/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargeTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFullyClosedLctx
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlue
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireIndBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Builders
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Lctx
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2AlgNameBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndDecl
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Capstone Sound Step — Compiled `V2IndObs` Callee & `GEnvIndState` Model Discharges
(`SingleFile/UnivV2CapstoneSoundStepInd`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/
`abbrev .*Hyp`**):

1. **Compiled `V2IndObsHeaderCallees` Discharge (`17/17`):**
   - `v2Obs_headerCallees_of_canon`: proves `V2IndObsHeaderCallees (sfV2IndCanonPreEnv ...)`
     directly from real compiled `sfCanonΓL1 lkSfRtLiveMod ro`,
     `sfV2IndPreEnv_has_check_dup_lparams`, and `sfCanonΓL1_has_v2_ngen_init` (`0` extern hyps!).
2. **Compiled `V2IndObsStage2Callees` Discharge (`22/22`):**
   - `v2Obs_stage2Callees_of_canon`: proves `V2IndObsStage2Callees (sfV2IndCanonPreEnv ...)`
     directly from real compiled `sfCanonΓL1 lkSfRtLiveMod ro`, `sfMpzBoundLeCompiledEnv`, and
     compiled `SimpleInductV2` WPs (`lk_v2_ind_has_occ`, `lk_v2_ind_mk_short_name`,
     `lk_v2_ind_name_in_list`, `lk_v2_ind_check_flags_and_elim` — BOTH `lkV2IndCheckFlagsSpec`
     AND `v2IndCheckFlagsAndElimSpec`) (`0` extern hypotheses!).
3. **`GEnvIndState` -> `V2IndObsStage1Model` & `V2IndObsStage3Model` Discharges:**
   - `v2Obs_stage1Model_of_gEnvIndState`: discharges `V2IndObsStage1Model.{10}` from
     `GEnvIndState boundedHierarchy8 budSub env` + `hPos` (`1 ≤ us.getD i 0`).
   - `v2Obs_nonRec_eraseInd_dummy_of_stage1`: discharges the non-recursive `v2Obs_eraseInd` dummy
     typing obligation of `V2IndObsStage3Model` from `GEnvIndState boundedHierarchy8 budSub env`,
     `v2Stage1CheckOk`, `hPos`, `hTele7` (`lps = [] ∨ VTelescopeWFB (fun k => k ≤ 7) ...`), and
     `(resLvl.inst ls1).eval v = 0 ∨ ((resLvl.inst ls1).eval v + 1 ≤ 8 ∧ ...)` (`Prop` or
     constant-level `Sort 0..7` inductives).
   - `v2Obs_addIndTypes_gEnvModel_of_gEnvIndState`: extends ANY `GEnvIndState H budSub env` to
     `GEnvModel H budInd envInd ∧ DefEqsSynInvB InBound budInd envInd ∧
     DefEqsAppInvCastB InBound budInd envInd (fun _ _ _ _ _ _ => False)` on `vd0.addIndTypes env`
     (ZERO `hNotIndTy` restriction!).
   - `v2Obs_stage3Model_of_gEnvIndState`: discharges `V2IndObsStage3Model.{10}` directly from
     `GEnvIndState boundedHierarchy8 budSub env` + `EnvFreshAligned` + `Sort 0..7` ceiling bounds!
4. **Discharged Compiled MR 183 Extraction Wrapper
   (`v2Obs_ad_add_inductive_extract_compiled_discharged`):**
   plugs compiled `V2IndObsHeaderCallees`, compiled `V2IndObsStage2Callees`, `V2IndObsStage1Model`,
   and `V2IndObsStage3Model` into `UnivV2IndObsDischargeTop.v2Obs_ad_add_inductive_extract_closed`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepInd

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObj2 Core.Spec Core.ProofsCoreAlgName
open Core.ProofsCoreAlgLevel2
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open Spec Spec.Model Spec.ModelCastBase Spec.ModelCastInd Spec.Consistency
open Spec.TcEnvMetaCastCore Spec.TcEnvMetaCastInv Spec.CallSafeAdequacy
open Kernel SimpleInductV2 Wp FullWpCanon FullWpBadHdr FullWpL1Env FullWpL1Env2
open FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivArenaDriverWpBase UnivArenaDriverWpModeV
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open UnivTcCicEnvWpBridges (lkExprEqvExtSpec)
open UnivTcCicEnvWpCompiled (sfLowerExtraSpecs sfLowerBaseEnv)
open UnivTcFullCicBase (LkExprLevelsBound)
open UnivTcFullCicCastEnv (TrEnvCastB)
open UnivTcTotalTermBase (LiveLctxChainMemSafe)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_extra sfMpzBoundLe_lift_asm)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv)
open UnivV2Layer1bGlue (sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1)
open UnivTcBudgetStepSoundL1 (sfTcReachL1Fns)
open UnivMetaCrNormEnc UnivMetaCrNormGlue UnivMetaCrNormSoundBase UnivMetaCrNormSound
open UnivMetaCrNormCastBase UnivMetaCrNormTop
open UnivGEnvIndBase UnivGEnvIndSound UnivGEnvIndDecl
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeL1
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecks1
open UnivV2SimpleIndExtractTop
open UnivV2CapstoneWireIndBase
open UnivV2CapstoneWireInd2Builders UnivV2CapstoneWireInd2Lctx
open UnivV2CapstoneWireInd2AlgNameBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage12
open UnivV2IndObsStage3Base UnivV2IndObsStage3Walk UnivV2IndObsStage3TeleBase
open UnivV2IndObsStage3Main UnivV2IndObsStage4
open UnivV2IndObsDischargeL1 UnivV2IndObsDischargePass5Base UnivV2IndObsDischargeTop
open UnivV2IndObsFullyClosedLctx

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2CapstoneSoundStepInd leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

/-! ## 0. Private Helpers: `sfV2IndPreEnv` Lifting & `v2IndCheckFlagsAndElimSpec` Restriction -/

private theorem ind_l1_to_base {ro : RoState} {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hHas : (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S) :
    (sfV2IndL1L2Base ro).Has nm S := by
  intro xs m Q X hs
  have h0 := hHas xs m Q X hs
  have hBoth : nm ∈ lkSfRtLiveMod.fns.map Fn.name ∧
      sfCanonΓL1 lkSfRtLiveMod ro nm as bs xs m Q (fun _ _ _ _ => False) := by
    unfold sfCanonΓL1 at h0 ⊢
    generalize lkSfRtLiveMod.fns = fns at h0 ⊢
    have h1 := foldFnEnv_xFree ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) fns
      nm as bs xs m Q X (fun _ _ _ _ => False) h0
    have hDom : EnvDomSub (foldFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) fns)
        (fns.map Fn.name) := by
      simpa only [List.append_nil] using
        envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := fns) envDomSub_bot
    exact ⟨hDom nm as bs xs m Q _ h1, h1⟩
  exact Or.inl hBoth

private theorem ind_sfCanonΓL1_has_reachL1_sig (ro : RoState) {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (hSig : (sfTcReachL1Fns.map Fn.sig).contains (nm, as, bs) = true)
    (hHas : (sfMpzBoundLeCompiledEnv sfBotCodeSpec).Has nm S) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S := by
  intro xs m Q X hs
  obtain ⟨f, hf, hEq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hSig)
  cases f with
  | mk fn fa fr fb =>
    dsimp only [Fn.sig] at hEq
    rcases Prod.mk.inj hEq with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    exact sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 ro
      (fun _ _ _ _ _ _ _ _ _ h => h.elim) hf (hHas xs m Q X hs)

private theorem ind_reachL1_2sigs :
    (sfTcReachL1Fns.map Fn.sig).contains ("lk_name_eq", [i64, i64, i64], [i32]) = true ∧
    (sfTcReachL1Fns.map Fn.sig).contains
      ("lk_level_normalizes_to_zero", [i64, i64], [i32]) = true := by
  have h :
      ((sfTcReachL1Fns.map Fn.sig).contains ("lk_name_eq", [i64, i64, i64], [i32]) &&
       (sfTcReachL1Fns.map Fn.sig).contains ("lk_level_normalizes_to_zero", [i64, i64], [i32])) =
        true := by t_kernel_rfl
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1, h.2⟩

private theorem ind_sfCanonΓL1_has_name_eq (ro : RoState) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_eq" Core.ProofsCoreAlgName.lkNameEqSpec :=
  ind_sfCanonΓL1_has_reachL1_sig ro ind_reachL1_2sigs.1
    (sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec).hRtCore.nameEq_has)

private theorem ind_sfCanonΓL1_has_norm_zero (ro : RoState) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_normalizes_to_zero"
      lkLevelNormalizesToZeroSpec :=
  ind_sfCanonΓL1_has_reachL1_sig ro ind_reachL1_2sigs.2
    (sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec).hRtCore.normZero_has)

private theorem ind_sfCanonΓL1_has_alloc_string (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_alloc_string" lkAllocStringSpec := by
  have hM : List.Sublist [LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap.c0_mheap_malloc]
      LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap.c0MultiHeapMod.fns :=
    an_sub_filt (fun f => f.name == "c0_mheap_malloc") (by t_kernel_rfl)
  have hO : List.Sublist [Runtime.LeanObj.lk_alloc_string] Runtime.LeanObj.lkObj_fns :=
    an_sub_filt (fun f => f.name == "lk_alloc_string") (by t_kernel_rfl)
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap.c0_mheap_malloc])
    (f := Runtime.LeanObj.lk_alloc_string)
    (an_core_sub_rtCoreEnv (by
      simpa only [List.append_nil] using an_name_sub_core hM hO (List.nil_sublist _)))
    (by t_kernel_rfl) Runtime.LeanObj.lk_alloc_string_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_alloc_string_wp _ (FullWpBadHdr.sfCanonΓL1_has_mheap_malloc ro hnd) xs m Q _ hs

private theorem ind_preEnv_has_of_split {ro : RoState} {Γbase : Env} (hx : EnvXFree Γbase)
    {pre post : List Fn} {f : Fn} {S : Spec f.as f.rs}
    (hsp : sfV2IndPreFns = pre ++ f :: post)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp (foldFnEnv ro sfBotCodeSpec Γbase pre) f.body xs m Q (fun _ _ _ _ => False))
    (hxf : S.XFree) :
    (sfV2IndPreEnv ro sfBotCodeSpec Γbase).Has f.name S := by
  have hnd31 : (sfV2IndPreFns.map Fn.name).Nodup := by
    have hnd := lkSfV2SimpleInd_names_nodup
    rw [sfV2Ind_split32_eq, List.map_append, List.nodup_append] at hnd
    exact hnd.1
  have hnp : f.name ∉ post.map Fn.name := by
    rw [hsp, List.map_append, List.map_cons, List.nodup_append] at hnd31
    exact (List.nodup_cons.mp hnd31.2.1).1
  unfold sfV2IndPreEnv
  rw [hsp]
  exact foldFnEnv_has_of_funcWp_split (f := f) hx hnp hwp hxf

private theorem ind_not_in_pre {ro : RoState} {Γbase : Env} (hx : EnvXFree Γbase)
    {fs : List Fn} {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hHas : Γbase.Has nm S) (hNot : nm ∉ fs.map Fn.name) :
    (foldFnEnv ro sfBotCodeSpec Γbase fs).Has nm S := by
  intro xs m Q X hs
  rw [foldFnEnv_eq_of_not_mem hNot]
  exact hx nm as bs xs m Q X (fun _ _ _ _ => False) (hHas xs m Q X hs)

private theorem ind_lift_base_to_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hHas : (sfV2IndPreEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro)).Has nm S) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has nm S :=
  fun xs m Q X hs =>
    sfV2IndPreEnv_l1l2_le_canon deps api hL2Sub ro hL1Le hB128 _ _ _ xs m Q X (hHas xs m Q X hs)

private theorem ind_lift_l1_to_preBase (ro : RoState) {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (hHas : (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S) :
    (sfV2IndPreEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro)).Has nm S :=
  fun xs m Q X hs =>
    sfV2IndL1L2Base_le_preEnv ro sfBotCodeSpec _ _ _ xs m Q X
      (ind_l1_to_base hHas xs m Q X hs)

private def indFlagsCallees : List Sym :=
  ["lk_indtype_is_impredicative", "lk_indtype_is_k", "lk_indtype_has_projections",
   "lk_indtype_has_eta", "lk_indtype_has_large_elim", "lk_level_normalizes_to_zero",
   "lk_is_scalar", "lk_obj_tag", "lk_ctor_get", "lk_ctor_decl_type",
   "lk_v2_ind_has_occ", "lk_v2_ind_mk_short_name", "lk_inc", "lk_dec",
   "lk_v2_ind_name_in_list", "lk_name_append_index_after",
   "lk_level_mk_param", "lk_level_zero"]

private theorem ind_v2IndFlagsSpec_restrict {Γ1 Γ2 : Env}
    (hAg : ∀ g ∈ indFlagsCallees, ∀ as bs xs m P E, Γ1 g as bs xs m P E → Γ2 g as bs xs m P E) :
    ∀ xs m Q X, v2IndCheckFlagsAndElimSpec Γ1 xs m Q X →
      v2IndCheckFlagsAndElimSpec Γ2 xs m Q X := by
  have cG : ∀ {fn as bs xs m K}, fn ∈ indFlagsCallees →
      v2Call Γ1 fn as bs xs K m → v2Call Γ2 fn as bs xs K m :=
    fun hmem ⟨P, h1, h2⟩ => ⟨P, hAg _ hmem _ _ _ _ _ _ h1, h2⟩
  have c0 : ∀ {fn as xs m K}, fn ∈ indFlagsCallees →
      v2Call0 Γ1 fn as xs K m → v2Call0 Γ2 fn as xs K m :=
    fun hmem h => cG hmem h
  have c1 : ∀ {fn as r xs m K}, fn ∈ indFlagsCallees →
      v2Call1 Γ1 fn as r xs K m → v2Call1 Γ2 fn as r xs K m :=
    fun hmem h => cG hmem h
  have hLF : ∀ {st off fn k1 k2 m}, fn ∈ indFlagsCallees →
      (∀ m', k1 m' → k2 m') →
      v2IndLoadFlag Γ1 st off fn k1 m → v2IndLoadFlag Γ2 st off fn k2 m :=
    fun hmem hk h => v2Rd64_mono h fun _ _ h1 =>
      v2Call1_mono (c1 hmem h1) fun fv _ h2 => by
        by_cases hf : fv ≠ 0#32
        · rw [ite_eq_left hf] at h2 ⊢; exact v2Wr32_mono h2 hk
        · rw [ite_eq_right hf] at h2 ⊢; exact v2Wr32_mono h2 hk
  have hInn : ∀ {st rt onO k t m} {onD1 onD2 : Mem 64 → Prop},
      (∀ m', onD1 m' → onD2 m') →
      v2IndIsRecInnerLoop Γ1 st rt onD1 onO k t m →
      v2IndIsRecInnerLoop Γ2 st rt onD2 onO k t m := by
    intro st rt onO k
    induction k with
    | zero =>
      intro t m onD1 onD2 hD h; dsimp only [v2IndIsRecInnerLoop] at h ⊢
      refine v2Call1_mono (c1 (by decide) h) fun sc m1 h1 => ?_
      by_cases hsc : sc ≠ 0#32
      · rw [ite_eq_left hsc] at h1 ⊢; exact hD _ h1
      · rw [ite_eq_right hsc] at h1 ⊢
        exact v2Call1_mono (c1 (by decide) h1) fun _ _ ⟨hn, hd⟩ => ⟨hn, hD _ hd⟩
    | succ n ih =>
      intro t m onD1 onD2 hD h; dsimp only [v2IndIsRecInnerLoop] at h ⊢
      refine v2Call1_mono (c1 (by decide) h) fun sc m1 h1 => ?_
      by_cases hsc : sc ≠ 0#32
      · rw [ite_eq_left hsc] at h1 ⊢; exact hD _ h1
      · rw [ite_eq_right hsc] at h1 ⊢
        refine v2Call1_mono (c1 (by decide) h1) fun tag m2 h2 => ?_
        by_cases htg : tag ≠ 7#32
        · rw [ite_eq_left htg] at h2 ⊢; exact hD _ h2
        · rw [ite_eq_right htg] at h2 ⊢
          refine v2Rd64_mono h2 fun _ _ h3 => v2Rd64_mono h3 fun _ _ h4 => ?_
          refine v2Call1_mono (c1 (by decide) h4) fun dom m3 h5 => ?_
          refine v2Call1_mono (c1 (by decide) h5) fun ho m4 h6 => ?_
          by_cases h2' : ho = 2#32
          · rw [ite_eq_left h2'] at h6 ⊢; exact h6
          · rw [ite_eq_right h2'] at h6 ⊢
            by_cases h0' : ho ≠ 0#32
            · rw [ite_eq_left h0'] at h6 ⊢; exact v2Wr32_mono h6 hD
            · rw [ite_eq_right h0'] at h6 ⊢
              exact v2Call1_mono (c1 (by decide) h6) fun bd m5 h7 => ih hD h7
  have hOut : ∀ {st rt onO k cs m} {onD1 onD2 : Mem 64 → Prop},
      (∀ m', onD1 m' → onD2 m') →
      v2IndIsRecOuterLoop Γ1 st rt onD1 onO k cs m →
      v2IndIsRecOuterLoop Γ2 st rt onD2 onO k cs m := by
    intro st rt onO k
    induction k with
    | zero =>
      intro cs m onD1 onD2 hD h
      exact v2Call1_mono (c1 (by decide) h) fun _ _ ⟨hn, hd⟩ => ⟨hn, hD _ hd⟩
    | succ n ih =>
      intro cs m onD1 onD2 hD h; dsimp only [v2IndIsRecOuterLoop] at h ⊢
      refine v2Call1_mono (c1 (by decide) h) fun sc m1 h1 => ?_
      by_cases hsc : sc ≠ 0#32
      · rw [ite_eq_left hsc] at h1 ⊢; exact hD _ h1
      · rw [ite_eq_right hsc] at h1 ⊢
        refine v2Call1_mono (c1 (by decide) h1) fun c0 m2 h2 => ?_
        refine v2Call1_mono (c1 (by decide) h2) fun t0 m3 ⟨ki, h3⟩ => ⟨ki, ?_⟩
        refine hInn (fun m4 h4 => v2Rd32_mono h4 fun ir _ h5 => ?_) h3
        by_cases hir : ir ≠ 0#32
        · rw [ite_eq_left hir] at h5 ⊢; exact hD _ h5
        · rw [ite_eq_right hir] at h5 ⊢
          exact v2Call1_mono (c1 (by decide) h5) fun tl m6 h6 => ih hD h6
  have hIsK : ∀ {st onE n ct k m} {onD1 onD2 : Mem 64 → Prop},
      (∀ m', onD1 m' → onD2 m') →
      v2IndIsKArityLoop Γ1 st onD1 onE n ct k m →
      v2IndIsKArityLoop Γ2 st onD2 onE n ct k m := by
    intro st onE n
    induction n with
    | zero =>
      intro ct k m onD1 onD2 hD h; dsimp only [v2IndIsKArityLoop] at h ⊢
      refine v2Call1_mono (c1 (by decide) h) fun sc m1 h1 => ?_
      by_cases hsc : sc ≠ 0#32
      · rw [ite_eq_left hsc] at h1 ⊢; exact hD _ h1
      · rw [ite_eq_right hsc] at h1 ⊢
        exact v2Call1_mono (c1 (by decide) h1) fun _ _ ⟨hn, hd⟩ => ⟨hn, hD _ hd⟩
    | succ n' ih =>
      intro ct k m onD1 onD2 hD h; dsimp only [v2IndIsKArityLoop] at h ⊢
      refine v2Call1_mono (c1 (by decide) h) fun sc m1 h1 => ?_
      by_cases hsc : sc ≠ 0#32
      · rw [ite_eq_left hsc] at h1 ⊢; exact hD _ h1
      · rw [ite_eq_right hsc] at h1 ⊢
        refine v2Call1_mono (c1 (by decide) h1) fun tag m2 h2 => ?_
        by_cases htg : tag ≠ 7#32
        · rw [ite_eq_left htg] at h2 ⊢; exact hD _ h2
        · rw [ite_eq_right htg] at h2 ⊢
          refine v2Rd64_mono h2 fun np _ h3 => ?_
          by_cases hlt : ¬ (k.ult np = true)
          · rw [ite_eq_left hlt] at h3 ⊢; exact h3
          · rw [ite_eq_right hlt] at h3 ⊢
            exact v2Call1_mono (c1 (by decide) h3) fun bd m4 h4 => ih hD h4
  have hFr : ∀ {st rt ub onO n uc idx m} {onD1 onD2 : BitVec 64 → Mem 64 → Prop},
      (∀ u m', onD1 u m' → onD2 u m') →
      v2IndFreshElimLoop Γ1 st rt ub onD1 onO n uc idx m →
      v2IndFreshElimLoop Γ2 st rt ub onD2 onO n uc idx m := by
    intro st rt ub onO n
    induction n with
    | zero =>
      intro uc idx m onD1 onD2 hD h; dsimp only [v2IndFreshElimLoop] at h ⊢
      exact v2Rd64_mono h fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 =>
        v2Call1_mono (c1 (by decide) h2) fun _ _ ⟨h0, hd⟩ => ⟨h0, hD _ _ hd⟩
    | succ n' ih =>
      intro uc idx m onD1 onD2 hD h; dsimp only [v2IndFreshElimLoop] at h ⊢
      refine v2Rd64_mono h fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 => ?_
      refine v2Call1_mono (c1 (by decide) h2) fun hit m1 h3 => ?_
      by_cases hht : hit ≠ 0#32
      · rw [ite_eq_left hht] at h3 ⊢
        refine v2Call1_mono (c1 (by decide) h3) fun nu m2 h4 => ?_
        refine v2Call_mono (cG (by decide) h4) fun _ m3 h5 => ?_
        by_cases hnu : nu = 0#64
        · rw [ite_eq_left hnu] at h5 ⊢; exact cG (by decide) h5
        · rw [ite_eq_right hnu] at h5 ⊢; exact ih hD h5
      · rw [ite_eq_right hht] at h3 ⊢; exact hD _ _ h3
  have hPick : ∀ {st rt Q m},
      v2IndFlagsPickElim Γ1 st rt Q m → v2IndFlagsPickElim Γ2 st rt Q m := by
    intro st rt Q m h; dsimp only [v2IndFlagsPickElim] at h ⊢
    refine v2Call1_mono (c1 (by decide) h) fun ub m4 h4 => ?_
    by_cases h0 : ub = 0#64
    · rw [ite_eq_left h0] at h4 ⊢; exact h4
    · rw [ite_eq_right h0] at h4 ⊢
      refine v2Call_mono (c0 (by decide) h4) fun _ m5 ⟨n, h5⟩ => ⟨n, ?_⟩
      refine hFr (fun ucur m6 h6 => ?_) h5
      refine v2Call_mono (cG (by decide) h6) fun _ m7 h7 => ?_
      exact c1 (by decide) h7
  have hAfterK : ∀ {st rt Q m},
      v2IndFlagsAfterK Γ1 st rt Q m → v2IndFlagsAfterK Γ2 st rt Q m := by
    intro st rt Q m h; dsimp only [v2IndFlagsAfterK] at h ⊢
    refine v2Rd32_mono h fun hle _ h1 => ?_
    by_cases hle0 : hle ≠ 0#32
    · rw [ite_eq_left hle0] at h1 ⊢
      refine v2Rd32_mono h1 fun imp _ h2 => ?_
      by_cases himp : imp ≠ 0#32
      · rw [ite_eq_left himp] at h2 ⊢; exact h2
      · rw [ite_eq_right himp] at h2 ⊢
        refine v2Rd32_mono h2 fun nz _ h3 => ?_
        by_cases hnz : nz = 0#32
        · rw [ite_eq_left hnz] at h3 ⊢
          refine v2Rd64_mono h3 fun nc _ h4 => ?_
          by_cases hnc : (1#64 : BitVec 64).ult nc = true
          · rw [ite_eq_left hnc] at h4 ⊢; exact h4
          · rw [ite_eq_right hnc] at h4 ⊢
            refine v2Rd64_mono h4 fun nc2 _ h5 => ?_
            by_cases hnc2 : nc2 = 1#64
            · rw [ite_eq_left hnc2] at h5 ⊢
              refine v2Rd32_mono h5 fun he _ h6 => ?_
              by_cases hhe : he = 0#32
              · rw [ite_eq_left hhe] at h6 ⊢
                refine v2Rd32_mono h6 fun ik _ h7 => ?_
                by_cases hik : ik = 0#32
                · rw [ite_eq_left hik] at h7 ⊢; exact h7
                · rw [ite_eq_right hik] at h7 ⊢; exact hPick h7
              · rw [ite_eq_right hhe] at h6 ⊢; exact hPick h6
            · rw [ite_eq_right hnc2] at h5 ⊢; exact hPick h5
        · rw [ite_eq_right hnz] at h3 ⊢; exact hPick h3
    · rw [ite_eq_right hle0] at h1 ⊢
      refine v2Rd32_mono h1 fun ik _ h2 => ?_
      by_cases hik : ik ≠ 0#32
      · rw [ite_eq_left hik] at h2 ⊢; exact h2
      · rw [ite_eq_right hik] at h2 ⊢; exact c1 (by decide) h2
  have hAfterP : ∀ {st rt Q m},
      v2IndFlagsAfterProj Γ1 st rt Q m → v2IndFlagsAfterProj Γ2 st rt Q m := by
    intro st rt Q m h; dsimp only [v2IndFlagsAfterProj] at h ⊢
    refine v2Rd32_mono h fun ik _ h1 => ?_
    by_cases hik : ik ≠ 0#32
    · rw [ite_eq_left hik] at h1 ⊢
      refine v2Rd64_mono h1 fun rl _ h2 => ?_
      refine v2Call1_mono (c1 (by decide) h2) fun nz m2 h3 => ?_
      by_cases h2' : nz = 2#32
      · rw [ite_eq_left h2'] at h3 ⊢; exact h3
      · rw [ite_eq_right h2'] at h3 ⊢
        by_cases h0' : nz = 0#32
        · rw [ite_eq_left h0'] at h3 ⊢; exact h3
        · rw [ite_eq_right h0'] at h3 ⊢
          refine v2Rd64_mono h3 fun nc _ h4 => ?_
          by_cases hnc : nc ≠ 1#64
          · rw [ite_eq_left hnc] at h4 ⊢; exact h4
          · rw [ite_eq_right hnc] at h4 ⊢
            refine v2Rd64_mono h4 fun cs0 _ h5 => ?_
            refine v2Call1_mono (c1 (by decide) h5) fun c0 m4 h6 => ?_
            refine v2Call1_mono (c1 (by decide) h6) fun ct0 m5 ⟨n, h7⟩ => ⟨n, ?_⟩
            exact hIsK (fun _ hx => hAfterK hx) h7
    · rw [ite_eq_right hik] at h1 ⊢; exact hAfterK h1
  have hTail : ∀ {st rt Q m},
      v2IndFlagsElimTail Γ1 st rt Q m → v2IndFlagsElimTail Γ2 st rt Q m := by
    intro st rt Q m h; dsimp only [v2IndFlagsElimTail] at h ⊢
    refine v2Rd32_mono h fun hp _ h1 => ?_
    by_cases hhp : hp = 0#32
    · rw [ite_eq_left hhp] at h1 ⊢
      refine v2Rd32_mono h1 fun he _ h2 => ?_
      by_cases hhe : he ≠ 0#32
      · rw [ite_eq_left hhe] at h2 ⊢; exact h2
      · rw [ite_eq_right hhe] at h2 ⊢; exact hAfterP h2
    · rw [ite_eq_right hhp] at h1 ⊢
      refine v2Rd64_mono h1 fun nc _ h2 => ?_
      by_cases hnc : nc ≠ 1#64
      · rw [ite_eq_left hnc] at h2 ⊢; exact h2
      · rw [ite_eq_right hnc] at h2 ⊢
        refine v2Rd64_mono h2 fun ni _ h3 => ?_
        by_cases hni : ni ≠ 0#64
        · rw [ite_eq_left hni] at h3 ⊢; exact h3
        · rw [ite_eq_right hni] at h3 ⊢
          refine v2Rd32_mono h3 fun imp _ h4 => ?_
          by_cases himp : imp ≠ 0#32
          · rw [ite_eq_left himp] at h4 ⊢; exact h4
          · rw [ite_eq_right himp] at h4 ⊢
            refine v2Rd32_mono h4 fun he _ h5 => ?_
            by_cases hhe : he ≠ 0#32
            · rw [ite_eq_left hhe] at h5 ⊢
              refine v2Rd32_mono h5 fun ir _ h6 => ?_
              by_cases hir : ir ≠ 0#32
              · rw [ite_eq_left hir] at h6 ⊢; exact h6
              · rw [ite_eq_right hir] at h6 ⊢; exact hAfterP h6
            · rw [ite_eq_right hhe] at h5 ⊢; exact hAfterP h5
  rintro ⟨st, ⟨⟩⟩ m Q _ h; dsimp only [v2IndCheckFlagsAndElimSpec] at h ⊢
  refine v2Rd64_mono h fun rt _ h0 =>
    hLF (by decide) (fun _ h1 =>
      hLF (by decide) (fun _ h2 =>
        hLF (by decide) (fun _ h3 =>
          hLF (by decide) (fun _ h4 =>
            hLF (by decide) (fun _ h5 => ?_) h4) h3) h2) h1) h0
  have hAfterImp : ∀ {m2},
      v2Rd64 (st + 80#64) (fun cs0 m3 =>
        ∃ n, v2IndIsRecOuterLoop Γ1 st rt (v2IndFlagsElimTail Γ1 st rt Q) (Q (15#32, ()))
          n cs0 m3) m2 →
      v2Rd64 (st + 80#64) (fun cs0 m3 =>
        ∃ n, v2IndIsRecOuterLoop Γ2 st rt (v2IndFlagsElimTail Γ2 st rt Q) (Q (15#32, ()))
          n cs0 m3) m2 := fun h =>
    v2Rd64_mono h fun cs0 _ ⟨n, hn⟩ =>
      ⟨n, hOut (fun _ hx => hTail hx) hn⟩
  refine v2Rd32_mono h5 fun imp _ h6 => ?_
  by_cases himp : imp ≠ 0#32
  · rw [ite_eq_left himp] at h6 ⊢
    refine v2Rd64_mono h6 fun rl _ h7 => ?_
    refine v2Call1_mono (c1 (by decide) h7) fun z m3 h8 => ?_
    by_cases hz2 : z = 2#32
    · rw [ite_eq_left hz2] at h8 ⊢; exact h8
    · rw [ite_eq_right hz2] at h8 ⊢
      by_cases hz0 : z = 0#32
      · rw [ite_eq_left hz0] at h8 ⊢; exact h8
      · rw [ite_eq_right hz0] at h8 ⊢; exact hAfterImp h8
  · rw [ite_eq_right himp] at h6 ⊢; exact hAfterImp h6

/-! ## 1. Compiled `V2IndObsHeaderCallees` Discharge (`17/17`, `0` Extern Hyps!) -/

public section

/-- **Complete `17/17` Compiled `V2IndObsHeaderCallees` Discharge
(`v2Obs_headerCallees_of_canon`):** proves ALL `17` obligations of
`V2IndObsHeaderCallees (sfV2IndCanonPreEnv ...)` directly from real compiled
`sfCanonΓL1 lkSfRtLiveMod ro`, `sfV2IndPreEnv_has_check_dup_lparams`,
`sfCanonΓL1_has_v2_ngen_init`, `sfV2IndCanonPreEnv_postMono`, and `sfV2IndCanonPreEnv_conj`
with **ZERO** extern hypotheses! -/
theorem v2Obs_headerCallees_of_canon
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
    V2IndObsHeaderCallees (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) := by
  have hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup :=
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hGet := sfCanonΓL1_has_v2_getters ro hnd
  have lift : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S →
      (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has nm S :=
    fun h => ind_lift_base_to_canon deps api hL2Sub ro hL1Le hB128
      (ind_lift_l1_to_preBase ro h)
  have hDup : (sfV2IndPreEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro)).Has
      "lk_v2_ind_check_dup_lparams" lkV2IndCheckDupLparamsSpec :=
    sfV2IndPreEnv_has_check_dup_lparams ro (sfV2IndL1L2Base_xFree ro)
      (ind_l1_to_base hGet.1)
      (ind_l1_to_base (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd))
      (ind_l1_to_base (ind_sfCanonΓL1_has_name_eq ro))
  exact ⟨sfV2IndCanonPreEnv_postMono L1Mod L2PlainMod semL2Plain ro hSemM,
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA,
    lift hGet.1,
    lift (sfCanonΓL1_has_decl_kind ro hnd),
    lift hGet.2.2.2.2.2.1,
    lift hGet.2.2.2.1,
    lift hGet.2.2.2.2.1,
    lift hGet.2.2.1,
    lift (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd),
    ind_lift_base_to_canon deps api hL2Sub ro hL1Le hB128 hDup,
    lift hGet.2.2.2.2.2.2.2.2.1,
    lift hGet.2.1,
    lift hGet.2.2.2.2.2.2.1,
    lift hGet.2.2.2.2.2.2.2.1,
    lift (sfCanonΓL1_has_mheap_malloc ro hnd),
    lift (sfCanonΓL1_has_lctx_init ro hnd),
    lift (sfCanonΓL1_has_v2_ngen_init ro hnd)⟩

/-! ## 2. Compiled `V2IndObsPosHelperCallees` & `V2IndObsStage2Callees` (`0` Extern Hyps!) -/

end

private theorem ind_sfCanonΓL1_has_expr_eqv_v2 (ro : RoState) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_eqv" v2ExprEqvSpec := by
  have hSig : (sfTcReachL1Fns.map Fn.sig).contains
      ("lk_expr_eqv", [i64, i64, i64, i64], [i32]) = true := by t_kernel_rfl
  have hHeap := ind_sfCanonΓL1_has_reachL1_sig ro hSig
    (sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec).hExprEqvHeap)
  exact fun xs m Q X hs => hHeap xs m Q X (v2_exprEqv_of_heap hs)

private theorem ind_sfLowerExtraSpecs_nodup (Ψ : CodeSpecEnv) :
    ((sfLowerExtraSpecs Ψ).map SpecEntry.name).Nodup := by
  have h : (sfLowerExtraSpecs Ψ).map SpecEntry.name =
      [ "lk_drop_children", "lk_dec", "lk_lit_mk_nat", "lk_expr_mk_lit", "lk_name_mk_str"
      , "lk_expr_mk_const", "lk_expr_mk_app", "lk_list_cons", "lk_mk_const_str1"
      , "lk_mk_const_str2", "lk_level_mk_succ", "lk_expr_mk_sort", "lk_nat_sub"
      , "lk_expr_instantiate_lparams", "lk_expr_eq_core", "lk_expr_eqv", "lk_hmap_insert"
      , "lk_level_check_with_vis", "lk_level_check_structural", "lk_str_lit_to_ctor"
      , "lk_expr_map_find", "lk_expr_map_insert", "lk_expr_pset_contains_ordered"
      , "lk_expr_pset_contains", "lk_expr_pset_insert", "lk_lit_type", "lk_is_str_oflist_app"
      , "lk_lctx_find_decl", "lk_lctx_find_decl_fvar", "lk_lctx_is_let_fvar"
      , "lk_lctx_get_let_value", "lk_lctx_whnf_fvar", "lk_sf_env_is_quot_init"
      , "lk_sf_env_find_local", "lk_env_find_rt", "lk_tc_check_level", "lk_tc_is_nat_succ"
      , "lk_tc_is_delta", "lk_apply_rev_args", "lk_tc_unfold_definition_core"
      , "lk_tc_unfold_definition", "lk_sf_tc_unfold_app_spine", "lk_cpp0_try_reduce_accel"
      , "lk_cpp0_try_reduce_accel_gated", "lk_tc_accel_dispatch"
      , "lk_sf_tc_unfold_definition" ] := rfl
  rw [h]; decide

private theorem ind_sfCanonΓL1_has_expr_eqv_ext (ro : RoState) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_eqv" lkExprEqvExtSpec := by
  have hSig : (sfTcReachL1Fns.map Fn.sig).contains
      ("lk_expr_eqv", [i64, i64, i64, i64], [i32]) = true := by t_kernel_rfl
  exact ind_sfCanonΓL1_has_reachL1_sig ro hSig
    (sfMpzBoundLe_lift_asm (fun xs m Q X hs =>
      Or.inl (Or.inl (Or.inr
        (Env.Sat.has_of_noExit_false
          (e := { name := "lk_expr_eqv", as := [i64, i64, i64, i64], rs := [i32],
                  spec := lkExprEqvExtSpec })
          (Env.Sat.ofTable_self (ind_sfLowerExtraSpecs_nodup sfBotCodeSpec))
          (by
            dsimp only [sfLowerExtraSpecs]
            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
          rfl xs m Q X hs)))))

private theorem ind_hasOccSpec_restrict {Γ1 Γ2 : Env}
    (hAg : ∀ g ∈ (["lk_is_scalar", "c0_mheap_malloc", "c0_mheap_free", "lk_obj_tag",
        "lk_ctor_get", "lk_name_eq"] : List Sym),
      ∀ as bs xs m P E, Γ1 g as bs xs m P E → Γ2 g as bs xs m P E) :
    ∀ xs m Q X, v2IndHasOccSpec Γ1 xs m Q X → v2IndHasOccSpec Γ2 xs m Q X := by
  have cG : ∀ {fn as bs xs m K}, fn ∈ (["lk_is_scalar", "c0_mheap_malloc", "c0_mheap_free",
      "lk_obj_tag", "lk_ctor_get", "lk_name_eq"] : List Sym) →
      v2Call Γ1 fn as bs xs K m → v2Call Γ2 fn as bs xs K m :=
    fun hm ⟨P, h1, h2⟩ => ⟨P, hAg _ hm _ _ _ _ _ _ h1, h2⟩
  have cG1 : ∀ {fn as r xs m K}, fn ∈ (["lk_is_scalar", "c0_mheap_malloc", "c0_mheap_free",
      "lk_obj_tag", "lk_ctor_get", "lk_name_eq"] : List Sym) →
      v2Call1 Γ1 fn as r xs K m → v2Call1 Γ2 fn as r xs K m :=
    fun hm ⟨P, h1, h2⟩ => ⟨P, hAg _ hm _ _ _ _ _ _ h1, h2⟩
  have hLp : ∀ {pool indN stk Q1 Q2 k sp m}, (∀ r m', Q1 r m' → Q2 r m') →
      v2IndHasOccLoop Γ1 pool indN stk Q1 k sp m →
      v2IndHasOccLoop Γ2 pool indN stk Q2 k sp m := by
    intro pool indN stk Q1 Q2 k
    induction k with
    | zero => intro sp m hQ ⟨h1, h2⟩; exact ⟨h1, hQ _ _ h2⟩
    | succ n ih =>
      intro sp m hQ h; dsimp only [v2IndHasOccLoop] at h ⊢
      by_cases hu : (0#64 : BitVec 64).ult sp = true
      · rw [ite_eq_left hu] at h ⊢
        refine v2Rd64_mono h fun cur m0 h0 => ?_
        by_cases hc0 : cur = 0#64
        · rw [ite_eq_left hc0] at h0 ⊢; exact ih hQ h0
        · rw [ite_eq_right hc0] at h0 ⊢
          refine v2Call1_mono (cG1 (by decide) h0) fun sc m1 h1 => ?_
          by_cases hsc : sc ≠ 0#32
          · rw [ite_eq_left hsc] at h1 ⊢; exact ih hQ h1
          · rw [ite_eq_right hsc] at h1 ⊢
            refine v2Call1_mono (cG1 (by decide) h1) fun tag m2 h2 => ?_
            by_cases h4 : tag = 4#32
            · rw [ite_eq_left h4] at h2 ⊢
              refine v2Call1_mono (cG1 (by decide) h2) fun cn m3 h3 =>
                v2Call1_mono (cG1 (by decide) h3) fun eq m4 h4' => ?_
              by_cases heq : eq ≠ 0#32
              · rw [ite_eq_left heq] at h4' ⊢; exact hQ _ _ h4'
              · rw [ite_eq_right heq] at h4' ⊢; exact ih hQ h4'
            · rw [ite_eq_right h4] at h2 ⊢
              by_cases h5 : tag = 5#32
              · rw [ite_eq_left h5] at h2 ⊢
                by_cases ho : (512#64 : BitVec 64).ult ((sp - 1#64) + 2#64) = true
                · rw [ite_eq_left ho] at h2 ⊢; exact hQ _ _ h2
                · rw [ite_eq_right ho] at h2 ⊢
                  exact v2Call1_mono (cG1 (by decide) h2) fun _ _ h3 =>
                    v2Wr64_mono h3 fun _ h4' =>
                      v2Call1_mono (cG1 (by decide) h4') fun _ _ h5' =>
                        v2Wr64_mono h5' fun _ h6 => ih hQ h6
              · rw [ite_eq_right h5] at h2 ⊢
                by_cases h67 : tag = 6#32 ∨ tag = 7#32
                · rw [ite_eq_left h67] at h2 ⊢
                  by_cases ho : (512#64 : BitVec 64).ult ((sp - 1#64) + 2#64) = true
                  · rw [ite_eq_left ho] at h2 ⊢; exact hQ _ _ h2
                  · rw [ite_eq_right ho] at h2 ⊢
                    exact v2Call1_mono (cG1 (by decide) h2) fun _ _ h3 =>
                      v2Wr64_mono h3 fun _ h4' =>
                        v2Call1_mono (cG1 (by decide) h4') fun _ _ h5' =>
                          v2Wr64_mono h5' fun _ h6 => ih hQ h6
                · rw [ite_eq_right h67] at h2 ⊢
                  by_cases h8 : tag = 8#32
                  · rw [ite_eq_left h8] at h2 ⊢
                    by_cases ho : (512#64 : BitVec 64).ult ((sp - 1#64) + 3#64) = true
                    · rw [ite_eq_left ho] at h2 ⊢; exact hQ _ _ h2
                    · rw [ite_eq_right ho] at h2 ⊢
                      exact v2Call1_mono (cG1 (by decide) h2) fun _ _ h3 =>
                        v2Wr64_mono h3 fun _ h4' =>
                          v2Call1_mono (cG1 (by decide) h4') fun _ _ h5' =>
                            v2Wr64_mono h5' fun _ h6 =>
                              v2Call1_mono (cG1 (by decide) h6) fun _ _ h7 =>
                                v2Wr64_mono h7 fun _ h8' => ih hQ h8'
                  · rw [ite_eq_right h8] at h2 ⊢
                    by_cases h10 : tag = 10#32
                    · rw [ite_eq_left h10] at h2 ⊢
                      by_cases ho : (512#64 : BitVec 64).ult ((sp - 1#64) + 1#64) = true
                      · rw [ite_eq_left ho] at h2 ⊢; exact hQ _ _ h2
                      · rw [ite_eq_right ho] at h2 ⊢
                        exact v2Call1_mono (cG1 (by decide) h2) fun _ _ h3 =>
                          v2Wr64_mono h3 fun _ h4' => ih hQ h4'
                    · rw [ite_eq_right h10] at h2 ⊢
                      by_cases h11 : tag = 11#32
                      · rw [ite_eq_left h11] at h2 ⊢
                        by_cases ho : (512#64 : BitVec 64).ult ((sp - 1#64) + 1#64) = true
                        · rw [ite_eq_left ho] at h2 ⊢; exact hQ _ _ h2
                        · rw [ite_eq_right ho] at h2 ⊢
                          exact v2Call1_mono (cG1 (by decide) h2) fun _ _ h3 =>
                            v2Wr64_mono h3 fun _ h4' => ih hQ h4'
                      · rw [ite_eq_right h11] at h2 ⊢; exact ih hQ h2
      · rw [ite_eq_right hu] at h ⊢; exact hQ _ _ h
  rintro ⟨rt, pool, indN, e, ⟨⟩⟩ m Q _ h; dsimp only [v2IndHasOccSpec] at h ⊢
  by_cases he : e = 0#64
  · rw [ite_eq_left he] at h ⊢; exact h
  · rw [ite_eq_right he] at h ⊢
    refine v2Call1_mono (cG1 (by decide) h) fun sc m1 h1 => ?_
    by_cases hsc : sc ≠ 0#32
    · rw [ite_eq_left hsc] at h1 ⊢; exact h1
    · rw [ite_eq_right hsc] at h1 ⊢
      refine v2Call1_mono (cG1 (by decide) h1) fun raw m2 h2 => ?_
      by_cases hr : raw = 0#64
      · rw [ite_eq_left hr] at h2 ⊢; exact h2
      · rw [ite_eq_right hr] at h2 ⊢
        refine v2Wr64_mono h2 fun m3 ⟨k, hk⟩ => ⟨k, hLp (fun res m4 h4 => cG (by decide) h4) hk⟩

private theorem ind_isValidAppSpec_restrict {Γ1 Γ2 : Env}
    (hAg : ∀ g ∈ (["lk_is_scalar", "lk_obj_tag", "lk_ctor_get", "lk_expr_eqv",
        "lk_v2_ind_has_occ"] : List Sym),
      ∀ as bs xs m P E, Γ1 g as bs xs m P E → Γ2 g as bs xs m P E) :
    ∀ xs m Q X, v2IndIsValidAppSpec Γ1 xs m Q X → v2IndIsValidAppSpec Γ2 xs m Q X := by
  have cG1 : ∀ {fn as r xs m K}, fn ∈ (["lk_is_scalar", "lk_obj_tag", "lk_ctor_get",
      "lk_expr_eqv", "lk_v2_ind_has_occ"] : List Sym) →
      v2Call1 Γ1 fn as r xs K m → v2Call1 Γ2 fn as r xs K m :=
    fun hm ⟨P, h1, h2⟩ => ⟨P, hAg _ hm _ _ _ _ _ _ h1, h2⟩
  have hUnw : ∀ {st onD1 onD2 onF k cur cnt m}, (∀ c n m', onD1 c n m' → onD2 c n m') →
      v2IndValidAppUnwind Γ1 st onD1 onF k cur cnt m →
      v2IndValidAppUnwind Γ2 st onD2 onF k cur cnt m := by
    intro st onD1 onD2 onF k; induction k with
    | zero =>
      intro cur cnt m hD h; dsimp only [v2IndValidAppUnwind] at h ⊢
      refine v2Call1_mono (cG1 (by decide) h) fun sc m1 h1 => ?_
      by_cases hsc : sc ≠ 0#32
      · rw [ite_eq_left hsc] at h1 ⊢; exact hD _ _ _ h1
      · rw [ite_eq_right hsc] at h1 ⊢
        exact v2Call1_mono (cG1 (by decide) h1) fun _ _ ⟨hn, hd⟩ => ⟨hn, hD _ _ _ hd⟩
    | succ n ih =>
      intro cur cnt m hD h; dsimp only [v2IndValidAppUnwind] at h ⊢
      refine v2Call1_mono (cG1 (by decide) h) fun sc m1 h1 => ?_
      by_cases hsc : sc ≠ 0#32
      · rw [ite_eq_left hsc] at h1 ⊢; exact hD _ _ _ h1
      · rw [ite_eq_right hsc] at h1 ⊢
        refine v2Call1_mono (cG1 (by decide) h1) fun tag m2 h2 => ?_
        by_cases ht : tag ≠ 5#32
        · rw [ite_eq_left ht] at h2 ⊢; exact hD _ _ _ h2
        · rw [ite_eq_right ht] at h2 ⊢
          by_cases hge : ¬ (cnt.ult 32#64 = true)
          · rw [ite_eq_left hge] at h2 ⊢; exact h2
          · rw [ite_eq_right hge] at h2 ⊢
            exact v2Call1_mono (cG1 (by decide) h2) fun _ _ h3 =>
              v2Wr64_mono h3 fun _ h4 =>
                v2Call1_mono (cG1 (by decide) h4) fun _ _ h5 => ih hD h5
  have hPar : ∀ {st onD1 onD2 onR k i m}, (∀ i' m', onD1 i' m' → onD2 i' m') →
      v2IndValidAppParams Γ1 st onD1 onR k i m →
      v2IndValidAppParams Γ2 st onD2 onR k i m := by
    intro st onD1 onD2 onR k; induction k with
    | zero =>
      intro i m hD h; dsimp only [v2IndValidAppParams] at h ⊢
      exact v2Rd64_mono h fun _ _ ⟨hn, hd⟩ => ⟨hn, hD _ _ hd⟩
    | succ n ih =>
      intro i m hD h; dsimp only [v2IndValidAppParams] at h ⊢
      refine v2Rd64_mono h fun np m1 h1 => ?_
      by_cases hu : i.ult np = true
      · rw [ite_eq_left hu] at h1 ⊢
        refine v2Rd64_mono h1 fun _ _ h2 => v2Rd64_mono h2 fun _ _ h3 =>
          v2Rd64_mono h3 fun _ _ h4 => v2Rd64_mono h4 fun _ _ h5 =>
            v2Call1_mono (cG1 (by decide) h5) fun heq m2 h6 => ?_
        by_cases h2' : heq = 2#32
        · rw [ite_eq_left h2'] at h6 ⊢; exact h6
        · rw [ite_eq_right h2'] at h6 ⊢
          by_cases h0' : heq = 0#32
          · rw [ite_eq_left h0'] at h6 ⊢; exact h6
          · rw [ite_eq_right h0'] at h6 ⊢; exact ih hD h6
      · rw [ite_eq_right hu] at h1 ⊢; exact hD _ _ h1
  have hIdxs : ∀ {st cnt out Q k i m},
      v2IndValidAppIdxs Γ1 st cnt out Q k i m →
      v2IndValidAppIdxs Γ2 st cnt out Q k i m := by
    intro st cnt out Q k; induction k with
    | zero => intro i m h; exact h
    | succ n ih =>
      intro i m h; dsimp only [v2IndValidAppIdxs] at h ⊢
      by_cases hu : i.ult cnt = true
      · rw [ite_eq_left hu] at h ⊢
        refine v2Rd64_mono h fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 =>
          v2Rd64_mono h2 fun _ _ h3 => v2Rd64_mono h3 fun _ _ h4 =>
            v2Call1_mono (cG1 (by decide) h4) fun ho m1 h5 => ?_
        by_cases h2' : ho = 2#32
        · rw [ite_eq_left h2'] at h5 ⊢; exact h5
        · rw [ite_eq_right h2'] at h5 ⊢
          by_cases h0' : ho ≠ 0#32
          · rw [ite_eq_left h0'] at h5 ⊢; exact h5
          · rw [ite_eq_right h0'] at h5 ⊢
            by_cases hout : out = 0#64
            · rw [ite_eq_left hout] at h5 ⊢; exact ih h5
            · rw [ite_eq_right hout] at h5 ⊢
              exact v2Rd64_mono h5 fun _ _ h6 => v2Rd64_mono h6 fun _ _ h7 =>
                v2Wr64_mono h7 fun _ h8 => ih h8
      · rw [ite_eq_right hu] at h ⊢; exact h
  rintro ⟨st, t, out, ⟨⟩⟩ m Q _ h; dsimp only [v2IndIsValidAppSpec] at h ⊢
  refine v2Rd64_mono h fun np0 _ h0 => v2Rd64_mono h0 fun ni0 _ ⟨k1, hk1⟩ => ⟨k1, ?_⟩
  refine hUnw (fun cur cnt m1 h1 => ?_) hk1
  by_cases hc : cnt ≠ np0 + ni0
  · rw [ite_eq_left hc] at h1 ⊢; exact h1
  · rw [ite_eq_right hc] at h1 ⊢
    rcases h1 with ⟨k2, hk2⟩; refine ⟨k2, ?_⟩
    have hRev : ∀ {k lo hi m2} {K1 K2 : Mem 64 → Prop}, (∀ m', K1 m' → K2 m') →
        v2IndValidAppRev st K1 k lo hi m2 → v2IndValidAppRev st K2 k lo hi m2 := by
      intro k; induction k with
      | zero => intro lo hi m2 K1 K2 hK ⟨h1, h2⟩; exact ⟨h1, hK _ h2⟩
      | succ n ih =>
        intro lo hi m2 K1 K2 hK h; dsimp only [v2IndValidAppRev] at h ⊢
        by_cases hu : (lo + 1#64).ult hi = true
        · rw [ite_eq_left hu] at h ⊢
          exact v2Rd64_mono h fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 =>
            v2Wr64_mono h2 fun _ h3 => v2Wr64_mono h3 fun _ h4 => ih hK h4
        · rw [ite_eq_right hu] at h ⊢; exact hK _ h
    refine hRev (fun m2 h2 =>
      v2Rd64_mono h2 fun _ _ h3 => v2Rd64_mono h3 fun _ _ h4 => v2Rd64_mono h4 fun _ _ h5 =>
        v2Call1_mono (cG1 (by decide) h5) fun heq m3 h6 => ?_) hk2
    by_cases h2' : heq = 2#32
    · rw [ite_eq_left h2'] at h6 ⊢; exact h6
    · rw [ite_eq_right h2'] at h6 ⊢
      by_cases h0' : heq = 0#32
      · rw [ite_eq_left h0'] at h6 ⊢; exact h6
      · rw [ite_eq_right h0'] at h6 ⊢
        rcases h6 with ⟨k3, hk3⟩
        exact ⟨k3, hPar (fun _ _ ⟨k4, hk4⟩ => ⟨k4, hIdxs hk4⟩) hk3⟩

public section

/-- **Complete `13/13` Compiled `V2IndObsPosHelperCallees` Discharge
(`v2Obs_posHelperCallees_of_canon_core`, `0` Extern Hyps!):**
discharges ALL `13` obligations of `V2IndObsPosHelperCallees (sfV2IndCanonPreEnv ...)` directly
from real compiled `sfCanonΓL1 lkSfRtLiveMod ro`, `sfMpzBoundLeCompiledEnv`, and `sfV2IndPreFns`
(`lk_v2_ind_has_occ` BOTH specs + `lk_v2_ind_is_valid_app` BOTH specs)! -/
theorem v2Obs_posHelperCallees_of_canon_core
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
    V2IndObsPosHelperCallees (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) := by
  have hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup :=
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hGet := sfCanonΓL1_has_v2_getters ro hnd
  have hx0 : EnvXFree (sfV2IndL1L2Base ro) := sfV2IndL1L2Base_xFree ro
  let Γ2 := sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro
  have hx2 : EnvXFree Γ2 := by unfold Γ2 sfCanonΓ2Plain; exact extendSemEnv_xFree _ _ _
  have liftL1 : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S →
      (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has nm S :=
    fun h => ind_lift_base_to_canon deps api hL2Sub ro hL1Le hB128 (ind_lift_l1_to_preBase ro h)
  let pOcc := lkSfV2SyncSrc_fns ++ [lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str,
    lk_v2_ind_mk_short_name, lk_v2_ind_name_in_list, lk_v2_ind_check_dup_lparams,
    lk_v2_ind_check_no_mvar_fvar, lk_v2_ind_mk_app_n]
  let sufOcc := [lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer, lk_v2_ind_tc_check,
    lk_v2_ind_tc_ensure_sort, lk_v2_ind_tc_is_def_eq, lk_v2_ind_mk_local_for,
    lk_v2_ind_is_valid_app, lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg] ++
    lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++ [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]
  have hSpOcc : sfV2IndPreFns = pOcc ++ lk_v2_ind_has_occ :: sufOcc := rfl
  let pVal := pOcc ++ [lk_v2_ind_has_occ, lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer,
    lk_v2_ind_tc_check, lk_v2_ind_tc_ensure_sort, lk_v2_ind_tc_is_def_eq, lk_v2_ind_mk_local_for]
  let sufVal := [lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg] ++
    lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++ [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]
  have hSpVal : sfV2IndPreFns = pVal ++ lk_v2_ind_is_valid_app :: sufVal := by
    dsimp only [sfV2IndPreFns, pVal, pOcc, sufVal, lkSfV2IndHelperSrc_fns]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hOccSafeBase : (sfV2IndPreEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro)).Has
      "lk_v2_ind_has_occ" lkV2IndHasOccSpec :=
    ind_preEnv_has_of_split hx0 hSpOcc (fun xs' m' Q' hs' =>
      UnivV2SimpleIndSafeBase.lk_v2_ind_has_occ_wp _
        (by intro a b c d e; rw [foldFnEnv_eq_of_not_mem (by decide)]
            exact hx0 _ _ _ _ _ _ _ _ (ind_l1_to_base hGet.1 a b c d e))
        (by intro a b c d e; rw [foldFnEnv_eq_of_not_mem (by decide)]
            exact hx0 _ _ _ _ _ _ _ _
              (ind_l1_to_base (sfCanonΓL1_has_mheap_malloc ro hnd) a b c d e))
        (by intro a b c d e; rw [foldFnEnv_eq_of_not_mem (by decide)]
            exact hx0 _ _ _ _ _ _ _ _
              (ind_l1_to_base (sfCanonΓL1_has_mheap_free ro hnd) a b c d e))
        (by intro a b c d e; rw [foldFnEnv_eq_of_not_mem (by decide)]
            exact hx0 _ _ _ _ _ _ _ _
              (ind_l1_to_base (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd) a b c d e))
        (by intro a b c d e; rw [foldFnEnv_eq_of_not_mem (by decide)]
            exact hx0 _ _ _ _ _ _ _ _
              (ind_l1_to_base (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) a b c d e))
        (by intro a b c d e; rw [foldFnEnv_eq_of_not_mem (by decide)]
            exact hx0 _ _ _ _ _ _ _ _ (ind_l1_to_base (ind_sfCanonΓL1_has_name_eq ro) a b c d e))
        xs' m' Q' _ hs') (fun _ _ _ _ _ h => h)
  have hOccSafe : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_v2_ind_has_occ" lkV2IndHasOccSpec :=
    ind_lift_base_to_canon deps api hL2Sub ro hL1Le hB128 hOccSafeBase
  have hOccSound : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_v2_ind_has_occ"
      (v2IndHasOccSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)) := by
    have hPre : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_has_occ"
        (v2IndHasOccSpec (foldFnEnv ro sfBotCodeSpec Γ2 pOcc)) :=
      ind_preEnv_has_of_split hx2 hSpOcc (fun xs m Q hs =>
        UnivV2SimpleIndSoundHelpers.lk_v2_ind_has_occ_wp (v2EnvSub_refl _) xs m Q _ hs)
        (fun _ _ _ _ _ h => h)
    have hAg : ∀ g ∈ (["lk_is_scalar", "c0_mheap_malloc", "c0_mheap_free", "lk_obj_tag",
        "lk_ctor_get", "lk_name_eq"] : List Sym),
        ∀ as bs xs m P E,
          sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro g as bs xs m P E →
          foldFnEnv ro sfBotCodeSpec Γ2 pOcc g as bs xs m P E := by
      intro g hg as bs xs m P E h
      have hnin : g ∉ (lk_v2_ind_has_occ :: sufOcc).map Fn.name := by
        have hNames : (lk_v2_ind_has_occ :: sufOcc).map Fn.name =
            ["lk_v2_ind_has_occ", "lk_v2_ind_tc_whnf", "lk_v2_ind_tc_infer", "lk_v2_ind_tc_check",
             "lk_v2_ind_tc_ensure_sort", "lk_v2_ind_tc_is_def_eq", "lk_v2_ind_mk_local_for",
             "lk_v2_ind_is_valid_app", "lk_v2_ind_check_positivity", "lk_v2_ind_is_rec_arg",
             "lk_v2_ind_destroy", "lk_v2_ind_add_const", "lk_v2_ind_check_type",
             "lk_v2_ind_check_flags_and_elim", "lk_v2_ind_check_ctors",
             "lk_v2_ind_declare_ind_ctors", "lk_v2_ind_build_minor", "lk_v2_ind_build_rule",
             "lk_v2_ind_declare_rec", "lk_v2_ind_check_rec"] := rfl
        rw [hNames]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      unfold sfV2IndCanonPreEnv sfV2IndPreEnv at h
      rw [hSpOcc, foldFnEnv_append _ _ hx2, foldFnEnv_eq_of_not_mem hnin] at h
      exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ E h
    exact fun xs m Q X hs => hPre xs m Q X (ind_hasOccSpec_restrict hAg xs m Q X hs)
  have hValSafe : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec := by
    have hL1InPVal : ∀ {g as bs} {S : Spec as bs},
        (sfCanonΓL1 lkSfRtLiveMod ro).Has g S →
        (["lk_is_scalar", "lk_obj_tag", "lk_ctor_get", "lk_expr_eqv"] : List Sym).contains g =
          true →
        (foldFnEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro) pVal).Has g S := by
      intro g as bs S hG hIn xs m Q X hs
      have hnin : g ∉ pVal.map Fn.name := by
        have hN : pVal.map Fn.name =
            ["lk_sf_v2_tc_err_to_ad_err", "lk_sf_v2_sync_ctx_env", "lk_sf_v2_alloc_tc",
             "lk_sf_v2_free_tc", "lk_v2_ind_dec_arr", "lk_v2_ind_mk_short_str",
             "lk_v2_ind_mk_short_name", "lk_v2_ind_name_in_list", "lk_v2_ind_check_dup_lparams",
             "lk_v2_ind_check_no_mvar_fvar", "lk_v2_ind_mk_app_n", "lk_v2_ind_has_occ",
             "lk_v2_ind_tc_whnf", "lk_v2_ind_tc_infer", "lk_v2_ind_tc_check",
             "lk_v2_ind_tc_ensure_sort", "lk_v2_ind_tc_is_def_eq", "lk_v2_ind_mk_local_for"] := rfl
        rw [hN]
        have hm := List.contains_iff_mem.mp hIn
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl <;> decide
      rw [foldFnEnv_eq_of_not_mem hnin]
      exact hx0 _ _ _ _ _ _ _ _ (ind_l1_to_base hG xs m Q X hs)
    have hOccInPVal : (foldFnEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro) pVal).Has
        "lk_v2_ind_has_occ" lkV2IndHasOccSpec := by
      intro xs m Q X hs
      have h2 := hOccSafeBase xs m Q X hs
      unfold sfV2IndPreEnv at h2
      rw [hSpVal, foldFnEnv_append _ _ hx0, foldFnEnv_eq_of_not_mem (by
        have hN : (lk_v2_ind_is_valid_app :: sufVal).map Fn.name =
            ["lk_v2_ind_is_valid_app", "lk_v2_ind_check_positivity", "lk_v2_ind_is_rec_arg",
             "lk_v2_ind_destroy", "lk_v2_ind_add_const", "lk_v2_ind_check_type",
             "lk_v2_ind_check_flags_and_elim", "lk_v2_ind_check_ctors",
             "lk_v2_ind_declare_ind_ctors", "lk_v2_ind_build_minor", "lk_v2_ind_build_rule",
             "lk_v2_ind_declare_rec", "lk_v2_ind_check_rec"] := rfl
        rw [hN]; decide)] at h2
      exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ X h2
    refine ind_lift_base_to_canon deps api hL2Sub ro hL1Le hB128
      (ind_preEnv_has_of_split hx0 hSpVal (fun xs m Q hs =>
        UnivV2SimpleIndSafePos.lk_v2_ind_is_valid_app_wp _
          (hL1InPVal hGet.1 (by decide))
          (hL1InPVal (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd) (by decide))
          (hL1InPVal (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (by decide))
          (hL1InPVal (ind_sfCanonΓL1_has_expr_eqv_v2 ro) (by decide))
          hOccInPVal xs m Q hs) (fun _ _ _ _ _ h => h))
  have hValSound : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_v2_ind_is_valid_app"
      (v2IndIsValidAppSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)) := by
    have hPre : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_is_valid_app"
        (v2IndIsValidAppSpec (foldFnEnv ro sfBotCodeSpec Γ2 pVal)) :=
      ind_preEnv_has_of_split hx2 hSpVal (fun xs m Q hs =>
        UnivV2SimpleIndSoundHelpers.lk_v2_ind_is_valid_app_wp (v2EnvSub_refl _) xs m Q _ hs)
        (fun _ _ _ _ _ h => h)
    have hAg : ∀ g ∈ (["lk_is_scalar", "lk_obj_tag", "lk_ctor_get", "lk_expr_eqv",
        "lk_v2_ind_has_occ"] : List Sym),
        ∀ as bs xs m P E,
          sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro g as bs xs m P E →
          foldFnEnv ro sfBotCodeSpec Γ2 pVal g as bs xs m P E := by
      intro g hg as bs xs m P E h
      have hnin : g ∉ (lk_v2_ind_is_valid_app :: sufVal).map Fn.name := by
        have hN : (lk_v2_ind_is_valid_app :: sufVal).map Fn.name =
            ["lk_v2_ind_is_valid_app", "lk_v2_ind_check_positivity", "lk_v2_ind_is_rec_arg",
             "lk_v2_ind_destroy", "lk_v2_ind_add_const", "lk_v2_ind_check_type",
             "lk_v2_ind_check_flags_and_elim", "lk_v2_ind_check_ctors",
             "lk_v2_ind_declare_ind_ctors", "lk_v2_ind_build_minor", "lk_v2_ind_build_rule",
             "lk_v2_ind_declare_rec", "lk_v2_ind_check_rec"] := rfl
        rw [hN]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide
      unfold sfV2IndCanonPreEnv sfV2IndPreEnv at h
      rw [hSpVal, foldFnEnv_append _ _ hx2, foldFnEnv_eq_of_not_mem hnin] at h
      exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ E h
    exact fun xs m Q X hs => hPre xs m Q X (ind_isValidAppSpec_restrict hAg xs m Q X hs)
  exact ⟨sfV2IndCanonPreEnv_postMono L1Mod L2PlainMod semL2Plain ro hSemM,
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA,
    hOccSound, hOccSafe, hValSound, hValSafe,
    liftL1 hGet.1,
    liftL1 (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd),
    liftL1 (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd),
    liftL1 (sfCanonΓL1_has_name_eq_ro ro hnd),
    liftL1 (ind_sfCanonΓL1_has_expr_eqv_ext ro),
    liftL1 (sfCanonΓL1_has_mheap_malloc ro hnd),
    liftL1 (sfCanonΓL1_has_mheap_free ro hnd)⟩

/-- **Complete `22/22` Compiled `V2IndObsStage2Callees` Discharge
(`v2Obs_stage2Callees_of_canon`):** proves ALL `22` obligations of
`V2IndObsStage2Callees (sfV2IndCanonPreEnv ...)` directly from real compiled
`sfCanonΓL1 lkSfRtLiveMod ro`, `sfMpzBoundLeCompiledEnv`, and compiled
`SimpleInductV2` WPs (`lk_v2_ind_has_occ` BOTH safe & `v2ObsHasOccValSpec`,
`lk_v2_ind_mk_short_name`, `lk_v2_ind_name_in_list`, `lk_v2_ind_check_flags_and_elim` — BOTH
`lkV2IndCheckFlagsSpec` AND `v2IndCheckFlagsAndElimSpec`) with **ZERO** extern hypotheses! -/
theorem v2Obs_stage2Callees_of_canon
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
    V2IndObsStage2Callees (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) := by
  have hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup :=
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hGet := sfCanonΓL1_has_v2_getters ro hnd
  have hx0 : EnvXFree (sfV2IndL1L2Base ro) := sfV2IndL1L2Base_xFree ro
  have liftL1 : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S →
      (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has nm S :=
    fun h => ind_lift_base_to_canon deps api hL2Sub ro hL1Le hB128
      (ind_lift_l1_to_preBase ro h)
  -- Helper prefixes inside `sfV2IndPreFns`:
  let p5 := lkSfV2SyncSrc_fns ++ [lk_v2_ind_dec_arr]
  let p6 := p5 ++ [lk_v2_ind_mk_short_str]
  let p7 := p6 ++ [lk_v2_ind_mk_short_name]
  let p8 := p7 ++ [lk_v2_ind_name_in_list]
  let p10 := p8 ++ [lk_v2_ind_check_dup_lparams, lk_v2_ind_check_no_mvar_fvar, lk_v2_ind_mk_app_n]
  let pFlags := lkSfV2SyncSrc_fns ++ lkSfV2IndHelperSrc_fns ++
    [lk_v2_ind_destroy, lk_v2_ind_add_const, lk_v2_ind_check_type]
  have hSpNm : sfV2IndPreFns = p6 ++ lk_v2_ind_mk_short_name ::
      ([lk_v2_ind_name_in_list, lk_v2_ind_check_dup_lparams, lk_v2_ind_check_no_mvar_fvar,
        lk_v2_ind_mk_app_n, lk_v2_ind_has_occ, lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer,
        lk_v2_ind_tc_check, lk_v2_ind_tc_ensure_sort, lk_v2_ind_tc_is_def_eq,
        lk_v2_ind_mk_local_for, lk_v2_ind_is_valid_app, lk_v2_ind_check_positivity,
        lk_v2_ind_is_rec_arg] ++
       lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++
       [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]) := rfl
  have hSpInL : sfV2IndPreFns = p7 ++ lk_v2_ind_name_in_list ::
      ([lk_v2_ind_check_dup_lparams, lk_v2_ind_check_no_mvar_fvar, lk_v2_ind_mk_app_n,
        lk_v2_ind_has_occ, lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer, lk_v2_ind_tc_check,
        lk_v2_ind_tc_ensure_sort, lk_v2_ind_tc_is_def_eq, lk_v2_ind_mk_local_for,
        lk_v2_ind_is_valid_app, lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg] ++
       lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++
       [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]) := rfl
  have hSpOcc : sfV2IndPreFns = p10 ++ lk_v2_ind_has_occ ::
      ([lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer, lk_v2_ind_tc_check, lk_v2_ind_tc_ensure_sort,
        lk_v2_ind_tc_is_def_eq, lk_v2_ind_mk_local_for, lk_v2_ind_is_valid_app,
        lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg] ++
       lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++
       [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]) := rfl
  let sufFlags : List Fn :=
    [lk_v2_ind_check_ctors, lk_v2_ind_declare_ind_ctors] ++ lkSfV2IndBuildSrc_fns ++
    [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]
  have hSpFlags : sfV2IndPreFns = pFlags ++ lk_v2_ind_check_flags_and_elim :: sufFlags := by
    dsimp only [sfV2IndPreFns, pFlags, sufFlags, lkSfV2IndHelperSrc_fns, lkSfV2IndCheckSrc_fns,
      lkSfV2IndBuildSrc_fns]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hPFlagsNames : pFlags.map Fn.name =
      ["lk_sf_v2_tc_err_to_ad_err", "lk_sf_v2_sync_ctx_env", "lk_sf_v2_alloc_tc",
       "lk_sf_v2_free_tc", "lk_v2_ind_dec_arr", "lk_v2_ind_mk_short_str",
       "lk_v2_ind_mk_short_name", "lk_v2_ind_name_in_list", "lk_v2_ind_check_dup_lparams",
       "lk_v2_ind_check_no_mvar_fvar", "lk_v2_ind_mk_app_n", "lk_v2_ind_has_occ",
       "lk_v2_ind_tc_whnf", "lk_v2_ind_tc_infer", "lk_v2_ind_tc_check",
       "lk_v2_ind_tc_ensure_sort", "lk_v2_ind_tc_is_def_eq", "lk_v2_ind_mk_local_for",
       "lk_v2_ind_is_valid_app", "lk_v2_ind_check_positivity", "lk_v2_ind_is_rec_arg",
       "lk_v2_ind_destroy", "lk_v2_ind_add_const", "lk_v2_ind_check_type"] := rfl
  have hAllNinPre : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs} (pre : List Fn),
      (∀ x ∈ pre, x ∈ pFlags) →
      (["lk_sf_v2_tc_err_to_ad_err", "lk_sf_v2_sync_ctx_env", "lk_sf_v2_alloc_tc",
       "lk_sf_v2_free_tc", "lk_v2_ind_dec_arr", "lk_v2_ind_mk_short_str",
       "lk_v2_ind_mk_short_name", "lk_v2_ind_name_in_list", "lk_v2_ind_check_dup_lparams",
       "lk_v2_ind_check_no_mvar_fvar", "lk_v2_ind_mk_app_n", "lk_v2_ind_has_occ",
       "lk_v2_ind_tc_whnf", "lk_v2_ind_tc_infer", "lk_v2_ind_tc_check",
       "lk_v2_ind_tc_ensure_sort", "lk_v2_ind_tc_is_def_eq", "lk_v2_ind_mk_local_for",
       "lk_v2_ind_is_valid_app", "lk_v2_ind_check_positivity", "lk_v2_ind_is_rec_arg",
       "lk_v2_ind_destroy", "lk_v2_ind_add_const", "lk_v2_ind_check_type"] : List Sym).contains nm
        = false →
      (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S →
      (foldFnEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro) pre).Has nm S := by
    intro nm as bs S pre hsub hc hHas
    refine ind_not_in_pre hx0 (ind_l1_to_base hHas) fun hm => ?_
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
    have hmP : f.name ∈ pFlags.map Fn.name := List.mem_map_of_mem (hsub f hf)
    rw [hPFlagsNames] at hmP
    have ht := List.contains_iff_mem.mpr hmP; rw [ht] at hc; cases hc
  have hSubP5 : ∀ x ∈ p5, x ∈ pFlags := by
    intro x hx; dsimp only [pFlags, p5, lkSfV2IndHelperSrc_fns] at hx ⊢
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with h | rfl
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl rfl))
  have hSubP6 : ∀ x ∈ p6, x ∈ pFlags := by
    intro x hx; dsimp only [p6] at hx
    rcases List.mem_append.mp hx with h | h
    · exact hSubP5 x h
    · rcases List.mem_singleton.mp h with rfl
      dsimp only [pFlags, lkSfV2IndHelperSrc_fns]; simp
  have hSubP7 : ∀ x ∈ p7, x ∈ pFlags := by
    intro x hx; dsimp only [p7] at hx
    rcases List.mem_append.mp hx with h | h
    · exact hSubP6 x h
    · rcases List.mem_singleton.mp h with rfl
      dsimp only [pFlags, lkSfV2IndHelperSrc_fns]; simp
  have hSubP10 : ∀ x ∈ p10, x ∈ pFlags := by
    intro x hx; dsimp only [p10, p8] at hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (h | rfl) | rfl | rfl | rfl
    · exact hSubP7 x h
    · dsimp only [pFlags, lkSfV2IndHelperSrc_fns]; simp
    · dsimp only [pFlags, lkSfV2IndHelperSrc_fns]; simp
    · dsimp only [pFlags, lkSfV2IndHelperSrc_fns]; simp
    · dsimp only [pFlags, lkSfV2IndHelperSrc_fns]; simp
  have hSubPF : ∀ x ∈ pFlags, x ∈ pFlags := fun _ h => h
  have hMkStr6 : (foldFnEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro) p6).Has
      "lk_v2_ind_mk_short_str" lkV2IndMkShortStrSpec := by
    dsimp only [p6]; rw [foldFnEnv_append _ _ hx0, foldFnEnv, foldFnEnv]
    intro xs m Q X hs
    dsimp only [extendFnEnv]
    have heq : ("lk_v2_ind_mk_short_str" : Sym) = lk_v2_ind_mk_short_str.name := rfl
    simp only [heq, ↓reduceIte]
    refine ⟨rfl, rfl, ?_⟩
    have hWp := UnivV2SimpleIndSafeBase.lk_v2_ind_mk_short_str_wp
      (foldFnEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro) p5)
      (hAllNinPre p5 hSubP5 (by decide) (ind_sfCanonΓL1_has_alloc_string ro hnd))
      xs m Q (fun _ _ _ _ => False) hs
    exact wpRoInd_conseq
      ⟨⟨fun _ _ h => by simp [RoState.empty] at h, fun _ _ h => by simp [RoState.empty] at h⟩,
       fun _ _ h => by simp [RoState.empty] at h⟩
      (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => False.elim h)
      (fun _ _ h => h) (fun _ _ _ _ h => False.elim h) _ m ((wp_iff_wpRoInd_empty _ m).mp hWp)
  have hMkNmBase : (sfV2IndPreEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro)).Has
      "lk_v2_ind_mk_short_name" lkV2IndMkShortNameSpec :=
    ind_preEnv_has_of_split hx0 hSpNm (fun xs m Q hs =>
      UnivV2SimpleIndSafeBase.lk_v2_ind_mk_short_name_wp _ hMkStr6
        (hAllNinPre p6 hSubP6 (by decide) (sfCanonΓL1_has_name_anon ro hnd))
        (hAllNinPre p6 hSubP6 (by decide) (sfCanonΓL1_has_name_mk_str_ext ro hnd))
        xs m Q (fun _ _ _ _ => False) hs)
      (fun _ _ _ _ _ h => h)
  have hInLBase : (sfV2IndPreEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro)).Has
      "lk_v2_ind_name_in_list" lkV2IndNameInListSpec :=
    ind_preEnv_has_of_split hx0 hSpInL (fun xs m Q hs =>
      UnivV2SimpleIndSafeBase.lk_v2_ind_name_in_list_wp _
        (hAllNinPre p7 hSubP7 (by decide) hGet.1)
        (hAllNinPre p7 hSubP7 (by decide) (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd))
        (hAllNinPre p7 hSubP7 (by decide) (ind_sfCanonΓL1_has_name_eq ro))
        xs m Q (fun _ _ _ _ => False) hs)
      (fun _ _ _ _ _ h => h)
  have hOccBase : (sfV2IndPreEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro)).Has
      "lk_v2_ind_has_occ" lkV2IndHasOccSpec :=
    ind_preEnv_has_of_split hx0 hSpOcc (fun xs m Q hs =>
      UnivV2SimpleIndSafeBase.lk_v2_ind_has_occ_wp _
        (hAllNinPre p10 hSubP10 (by decide) hGet.1)
        (hAllNinPre p10 hSubP10 (by decide) (sfCanonΓL1_has_mheap_malloc ro hnd))
        (hAllNinPre p10 hSubP10 (by decide) (sfCanonΓL1_has_mheap_free ro hnd))
        (hAllNinPre p10 hSubP10 (by decide) (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd))
        (hAllNinPre p10 hSubP10 (by decide) (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd))
        (hAllNinPre p10 hSubP10 (by decide) (ind_sfCanonΓL1_has_name_eq ro))
        xs m Q (fun _ _ _ _ => False) hs)
      (fun _ _ _ _ _ h => h)
  have hSufFlagsNames : (lk_v2_ind_check_flags_and_elim :: sufFlags).map Fn.name =
      ["lk_v2_ind_check_flags_and_elim", "lk_v2_ind_check_ctors", "lk_v2_ind_declare_ind_ctors",
       "lk_v2_ind_build_minor", "lk_v2_ind_build_rule", "lk_v2_ind_declare_rec",
       "lk_v2_ind_check_rec"] := rfl
  have hFlagsSafeBase : (sfV2IndPreEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro)).Has
      "lk_v2_ind_check_flags_and_elim" lkV2IndCheckFlagsSpec := by
    have hPreEq : ∀ {g as bs} {S : Spec as bs},
        (sfV2IndPreEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro)).Has g S →
        (["lk_v2_ind_check_flags_and_elim", "lk_v2_ind_check_ctors",
          "lk_v2_ind_declare_ind_ctors", "lk_v2_ind_build_minor", "lk_v2_ind_build_rule",
          "lk_v2_ind_declare_rec", "lk_v2_ind_check_rec"] : List Sym).contains g = false →
        (foldFnEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro) pFlags).Has g S := by
      intro g as bs S hG hc xs m Q X hs
      have hnin : g ∉ (lk_v2_ind_check_flags_and_elim :: sufFlags).map Fn.name := fun hm => by
        rw [hSufFlagsNames] at hm
        have ht := List.contains_iff_mem.mpr hm; rw [ht] at hc; cases hc
      have h1 := hG xs m Q X hs
      unfold sfV2IndPreEnv at h1
      rw [hSpFlags, foldFnEnv_append _ _ hx0, foldFnEnv_eq_of_not_mem hnin] at h1
      exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ X h1
    refine ind_preEnv_has_of_split hx0 hSpFlags (fun xs m Q hs =>
      UnivV2SimpleIndSafeChecks1.lk_v2_ind_check_flags_and_elim_wp _
        (hAllNinPre pFlags hSubPF (by decide) hGet.2.2.2.2.2.2.2.2.2.1)
        (hAllNinPre pFlags hSubPF (by decide) hGet.2.2.2.2.2.2.2.2.2.2.1)
        (hAllNinPre pFlags hSubPF (by decide) hGet.2.2.2.2.2.2.2.2.2.2.2.1)
        (hAllNinPre pFlags hSubPF (by decide) hGet.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (hAllNinPre pFlags hSubPF (by decide) hGet.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (fun xs' m' Q' X' hs' =>
          hAllNinPre pFlags hSubPF (by decide) (ind_sfCanonΓL1_has_norm_zero ro) xs' m' Q' X'
            (v2_levelNormToZero_of_core hs'))
        (hAllNinPre pFlags hSubPF (by decide) hGet.1)
        (hAllNinPre pFlags hSubPF (by decide) (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd))
        (hAllNinPre pFlags hSubPF (by decide) hGet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (hAllNinPre pFlags hSubPF (by decide) (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd))
        (hPreEq hOccBase (by decide))
        (hAllNinPre pFlags hSubPF (by decide) (sfCanonΓL1_has_inc ro hnd))
        (hAllNinPre pFlags hSubPF (by decide) (sfCanonΓL1_has_dec_ext_core ro hnd))
        (hPreEq hMkNmBase (by decide))
        (hPreEq hInLBase (by decide))
        (hAllNinPre pFlags hSubPF (by decide) (sfCanonΓL1_has_v2_name_append_index_after ro hnd))
        (hAllNinPre pFlags hSubPF (by decide) (sfCanonΓL1_has_v2_level_mk_param ro hnd))
        (hAllNinPre pFlags hSubPF (by decide) (sfCanonΓL1_has_level_zero ro hnd))
        xs m Q hs) (fun _ _ _ _ _ h => h)
  have hFlagsSoundCanon : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_v2_ind_check_flags_and_elim"
      (v2IndCheckFlagsAndElimSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)) := by
    let Γ2 := sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro
    have hx2 : EnvXFree Γ2 := by unfold Γ2 sfCanonΓ2Plain; exact extendSemEnv_xFree _ _ _
    have hDisjFlags : (indFlagsCallees.all fun g =>
        !(["lk_v2_ind_check_flags_and_elim", "lk_v2_ind_check_ctors",
           "lk_v2_ind_declare_ind_ctors", "lk_v2_ind_build_minor", "lk_v2_ind_build_rule",
           "lk_v2_ind_declare_rec", "lk_v2_ind_check_rec"] : List Sym).contains g) = true := by
      dsimp only [indFlagsCallees]; decide
    have hAg : ∀ g ∈ indFlagsCallees, ∀ as bs xs m P E,
        sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro g as bs xs m P E →
        foldFnEnv ro sfBotCodeSpec Γ2 pFlags g as bs xs m P E := by
      intro g hg as bs xs m P E h
      have hnin : g ∉ (lk_v2_ind_check_flags_and_elim :: sufFlags).map Fn.name := by
        rw [hSufFlagsNames]
        have hc := List.all_eq_true.mp hDisjFlags g hg
        simp only [Bool.not_eq_true'] at hc
        intro hm; have ht := List.contains_iff_mem.mpr hm; rw [ht] at hc; cases hc
      unfold sfV2IndCanonPreEnv sfV2IndPreEnv at h
      rw [hSpFlags, foldFnEnv_append _ _ hx2, foldFnEnv_eq_of_not_mem hnin] at h
      exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ E h
    have hPreSound : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
        "lk_v2_ind_check_flags_and_elim"
        (v2IndCheckFlagsAndElimSpec (foldFnEnv ro sfBotCodeSpec Γ2 pFlags)) :=
      ind_preEnv_has_of_split hx2 hSpFlags
        (fun xs m Q hs => UnivV2SimpleIndSoundChecks.lk_v2_ind_check_flags_and_elim_wp
          (v2EnvSub_refl _) xs m Q _ hs)
        (fun _ _ _ _ _ h => h)
    exact fun xs m Q X hs => hPreSound xs m Q X (ind_v2IndFlagsSpec_restrict hAg xs m Q X hs)
  exact ⟨sfV2IndCanonPreEnv_postMono L1Mod L2PlainMod semL2Plain ro hSemM,
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA,
    ind_lift_base_to_canon deps api hL2Sub ro hL1Le hB128 hFlagsSafeBase,
    hFlagsSoundCanon,
    liftL1 (ind_sfCanonΓL1_has_norm_zero ro),
    liftL1 hGet.2.2.2.2.2.2.2.2.2.1,
    liftL1 hGet.2.2.2.2.2.2.2.2.2.2.1,
    liftL1 hGet.2.2.2.2.2.2.2.2.2.2.2.1,
    liftL1 hGet.2.2.2.2.2.2.2.2.2.2.2.2.1,
    liftL1 hGet.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    liftL1 hGet.1,
    liftL1 (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd),
    liftL1 (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd),
    liftL1 hGet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    ⟨ind_lift_base_to_canon deps api hL2Sub ro hL1Le hB128 hOccBase,
      v2Obs_hasOccVal_of_posHelper
        (v2Obs_posHelperCallees_of_canon_core deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA)
        (v2Obs_envXFree_to_xMono (by
          unfold sfV2IndCanonPreEnv sfV2IndPreEnv; exact foldFnEnv_xFree _ _ _ _))⟩,
    ind_lift_base_to_canon deps api hL2Sub ro hL1Le hB128 hMkNmBase,
    liftL1 (sfCanonΓL1_has_inc ro hnd),
    liftL1 (sfCanonΓL1_has_dec_ext_core ro hnd),
    ind_lift_base_to_canon deps api hL2Sub ro hL1Le hB128 hInLBase,
    liftL1 (sfCanonΓL1_has_v2_name_append_index_after ro hnd),
    liftL1 (sfCanonΓL1_has_v2_level_mk_param ro hnd),
    liftL1 (sfCanonΓL1_has_level_zero ro hnd)⟩

/-! ## 3. `GEnvIndState` -> `V2IndObsStage1Model` & `V2IndObsStage3Model` Discharges -/

/-- **`V2IndObsStage1Model.{10}` Discharge (`v2Obs_stage1Model_of_gEnvIndState`):**
discharges Stage-1's semantic model directly from
`S : GEnvIndState boundedHierarchy8 budSub env` + `hPos` (`1 ≤ us.getD i 0`). -/
theorem v2Obs_stage1Model_of_gEnvIndState {budSub : VBudget} {env : Spec.VEnv}
    {lps : List LkName} {okInd : List Nat → Prop}
    (S : GEnvIndState boundedHierarchy8 budSub env)
    (hPos : ∀ us, us.length = lps.length → okInd us → ∀ i < lps.length, 1 ≤ us.getD i 0) :
    V2IndObsStage1Model.{10} (fun k => k ≤ 8) budSub env lps okInd := by
  refine ⟨S.closed, fun us hlen hok => ⟨hPos us hlen hok, ?_⟩⟩
  obtain ⟨M, hM, _⟩ := S.to_gEnvModel_with_tag lps.length (fun i => us.getD i 0) (hPos us hlen hok)
  exact ⟨boundedHierarchy8, M, hM, S.syn_inv⟩

end

private theorem ind_vLevelOfNat_wf (U : Nat) : ∀ k : Nat, (v2Obs_vLevelOfNat k).WF U
  | 0 => trivial
  | k + 1 => ind_vLevelOfNat_wf U k

private theorem ind_vLevelOfNat_eval (v : Nat → Nat) : ∀ k : Nat,
    (v2Obs_vLevelOfNat k).eval v = k
  | 0 => rfl
  | k + 1 => by simp [v2Obs_vLevelOfNat, VLevel.eval, ind_vLevelOfNat_eval v k]

private theorem ind_vLevelOfNat_inst (ls : List VLevel) : ∀ k : Nat,
    (v2Obs_vLevelOfNat k).inst ls = v2Obs_vLevelOfNat k
  | 0 => rfl
  | k + 1 => by simp [v2Obs_vLevelOfNat, VLevel.inst, ind_vLevelOfNat_inst ls k]

private theorem ind_lams_instL (tele : List VExpr) (body : VExpr) (ls : List VLevel) :
    (VExpr.lams tele body).instL ls = VExpr.lams (tele.map (·.instL ls)) (body.instL ls) := by
  induction tele with
  | nil => rfl
  | cons A rest ih =>
    simp only [VExpr.lams, List.foldr_cons, List.map_cons, VExpr.instL]
    exact congrArg (VExpr.lam (A.instL ls)) ih

private theorem ind_foralls_instL (tele : List VExpr) (body : VExpr) (ls : List VLevel) :
    (VExpr.foralls tele body).instL ls = VExpr.foralls (tele.map (·.instL ls)) (body.instL ls) := by
  induction tele with
  | nil => rfl
  | cons A rest ih =>
    simp only [VExpr.foralls, List.foldr_cons, List.map_cons, VExpr.instL]
    exact congrArg (VExpr.forallE (A.instL ls)) ih

private theorem ind_teleWFB_append {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} :
    ∀ {Γ xs ys : List VExpr},
      VTelescopeWFB InBound bud env U v Γ xs →
      VTelescopeWFB InBound bud env U v (xs.reverse ++ Γ) ys →
      VTelescopeWFB InBound bud env U v Γ (xs ++ ys)
  | _, [], _, .nil, hy => hy
  | Γ, x :: xs, ys, .cons hB hA hR, hy =>
    .cons hB hA (ind_teleWFB_append hR (by simpa [List.reverse_cons, List.append_assoc] using hy))

private theorem ind_ctxLift_closed_append_right (Δ : List VExpr) :
    ∀ (pre : List VExpr), (∀ i (hi : i < pre.length), (pre[i]'hi).ClosedN (pre.length - 1 - i)) →
      CtxLift pre.length Δ.length pre (pre ++ Δ)
  | [], _ => by
    have h0 := CtxLift.zero (n := Δ.length) (Γ := []) (Δ := Δ) rfl
    simpa using h0
  | A :: pre, hcl => by
    have hA : A.ClosedN pre.length := by simpa using hcl 0 (Nat.zero_lt_succ _)
    have hR := ind_ctxLift_closed_append_right Δ pre fun i hi => by
      have h1 := hcl (i + 1) (Nat.succ_lt_succ hi)
      simp only [List.getElem_cons_succ, List.length_cons] at h1
      rwa [show pre.length + 1 - 1 - (i + 1) = pre.length - 1 - i by omega] at h1
    have hs := CtxLift.succ (A := A) hR
    rwa [VExpr.liftN_closed hA] at hs

private theorem ind_hasTypeB_sort_instL_equiv {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : Spec.VEnv} {U0 U : Nat} {v : Nat → Nat}
    {ls1 ls2 : List VLevel} {Γ : List VExpr} {A : VExpr} {uA : VLevel}
    (S : GEnvIndState H bud env) (hvPos : ∀ i < U, 1 ≤ v i)
    (hw1 : ∀ l ∈ ls1, l.WF U) (hw2 : ∀ l ∈ ls2, l.WF U) (hEq : VLevel.ListEquiv ls1 ls2)
    (hCtxWF : CtxWfB InBound bud env U v (Γ.map (VExpr.instL ls1)))
    (hCtxConv : CtxConvB InBound bud env U v (Γ.map (VExpr.instL ls2)) (Γ.map (VExpr.instL ls1)))
    (hBu : InBound ((uA.inst ls1).eval v))
    (hEqOrSucc : ls1 = ls2 ∨ InBound ((uA.inst ls1).eval v + 1))
    (hA : HasTypeB InBound bud env U0
      (fun i => (ls1.map (VLevel.eval v)).getD i 0) Γ A (.sort uA)) :
    IsDefEqB InBound bud env U v (Γ.map (VExpr.instL ls1))
      (A.instL ls1) (A.instL ls2) (.sort (uA.inst ls1)) := by
  have hA1 : HasTypeB InBound bud env U v (Γ.map (VExpr.instL ls1))
      (A.instL ls1) (.sort (uA.inst ls1)) := by
    simpa [HasTypeB, VExpr.instL] using isDefEqB_instL hw1 hA
  rcases hEqOrSucc with rfl | hBu1
  · exact hA1
  have hMap : ls1.map (VLevel.eval v) = ls2.map (VLevel.eval v) := vLevel_listEquiv_map_eval hEq v
  have hA2_0 : HasTypeB InBound bud env U0 (fun i => (ls2.map (VLevel.eval v)).getD i 0)
      Γ A (.sort uA) := hMap ▸ hA
  have hA2_on2 : HasTypeB InBound bud env U v (Γ.map (VExpr.instL ls2))
      (A.instL ls2) (.sort (uA.inst ls2)) := by
    simpa [HasTypeB, VExpr.instL] using isDefEqB_instL hw2 hA2_0
  have hA2 : HasTypeB InBound bud env U v (Γ.map (VExpr.instL ls1))
      (A.instL ls2) (.sort (uA.inst ls2)) :=
    isDefEqB_ctxConvB S.closed hCtxConv hA2_on2
  have hAmb := AmbientExt.refl (bud := bud) S.closed
  obtain ⟨M, hMOn, hTag⟩ := S.ambient_model bud env hAmb U v hvPos
  have hM := hMOn.to_gEnvModel
  obtain ⟨ρ0, hSub0⟩ := gSubRel_id_of_ctxWfB H bud env U v S.closed hvPos hM hCtxWF
  have hG0 := hSub0.to_envRel
  have hwu1 : (uA.inst ls1).WF U :=
    isDefEqB_levelWF_type InBound bud env U v S.closed hG0.ctxLevelWF hA1
  have hwu2 : (uA.inst ls2).WF U :=
    isDefEqB_levelWF_type InBound bud env U v S.closed hG0.ctxLevelWF hA2
  have hBu2 : InBound ((uA.inst ls2).eval v) := by
    rw [← (vLevel_equiv_inst_r hEq uA) v]; exact hBu
  obtain ⟨_, _, hMem1, _⟩ := gEval_sound_sem_on H bud env bud env U v hAmb hvPos hMOn hA1 hG0
  simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwu1 hBu] at hMem1
  obtain ⟨_, hRel1, _, _, _⟩ := gEval_sound_rel_on H bud env bud env U v hAmb hvPos hMOn hA1 hSub0
  simp only [gSpineRel, gEval, gEffRel_gSort H bud env U v hwu1 hBu hMem1] at hRel1
  have hClA1 : (A.instL ls1).ClosedN (Γ.map (VExpr.instL ls1)).length := by
    have := (isDefEqB_closedN S.closed hA1).1; simpa using this
  have hEvEq : gEval H bud env U v M ρ0 (A.instL ls1) =
      gEval H bud env U v M ρ0 (A.instL ls2) :=
    gEval_instL_congr H bud env U v M hTag.const_congr_all hw1 hw2 hEq A ρ0
  obtain ⟨_, hRel2, _, _, _⟩ :=
    gEval_sound_rel_on H bud env bud env U v hAmb hvPos hMOn hA2 hSub0
  have hMem2 : H.mem (gEval H bud env U v M ρ0 (A.instL ls2))
      (gSortCar H bud env U v (uA.inst ls2)) := by
    rw [← hEvEq]
    exact (gSortCar_congr_lvl H bud env U v hwu1 hwu2 (vLevel_equiv_inst_r hEq uA) hBu) ▸ hMem1
  simp only [gSpineRel, gEval, gEffRel_gSort H bud env U v hwu2 hBu2 hMem2] at hRel2
  have hClA2 : (A.instL ls2).ClosedN (Γ.map (VExpr.instL ls1)).length := by
    have := (isDefEqB_closedN S.closed hA2).1; simpa using this
  rw [instSub_idSub (k := 0) (by simpa using hClA1)] at hRel1
  rw [instSub_idSub (k := 0) (by simpa using hClA2)] at hRel2
  rw [← hEvEq] at hRel2
  obtain ⟨_, _, _, synA, _, _, _, _, hAeq, _, _, hTySyn, _, _, _, _, _⟩ :=
    mem_gSortCar_isGTypeAt H bud env U v hMem1
  rw [hAeq, gSyn_gType] at hRel1 hRel2
  have hTyEq := hTySyn.2.2.2.1 (Γ.map (VExpr.instL ls1)) (A.instL ls1) (A.instL ls2) hRel1 hRel2
  exact hTyEq.to_isDefEqB hwu1 hBu1

private theorem ind_teleWFB_to_foralls_hasTypeB {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} (hcl : env.Closed)
    {resLvl : VLevel} (hResWf : resLvl.WF U) (hResB1 : InBound (resLvl.eval v + 1)) :
    ∀ {Γ tele : List VExpr}, CtxLevelWF U Γ →
      VTelescopeWFB InBound bud env U v Γ tele →
      ∃ u : VLevel, u.WF U ∧ InBound (u.eval v) ∧
        HasTypeB InBound bud env U v Γ (VExpr.foralls tele (.sort resLvl)) (.sort u)
  | Γ, [], _, .nil =>
    ⟨.succ resLvl, hResWf, hResB1,
      .sortDF hResWf hResWf (VLevel.equiv_refl _) hResB1⟩
  | Γ, A :: rest, hΓL, .cons (u := uA) hBuA hA hR => by
    have hAL : A.LevelWF U := (isDefEqB_levelWF hcl hA).1
    obtain ⟨uR, hwuR, hBuR, hForall⟩ :=
      ind_teleWFB_to_foralls_hasTypeB H hcl hResWf hResB1 (.cons hΓL hAL) hR
    have hwuA : uA.WF U := isDefEqB_levelWF_type InBound bud env U v hcl hΓL hA
    exact ⟨.imax uA uR, ⟨hwuA, hwuR⟩, inBound_imax H hBuA hBuR, .forallEDF hBuA hBuR hA hForall⟩

private theorem ind_teleWFB_wf {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} (hcl : env.Closed) {resLvl : VLevel} (hResWf : resLvl.WF U) :
    ∀ {Γ tele : List VExpr},
      VTelescopeWFB InBound bud env U v Γ tele →
      (VExpr.foralls tele (.sort resLvl)).WF U Γ.length
  | _, [], .nil => ⟨hResWf, trivial⟩
  | _, _ :: _, .cons _ hA hR =>
    let hL := (isDefEqB_levelWF hcl hA).1
    let hC := (isDefEqB_closedN hcl hA).1
    let ⟨hR1, hR2⟩ := ind_teleWFB_wf hcl hResWf hR
    ⟨⟨hL, hR1⟩, ⟨hC, hR2⟩⟩

private theorem ind_teleWFB_uses {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} (hUses : EnvUsesOnlyDeclared env) {resLvl : VLevel} :
    ∀ {Γ tele : List VExpr},
      (∀ e : VExpr, e ∈ Γ → e.hasConst (fun n => (env.constants n).isNone) = false) →
      VTelescopeWFB InBound bud env U v Γ tele →
      (VExpr.foralls tele (.sort resLvl)).hasConst (fun n => (env.constants n).isNone) = false
  | _, [], _, .nil => rfl
  | Γ, A :: rest, hΓ, .cons _ hA hR => by
    have huA := (IsDefEqCastB.usesOnlyDeclared hUses hΓ
      (isDefEqB_to_isDefEqCastB (oc := fun _ _ _ _ _ _ => False) hA)).1
    have hΓ' : ∀ e : VExpr, e ∈ A :: Γ → e.hasConst (fun n => (env.constants n).isNone) = false :=
      fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ huA) (hΓ e)
    simp only [VExpr.foralls, List.foldr_cons, VExpr.hasConst, huA, Bool.false_or]
    exact ind_teleWFB_uses hUses hΓ' hR

private theorem ind_isDefEqB_mono_bound {IB1 IB2 : Nat → Prop} (hIB : ∀ k, IB1 k → IB2 k)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
    {e1 e2 T : VExpr} (h : IsDefEqB IB1 bud env U v Γ e1 e2 T) :
    IsDefEqB IB2 bud env U v Γ e1 e2 T := by
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq hB => exact .sortDF h1 h2 heq (hIB _ hB)
  | constDF hc h1 h2 w1 w2 heq hok => exact .constDF hc h1 h2 w1 w2 heq hok
  | appDF _ _ ih1 ih2 => exact .appDF ih1 ih2
  | lamDF hBu _ _ ih1 ih2 => exact .lamDF (hIB _ hBu) ih1 ih2
  | forallEDF hBu hBw _ _ ih1 ih2 => exact .forallEDF (hIB _ hBu) (hIB _ hBw) ih1 ih2
  | defeq hBu _ _ ih1 ih2 => exact .defeq (hIB _ hBu) ih1 ih2
  | beta hBu _ _ _ ih1 ih2 ih3 => exact .beta (hIB _ hBu) ih1 ih2 ih3
  | eta hBu _ _ ih1 ih2 => exact .eta (hIB _ hBu) ih1 ih2
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
  | extra hd hl hw hok => exact .extra hd hl hw hok

public section

/-- **Non-Recursive `v2Obs_eraseInd` Dummy Typing Discharge
(`v2Obs_nonRec_eraseInd_dummy_of_stage1`):**
discharges the non-recursive `v2Obs_eraseInd` dummy typing obligation of `V2IndObsStage3Model`
from `S : GEnvIndState boundedHierarchy8 budSub env`, `v2Stage1CheckOk`, `hPos`, `hTele7`
(`lps = [] ∨ VTelescopeWFB (fun k => k ≤ 7) ...`), and the `Prop`-or-constant-`Sort 0..7` level
condition `(resLvl.inst ls1).eval v = 0 ∨ ((resLvl.inst ls1).eval v + 1 ≤ 8 ∧
(resLvl.inst ls1).Equiv (v2Obs_vLevelOfNat ((resLvl.inst ls1).eval v)))`. -/
theorem v2Obs_nonRec_eraseInd_dummy_of_stage1 {budSub : VBudget} {env : Spec.VEnv}
    {lkenv : LkEnv} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {okInd : List Nat → Prop}
    {isKB hasLEB : Bool}
    (S : GEnvIndState boundedHierarchy8 budSub env)
    (h1 : v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl okInd)
    (hPos : ∀ us, us.length = lps.length → okInd us → ∀ i < lps.length, 1 ≤ us.getD i 0)
    (hTele7 : ∀ us, us.length = lps.length → okInd us →
      lps = [] ∨
      (VTelescopeWFB (fun k => k ≤ 7) budSub env lps.length (fun i => us.getD i 0) [] params ∧
       VTelescopeWFB (fun k => k ≤ 7) budSub env lps.length (fun i => us.getD i 0) params.reverse
         indices))
    {us : List Nat} (husLen : us.length = lps.length) (husOk : okInd us) :
    let v := fun i => us.getD i 0
    let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
    let vd0 : VInductDecl := v2Obs_singleVd lps.length params vIt0 resLvl hasLEB isKB
    ∀ (Γ : List VExpr) (ls1 ls2 : List VLevel),
      ls1.length = lps.length → ls2.length = lps.length →
      (∀ l ∈ ls1, l.WF lps.length) → (∀ l ∈ ls2, l.WF lps.length) →
      VLevel.ListEquiv ls1 ls2 → okInd (ls1.map (VLevel.eval v)) →
      ((resLvl.inst ls1).eval v = 0 ∨
        (resLvl.inst ls1).eval v + 1 ≤ 8 ∧
        (resLvl.inst ls1).Equiv (v2Obs_vLevelOfNat ((resLvl.inst ls1).eval v))) →
      IsDefEqB (fun k => k ≤ 8) budSub env lps.length v Γ
        (v2Obs_eraseInd vIt0.name (params ++ indices) resLvl v (.const vIt0.name ls1))
        (v2Obs_eraseInd vIt0.name (params ++ indices) resLvl v (.const vIt0.name ls2))
        ((vd0.indTypeExpr vIt0).instL ls1) := by
  intro v vIt0 vd0 Γ ls1 ls2 hlen1 hlen2 hwf1 hwf2 hEq hok1 hConstOrProp
  have hvPos : ∀ i < lps.length, 1 ≤ v i := hPos us husLen husOk
  have hMapEq : ls1.map (VLevel.eval v) = ls2.map (VLevel.eval v) :=
    vLevel_listEquiv_map_eval hEq v
  have hkEq : (resLvl.inst ls2).eval v = (resLvl.inst ls1).eval v := by
    rw [vLevel_eval_inst_d, vLevel_eval_inst_d, hMapEq]
  let k := (resLvl.inst ls1).eval v
  let body : VExpr :=
    if k = 0 then .forallE (.sort .zero) (.bvar 0) else .sort (v2Obs_vLevelOfNat (k - 1))
  have hBodyInst : ∀ ls, body.instL ls = body := fun ls => by
    dsimp only [body]; split
    · rfl
    · simp [VExpr.instL, ind_vLevelOfNat_inst]
  have hEras1 : v2Obs_eraseInd vIt0.name (params ++ indices) resLvl v (.const vIt0.name ls1) =
      VExpr.lams ((params ++ indices).map (·.instL ls1)) body := by
    simp only [v2Obs_eraseInd, BEq.rfl, ↓reduceIte, ind_lams_instL]
    rw [hBodyInst]
  have hEras2 : v2Obs_eraseInd vIt0.name (params ++ indices) resLvl v (.const vIt0.name ls2) =
      VExpr.lams ((params ++ indices).map (·.instL ls2)) body := by
    simp only [v2Obs_eraseInd, BEq.rfl, ↓reduceIte, ind_lams_instL]
    dsimp only [body, k]
    rw [hkEq, hBodyInst]
  have hIndTy : (vd0.indTypeExpr vIt0).instL ls1 =
      VExpr.foralls ((params ++ indices).map (·.instL ls1)) (.sort (resLvl.inst ls1)) := by
    simp only [VInductDecl.indTypeExpr, vd0, v2Obs_singleVd, vIt0, ind_foralls_instL, VExpr.instL]
  rw [hEras1, hEras2, hIndTy]
  obtain ⟨_, hResWf, _, _, _, hTeleAll⟩ := h1
  obtain ⟨hResB, hParWF, hIdxWF⟩ := hTeleAll (ls1.map (VLevel.eval v)) (by simp [hlen1]) hok1
  have hTele : VTelescopeWFB (fun k => k ≤ 8) budSub env lps.length
      (fun i => (ls1.map (VLevel.eval v)).getD i 0) [] (params ++ indices) :=
    ind_teleWFB_append hParWF (by simpa using hIdxWF)
  have hResLe8 : k ≤ 8 := by dsimp only [k]; rw [vLevel_eval_inst_d]; exact hResB
  have hResLvlWf : (resLvl.inst ls1).WF lps.length := VLevel.inst_wf resLvl hwf1
  have hBodyTy : ∀ Δ : List VExpr,
      IsDefEqB (fun k => k ≤ 8) budSub env lps.length v Δ body body (.sort (resLvl.inst ls1)) := by
    intro Δ
    dsimp only [body]
    by_cases hk0 : k = 0
    · rw [ite_eq_left hk0]
      have hResZ : (resLvl.inst ls1).Equiv .zero :=
        (vLevel_eval_eq_zero_iff_equiv_zero hvPos hResLvlWf).mp hk0
      have hSort0 : HasTypeB (fun k => k ≤ 8) budSub env lps.length v Δ
          (.sort .zero) (.sort (.succ .zero)) :=
        .sortDF trivial trivial (VLevel.equiv_refl _) (by simp [VLevel.eval])
      have hBvar0 : HasTypeB (fun k => k ≤ 8) budSub env lps.length v (.sort .zero :: Δ)
          (.bvar 0) (.sort .zero) := by
        simpa [HasTypeB, VExpr.liftN] using IsDefEqB.bvar (InBound := fun k => k ≤ 8)
          (bud := budSub) (env := env) (U := lps.length) (v := v) (Γ := .sort .zero :: Δ) (i := 0)
          (A := .sort .zero) .zero
      have hPi0 : HasTypeB (fun k => k ≤ 8) budSub env lps.length v Δ
          (.forallE (.sort .zero) (.bvar 0)) (.sort (.imax (.succ .zero) .zero)) :=
        .forallEDF (by simp [VLevel.eval]) (by simp [VLevel.eval]) hSort0 hBvar0
      have hEqS : IsDefEqB (fun k => k ≤ 8) budSub env lps.length v Δ
          (.sort (.imax (.succ .zero) .zero)) (.sort (resLvl.inst ls1))
          (.sort (.succ (.imax (.succ .zero) .zero))) :=
        .sortDF ⟨trivial, trivial⟩ hResLvlWf
          (fun ρ => by
            have hz := hResZ ρ
            simp only [VLevel.eval, ↓reduceIte] at hz ⊢; omega)
          (by simp [VLevel.eval])
      exact .defeq (u := .succ (.imax (.succ .zero) .zero)) (by simp [VLevel.eval]) hEqS hPi0
    · rw [ite_eq_right hk0]
      obtain ⟨hLt8, hEqK⟩ := hConstOrProp.resolve_left hk0
      have hEqS : (VLevel.succ (v2Obs_vLevelOfNat (k - 1))).Equiv (resLvl.inst ls1) := fun ρ => by
        have h1 := hEqK ρ
        simp only [VLevel.eval, ind_vLevelOfNat_eval] at h1 ⊢
        omega
      have hSortK : HasTypeB (fun k => k ≤ 8) budSub env lps.length v Δ
          (.sort (v2Obs_vLevelOfNat (k - 1))) (.sort (.succ (v2Obs_vLevelOfNat (k - 1)))) :=
        .sortDF (ind_vLevelOfNat_wf _ _) (ind_vLevelOfNat_wf _ _) (VLevel.equiv_refl _)
          (by simp [ind_vLevelOfNat_eval]; omega)
      have hEqSort : IsDefEqB (fun k => k ≤ 8) budSub env lps.length v Δ
          (.sort (.succ (v2Obs_vLevelOfNat (k - 1)))) (.sort (resLvl.inst ls1))
          (.sort (.succ (.succ (v2Obs_vLevelOfNat (k - 1))))) :=
        .sortDF (ind_vLevelOfNat_wf _ _) hResLvlWf hEqS
          (by simp only [VLevel.eval, ind_vLevelOfNat_eval]; dsimp only [k]; omega)
      exact .defeq (u := .succ (.succ (v2Obs_vLevelOfNat (k - 1))))
        (by simp only [VLevel.eval, ind_vLevelOfNat_eval]; dsimp only [k]; omega) hEqSort hSortK
  have hTeleOrNil : ls1 = ls2 ∨
      VTelescopeWFB (fun k => k ≤ 7) budSub env lps.length
        (fun i => (ls1.map (VLevel.eval v)).getD i 0) [] (params ++ indices) := by
    rcases hTele7 (ls1.map (VLevel.eval v)) (by simp [hlen1]) hok1 with hNil | ⟨hP7, hI7⟩
    · left
      rw [hNil, List.length_nil] at hlen1 hlen2
      rw [List.eq_nil_of_length_eq_zero hlen1, List.eq_nil_of_length_eq_zero hlen2]
    · exact Or.inr (ind_teleWFB_append hP7 (by simpa using hI7))
  have hBuild : ∀ {InB : Nat → Prop} {pre rest : List VExpr},
      (∀ k, InB k → k ≤ 8) →
      (ls1 = ls2 ∨ ∀ k, InB k → k + 1 ≤ 8) →
      CtxWfB (fun k => k ≤ 8) budSub env lps.length v (pre.map (VExpr.instL ls1)) →
      CtxConvB (fun k => k ≤ 8) budSub env lps.length v
        (pre.map (VExpr.instL ls2)) (pre.map (VExpr.instL ls1)) →
      (∀ i (hi : i < (pre.map (VExpr.instL ls1)).length),
        ((pre.map (VExpr.instL ls1))[i]'hi).ClosedN ((pre.map (VExpr.instL ls1)).length - 1 - i)) →
      VTelescopeWFB InB budSub env lps.length
        (fun i => (ls1.map (VLevel.eval v)).getD i 0) pre rest →
      IsDefEqB (fun k => k ≤ 8) budSub env lps.length v (pre.map (VExpr.instL ls1) ++ Γ)
        (VExpr.lams (rest.map (VExpr.instL ls1)) body)
        (VExpr.lams (rest.map (VExpr.instL ls2)) body)
        (VExpr.foralls (rest.map (VExpr.instL ls1)) (.sort (resLvl.inst ls1))) := by
    intro InB pre rest hSub8 hEqOr7 hCw hConv hPreCl hT
    induction hT with
    | nil => exact hBodyTy _
    | @cons pre' A uA rest' hBuA hA _ ih =>
      have hA8 : HasTypeB (fun k => k ≤ 8) budSub env lps.length
          (fun i => (ls1.map (VLevel.eval v)).getD i 0) pre' A (.sort uA) :=
        ind_isDefEqB_mono_bound hSub8 hA
      have hBuA' : (uA.inst ls1).eval v ≤ 8 := by
        rw [vLevel_eval_inst_d v ls1 uA]; exact hSub8 _ hBuA
      have hEqOrSucc : ls1 = ls2 ∨ (uA.inst ls1).eval v + 1 ≤ 8 :=
        hEqOr7.imp id fun h7 => by rw [vLevel_eval_inst_d v ls1 uA]; exact h7 _ hBuA
      have hAeq := ind_hasTypeB_sort_instL_equiv S hvPos hwf1 hwf2 hEq hCw hConv hBuA' hEqOrSucc hA8
      have hClA1 : (A.instL ls1).ClosedN (pre'.map (VExpr.instL ls1)).length := by
        simpa using (isDefEqB_closedN S.closed hAeq).1
      have hClA2 : (A.instL ls2).ClosedN (pre'.map (VExpr.instL ls1)).length := by
        simpa using (isDefEqB_closedN S.closed hAeq).2
      have hAW : IsDefEqB (fun k => k ≤ 8) budSub env lps.length v
          (pre'.map (VExpr.instL ls1) ++ Γ) (A.instL ls1) (A.instL ls2) (.sort (uA.inst ls1)) := by
        have hw := IsDefEqB.liftN S.closed
          (ind_ctxLift_closed_append_right Γ (pre'.map (VExpr.instL ls1)) hPreCl) hAeq
        rw [VExpr.liftN_closed (by simpa using hClA1), VExpr.liftN_closed (by simpa using hClA2)]
          at hw
        simpa [VExpr.liftN] using hw
      have hA1 : HasTypeB (fun k => k ≤ 8) budSub env lps.length v
          (pre'.map (VExpr.instL ls1)) (A.instL ls1) (.sort (uA.inst ls1)) :=
        IsDefEqB.trans hAeq (IsDefEqB.symm hAeq)
      have hPreCl' : ∀ i (hi : i < ((A :: pre').map (VExpr.instL ls1)).length),
          (((A :: pre').map (VExpr.instL ls1))[i]'hi).ClosedN
            (((A :: pre').map (VExpr.instL ls1)).length - 1 - i) := by
        intro i hi
        cases i with
        | zero => simpa using hClA1
        | succ j =>
          have h1 := hPreCl j (Nat.lt_of_succ_lt_succ hi)
          simp only [List.map_cons, List.getElem_cons_succ, List.length_cons] at h1 ⊢
          rwa [show (pre'.map (VExpr.instL ls1)).length + 1 - 1 - (j + 1) =
            (pre'.map (VExpr.instL ls1)).length - 1 - j by omega]
      have hwuA1 : (uA.inst ls1).WF lps.length := by
        have hCtxL : CtxLevelWF lps.length (pre'.map (VExpr.instL ls1)) := by
          have hAux : ∀ {Δ : List VExpr}, CtxWfB (fun k => k ≤ 8) budSub env lps.length v Δ →
              CtxLevelWF lps.length Δ := by
            intro Δ hc; induction hc with
            | nil => exact .nil
            | cons _ _ hB ih => exact .cons ih (isDefEqB_levelWF S.closed hB).1
          exact hAux hCw
        exact isDefEqB_levelWF_type (fun k => k ≤ 8) budSub env lps.length v S.closed hCtxL hA1
      have hConv' : CtxConvB (fun k => k ≤ 8) budSub env lps.length v
          ((A :: pre').map (VExpr.instL ls2)) ((A :: pre').map (VExpr.instL ls1)) :=
        .trans (hConv.append_left [A.instL ls2])
          (.step (pre := []) hBuA' (.base ⟨uA.inst ls1, hwuA1, VLevel.equiv_refl _, hAeq.symm⟩))
      exact .lamDF hBuA' hAW (ih (.cons hCw hBuA' hA1) hConv' hPreCl')
  rcases hTeleOrNil with hEqLs | hT7
  · simpa using hBuild (InB := fun k => k ≤ 8) (fun _ h => h) (Or.inl hEqLs)
      .nil (.refl []) (fun _ hi => absurd hi (Nat.not_lt_zero _)) hTele
  · simpa using hBuild (InB := fun k => k ≤ 7) (fun _ h => by omega) (Or.inr fun _ h => by omega)
      .nil (.refl []) (fun _ hi => absurd hi (Nat.not_lt_zero _)) hT7

/-- **Constructive `addIndTypes` Glued-Model Extension
(`v2Obs_addIndTypes_gEnvModel_of_gEnvIndState`):** extends ANY `S : GEnvIndState H budSub env` to
`GEnvModel H budInd envInd lps.length v M'`, `DefEqsSynInvB InBound budInd envInd`, AND
`DefEqsAppInvCastB InBound budInd envInd (fun _ _ _ _ _ _ => False)` for
`envInd := vd0.addIndTypes env` via Kripke reflection `gEffRefl`
(ZERO `hNotIndTy` restriction!). -/
theorem v2Obs_addIndTypes_gEnvModel_of_gEnvIndState {InBound : Nat → Prop}
    (H : SemHierarchy InBound) {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {okInd : List Nat → Prop} {isKB hasLEB : Bool}
    (S : GEnvIndState H budSub env) (hFresh : EnvFreshAligned lkenv env)
    (h1 : v2Stage1CheckOk InBound budSub env lkenv lps lkIt params indices resLvl okInd)
    (hResB1 : ∀ us, us.length = lps.length → okInd us →
      InBound (resLvl.eval (fun i => us.getD i 0) + 1))
    (hTyEquiv : ∀ {ls1 ls2 : List VLevel} {U' : Nat} {v' : Nat → Nat},
      ls1.length = lps.length → ls2.length = lps.length →
      (∀ l ∈ ls1, l.WF U') → (∀ l ∈ ls2, l.WF U') →
      VLevel.ListEquiv ls1 ls2 → okInd (ls1.map (VLevel.eval v')) →
      ∃ u : VLevel, InBound (u.eval v') ∧
        IsDefEqB InBound budSub env U' v' []
          ((VExpr.foralls (params ++ indices) (.sort resLvl)).instL ls1)
          ((VExpr.foralls (params ++ indices) (.sort resLvl)).instL ls2) (.sort u))
    {us : List Nat} (hvPos : ∀ i < lps.length, 1 ≤ us.getD i 0) :
    let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
    let vd0 : VInductDecl := v2Obs_singleVd lps.length params vIt0 resLvl hasLEB isKB
    let budInd := addIndTypesBudget budSub vd0 okInd
    let envInd := vd0.addIndTypes env
    ∃ M : VName → List VLevel → H.Val,
      GEnvModel H budInd envInd lps.length (fun i => us.getD i 0) M ∧
      DefEqsSynInvB InBound budInd envInd ∧
      DefEqsAppInvCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) := by
  intro vIt0 vd0 budInd envInd
  let v : Nat → Nat := fun i => us.getD i 0
  let name : VName := vIt0.name
  let ty : VExpr := vd0.indTypeExpr vIt0
  obtain ⟨⟨us0, hus0L, hus0Ok⟩, hResWf, hIndAbs, _, _, hTeleAll⟩ := h1
  have hEnvFresh : env.constants name = none := by
    have h := hFresh lkIt.name hIndAbs
    simpa [name, vIt0, vNameToLkName_lkNameToVName] using h
  have hEnvEq : envInd = env.addConstRaw name ⟨lps.length, ty⟩ := by
    simp [envInd, VInductDecl.addIndTypes, vd0, v2Obs_singleVd, ty, name]
  have hBudOldC : ∀ c ci ws, env.constants c = some ci →
      (budInd.okConst c ws ↔ budSub.okConst c ws) := by
    intro c ci ws hc
    have hne : c ≠ name := fun he => by subst he; rw [hEnvFresh] at hc; cases hc
    simp [budInd, addIndTypesBudget, VInductDecl.indNames, vd0, v2Obs_singleVd, name, hne]
  have hBudOldD : ∀ df ws, env.defeqs df →
      (budInd.okDefEq df ws ↔ budSub.okDefEq df ws) := by
    intro df ws _; simp [budInd, addIndTypesBudget]
  have hTele0 : VTelescopeWFB InBound budSub env lps.length
      (fun i => us0.getD i 0) [] (params ++ indices) :=
    let ⟨_, hP0, hI0⟩ := hTeleAll us0 hus0L hus0Ok
    ind_teleWFB_append hP0 (by simpa using hI0)
  have hTyWF : ty.WF lps.length 0 := ind_teleWFB_wf S.closed hResWf hTele0
  have hTyUses : ty.hasConst (fun n => (env.constants n).isNone) = false :=
    ind_teleWFB_uses S.uses_only (fun _ h => False.elim (List.not_mem_nil h)) hTele0
  have hle : env.LE envInd := by rw [hEnvEq]; exact Spec.VEnv.le_addConstRaw hEnvFresh
  have hCl' : envInd.Closed := by rw [hEnvEq]; exact envClosed_addConstRaw S.closed hTyWF
  have hAmb01 : AmbientExt budSub env budInd envInd := ⟨hle, hCl', hBudOldC, hBudOldD⟩
  have hSyn' : DefEqsSynInvB InBound budInd envInd := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro df ws hd hlen hok
      have hd0 : env.defeqs df := by rwa [hEnvEq, Spec.VEnv.addConstRaw] at hd
      have hok0 : budSub.okDefEq df ws := (hBudOldD df ws hd0).mp hok
      have hP0 := S.syn_inv.pi_inv df ws hd0 hlen hok0
      refine ⟨fun A B hEqL => ?_, fun A B hEqR => ?_⟩
      · obtain ⟨uA, uB, hBuA, hBuB, hA, hB⟩ := hP0.1 A B hEqL
        exact ⟨uA, uB, hBuA, hBuB, isDefEqB_mono_ambient hAmb01 hA, isDefEqB_mono_ambient hAmb01 hB⟩
      · obtain ⟨uA, uB, hBuA, hBuB, hA, hB⟩ := hP0.2 A B hEqR
        exact ⟨uA, uB, hBuA, hBuB, isDefEqB_mono_ambient hAmb01 hA, isDefEqB_mono_ambient hAmb01 hB⟩
    · intro df hd; exact S.syn_inv.no_sort df (by rwa [hEnvEq, Spec.VEnv.addConstRaw] at hd)
    · intro df hd; exact S.syn_inv.no_forallE df (by rwa [hEnvEq, Spec.VEnv.addConstRaw] at hd)
    · intro df hd; exact S.syn_inv.no_app df (by rwa [hEnvEq, Spec.VEnv.addConstRaw] at hd)
    · intro df ws hd hlen hok
      have hd0 : env.defeqs df := by rwa [hEnvEq, Spec.VEnv.addConstRaw] at hd
      have hok0 : budSub.okDefEq df ws := (hBudOldD df ws hd0).mp hok
      have hC0 := S.syn_inv.const_ty df ws hd0 hlen hok0
      refine ⟨fun c ls hl => ?_, fun c ls hr => ?_⟩
      · obtain ⟨ci, hc, h1, h2, h3⟩ := hC0.1 c ls hl
        exact ⟨ci, hle.1 c ci hc, h1, h2, h3⟩
      · obtain ⟨ci, hc, h1, h2, h3⟩ := hC0.2 c ls hr
        exact ⟨ci, hle.1 c ci hc, h1, h2, h3⟩
    · intro df ws hd hlen hok
      have hd0 : env.defeqs df := by rwa [hEnvEq, Spec.VEnv.addConstRaw] at hd
      have hok0 : budSub.okDefEq df ws := (hBudOldD df ws hd0).mp hok
      have hL0 := S.syn_inv.lam_ty df ws hd0 hlen hok0
      refine ⟨fun A b hl => ?_, fun A b hr => ?_⟩
      · obtain ⟨u, B, hwu, hBu, hty, hA, hb⟩ := hL0.1 A b hl
        exact ⟨u, B, hwu, hBu, hty, isDefEqB_mono_ambient hAmb01 hA,
          isDefEqB_mono_ambient hAmb01 hb⟩
      · obtain ⟨u, B, hwu, hBu, hty, hA, hb⟩ := hL0.2 A b hr
        exact ⟨u, B, hwu, hBu, hty, isDefEqB_mono_ambient hAmb01 hA,
          isDefEqB_mono_ambient hAmb01 hb⟩
    · intro c ci ls1 ls2 U' v' hc h1L h2L hw1 hw2 hEqL hokL
      rw [hEnvEq] at hc; simp only [Spec.VEnv.addConstRaw] at hc
      split at hc
      · rename_i heqC; rcases heqC.symm with rfl; injection hc with hci; subst hci
        have hokMap : okInd (ls1.map (VLevel.eval v')) := by
          simpa [budInd, addIndTypesBudget, VInductDecl.indNames, vd0, v2Obs_singleVd, name]
            using hokL
        obtain ⟨u, hBu, hD⟩ := hTyEquiv h1L h2L hw1 hw2 hEqL hokMap
        exact ⟨u, hBu, isDefEqB_mono_ambient hAmb01 hD⟩
      · obtain ⟨u, hBu, hD⟩ :=
          S.syn_inv.const_ty_equiv hc h1L h2L hw1 hw2 hEqL ((hBudOldC c ci _ hc).mp hokL)
        exact ⟨u, hBu, isDefEqB_mono_ambient hAmb01 hD⟩
  have hApp' : DefEqsAppInvCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) :=
    fun df _ hd _ _ => ⟨fun f a hl => absurd hl ((hSyn'.no_app df hd).1 f a),
      fun f a hr => absurd hr ((hSyn'.no_app df hd).2 f a)⟩
  obtain ⟨M, hM, hTag⟩ := S.ambient_model budInd envInd hAmb01 lps.length v hvPos
  let valOf : List VLevel → H.Val := fun ls =>
    let lsC := canonLevels lps.length ls
    let T := gEval H budInd envInd lps.length v M [] (ty.instL lsC)
    let Q := fun Δ e =>
      IsDefEqB InBound budInd envInd lps.length v Δ e (.const name lsC) (ty.instL lsC)
    gEffRefl H budInd envInd lps.length v T (encKSet H Q)
  let M' : VName → List VLevel → H.Val := fun c ls => if c = name then valOf ls else M c ls
  have hAgree : ∀ c ci, env.constants c = some ci → ∀ ls, M' c ls = M c ls := by
    intro c ci hc ls; have hne : c ≠ name := fun h => by subst h; rw [hEnvFresh] at hc; cases hc
    simp [M', hne]
  have hConM' : ∀ {c : VName} {ls1 ls2 : List VLevel},
      (∀ l ∈ ls1, l.WF lps.length) → (∀ l ∈ ls2, l.WF lps.length) → VLevel.ListEquiv ls1 ls2 →
      M' c ls1 = M' c ls2 := by
    intro c ls1 ls2 hw1 hw2 heq
    by_cases hc : c = name
    · subst hc; simp only [M', ↓reduceIte, valOf]; rw [canonLevels_eq_wf hw1 heq]
    · simp only [M', hc, ↓reduceIte]; exact hTag.const_congr_all hw1 hw2 heq
  have hM0' := hM.update_fresh S.uses_only hAgree
  have hAgreeP : ∀ c ls, (env.constants c).isNone = false → M' c ls = M c ls := by
    intro c ls h; cases hc : env.constants c with
    | none => simp [hc] at h | some ci => exact hAgree c ci hc ls
  refine ⟨M', ⟨fun _ _ _ hw1 hw2 heq _ => hConM' hw1 hw2 heq, ?_, hM0'.defeq_ok⟩, hSyn', hApp'⟩
  intro c ci ls hc hlen hwf hokInd
  rw [hEnvEq] at hc
  simp only [Spec.VEnv.addConstRaw] at hc
  split at hc
  · rename_i heqC; rcases heqC.symm with rfl; injection hc with hci; subst hci
    have hcA : envInd.constants name = some ⟨lps.length, ty⟩ := by
      rw [hEnvEq]; simp [Spec.VEnv.addConstRaw]
    have hokMap : okInd (ls.map (VLevel.eval v)) := by
      have h1 : (addIndTypesBudget budSub vd0 okInd).okConst name (ls.map (VLevel.eval v)) := hokInd
      simpa [addIndTypesBudget, VInductDecl.indNames, vd0, v2Obs_singleVd, name] using h1
    obtain ⟨_, hP, hI⟩ := hTeleAll (ls.map (VLevel.eval v)) (by simp [hlen]) hokMap
    have hTeleL := ind_teleWFB_append hP (by simpa using hI)
    obtain ⟨u, _, hBu0, hTy0⟩ :=
      ind_teleWFB_to_foralls_hasTypeB H S.closed hResWf
        (hResB1 (ls.map (VLevel.eval v)) (by simp [hlen]) hokMap) .nil hTeleL
    obtain ⟨hLenC, hWfC, hEqC⟩ := canonLevels_spec hwf
    have hMapC : (canonLevels lps.length ls).map (VLevel.eval v) = ls.map (VLevel.eval v) :=
      (vLevel_listEquiv_map_eval hEqC v).symm
    have hTyL : HasTypeB InBound budSub env lps.length v [] (ty.instL ls) (.sort (u.inst ls)) := by
      have hi := isDefEqB_instL hwf hTy0
      simpa [HasTypeB, ty, VInductDecl.indTypeExpr, vd0, v2Obs_singleVd, vIt0, VExpr.instL] using hi
    have hTyLC : HasTypeB InBound budSub env lps.length v []
        (ty.instL (canonLevels lps.length ls)) (.sort (u.inst (canonLevels lps.length ls))) := by
      have hTy0' : HasTypeB InBound budSub env lps.length
          (fun i => ((canonLevels lps.length ls).map (VLevel.eval v)).getD i 0)
          [] ty (.sort u) := by
        rw [hMapC]; exact hTy0
      have hi := isDefEqB_instL hWfC hTy0'
      simpa [HasTypeB, ty, VInductDecl.indTypeExpr, vd0, v2Obs_singleVd, vIt0, VExpr.instL] using hi
    have hwu : (u.inst ls).WF lps.length := VLevel.inst_wf u hwf
    have hwuC : (u.inst (canonLevels lps.length ls)).WF lps.length := VLevel.inst_wf u hWfC
    have hBu : InBound ((u.inst ls).eval v) := by rwa [vLevel_eval_inst_d v ls u]
    have hBuC : InBound ((u.inst (canonLevels lps.length ls)).eval v) := by
      rw [← (vLevel_equiv_inst_r hEqC u) v]; exact hBu
    obtain ⟨_, _, hMemT, hGTT⟩ :=
      gEval_sound_sem_on H budInd envInd budSub env lps.length v hAmb01 hvPos hM hTyL .nil
    simp only [gSpineCar, gEval, gEffCar_gSort H budInd envInd lps.length v hwu hBu] at hMemT
    obtain ⟨_, hRelT, _, hPiT, _⟩ :=
      gEval_sound_rel_on H budInd envInd budSub env lps.length v hAmb01 hvPos hM hTyL .nil
    simp only [gSpineRel, gEval, gEffRel_gSort H budInd envInd lps.length v hwu hBu hMemT] at hRelT
    have hclTyL : (ty.instL ls).ClosedN 0 := VExpr.closedN_instL hTyWF.2
    have hclTyLC : (ty.instL (canonLevels lps.length ls)).ClosedN 0 := VExpr.closedN_instL hTyWF.2
    have hTyU : (ty.instL ls).hasConst (fun n => (env.constants n).isNone) = false := by
      rw [vExpr_hasConst_instL]; exact hTyUses
    have hEvEqM := gEval_congr_M H budInd envInd lps.length v hAgreeP (ty.instL ls) [] hTyU
    have hEvEqC := gEval_instL_congr H budInd envInd lps.length v M hTag.const_congr_all hWfC hwf
      (VLevel.listEquiv_symm hEqC) ty []
    have hGT_T : GTypeSem H budInd envInd lps.length v M' [] (ty.instL ls) :=
      (gTypeSem_congr_M H budInd envInd lps.length v hAgreeP (ty.instL ls) [] hTyU).mpr
        (hGTT (u.inst ls) hwu hBu hMemT).1
    have hSp_T : ∀ Δ, gSpineSyn H budInd envInd lps.length v M' [] (ty.instL ls) Δ [] := by
      intro Δ
      apply (gSpineSyn_congr_M H budInd envInd lps.length v hAgreeP (ty.instL ls) [] Δ [] hTyU).mpr
      have hSp0 : gSpineSyn H budInd envInd lps.length v M [] (ty.instL ls) [] [] := by
        cases hTyEq : ty.instL ls with
        | forallE A B => rw [← hTyEq]; exact hPiT (u.inst ls) hwu hBu hMemT A B hTyEq
        | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
          simpa [gSpineSyn, hTyEq] using hRelT
      have hW := gSpineSyn_weaken_ctxConv H budInd envInd lps.length v M hCl' hvPos
        hclTyL (hGTT (u.inst ls) hwu hBu hMemT).1 (pre := Δ) (.refl (Δ ++ [])) hSp0
      simpa [VExpr.liftN_closed hclTyL] using hW
    let lsC := canonLevels lps.length ls
    let T := gEval H budInd envInd lps.length v M [] (ty.instL lsC)
    let Q : List VExpr → VExpr → Prop := fun Δ e =>
      IsDefEqB InBound budInd envInd lps.length v Δ e (.const name lsC) (ty.instL lsC)
    have hMemTC : H.mem T (gSortCar H budInd envInd lps.length v (u.inst ls)) := by
      dsimp only [T, lsC]; rw [hEvEqC]; exact hMemT
    have hGisT : IsGType H budInd envInd lps.length v T :=
      isGType_of_mem_gSortCar H budInd envInd lps.length v hBu hMemTC
    obtain ⟨_, _, _, synT, _, _, _, _, hTeq, _, _, hTySyn, _, _, _, _, hreflT⟩ :=
      mem_gSortCar_isGTypeAt H budInd envInd lps.length v hMemTC
    have hSynTC : ∀ Δ, decKSet H synT Δ (ty.instL lsC) := by
      intro Δ
      obtain ⟨_, hRelC, _, _, _⟩ :=
        gEval_sound_rel_on H budInd envInd budSub env lps.length v hAmb01 hvPos hM hTyLC
          (Δ := []) .nil
      have hMemC' : H.mem (gEval H budInd envInd lps.length v M [] (ty.instL lsC))
          (gSortCar H budInd envInd lps.length v (u.inst lsC)) := by
        have := (gEval_sound_sem_on H budInd envInd budSub env lps.length v hAmb01 hvPos hM
          hTyLC .nil).2.2.1
        simpa [gSpineCar, gEval, gEffCar_gSort H budInd envInd lps.length v hwuC hBuC] using this
      have hRelC' : decKSet H (gSyn H T) [] (ty.instL lsC) := by
        simp only [gSpineRel, gEval] at hRelC
        rw [gEffRel_gSort H budInd envInd lps.length v hwuC hBuC hMemC',
          instSub_closed hclTyLC] at hRelC
        exact hRelC
      rw [hTeq, gSyn_gType] at hRelC'
      have hW := hTySyn.2.1 [] Δ (ty.instL lsC) hRelC'
      have hcl0 : (ty.instL lsC).ClosedN 0 := hclTyLC
      rw [VExpr.liftN_closed hcl0] at hW
      simpa using hW
    have hQ_tm : IsTmSyn InBound budInd envInd lps.length v (decKSet H synT) Q :=
      ⟨fun Δ _ he => ⟨ty.instL lsC, hSynTC Δ, IsDefEqB.refl_l he⟩,
       fun _ pre _ he => by
         have hw := IsDefEqB.weakenN (Δ := pre) hCl' he
         have hcl0 : (ty.instL lsC).ClosedN 0 := hclTyLC
         have hL0 := VExpr.liftN_closed (n := pre.length) (k := 0) hcl0
         simpa [Q, VExpr.liftN, hL0] using hw,
       fun _ _ _ hcc he => isDefEqB_ctxConvB hCl' hcc he,
       fun Δ _ _ he1 he2 A hA =>
         (hTySyn.2.2.2.1 Δ (ty.instL lsC) A (hSynTC Δ) hA).transfer_isDefEqB hBu
           (.trans he1 (.symm he2)),
       fun Δ _ _ he1 ⟨A, hA, h12⟩ =>
         .trans (.symm ((hTySyn.2.2.2.1 Δ A (ty.instL lsC) hA (hSynTC Δ)).transfer_isDefEqB hBu
           h12)) he1⟩
    have hQeq : decKSet H (encKSet H Q) = Q := by
      funext Δ e; exact propext (decKSet_encKSet H Q Δ e)
    have hValMem : H.mem (valOf ls) (gEffCar H budInd envInd lps.length v T) :=
      gEffRefl_mem H budInd envInd lps.length v hCl' hvPos (encKSet_mem_powerset H Q)
    have hValRel : ∀ Δ, gEffRel H budInd envInd lps.length v T (valOf ls) Δ (.const name ls) := by
      intro Δ
      change gEffRel H budInd envInd lps.length v T
        (gEffRefl H budInd envInd lps.length v T (encKSet H Q)) Δ _
      rw [gEffRel_of_isGType H budInd envInd lps.length v hGisT,
        gEffRefl_of_isGType H budInd envInd lps.length v hGisT,
        hTeq, gRelMap_gType, gReflMap_gType]
      have hConstEq : Q Δ (.const name ls) := by
        have hokC : budInd.okConst name (lsC.map (VLevel.eval v)) := by rw [hMapC]; exact hokInd
        exact .symm (.constDF hcA (hLenC.trans hlen) hlen hWfC hwf
          (VLevel.listEquiv_symm hEqC) hokC)
      exact (hreflT (encKSet H Q) (encKSet_mem_powerset H Q)).2 (hQeq.symm ▸ hQ_tm) Δ _
        ((decKSet_encKSet H Q Δ _).mpr hConstEq)
    have hGoalEq : gEval H budInd envInd lps.length v M' [] (ty.instL ls) = T :=
      hEvEqM.trans hEvEqC.symm
    change (∃ u, u.WF lps.length ∧ InBound (u.eval v) ∧
        H.mem (gEval H budInd envInd lps.length v M' [] (ty.instL ls))
          (gSortCar H budInd envInd lps.length v u)) ∧
      GTypeSem H budInd envInd lps.length v M' [] (ty.instL ls) ∧
      H.mem (M' name ls)
        (gEffCar H budInd envInd lps.length v
          (gEval H budInd envInd lps.length v M' [] (ty.instL ls))) ∧
      (∀ Δ, gSpineSyn H budInd envInd lps.length v M' [] (ty.instL ls) Δ []) ∧
      (∀ Δ, gEffRel H budInd envInd lps.length v
        (gEval H budInd envInd lps.length v M' [] (ty.instL ls)) (M' name ls) Δ (.const name ls))
    rw [hGoalEq]; simp only [M', ↓reduceIte]
    exact ⟨⟨u.inst ls, hwu, hBu, hMemTC⟩, hGT_T, hValMem, hSp_T, hValRel⟩
  · exact hM0'.const_ok hc hlen hwf hokInd

/-- **Discharged `V2IndObsStage3Model.{10}` from `GEnvIndState`
(`v2Obs_stage3Model_of_gEnvIndState`):** discharges `V2IndObsStage3Model.{10}` directly from
`S : GEnvIndState boundedHierarchy8 budSub env` + `EnvFreshAligned lkenv env`, leaving ONLY the
honest `Sort 0..7` ceiling bounds, telescope level-equivalence, and constant-or-`Prop` dummy
condition on non-recursive inductives! -/
theorem v2Obs_stage3Model_of_gEnvIndState {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {okInd : List Nat → Prop} {isRecB isKB hasLEB : Bool}
    (S : GEnvIndState boundedHierarchy8 budSub env) (hFresh : EnvFreshAligned lkenv env)
    (hResLt8 : ∀ us, us.length = lps.length → okInd us →
      resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8)
    (hTyEquiv : ∀ {ls1 ls2 : List VLevel} {U' : Nat} {v' : Nat → Nat},
      ls1.length = lps.length → ls2.length = lps.length →
      (∀ l ∈ ls1, l.WF U') → (∀ l ∈ ls2, l.WF U') →
      VLevel.ListEquiv ls1 ls2 → okInd (ls1.map (VLevel.eval v')) →
      ∃ u : VLevel, u.eval v' ≤ 8 ∧
        IsDefEqB (fun k => k ≤ 8) budSub env U' v' []
          ((VExpr.foralls (params ++ indices) (.sort resLvl)).instL ls1)
          ((VExpr.foralls (params ++ indices) (.sort resLvl)).instL ls2) (.sort u))
    (hFieldLt8 : ∀ (vCtors : List VInductCtor) (isImpredB hasProjsB : Bool),
      v2Stage3CheckOkCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps lkIt
        params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB hasLEB →
      ∀ us, us.length = lps.length → okInd us →
        ∀ c ∈ vCtors, ∀ u ∈ c.fieldSorts, u.eval (fun i => us.getD i 0) + 1 ≤ 8)
    (hDummyLvl : isRecB = false →
      (∀ us, us.length = lps.length → okInd us →
        lps = [] ∨
        (VTelescopeWFB (fun k => k ≤ 7) budSub env lps.length (fun i => us.getD i 0) [] params ∧
         VTelescopeWFB (fun k => k ≤ 7) budSub env lps.length (fun i => us.getD i 0) params.reverse
           indices)) ∧
      ∀ us, us.length = lps.length → okInd us →
        let v := fun i => us.getD i 0
        ∀ ls1 : List VLevel, ls1.length = lps.length → (∀ l ∈ ls1, l.WF lps.length) →
          okInd (ls1.map (VLevel.eval v)) →
          (resLvl.inst ls1).eval v = 0 ∨
          ((resLvl.inst ls1).eval v + 1 ≤ 8 ∧
           (resLvl.inst ls1).Equiv (v2Obs_vLevelOfNat ((resLvl.inst ls1).eval v)))) :
    V2IndObsStage3Model.{10} (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl
      okInd isRecB isKB hasLEB := by
  refine ⟨S.closed, S.uses_only, fun h1 hPos => ⟨?_, ?_⟩⟩
  · intro us husLen husOk
    obtain ⟨M, hM, hSyn, hApp⟩ :=
      v2Obs_addIndTypes_gEnvModel_of_gEnvIndState boundedHierarchy8 S hFresh h1 hResLt8 hTyEquiv
        (hPos us husLen husOk)
    exact ⟨boundedHierarchy8, M, hM, hSyn, hApp⟩
  · intro vCtors isImpredB hasProjsB h3 us husLen husOk
    refine ⟨hFieldLt8 vCtors isImpredB hasProjsB h3 us husLen husOk, ?_⟩
    intro hRecF _ _ Γ ls1 ls2 hlen1 hlen2 hwf1 hwf2 hEq hok1
    exact v2Obs_nonRec_eraseInd_dummy_of_stage1 S h1 hPos (hDummyLvl hRecF).1 husLen husOk Γ
      ls1 ls2 hlen1 hlen2 hwf1 hwf2 hEq hok1
      ((hDummyLvl hRecF).2 us husLen husOk ls1 hlen1 hwf1 hok1)

/-- Zero-hypothesis `hTyEquiv` discharge from `HasTypeSynB` (covering EVERY telescope built by
standard CIC typing rules, e.g. `False`, `True`, `Eq.{u}`, `Iff`, `Nonempty.{u}`, `Bool`, `Nat`,
`List.{u}`, `Prod.{u, v}`, `And`, `Or`!). -/
theorem v2Obs_tyEquiv_of_hasTypeSynB {InBound : Nat → Prop} {budSub : VBudget} {env : Spec.VEnv}
    {lps : List LkName} {params indices : List VExpr} {resLvl : VLevel} {okInd : List Nat → Prop}
    (hSyn : ∀ us, us.length = lps.length → okInd us →
      ∃ u : VLevel, InBound (u.eval (fun i => us.getD i 0)) ∧
        HasTypeSynB InBound budSub env lps.length (fun i => us.getD i 0) []
          (VExpr.foralls (params ++ indices) (.sort resLvl)) (.sort u)) :
    ∀ {ls1 ls2 : List VLevel} {U' : Nat} {v' : Nat → Nat},
      ls1.length = lps.length →
      (∀ l ∈ ls1, l.WF U') → (∀ l ∈ ls2, l.WF U') →
      VLevel.ListEquiv ls1 ls2 → okInd (ls1.map (VLevel.eval v')) →
      ∃ u : VLevel, InBound (u.eval v') ∧
        IsDefEqB InBound budSub env U' v' []
          ((VExpr.foralls (params ++ indices) (.sort resLvl)).instL ls1)
          ((VExpr.foralls (params ++ indices) (.sort resLvl)).instL ls2) (.sort u) := by
  intro ls1 ls2 U' v' h1L hw1 hw2 hEqL hok
  obtain ⟨u, hBu, hTy⟩ := hSyn (ls1.map (VLevel.eval v')) (by simp [h1L]) hok
  exact ⟨u.inst ls1, by rwa [vLevel_eval_inst_d],
    by simpa [VExpr.instL] using hTy.instL_equiv hw1 hw2 hEqL⟩

/-! ## 4. Discharged Compiled MR 183 Extraction Wrapper -/

/-- **Compiled MR 183 Extraction with Discharged `HeaderCallees` (`17/17`), `Stage2Callees`
(`22/22`), `Stage1Model`, & `Stage3Model` (`v2Obs_ad_add_inductive_extract_compiled_discharged`):**
plugs `v2Obs_headerCallees_of_canon`, `v2Obs_stage2Callees_of_canon`,
`v2Obs_stage1Model_of_gEnvIndState`, and `v2Obs_stage3Model_of_gEnvIndState` directly into
MR 183's `v2Obs_ad_add_inductive_extract_closed`! -/
theorem v2Obs_ad_add_inductive_extract_compiled_discharged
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
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {budSub bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {tcCtx rt pool envRaw decl outErr : BitVec 64} {declV : LkDecl}
    (S : GEnvIndState boundedHierarchy8 budSub env)
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hFresh : EnvFreshAligned lkenv env)
    (hS1Cal : ∀ (lps : List LkName) (lkIt : LkInductiveType),
      (∃ np, declV = .inductDecl lps np [lkIt] false) →
      ∃ (Frame : Type) (okInd : List Nat → Prop) (okV : List LkName → Prop)
        (invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
          Mem 64 → Prop)
        (lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop),
        V2IndObsStage1Callees (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv
          rt pool lps okInd okV invH lctxOk (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) ∧
        (∀ us, us.length = lps.length → okInd us →
          LkExprLevelsBound (fun k => k ≤ 8) budSub env lps (fun i => us.getD i 0) lkIt.type) ∧
        (∀ us, us.length = lps.length → okInd us → ∀ i < lps.length, 1 ≤ us.getD i 0))
    (hCal4 : V2IndObsStage4Callees rt pool (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro))
    (hS3Cal : ∀ (lps : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (okInd : List Nat → Prop)
        (isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool),
      (∃ np, declV = .inductDecl lps np [lkIt] false) →
      v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl okInd →
      v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
        isNotZeroB →
      isKB = lkIt.isK → hasLEB = lkIt.hasLargeElim →
      TrExprS env lkenv lps .empty lkIt.type (VExpr.foralls (params ++ indices) (.sort resLvl)) →
      (∀ us, us.length = lps.length → okInd us → ∀ i < lps.length, 1 ≤ us.getD i 0) →
      (∃ (Frame : Type) (okV : List LkName → Prop)
        (invHInd : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
          Mem 64 → Prop)
        (lctxOkInd : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop),
        V2IndObsStage3ClosedCallees (fun k => k ≤ 8) budSub env lkenv rt pool lps lkIt params
          indices resLvl okInd okV isKB hasLEB invHInd lctxOkInd
          (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) ∧
        V2IndObsCtorParamAlign env lkenv lps lkIt params indices resLvl isKB hasLEB ∧
        (∀ {H' lctxN' lh'}, LiveLctxChainMemSafe H' lctxN' lh' → lctxOkInd H' lctxN' lh' .empty)) ∧
      (∀ us, us.length = lps.length → okInd us → resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
      (∀ {ls1 ls2 : List VLevel} {U' : Nat} {v' : Nat → Nat},
        ls1.length = lps.length → ls2.length = lps.length →
        (∀ l ∈ ls1, l.WF U') → (∀ l ∈ ls2, l.WF U') →
        VLevel.ListEquiv ls1 ls2 → okInd (ls1.map (VLevel.eval v')) →
        ∃ u : VLevel, u.eval v' ≤ 8 ∧
          IsDefEqB (fun k => k ≤ 8) budSub env U' v' []
            ((VExpr.foralls (params ++ indices) (.sort resLvl)).instL ls1)
            ((VExpr.foralls (params ++ indices) (.sort resLvl)).instL ls2) (.sort u)) ∧
      (∀ (vCtors : List VInductCtor) (isImpredB' hasProjsB' : Bool),
        v2Stage3CheckOkCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps lkIt
          params indices resLvl vCtors okInd isRecB isImpredB' isKB hasProjsB' hasLEB →
        ∀ us, us.length = lps.length → okInd us →
          ∀ c ∈ vCtors, ∀ u ∈ c.fieldSorts, u.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
      (isRecB = false →
        (∀ us, us.length = lps.length → okInd us →
          lps = [] ∨
          (VTelescopeWFB (fun k => k ≤ 7) budSub env lps.length (fun i => us.getD i 0) [] params ∧
           VTelescopeWFB (fun k => k ≤ 7) budSub env lps.length (fun i => us.getD i 0)
             params.reverse indices)) ∧
        ∀ us, us.length = lps.length → okInd us →
          let v := fun i => us.getD i 0
          ∀ ls1 : List VLevel, ls1.length = lps.length → (∀ l ∈ ls1, l.WF lps.length) →
            okInd (ls1.map (VLevel.eval v)) →
            (resLvl.inst ls1).eval v = 0 ∨
            ((resLvl.inst ls1).eval v + 1 ≤ 8 ∧
             (resLvl.inst ls1).Equiv (v2Obs_vLevelOfNat ((resLvl.inst ls1).eval v)))))
    (hS5Cal : ∀ (lps : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (vCtors : List VInductCtor) (isKB hasLEB : Bool),
      (∃ np, declV = .inductDecl lps np [lkIt] false) →
      V2IndObsPass5Callees env lkenv rt pool lps lkIt params indices resLvl vCtors isKB hasLEB
        (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro))
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hEntry : V2IndObsEntryInv env lkenv tcCtx rt pool envRaw decl outErr declV m)
    (hPre : v2AdAddInductiveSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q (fun _ _ _ _ => False)) :
    sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
      [i64, i64, i64, i64, i64, i64] [i32] (tcCtx, rt, pool, envRaw, decl, outErr, ()) m
      (fun r m' => Q r m' ∧ (r.1 = 0#32 →
        ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
          v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False)
            vd okInd lkenv')) X := by
  have hCal2 := v2Obs_stage2Callees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hCl : V2IndObsClosedBundle.{10} (fun k => k ≤ 8) budSub env lkenv rt pool declV
      (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) := by
    refine ⟨v2Obs_headerCallees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA,
      fun lps lkIt hDecl => ?_,
      hCal2,
      v2Obs_stage2Full_of_callees hCal2, hCal4,
      fun lps lkIt params indices resLvl okInd isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
          isNotZeroB hDecl h1 h2 hK hLE hTr hPos => ?_,
      hS5Cal⟩
    · obtain ⟨Fr, okInd, okV, invH, lctxOk, hC1, hLv, hPos⟩ := hS1Cal lps lkIt hDecl
      exact ⟨Fr, okInd, okV, invH, lctxOk, hC1, hLv, v2Obs_stage1Model_of_gEnvIndState S hPos⟩
    · obtain ⟨⟨Fr, okV, invHInd, lctxOkInd, hC3, hPar, hLcE⟩, hRes8, hTyEq, hF8, hDum⟩ :=
        hS3Cal lps lkIt params indices resLvl okInd isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
          isNotZeroB hDecl h1 h2 hK hLE hTr hPos
      exact ⟨Fr, okV, invHInd, lctxOkInd, hC3, hPar, hLcE,
        v2Obs_stage3Model_of_gEnvIndState S hFresh hRes8 hTyEq hF8 hDum⟩
  exact v2Obs_ad_add_inductive_extract_closed.{10} htr hFresh hCl hEntry hPre

end

#assert_std3 v2Obs_headerCallees_of_canon
#assert_std3 v2Obs_posHelperCallees_of_canon_core
#assert_std3 v2Obs_stage2Callees_of_canon
#assert_std3 v2Obs_stage1Model_of_gEnvIndState
#assert_std3 v2Obs_nonRec_eraseInd_dummy_of_stage1
#assert_std3 v2Obs_addIndTypes_gEnvModel_of_gEnvIndState
#assert_std3 v2Obs_stage3Model_of_gEnvIndState
#assert_std3 v2Obs_tyEquiv_of_hasTypeSynB
#assert_std3 v2Obs_ad_add_inductive_extract_compiled_discharged

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepInd
