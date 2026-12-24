/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepGates
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepInd
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverBodyCloseSound
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2

/-!
# V2 Capstone Sound Step — Arch-Free `lk_sf_v2_check_decl_hooks` & `lkSfV2LoopStepSoundCastB`
(`SingleFile/UnivV2CapstoneSoundStepCore`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/
`abbrev .*Hyp`**):

1. **Zero-Hypothesis Frame & `ΓpreDH` Callee Lifts:**
   - `sfV2Capstone_keepMetaOnFrame_ctxSt`: unconditional `KeepMetaOnFrame` for
     `SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, st)]` on
     `SfDeclStepExtFrame sfTcStateInitMem sfScratchPad` (`0` hyps!).
   - `sfV2Capstone_preDeclHooks_has_all5`: lifts ALL `5` callees of `lk_sf_v2_check_decl_hooks`
     (`lk_sf_v2_decl_depth_no_mdata`, `lk_sf_v2_check_std3_decl`, `c0_mheap_malloc`,
     `c0_mheap_free`, `lk_env_add_decl` with MR 106 leaf-safe `lkEnvAddDeclExtSpec`) +
     `v2ObsEnvPostMono` + `v2ObsEnvConj` directly into
     `ΓpreDH := foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks`!
2. **Zero-`h438`, Zero-`hNonHook`, Zero-`hRef` Axiom & Non-Inductive Gate Bridges:**
   - `sfV2Capstone_ax_policy_of_gate_and_type`: discharges `Std3DeclPolicy env lkenv (.axDecl av)`
     directly from `LkDeclStd3GateOk`, `LkEnvDataReflectsLkEnv`, `TrEnvCastB`, and `HasTypeCastB`
     at `v = fun _ => 0` via `quotSound_eqLvl_must_be_438_of_hasTypeCastB` (**ZERO `h438`**,
     **ZERO `hNonHook`**, **ZERO `hRef`**!).
   - `sfV2Capstone_indExtract_to_wfStd3`: lifts MR 183 `v2IndExtractOutcome.{10}` on any
     `WFStd3CastB`-representable regime (Regime A or Regime C with `largeElim = true`) directly
     into `WFStd3CastB ∧ TrEnvCastB ∧ EnvFreshAligned ∧ env.LE env'`!
3. **Unified Arch-Free `lkSfV2LoopStepSoundCastB` Closure (`sfV2Capstone_loopStepSoundCastB`):**
   - Directly closes `lkSfV2LoopStepSoundCastB` from verbatim `S_declIn` (`lkSfV2CheckDeclHooksSpec`
     with `lkEnvAddDeclExtSpec`) to concrete `S_declOut := sfV2CapstoneDeclOutSpec ro Ψ Γ0`
     (`hDeclOutPre` = `0` hyps, `hOutM` = `EnvXFree Γ0`) for **ANY `hooks : BitVec 64`** (covering
     BOTH Plain `hooks = 0#64` AND Mode-V `hooks = blk + 400#64`), bypassing `SfTcStateFrameOk`
     via `sfTcStateInitMem_header` (`0` `hTcSt`!) and discharging `hMh` via `sfMHeapFrameOk_real`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepCore

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.DeclCicBridge Env.InductiveCicBridge Env.AddDeclProofs
open Env.QuotProofs (SpecMono lkCps lkCps_mono)
open TypeChecker.Spec TypeChecker.EngineProofs
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open Kernel KernelV2 SimpleInductV2 Wp FullWpCanon FullWpBadHdr
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase
open UnivArenaDriverWpBase UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeAddDeclBase
open UnivAddDeclLeafTotalSafeStructBase UnivLeafUpdQuotSafeUpd UnivLeafQuotSafeCore
open UnivAddDeclOwned UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivTcFullCicBase UnivTcFullCicCastEnv
open UnivSingleFileDeclLoop
open UnivV2DriverWpRo UnivV2DriverWpDeclStep UnivV2DriverWpLoop
open UnivV2DriverBodyCloseChain UnivV2DriverBodyCloseSound
open UnivV2Std3GateWpBase UnivV2Std3GateWpSc UnivV2Std3GateWpTop
open UnivV2CapstoneWireGates
open UnivV2SimpleIndExtractTop
open UnivV2IndObsBase UnivV2IndObsDischargeTop
open UnivV2CapstoneSoundStepBase UnivV2CapstoneSoundStepGates UnivV2CapstoneSoundStepInd
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2CapstoneSoundStepCore leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1

private theorem core_ctxOps_init {rt : BitVec 64} {H : LkHeapMap} {P K : Mem 64 → Prop}
    {ctxRaw opsRaw st hooks pChk pES pIP pDE pAI : BitVec 64}
    {c0 c1 c2 c3 : BitVec 64} {c4 c5 : BitVec 32}
    {o0 o1 o2 o3 o4 o5 : BitVec 64} {o6 o7 : BitVec 32} {m2 m3 mRm : Mem 64}
    (hLoc : SfHeapCoreLocal rt K)
    (hP : ((LkLiveHeapInvCore rt H ⋆ P) ⋆ (region ctxRaw 40 ⋆ region opsRaw 56)) m2)
    (hm2 : ((lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
      lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7) ⋆ Eq mRm) m2)
    (hm3 : ((lkSfCtxMem ctxRaw st hooks 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32) ⋆ Eq mRm) m3)
    (hK : K m2) :
    ((LkLiveHeapInvCore rt H ⋆ P) ⋆ (lkSfCtxMem ctxRaw st hooks 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32)) m3 ∧ K m3 :=
  sep_sameDom_replace_coreLocal hLoc
    (dom := fun k => (∃ i : Nat, i < 40 ∧ k = ctxRaw + BitVec.ofNat 64 i) ∨
      (∃ i : Nat, i < 56 ∧ k = opsRaw + BitVec.ofNat 64 i))
    (fun _ h => sep_dom_iff (fun _ => region_mem_iff) (fun _ => region_mem_iff) h)
    (fun _ h => sep_dom_iff
      (fun _ hc => region_mem_iff (lkSfCtxMem_to_region hc))
      (fun _ ho => region_mem_iff (lkAddDeclTcOpsMem_to_region ho)) h)
    hP hm2 hm3 hK

private theorem core_sep_mem_left {A B : Mem 64 → Prop} {p : BitVec 64} {m : Mem 64}
    (h : (A ⋆ B) m) (hA : ∀ m1, A m1 → p ∈ m1) : p ∈ m := by
  obtain ⟨m1, _, hu, _, hm1, _⟩ := sep_iff.mp h
  rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
  exact Or.inl (hA m1 hm1)

private theorem core_region_mem_base {p : BitVec 64} {n : Nat} {m : Mem 64}
    (hn : 0 < n) (hr : region p n m) : p ∈ m :=
  (region_mem_iff hr p).mpr ⟨0, hn, by simp⟩

private theorem core_preDeclHooks_split_post :
    lkSfV2AdPostFns = lkSfV2AdPostPreDeclHooks ++ lkSfV2EntrySrc_fns.drop 1 := by
  have hEnt : lkSfV2EntrySrc_fns = [lk_sf_v2_accel_cb] ++ lkSfV2EntrySrc_fns.drop 1 := rfl
  dsimp only [lkSfV2AdPostFns, lkSfV2AdPostPreDeclHooks]
  conv => lhs; rw [hEnt]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem core_drop1_names :
    (lkSfV2EntrySrc_fns.drop 1).map Fn.name =
      ["lk_sf_v2_check_decl_hooks", "lk_sf_v2_check_decl", "lk_sf_v2_check_decls_hooks",
       "lk_sf_v2_check_decls", "lk_sf_v2_check_file_from_empty", "lk_sf_v2_check_decls_native",
       "lk_sf_v2_check_file_native", "lk_sf_v2_check_file_mode_v_with_jit",
       "lk_sf_v2_check_file_mode_v", "lk_sf_v2_run_arena_decoded", "lk_sf_v2_check_arena_native",
       "lk_sf_v2_check_single_file_std3"] := rfl

private theorem core_preDeclHooks_not_in_adPost {ro : RoState} {Ψ : CodeSpecEnv} {Γ0 : Env}
    (hxb : EnvXFree Γ0) {g : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : Γ0.Has g S) (hNot : g ∉ lkSfV2AdPostPreDeclHooks.map Fn.name) :
    (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks).Has g S := fun xs m Q X hs => by
  rw [foldFnEnv_eq_of_not_mem hNot]
  exact hxb g as bs xs m Q X (fun _ _ _ _ => False) (h xs m Q X hs)

private def corePreDHNames : List Sym := by_elab
  let fns := Env.AddDecl.lkAddDecl_fns ++ lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++
    lkSfV2NbRoAccessor_fns ++ lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]
  return Lean.toExpr (fns.map Fn.name)

private theorem core_preDHNames_eq : lkSfV2AdPostPreDeclHooks.map Fn.name = corePreDHNames := by
  t_kernel_rfl

private theorem core_not_in_preDH {g : Sym} (hc : corePreDHNames.contains g = false) :
    g ∉ lkSfV2AdPostPreDeclHooks.map Fn.name := fun hm => by
  rw [core_preDHNames_eq] at hm
  have ht := List.contains_iff_mem.mpr hm
  rw [ht] at hc; cases hc

public section

/-! ## 1. Zero-Hypothesis `KeepMetaOnFrame` & Compiled `ΓpreDH` Callee Bundle -/

/-- **Zero-Hypothesis `KeepMetaOnFrame` Discharge (`sfV2Capstone_keepMetaOnFrame_ctxSt`):**
both `ctxRaw` (via `lkSfCtxMem`) and `st` (via `sfTcStateInitMem_header`) lie inside
`SfDeclStepExtFrame sfTcStateInitMem sfScratchPad`, discharging `KeepMetaOnFrame` unconditionally
with `0` hypotheses! -/
theorem sfV2Capstone_keepMetaOnFrame_ctxSt (rt pool envPtr st hooks ctxRaw opsRaw : BitVec 64)
    (RoFrame : Mem 64 → Prop) :
    KeepMetaOnFrame rt
      (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt pool envPtr st hooks ctxRaw opsRaw
        RoFrame)
      (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, st)]) := by
  refine sfScratchOwn_keepMetaOnFrame fun bp hbp mF hmF => ?_
  rcases List.mem_cons.mp hbp with rfl | hbp1
  · have h1 : ((fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
        lkSfCtxMem ctxRaw st hooks mR fu lE pC m) ⋆
        (sfTcStateInitMem st rt pool envPtr ⋆ sfScratchPad 40#64 ctxRaw ⋆
          sfScratchPad 56#64 opsRaw ⋆ RoFrame)) mF := by
      dsimp only [SfDeclStepExtFrame] at hmF; fperm hmF
    exact core_sep_mem_left h1 fun _ ⟨_, _, _, _, hc⟩ =>
      core_region_mem_base (by decide) (lkSfCtxMem_to_region hc)
  · rcases List.mem_singleton.mp hbp1 with rfl
    have h1 : (sfTcStateInitMem st rt pool envPtr ⋆
        ((fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
          lkSfCtxMem ctxRaw st hooks mR fu lE pC m) ⋆
         sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame)) mF := by
      dsimp only [SfDeclStepExtFrame] at hmF; fperm hmF
    exact core_sep_mem_left h1 fun mSt hSt => by
      obtain ⟨Rst, hCell⟩ := sfTcStateInitMem_header hSt
      have hCell' : (cell64 st rt ⋆
          (cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envPtr ⋆ Rst)) mSt := by fperm hCell
      exact core_sep_mem_left hCell' fun _ hc =>
        core_region_mem_base (by decide) (cell_to_region (b := 8) hc)

/-- **Complete `5/5` Compiled `ΓpreDH` Callee & Conjunction Bundle
(`sfV2Capstone_preDeclHooks_has_all5`):**
lifts ALL `5` callees of `lk_sf_v2_check_decl_hooks` + `v2ObsEnvPostMono` + `v2ObsEnvConj`
directly into `ΓpreDH := foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks`! -/
theorem sfV2Capstone_preDeclHooks_has_all5 (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0) :
    let ΓpreDH := foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks
    ΓpreDH.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec ∧
    ΓpreDH.Has "lk_sf_v2_check_std3_decl" lkSfV2CheckStd3DeclSpec ∧
    ΓpreDH.Has "c0_mheap_malloc" c0MheapMallocSpec ∧
    ΓpreDH.Has "c0_mheap_free" c0MheapFreeSpec ∧
    ΓpreDH.Has "lk_env_add_decl"
      (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec) ∧
    v2ObsEnvPostMono ΓpreDH ∧
    v2ObsEnvConj ΓpreDH := by
  have hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup :=
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hL1Has : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has g S → Γ0.Has g S :=
    fun h xs m Q X hs => hL1 _ _ _ xs m Q X (h xs m Q X hs)
  have hFin := v2AdPost_has_std3_and_check_decl_hooks ro Ψ hxb hL1 hShortNm hGd
  have hS3 : (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks).Has
      "lk_sf_v2_check_std3_decl" lkSfV2CheckStd3DeclSpec := fun xs m Q X hs => by
    have h1 := hFin.1 xs m Q X hs
    rw [core_preDeclHooks_split_post, foldFnEnv_append ro Ψ hxb,
      foldFnEnv_eq_of_not_mem (by rw [core_drop1_names]; decide)] at h1
    exact foldFnEnv_xFree ro Ψ Γ0 lkSfV2AdPostPreDeclHooks _ _ _ _ _ _ _ X h1
  have hAd : (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks).Has "lk_env_add_decl"
      (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec) := fun xs m Q X hs => by
    have h1 := hFin.2.1 xs m Q X hs
    rw [core_preDeclHooks_split_post, foldFnEnv_append ro Ψ hxb,
      foldFnEnv_eq_of_not_mem (by rw [core_drop1_names]; decide)] at h1
    exact foldFnEnv_xFree ro Ψ Γ0 lkSfV2AdPostPreDeclHooks _ _ _ _ _ _ _ X h1
  exact ⟨core_preDeclHooks_not_in_adPost hxb hGd (core_not_in_preDH (by decide)),
    hS3,
    core_preDeclHooks_not_in_adPost hxb
      (hL1Has (sfCanonΓL1_has_mheap_malloc RoState.empty hndRt)) (core_not_in_preDH (by decide)),
    core_preDeclHooks_not_in_adPost hxb
      (hL1Has (sfCanonΓL1_has_mheap_free RoState.empty hndRt)) (core_not_in_preDH (by decide)),
    hAd,
    v2PreDeclHooks_postMono ro Ψ hM0,
    v2PreDeclHooks_conj ro hΨM hΨA hM0 (v2Obs_envXFree_to_xMono hxb) hA0⟩

/-! ## 2. Zero-`h438`, Zero-`hNonHook`, Zero-`hRef` Axiom & Inductive Outcome Bridges -/

/-- **Zero-`h438`, Zero-`hNonHook`, Zero-`hRef` Axiom Policy Discharge
(`sfV2Capstone_ax_policy_of_gate_and_type`):**
combines `LkDeclStd3GateOk H envD (.axDecl av)`, `LkEnvDataReflectsLkEnv H envD lkenv`,
`TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv`, and `HasTypeCastB` at `v := fun _ => 0`
to prove `Std3DeclPolicy env lkenv (.axDecl av)` unconditionally via
`quotSound_eqLvl_must_be_438_of_hasTypeCastB` + `lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook`! -/
theorem sfV2Capstone_ax_policy_of_gate_and_type {H : LkHeapMap} {envD : LkDecodeEnvData}
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {av : LkAxiomVal} {ty' : VExpr} {w : VLevel}
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hGate : LkDeclStd3GateOk H envD (.axDecl av))
    (hRef : LkEnvDataReflectsLkEnv H envD lkenv)
    (hTrTy : TrExprS env lkenv av.toConstantVal.levelParams .empty av.toConstantVal.type ty')
    (hTy0 : HasTypeCastB (fun k => k ≤ 8) bud env oc av.toConstantVal.levelParams.length
      (fun _ => 0) [] ty' (.sort w)) :
    Std3DeclPolicy env lkenv (.axDecl av) := by
  refine lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook hGate hRef ?_
  intro av0 u hEq hNm hLps hAny
  injection hEq with hAvEq; subst hAvEq
  rcases hGate with ⟨_, ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨_, hEqEnv, hQuotEnv⟩⟩
  · exfalso
    have hv := congrArg lkNameToVName (hBad.symm.trans hNm)
    simp [lkNameToVName_lkStrName1, lkNameToVName_lkStrName2, VName.mkStr1, VName.mkStr2] at hv
  · exfalso
    have hv := congrArg lkNameToVName (hBad.symm.trans hNm)
    simp only [lkNameToVName_lkStrName2, VName.mkStr2, VName.mkStr1, VName.str.injEq] at hv
    have hne : "Classical".toUTF8.toList ≠ "Quot".toUTF8.toList := by
      rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList,
        LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide
    exact hne hv.1.2
  · have hEqV := (lkEnvHasCanonEq_to_vEnv hEqEnv hRef hTr).1
    have hQuotNe := (lkEnvHasCanonQuotTypes_to_vEnv hQuotEnv hRef hTr).1
    rw [hLps] at hTrTy hTy0
    exact quotSound_eqLvl_must_be_438_of_hasTypeCastB hTr.wf_cast hEqV hQuotNe hAny hTrTy hTy0

/-- **MR 183 `v2IndExtractOutcome` -> `WFStd3CastB ∧ TrEnvCastB ∧ EnvFreshAligned ∧ env.LE` Bridge
(`sfV2Capstone_indExtract_to_wfStd3`):**
extracts the exact `SfDeclLoopInvCastB` logical state from `v2IndExtractOutcome.{10}` for every
`WFStd3CastB`-representable inductive (Regime A — all standard large-elim & small-elim inductives —
or Regime C with `vd.largeElim = true`). -/
theorem sfV2Capstone_indExtract_to_wfStd3 {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {vd : VInductDecl} {okInd : List Nat → Prop} {lkenv' : LkEnv}
    (hOut : v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env oc vd okInd lkenv')
    (hRep : (vd.largeElim = true → vd.CanLargeElim) ∧ (vd.CanLargeElim → vd.largeElim = true)) :
    ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (env' : Spec.VEnv),
      WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
      TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
      EnvFreshAligned lkenv' env' ∧
      env.LE env' := by
  rcases hOut with hA | hD | hC
  · obtain ⟨_, _, _, hwf, htr, hle, hfr⟩ := hA
    exact ⟨_, _, _, vd.addInduct env, hwf, htr, hfr, hle⟩
  · exact False.elim (hD.2.1 (hRep.1 hD.1))
  · obtain ⟨hCan, isKC, _, _, _, _, hwfC, hleC, hfrC, hTrOrSem⟩ := hC
    rcases hTrOrSem with ⟨_, htrC⟩ | ⟨hLeF, _⟩
    · exact ⟨_, _, _, _, hwfC, htrC, hfrC, hleC⟩
    · exact absurd (hRep.2 hCan) (by rw [hLeF]; decide)

/-! ## 3. Unified Arch-Free `lk_sf_v2_check_decl_hooks` & `lkSfV2LoopStepSoundCastB` Closure -/

/-- **Arch-Free Single-Step Soundness Closure (`sfV2Capstone_checkDeclHooks_sound_step`):**
proves `sfV2CapstoneDeclOutSpec ro Ψ Γ0` (concrete compiled `lk_sf_v2_check_decl_hooks` inside
`foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclsHooks`) directly from verbatim `S_declIn`
(`lkSfV2CheckDeclHooksSpec` with MR 106 leaf-safe `lkEnvAddDeclExtSpec`), bypassing
`SfTcStateFrameOk` completely via `sfTcStateInitMem_header` (`0` `hTcSt`!) and discharging `hMh`
unconditionally via `sfMHeapFrameOk_real rt` (`0` `hMh`!)! -/
theorem sfV2Capstone_checkDeclHooks_sound_step (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    {rt st envPtr declPtr hooks : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {RoFrame F0 : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {decl : LkDecl} {m : Mem 64} {Q : Post [i32]}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hGdSound : ∀ (m0 : Mem 64) (Q0 : Post [i32]),
      (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv ⋆
        sfTcStateInitMem st rt 0#64 envPtr ⋆ RoFrame ⋆ F0) m0 →
      SfScratchOwned (sfScratchOwn rt) kept m0 →
      lkCps lkSfV2DeclDepthNoMDataSpec (rt, declPtr, 64#64, ()) Q0 m0 →
      foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_sf_v2_decl_depth_no_mdata"
        [i64, i64, i64] [i32] (rt, declPtr, 64#64, ()) m0
        (fun (gd, ()) m1 =>
          Q0 (gd, ()) m1 ∧
          (gd ≠ 2#32 → gd ≠ 0#32 →
            ∃ (H1 : LkHeapMap) (F1 : Mem 64 → Prop),
              LkDeclGuardOk 64 decl ∧
              LkHeapLeOn (HeapReach H0 Roots) H0 H1 ∧
              LiveDeclIn H1 declPtr decl ∧
              (SfLiveEnvCore (lkConcreteHeapDen rt) H1 envPtr lkenv ⋆
                sfTcStateInitMem st rt 0#64 envPtr ⋆ RoFrame ⋆ F1) m1 ∧
              SfScratchOwned (sfScratchOwn rt) kept m1))
        (fun _ _ _ _ => False))
    (hS3Sound : ∀ (H1 : LkHeapMap) (F1 : Mem 64 → Prop) (m1 : Mem 64) (Q1 : Post [i32]),
      LkDeclGuardOk 64 decl → LiveDeclIn H1 declPtr decl →
      (SfLiveEnvCore (lkConcreteHeapDen rt) H1 envPtr lkenv ⋆
        sfTcStateInitMem st rt 0#64 envPtr ⋆ RoFrame ⋆ F1) m1 →
      SfScratchOwned (sfScratchOwn rt) kept m1 →
      lkCps lkSfV2CheckStd3DeclSpec (rt, 0#64, envPtr, declPtr, ()) Q1 m1 →
      foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_sf_v2_check_std3_decl"
        [i64, i64, i64, i64] [i32] (rt, 0#64, envPtr, declPtr, ()) m1
        (fun (s3, ()) m2 =>
          Q1 (s3, ()) m2 ∧
          (s3 ≠ 2#32 → s3 ≠ 0#32 →
            ∃ (H2 : LkHeapMap) (envD : LkDecodeEnvData) (F2 : Mem 64 → Prop),
              LkDeclStd3GateOk H2 envD decl ∧
              LkEnvDataReflectsLkEnv H2 envD lkenv ∧
              LkHeapLeOn (HeapReach H1 Roots) H1 H2 ∧
              LiveDeclIn H2 declPtr decl ∧
              (SfLiveEnvCore (lkConcreteHeapDen rt) H2 envPtr lkenv ⋆
                sfTcStateInitMem st rt 0#64 envPtr ⋆ RoFrame ⋆ F2) m2 ∧
              SfScratchOwned (sfScratchOwn rt) kept m2))
        (fun _ _ _ _ => False))
    (hAdSound : ∀ (H2 : LkHeapMap) (envD : LkDecodeEnvData)
        (ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64)
        (F2 : Mem 64 → Prop) (m3 : Mem 64) (Q3 : Post [i32]),
      let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr st hooks
        ctxRaw opsRaw RoFrame
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      LkDeclGuardOk 64 decl → LkDeclStd3GateOk H2 envD decl →
      LkEnvDataReflectsLkEnv H2 envD lkenv → SfSupportedDecl decl →
      LiveDeclIn H2 declPtr decl → Roots declPtr →
      SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3 →
      SfScratchOwned (sfScratchOwn rt) ((56#64, opsRaw) :: (40#64, ctxRaw) :: kept) m3 →
      (LkLiveHeapInvCore rt H2 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
       lkEnvLiveMem H2 envPtr lkenv ⋆ ExtFrame ⋆ F2) m3 →
      lkCps (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
          lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
        (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) Q3 m3 →
      foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
        [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
        (fun (rc, ()) m4 =>
          Q3 (rc, ()) m4 ∧
          (rc = 0#32 →
            ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
              (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
              WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
              TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
              EnvFreshAligned lkenv' env' ∧
              env.LE env' ∧
              LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
              SfScratchOwned (sfScratchOwn rt) ((56#64, opsRaw) :: (40#64, ctxRaw) :: kept) m4 ∧
              (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
                region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
        (fun _ _ _ _ => False))
    (hInv : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H0 m)
    (hMem : (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv ⋆
      sfTcStateInitMem st rt 0#64 envPtr ⋆ RoFrame ⋆ F0) m)
    (hOwn0 : SfScratchOwned (sfScratchOwn rt) kept m)
    (hRootDecl : Roots declPtr)
    (hPre : lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
      c0MheapMallocSpec c0MheapFreeSpec
      (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
      (rt, 0#64, st, declPtr, 1#32, hooks, ()) m Q (fun _ _ _ _ => False)) :
    sfV2CapstoneDeclOutSpec ro Ψ Γ0 (rt, 0#64, st, declPtr, 1#32, hooks, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F' : Mem 64 → Prop),
            SfDeclLoopInvCastB rt envPtr budSub' bud' oc' lkenv' env' H' m' ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
             sfTcStateInitMem st rt 0#64 envPtr ⋆ RoFrame ⋆ F') m' ∧
            SfScratchOwned (sfScratchOwn rt) kept m' ∧
            LkHeapLeOn (HeapReach H0 Roots) H0 H' ∧
            env.LE env'))
      (fun _ _ _ _ => False) := by
  let ΓpreDH := foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks
  have h5 := sfV2Capstone_preDeclHooks_has_all5 ro Ψ hxb hL1 hShortNm hGd hΨM hΨA hM0 hA0
  have hMonoDH : v2ObsEnvPostMono ΓpreDH := h5.2.2.2.2.2.1
  let S_gd_out : Spec [i64, i64, i64] [i32] :=
    fun xs mx Qx _ => ΓpreDH "lk_sf_v2_decl_depth_no_mdata" [i64, i64, i64] [i32] xs mx Qx
      (fun _ _ _ _ => False)
  let S_s3_out : Spec [i64, i64, i64, i64] [i32] :=
    fun xs mx Qx _ => ΓpreDH "lk_sf_v2_check_std3_decl" [i64, i64, i64, i64] [i32] xs mx Qx
      (fun _ _ _ _ => False)
  let S_ad_out : Spec [i64, i64, i64, i64, i32, i64] [i32] :=
    fun xs mx Qx _ => ΓpreDH "lk_env_add_decl" [i64, i64, i64, i64, i32, i64] [i32] xs mx Qx
      (fun _ _ _ _ => False)
  have hGdM : SpecMono S_gd_out := fun xs mx Q1 Q2 _ _ h hi => hMonoDH _ _ _ xs mx Q1 Q2 _ hi h
  have hS3M : SpecMono S_s3_out := fun xs mx Q1 Q2 _ _ h hi => hMonoDH _ _ _ xs mx Q1 Q2 _ hi h
  have hAdM : SpecMono S_ad_out := fun xs mx Q1 Q2 _ _ h hi => hMonoDH _ _ _ xs mx Q1 Q2 _ hi h
  have hMh := sfMHeapFrameOk_real rt
  refine sfV2CapstoneDeclOutSpec_of_preDeclHooks ro Ψ hxb ?_
  refine lk_sf_v2_check_decl_hooks_wp ro ΓpreDH Ψ hGdM hS3M hMh.mal_mono hMh.free_mono hAdM
    (fun xs mx Qx Xx h => foldFnEnv_xFree ro Ψ Γ0 lkSfV2AdPostPreDeclHooks _ _ _ xs mx Qx _ Xx h)
    (fun xs mx Qx Xx h => foldFnEnv_xFree ro Ψ Γ0 lkSfV2AdPostPreDeclHooks _ _ _ xs mx Qx _ Xx h)
    h5.2.2.1 h5.2.2.2.1
    (fun xs mx Qx Xx h => foldFnEnv_xFree ro Ψ Γ0 lkSfV2AdPostPreDeclHooks _ _ _ xs mx Qx _ Xx h)
    (rt, 0#64, st, declPtr, 1#32, hooks, ()) m _ (fun _ _ _ _ => False) ?_
  let Q' : Post [i32] := fun (rc, ()) m' =>
    Q (rc, ()) m' ∧
    (rc = 0#32 →
      ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap) (F' : Mem 64 → Prop),
        SfDeclLoopInvCastB rt envPtr budSub' bud' oc' lkenv' env' H' m' ∧
        (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
         sfTcStateInitMem st rt 0#64 envPtr ⋆ RoFrame ⋆ F') m' ∧
        SfScratchOwned (sfScratchOwn rt) kept m' ∧
        LkHeapLeOn (HeapReach H0 Roots) H0 H' ∧
        env.LE env')
  have hErr : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 → Q (e, ()) m' → Q' (e, ()) m' :=
    fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [TypeChecker.EngineWpState.lkCps, lkSfV2CheckDeclHooksSpec, lkCps] at hPre ⊢
  by_cases h0 : rt = 0#64 ∨ st = 0#64
  · rw [ite_eq_left h0] at hPre ⊢; exact hErr 13#32 m (by decide) hPre
  rw [ite_eq_right h0] at hPre ⊢
  rcases hPre with ⟨envP, upEnv, R0, hm0, hbr⟩
  refine ⟨envP, upEnv, R0, hm0, ?_⟩
  have hEqEnv : envP = envPtr := by
    have hStM : (sfTcStateInitMem st rt 0#64 envPtr ⋆
        (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv ⋆ RoFrame ⋆ F0)) m := by fperm hMem
    obtain ⟨mS, mR, hu, hd, hS, _⟩ := sep_iff.mp hStM
    obtain ⟨Rs, hRs⟩ := sfTcStateInitMem_header hS
    have h16 : (cell64 (st + 16#64) envPtr ⋆
        (cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ Rs ⋆ Eq mR)) m := by
      have t : ((cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envPtr ⋆ Rs) ⋆
        Eq mR) m := sep_iff.mpr ⟨mS, mR, hu, hd, hRs, rfl⟩
      fperm t
    have h1 := loadVal_cell64 (by rw [sep_assoc] at hm0; exact hm0)
    have h2 := loadVal_cell64 h16
    rw [h1] at h2; exact Option.some.inj h2
  subst envP
  by_cases hbad : envPtr = 0#64 ∨ declPtr = 0#64 ∨ upEnv ≠ 0#64
  · rw [ite_eq_left hbad] at hbr ⊢; exact hErr 13#32 m (by decide) hbr
  rw [ite_eq_right hbad] at hbr ⊢
  refine lkCps_mono hGdM (hGdSound m _ hMem hOwn0 hbr) fun ⟨gd, ⟨⟩⟩ m0a ⟨h0a, hGdOk⟩ => ?_
  dsimp only at h0a ⊢
  by_cases hg2 : gd = 2#32
  · rw [ite_eq_left hg2] at h0a ⊢; exact hErr 15#32 m0a (by decide) h0a
  rw [ite_eq_right hg2] at h0a ⊢
  by_cases hg0 : gd = 0#32
  · rw [ite_eq_left hg0] at h0a ⊢; exact hErr 13#32 m0a (by decide) h0a
  rw [ite_eq_right hg0] at h0a ⊢
  obtain ⟨H1, F1, hGuard, hLe01, hDecl1, hMem1, hOwn1⟩ := hGdOk hg2 hg0
  refine lkCps_mono hS3M (hS3Sound H1 F1 m0a _ hGuard hDecl1 hMem1 hOwn1 h0a)
    fun ⟨s3, ⟨⟩⟩ m0b ⟨h0b, hS3Ok⟩ => ?_
  dsimp only at h0b ⊢
  by_cases hs2 : s3 = 2#32
  · rw [ite_eq_left hs2] at h0b ⊢; exact hErr 15#32 m0b (by decide) h0b
  rw [ite_eq_right hs2] at h0b ⊢
  by_cases hs0 : s3 = 0#32
  · rw [ite_eq_left hs0] at h0b ⊢; exact hErr 13#32 m0b (by decide) h0b
  rw [ite_eq_right hs0] at h0b ⊢
  obtain ⟨H2, envD, F2, hGate, hRef, hLe12, hDecl2, hMem2, hOwn2⟩ := hS3Ok hs2 hs0
  have hSup : SfSupportedDecl decl := lkDeclStd3GateOk_to_sfSupportedDecl hGate
  have hLe02 : LkHeapLeOn (HeapReach H0 Roots) H0 H2 :=
    LkHeapLeOn.trans hLe01 (fun p obj hp ho => hLe12 p obj (lkHeapLeOn_reach_mono hLe01 hp) ho)
  have hmCore2 : (LkLiveHeapInvCore rt H2 ⋆
      (lkEnvLiveMem H2 envPtr lkenv ⋆ sfTcStateInitMem st rt 0#64 envPtr ⋆ RoFrame ⋆ F2)) m0b := by
    dsimp only [SfLiveEnvCore, lkConcreteHeapDen] at hMem2; fperm hMem2
  refine hMh.mal_mono _ _ _ _ _ _ (hMh.mal_pres (by decide) hmCore2 hOwn2 h0b)
    fun ⟨ctxRaw, ⟨⟩⟩ m1 ⟨h1, hCx1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hcx : ctxRaw = 0#64
  · rw [ite_eq_left hcx] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hcx] at h1 ⊢
  obtain ⟨hm1a, hOwnCx1, hOwnK1, hNeCx⟩ := hCx1 hcx
  have hOwnC1 : SfScratchOwned (sfScratchOwn rt) ((40#64, ctxRaw) :: kept) m1 := fun bp hbp => by
    rcases List.mem_cons.mp hbp with rfl | hmem
    · exact hOwnCx1
    · exact hOwnK1 bp hmem
  have hm1 : (LkLiveHeapInvCore rt H2 ⋆
      (region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆
       lkEnvLiveMem H2 envPtr lkenv ⋆ sfTcStateInitMem st rt 0#64 envPtr ⋆ RoFrame ⋆ F2)) m1 := by
    fperm hm1a
  refine hMh.mal_mono _ _ _ _ _ _ (hMh.mal_pres (by decide) hm1 hOwnC1 h1)
    fun ⟨opsRaw, ⟨⟩⟩ m2 ⟨h2, hOp2⟩ => ?_
  dsimp only at h2 ⊢
  by_cases hop : opsRaw = 0#64
  · rw [ite_eq_left hop] at h2 ⊢
    exact hMh.free_mono _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hop] at h2 ⊢
  obtain ⟨hm2All, hOwnOp2, hOwnK2, hNeOp⟩ := hOp2 hop
  let kept2 : List (BitVec 64 × BitVec 64) := (56#64, opsRaw) :: (40#64, ctxRaw) :: kept
  have hOwnK2All : SfScratchOwned (sfScratchOwn rt) kept2 m2 := fun bp hbp => by
    rcases List.mem_cons.mp hbp with rfl | hmem
    · exact hOwnOp2
    · exact hOwnK2 bp hmem
  rcases h2 with ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5,
    o0, o1, o2, o3, o4, o5, o6, o7, Rm, hRo, hm2, hk3⟩
  obtain ⟨mBlk2, mRm2, hu2, hd2, hBlk2, hRm2⟩ := sep_iff.mp hm2
  have hm2Eq : (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
      lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆ Eq mRm2) m2 :=
    sep_iff.mpr ⟨mBlk2, mRm2, hu2, hd2, hBlk2, rfl⟩
  refine ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5,
    o0, o1, o2, o3, o4, o5, o6, o7, Eq mRm2, hRo, hm2Eq, fun m3 hm3 => ?_⟩
  have hm3Rm : (lkSfCtxMem ctxRaw st hooks 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ Rm) m3 :=
    sep_mono_r (fun _ h => h ▸ hRm2) hm3
  obtain ⟨hP3, hOwn3⟩ := core_ctxOps_init
    (P := lkEnvLiveMem H2 envPtr lkenv ⋆ sfTcStateInitMem st rt 0#64 envPtr ⋆
      sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F2)
    (sfScratchOwned_local hMh.own_local kept2)
    (by fperm hm2All) hm2Eq hm3 hOwnK2All
  let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr st hooks ctxRaw
    opsRaw RoFrame
  have hExt3 : (LkLiveHeapInvCore rt H2 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      lkEnvLiveMem H2 envPtr lkenv ⋆ ExtFrame ⋆ F2) m3 := by
    have t1 : (lkSfCtxMem ctxRaw st hooks 64#64 128#64 0#32 0#32 ⋆
        (LkLiveHeapInvCore rt H2 ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
         lkEnvLiveMem H2 envPtr lkenv ⋆ sfTcStateInitMem st rt 0#64 envPtr ⋆
         sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F2)) m3 := by fperm hP3
    have t2 := sep_mono
      (P' := fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
        lkSfCtxMem ctxRaw st hooks mR fu lE pC m)
      (fun _ hc => ⟨64#64, 128#64, 0#32, 0#32, hc⟩) t1
    dsimp only [ExtFrame, SfDeclStepExtFrame]; fperm t2
  have hLive3 : SfLiveEnvMem (lkConcreteHeapDen rt) H2 envPtr lkenv m3 :=
    ⟨lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ ExtFrame ⋆ F2, by
      dsimp only [lkConcreteHeapDen]; fperm hExt3⟩
  have hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3 :=
    ⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1, sfLiveEnvMem_to_heapInv hLive3, hLive3⟩
  refine lkCps_mono hAdM
    (hAdSound H2 envD ctxRaw opsRaw pChk pES pIP pDE pAI F2 m3 _
      hRo hGuard hGate hRef hSup hDecl2 hRootDecl hInv3 hOwn3 hExt3 (hk3 m3 hm3Rm))
    fun ⟨rc, ⟨⟩⟩ m4 ⟨h4, hOut4⟩ => ?_
  by_cases hrc : rc = 0#32
  · subst hrc
    obtain ⟨budSub', bud', oc', lkenv', env', H4, F4, hwf4, htr4, hfr4, hle4, hLe24, hOwn4,
      hAll4⟩ := hOut4 rfl
    have hLe04 : LkHeapLeOn (HeapReach H0 Roots) H0 H4 :=
      LkHeapLeOn.trans hLe02 (fun p obj hp ho => hLe24 p obj (lkHeapLeOn_reach_mono hLe02 hp) ho)
    have hOwnOp4 : sfScratchOwn rt 56#64 opsRaw m4 := hOwn4 (56#64, opsRaw) List.mem_cons_self
    have hOwnK4 : SfScratchOwned (sfScratchOwn rt) ((40#64, ctxRaw) :: kept) m4 :=
      fun bp hbp => hOwn4 bp (List.mem_cons_of_mem _ hbp)
    have hFlat4 : (LkLiveHeapInvCore rt H4 ⋆ region opsRaw 56 ⋆ sfScratchPad 56#64 opsRaw ⋆
        (region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆
         lkEnvLiveMem H4 envPtr lkenv' ⋆ sfTcStateInitMem st rt 0#64 envPtr ⋆
         RoFrame ⋆ F4)) m4 := by
      have t1 : ((fun m => ∃ (mR fu : BitVec 64) (lE pC : BitVec 32),
            lkSfCtxMem ctxRaw st hooks mR fu lE pC m) ⋆
          (LkLiveHeapInvCore rt H4 ⋆ region opsRaw 56 ⋆ sfScratchPad 56#64 opsRaw ⋆
           sfScratchPad 40#64 ctxRaw ⋆ lkEnvLiveMem H4 envPtr lkenv' ⋆
           sfTcStateInitMem st rt 0#64 envPtr ⋆ RoFrame ⋆ F4)) m4 := by
        dsimp only [SfLiveEnvCore, lkConcreteHeapDen, ExtFrame, SfDeclStepExtFrame] at hAll4
        fperm hAll4
      have t2 := sep_mono (P' := region ctxRaw 40)
        (fun _ ⟨_, _, _, _, hc⟩ => lkSfCtxMem_to_region hc) t1
      fperm t2
    refine hMh.free_mono _ _ _ _ _ _
      (hMh.free_pres (sz := 56#64) (by decide) hop hFlat4 hOwnOp4 hOwnK4
        (fun bp hbp => (hNeOp bp hbp).symm) h4)
      fun () m5 ⟨h5, hm5, hOwn5⟩ => ?_
    have hOwnCx5 : sfScratchOwn rt 40#64 ctxRaw m5 := hOwn5 (40#64, ctxRaw) List.mem_cons_self
    have hOwnK5 : SfScratchOwned (sfScratchOwn rt) kept m5 :=
      fun bp hbp => hOwn5 bp (List.mem_cons_of_mem _ hbp)
    have hm5' : (LkLiveHeapInvCore rt H4 ⋆ region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆
        (lkEnvLiveMem H4 envPtr lkenv' ⋆ sfTcStateInitMem st rt 0#64 envPtr ⋆
          RoFrame ⋆ F4)) m5 := by fperm hm5
    refine hMh.free_mono _ _ _ _ _ _
      (hMh.free_pres (sz := 40#64) (by decide) hcx hm5' hOwnCx5 hOwnK5
        (fun bp hbp => (hNeCx bp hbp).symm) h5)
      fun () m6 ⟨hq6, hm6, hOwn6⟩ => ?_
    have hCore6 : (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
        sfTcStateInitMem st rt 0#64 envPtr ⋆ RoFrame ⋆ F4) m6 := by
      dsimp only [SfLiveEnvCore, lkConcreteHeapDen]; fperm hm6
    have hLive6 : SfLiveEnvMem (lkConcreteHeapDen rt) H4 envPtr lkenv' m6 :=
      sfLiveEnvMem_iff_core.mpr ⟨sfTcStateInitMem st rt 0#64 envPtr ⋆ RoFrame ⋆ F4, by fperm hCore6⟩
    have hInv6 : SfDeclLoopInvCastB rt envPtr budSub' bud' oc' lkenv' env' H4 m6 :=
      ⟨hwf4, htr4, hfr4, Spec.VEnv.le_trans hInv.2.2.2.1 hle4,
        sfLiveEnvMem_to_heapInv hLive6, hLive6⟩
    exact ⟨hq6, fun _ =>
      ⟨budSub', bud', oc', lkenv', env', H4, F4, hInv6, hCore6, hOwn6, hLe04, hle4⟩⟩
  · refine hMh.free_mono _ _ _ _ _ _ h4 fun () _ h5 =>
      hMh.free_mono _ _ _ _ _ _ h5 fun () m6 h6 => hErr rc m6 hrc h6

/-- **Unified Arch-Free `lkSfV2LoopStepSoundCastB` Closure (`sfV2Capstone_loopStepSoundCastB`):**
directly produces `lkSfV2LoopStepSoundCastB` matching the exact `S_declIn`
(`lkSfV2CheckDeclHooksSpec` with MR 106 leaf-safe `lkEnvAddDeclExtSpec`) and concrete
`S_declOut := sfV2CapstoneDeclOutSpec ro Ψ Γ0` required by
`v2AdPost_std3_arenaSpecLiftNoWrap_dom_noWrap_noMvNe` for **ANY `hooks : BitVec 64`**
(covering BOTH Plain `hooks = 0#64` AND Mode-V `hooks = blk + 400#64`)! -/
theorem sfV2Capstone_loopStepSoundCastB (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (rt envPtr stRaw declsPtr hooks : BitVec 64)
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hGdSound : ∀ (lkenv : LkEnv) (H0 : LkHeapMap) (declPtr : BitVec 64) (decl : LkDecl)
        (Roots : BitVec 64 → Prop) (RoFrame F0 : Mem 64 → Prop) (m0 : Mem 64) (Q0 : Post [i32]),
      LiveDeclIn H0 declPtr decl → Roots declPtr →
      (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv ⋆
        sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F0) m0 →
      SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m0 →
      lkCps lkSfV2DeclDepthNoMDataSpec (rt, declPtr, 64#64, ()) Q0 m0 →
      foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_sf_v2_decl_depth_no_mdata"
        [i64, i64, i64] [i32] (rt, declPtr, 64#64, ()) m0
        (fun (gd, ()) m1 =>
          Q0 (gd, ()) m1 ∧
          (gd ≠ 2#32 → gd ≠ 0#32 →
            ∃ (H1 : LkHeapMap) (F1 : Mem 64 → Prop),
              LkDeclGuardOk 64 decl ∧
              LkHeapLeOn (HeapReach H0 Roots) H0 H1 ∧
              LiveDeclIn H1 declPtr decl ∧
              (SfLiveEnvCore (lkConcreteHeapDen rt) H1 envPtr lkenv ⋆
                sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F1) m1 ∧
              SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m1))
        (fun _ _ _ _ => False))
    (hS3Sound : ∀ (lkenv : LkEnv) (H1 : LkHeapMap) (declPtr : BitVec 64) (decl : LkDecl)
        (Roots : BitVec 64 → Prop) (RoFrame F1 : Mem 64 → Prop) (m1 : Mem 64) (Q1 : Post [i32]),
      LkDeclGuardOk 64 decl → LiveDeclIn H1 declPtr decl → Roots declPtr →
      (SfLiveEnvCore (lkConcreteHeapDen rt) H1 envPtr lkenv ⋆
        sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F1) m1 →
      SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m1 →
      lkCps lkSfV2CheckStd3DeclSpec (rt, 0#64, envPtr, declPtr, ()) Q1 m1 →
      foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_sf_v2_check_std3_decl"
        [i64, i64, i64, i64] [i32] (rt, 0#64, envPtr, declPtr, ()) m1
        (fun (s3, ()) m2 =>
          Q1 (s3, ()) m2 ∧
          (s3 ≠ 2#32 → s3 ≠ 0#32 →
            ∃ (H2 : LkHeapMap) (envD : LkDecodeEnvData) (F2 : Mem 64 → Prop),
              LkDeclStd3GateOk H2 envD decl ∧
              LkEnvDataReflectsLkEnv H2 envD lkenv ∧
              LkHeapLeOn (HeapReach H1 Roots) H1 H2 ∧
              LiveDeclIn H2 declPtr decl ∧
              (SfLiveEnvCore (lkConcreteHeapDen rt) H2 envPtr lkenv ⋆
                sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F2) m2 ∧
              SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m2))
        (fun _ _ _ _ => False))
    (hAdSound : ∀ (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv) (H2 : LkHeapMap) (envD : LkDecodeEnvData)
        (declPtr ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64) (decl : LkDecl)
        (Roots : BitVec 64 → Prop) (RoFrame F2 : Mem 64 → Prop)
        (m3 : Mem 64) (Q3 : Post [i32]),
      let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks
        ctxRaw opsRaw RoFrame
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      LkDeclGuardOk 64 decl → LkDeclStd3GateOk H2 envD decl →
      LkEnvDataReflectsLkEnv H2 envD lkenv → SfSupportedDecl decl →
      LiveDeclIn H2 declPtr decl → Roots declPtr →
      SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3 →
      SfScratchOwned (sfScratchOwn rt) [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3 →
      (LkLiveHeapInvCore rt H2 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
       lkEnvLiveMem H2 envPtr lkenv ⋆ ExtFrame ⋆ F2) m3 →
      lkCps (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
          lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
        (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) Q3 m3 →
      foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
        [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
        (fun (rc, ()) m4 =>
          Q3 (rc, ()) m4 ∧
          (rc = 0#32 →
            ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
              (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
              WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
              TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
              EnvFreshAligned lkenv' env' ∧
              env.LE env' ∧
              LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
              SfScratchOwned (sfScratchOwn rt)
                [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m4 ∧
              (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
                region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
        (fun _ _ _ _ => False)) :
    lkSfV2LoopStepSoundCastB sfTcStateInitMem (sfScratchPad 216#64 stRaw)
      (SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)])
      (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
        c0MheapMallocSpec c0MheapFreeSpec
        (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
          lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec))
      (sfV2CapstoneDeclOutSpec ro Ψ Γ0)
      rt 0#64 stRaw envPtr declsPtr hooks := by
  intro idx p ps d ds budSub bud oc lkenv env H F_used m Q hInv hLiveArr hOwn hMem hPre
  have hArrSplit : (SfLiveEnvCore (lkConcreteHeapDen rt) H envPtr lkenv ⋆
      sfTcStateInitMem stRaw rt 0#64 envPtr ⋆
      (SfDeclsArrayMem declsPtr (idx + 1) ps ⋆ sfScratchPad 216#64 stRaw) ⋆
      (cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆ F_used)) m := by
    have t1 : (SfDeclsArrayMem declsPtr idx (p :: ps) ⋆
        (SfLiveEnvCore (lkConcreteHeapDen rt) H envPtr lkenv ⋆
         sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ sfScratchPad 216#64 stRaw ⋆ F_used)) m := by
      fperm hMem
    have t2 := sep_mono (P' := cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆
        SfDeclsArrayMem declsPtr (idx + 1) ps) (fun _ ha => sfDeclsArrayMem_cons_split ha) t1
    fperm t2
  let Roots : BitVec 64 → Prop := fun q => q ∈ (p :: ps)
  have hStep := sfV2Capstone_checkDeclHooks_sound_step (Roots := Roots) ro Ψ hxb hL1 hShortNm hGd
    hΨM hΨA hM0 hA0
    (fun m0 Q0 hm0 ho0 hq0 => hGdSound lkenv H p d Roots _ _ m0 Q0
      (sfDeclsLiveIn_head hLiveArr) List.mem_cons_self hm0 ho0 hq0)
    (fun H1 F1 m1 Q1 hG hD hm1 ho1 hq1 => hS3Sound lkenv H1 p d Roots _ F1 m1 Q1 hG hD
      List.mem_cons_self hm1 ho1 hq1)
    (fun H2 envD cx op a b c d' e F2 m3 Q3 hR hG hGt hRf hS hD hRt hI3 ho3 hm3 hq3 =>
      hAdSound budSub bud oc lkenv env H2 envD p cx op a b c d' e d Roots _ F2 m3 Q3
        hR hG hGt hRf hS hD hRt hI3 ho3 hm3 hq3)
    hInv hArrSplit hOwn List.mem_cons_self hPre
  refine sfV2CapstoneDeclOutSpec_mono ro Ψ hxb _ _ _ _ _ _ hStep
    fun ⟨rc, ⟨⟩⟩ m' ⟨hq, hrc⟩ => ⟨hq, fun hrc0 => ?_⟩
  obtain ⟨budSub', bud', oc', lkenv', env', H', F', hInv', hMem', hOwn', hLe, hEnvLe⟩ := hrc hrc0
  exact ⟨budSub', bud', oc', lkenv', env', H', F', hInv', hOwn', hEnvLe,
    sfDeclsLiveIn_tail_mono_on hLiveArr hLe, by fperm hMem'⟩

end

#assert_std3 sfV2Capstone_keepMetaOnFrame_ctxSt
#assert_std3 sfV2Capstone_preDeclHooks_has_all5
#assert_std3 sfV2Capstone_ax_policy_of_gate_and_type
#assert_std3 sfV2Capstone_indExtract_to_wfStd3
#assert_std3 sfV2Capstone_checkDeclHooks_sound_step
#assert_std3 sfV2Capstone_loopStepSoundCastB

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepCore
