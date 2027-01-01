/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypIndS3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotHdr
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotS1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotS3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiCanon
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitWpHdr
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitWpS1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitWpS3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCorePipe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireStage4
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreStage4Qi
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreStage5
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepInd
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargeL1
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Post-Inductive Let/Proj/Iota/Quot/Eta/ProofIrrel Zero-Hyp — Shard 4:
  `v2PiLpiSymTabInv`-Preserving Unified 6-Stage Extraction (`SingleFile/UnivV2PostIndLpiExtract`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, polymorphic `{X : XPost}` on
`v2PiLpi_ad_add_inductive_extract` with `XPost := False` internally on `Γc`, `<= std3`, `100%`
direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Exports **`v2PiLpi_ad_add_inductive_extract`**: unified compiled 6-stage inductive extraction on
real compiled `sfV2IndCanonΓ` for ANY `v2PiLitIndDecl hasNat hasEqRefl st.2 declV = true` (the
entire `v2All5ZeroHypIndDecl` family, canonical `Eq.{u}`, `Nat`, `String`, `ByteArray`, AND
4-index `NativeBinWp` via `v2PiLitIsNativeBinWpDecl`) over ANY prior accumulated
`(budSub, bud, env, oc, lkenv, lkenvC)` satisfying `TrEnvCastB ... lkenvC`,
`v2PiLpiLkEnvRel lkenv lkenvC`, `EnvFreshAligned lkenvC env`, `v2MiqNatInv`, `v2MiqNoEqReflInv`,
`v2PiLpiSymTabInv`, and `v2PiLpiQuotBudInv`, preserving ALL loop invariants across arbitrarily
many inductives!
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
    throwError "SingleFile.UnivV2PostIndLpiExtract leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiExtract

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open Spec Spec.Model Spec.ModelCastBase
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivAddDeclOwned (SfEnvLiveCore)
open UnivTcFullCicBase (WFStd3CastB)
open UnivTcFullCicCastEnv (TrEnvCastB)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivV2CapstoneSoundStepInd (v2Obs_headerCallees_of_canon v2Obs_stage2Callees_of_canon)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundTop UnivV2SimpleIndExtractTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeStOps (lkV2IndDestroySpec)
open UnivV2SimpleIndSafeAddIndBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage12
open UnivV2IndObsStage13SemProps (v2Obs_okInd1)
open UnivV2IndObsDischargeL1 (v2Obs_singleVd v2Obs_addIndTypes_closed_of_teleWFB)
open UnivV2IndObsCalleesCloseSafe
open UnivV2IndObsWireBase (V2IndObsWireSt3 v2ObsEnvMetaMatch)
open UnivV2IndObsWireStage4 (v2ObsWire_stage4_declare_ind_ctors)
open UnivV2IndObsLiveCoreStage4Qi (v2LiveCore_stage4_qiBit_of_canon)
open UnivV2IndObsLiveCoreStage5 (v2LiveCore_stage5_declare_rec_of_canon)
open UnivV2IndObsLiveCorePipe
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl)
open UnivV2All5ZeroHypDom UnivV2All5ZeroHypIndSpec UnivV2All5ZeroHypIndHdr
open UnivV2All5ZeroHypIndS1Base UnivV2All5ZeroHypIndS1 UnivV2All5ZeroHypIndS2
open UnivV2All5ZeroHypIndS3
open UnivV2MultiIndQuotDom UnivV2MultiIndQuotSpec UnivV2MultiIndQuotHdr
open UnivV2PostIndLitTc UnivV2PostIndLitDom
open UnivV2PostIndLpiTcBase UnivV2PostIndLpiDom UnivV2PostIndLpiCanonBase
open UnivV2PostIndLpiCanon
open UnivV2PostIndLitWpSpec UnivV2PostIndLitWpHdr UnivV2PostIndLitWpS1
open UnivV2PostIndLitWpS3
open UnivV2MultiIndQuotS1 UnivV2MultiIndQuotS3
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Pure Helpers & Pipeline Monotonicity / Switch Environment -/

private abbrev piPostOk (env : Spec.VEnv) (hasNat hasEqRefl : Bool) (stTab : V2PiLpiSymTab)
    (rt envRaw : BitVec 64) (declV : LkDecl) (m4 : Mem 64) : Prop :=
  ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv' lkenvC' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
    WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
    TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenvC' ∧
    v2PiLpiLkEnvRel lkenv' lkenvC' ∧
    EnvFreshAligned lkenvC' env' ∧
    env.LE env' ∧
    LkEnvContainsDecl lkenvC' declV ∧
    VEnvContainsDecl env' declV ∧
    v2MiqNatInv (hasNat || v2MiqIsCanonNatDecl declV) budSub' env' lkenv' ∧
    v2MiqNoEqReflInv (hasEqRefl || v2MiqDeclDeclaresEqRefl declV) lkenv' ∧
    v2PiLpiSymTabInv (v2PiLpiUpdateFlagsInd stTab.1 declV, v2PiLitIndEntries declV ++ stTab.2)
      budSub' env' lkenvC' ∧
    v2PiLpiQuotBudInv lkenv' budSub' env' ∧
    (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4

private theorem mq_noEqRefl_step {env : Spec.VEnv} {lkenv lkenv' : LkEnv}
    {hasEqRefl : Bool} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor} {isKB : Bool}
    (hNoRf0 : v2MiqNoEqReflInv hasEqRefl lkenv)
    (h6 : v2Stage6DeclOk env lkenv lkenv' lps lkIt params indices resLvl vCtors false isKB) :
    v2MiqNoEqReflInv (hasEqRefl ||
      v2MiqDeclDeclaresEqRefl (.inductDecl lps params.length [lkIt] false)) lkenv' := by
  intro hF
  simp only [Bool.or_eq_false_iff] at hF
  have hAbs0 := hNoRf0 hF.1
  have hDeclF := hF.2
  simp only [v2MiqDeclDeclaresEqRefl, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_false_iff, List.any_eq_false] at hDeclF
  cases hf : lkenv'.find? (lkStrName2 "Eq" "refl") with
  | none => rfl
  | some ci =>
    rcases h6.2.2.1 _ ci hf with hold | ⟨d0, lkIt0, hIt0, hnew⟩
    · rw [hAbs0] at hold; cases hold
    · cases d0 with
      | succ _ => simp at hIt0
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hIt0; subst hIt0
        rcases hnew with ⟨h1, _, _⟩ | ⟨_, lkC, hlkC, h1, _, _⟩ | ⟨h1, _, _⟩
        · have hEq : lkIt.name = lkStrName2 "Eq" "refl" := h1.symm
          rw [hEq] at hDeclF
          have ht : v2All5ZeroHypNameEq (lkStrName2 "Eq" "refl") (lkStrName2 "Eq" "refl") =
              true := by t_kernel_rfl
          rw [ht] at hDeclF; cases hDeclF.1.1
        · have hEq : lkC.name = lkStrName2 "Eq" "refl" := h1.symm
          have hC := hDeclF.2 lkC (List.mem_of_getElem? hlkC)
          rw [hEq] at hC
          have ht : v2All5ZeroHypNameEq (lkStrName2 "Eq" "refl") (lkStrName2 "Eq" "refl") =
              true := by t_kernel_rfl
          exact False.elim (hC ht)
        · have hRecEq : vNameToLkName (lkNameToVName lkIt.name).mkRec =
              LkName.str lkIt.name "rec".toUTF8.toList := by
            rw [← lkMkRecName_eq_vNameMkRec]
          have hEq : LkName.str lkIt.name "rec".toUTF8.toList = lkStrName2 "Eq" "refl" :=
            hRecEq.symm.trans h1.symm
          rw [hEq] at hDeclF
          have ht : v2All5ZeroHypNameEq (lkStrName2 "Eq" "refl") (lkStrName2 "Eq" "refl") =
              true := by t_kernel_rfl
          rw [ht] at hDeclF; cases hDeclF.1.2

private theorem mq_all5ZeroHyp_not_nat {lps : List LkName} {np : Nat} {lkIt : LkInductiveType}
    (hInd : v2All5ZeroHypIndDecl (.inductDecl lps np [lkIt] false) = true) :
    v2MiqIsCanonNatDecl (.inductDecl lps np [lkIt] false) = false := by
  cases hN : v2MiqIsCanonNatDecl (.inductDecl lps np [lkIt] false) with
  | false => rfl
  | true =>
    exfalso
    cases lps with | cons _ _ => cases hN | nil =>
    cases np with | succ _ => cases hN | zero =>
    simp only [v2MiqIsCanonNatDecl, Bool.and_eq_true] at hN
    have hNm := v2All5ZeroHypNameEq_eq hN.1.1.1.1.1.1.1
    unfold v2All5ZeroHypIndDecl at hInd
    rcases Bool.or_eq_true_iff.mp hInd with hZ | hP6
    · simp only [v2All5ZeroHypZeroParamInd, Bool.and_eq_true] at hZ
      have hSh := hZ.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      rw [hNm] at hSh
      have hf : UnivV2TcTriadCloseInv.tcNameNoKernelHookShadow (lkStrName1 "Nat") = false := by
        t_kernel_rfl
      rw [hf] at hSh; cases hSh
    · unfold v2All5ZeroHypParam6Ind at hP6; simp only [Bool.or_eq_true] at hP6
      rcases hP6 with ((((h | h) | h) | h) | h) | h <;>
        (have hE := v2All5ZeroHypIndDeclEq_eq h; injection hE with _ h2 _; cases h2)

private theorem mq_pipeline_mono {Γc : Env} {st rt envRaw outErr : BitVec 64}
    {P Q : Post [i32]} {m : Mem 64} (hImp : ∀ r m', P r m' → Q r m')
    (h : v2AdPipeline Γc st rt envRaw outErr P m) :
    v2AdPipeline Γc st rt envRaw outErr Q m := by
  have hRE : ∀ {rc mx}, v2AdRetErr outErr rc P mx → v2AdRetErr outErr rc Q mx := by
    intro rc mx hr; unfold v2AdRetErr at hr ⊢
    by_cases hoe : outErr ≠ 0#64
    · rw [ite_eq_left hoe] at hr ⊢
      obtain ⟨o, R, hm, hk⟩ := hr; exact ⟨o, R, hm, fun m' hm' => hImp _ _ (hk m' hm')⟩
    · rw [ite_eq_right hoe] at hr ⊢; exact hImp _ _ hr
  have hFin : ∀ {rc mx}, v2AdFin Γc st rt envRaw outErr P rc mx →
      v2AdFin Γc st rt envRaw outErr Q rc mx := by
    intro rc mx hf; unfold v2AdFin at hf ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hf ⊢
      exact v2Rd64_mono hf fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 =>
        v2Call_mono h2 fun _ _ ⟨Qd, hQd, hkd⟩ => ⟨Qd, hQd, fun r m' hq => hRE (hkd r m' hq)⟩
    · rw [ite_eq_right h0] at hf ⊢
      obtain ⟨Qd, hQd, hkd⟩ := hf; exact ⟨Qd, hQd, fun r m' hq => hRE (hkd r m' hq)⟩
  have h6 : ∀ {rc mx}, v2AdStage6 Γc st rt envRaw outErr P rc mx →
      v2AdStage6 Γc st rt envRaw outErr Q rc mx := fun {rc _} hs => by
    unfold v2AdStage6 at hs ⊢; by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢; exact v2Call1_mono hs fun _ _ hf => hFin hf
    · rw [ite_eq_right h0] at hs ⊢; exact hFin hs
  have h5 : ∀ {rc mx}, v2AdStage5 Γc st rt envRaw outErr P rc mx →
      v2AdStage5 Γc st rt envRaw outErr Q rc mx := fun {rc _} hs => by
    unfold v2AdStage5 at hs ⊢; by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢; exact v2Call1_mono hs fun _ _ h' => h6 h'
    · rw [ite_eq_right h0] at hs ⊢; exact h6 hs
  have h4 : ∀ {rc mx}, v2AdStage4 Γc st rt envRaw outErr P rc mx →
      v2AdStage4 Γc st rt envRaw outErr Q rc mx := fun {rc _} hs => by
    unfold v2AdStage4 at hs ⊢; by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢; exact v2Call1_mono hs fun _ _ h' => h5 h'
    · rw [ite_eq_right h0] at hs ⊢; exact h5 hs
  have h3 : ∀ {rc mx}, v2AdStage3 Γc st rt envRaw outErr P rc mx →
      v2AdStage3 Γc st rt envRaw outErr Q rc mx := fun {rc _} hs => by
    unfold v2AdStage3 at hs ⊢; by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢; exact v2Call1_mono hs fun _ _ h' => h4 h'
    · rw [ite_eq_right h0] at hs ⊢; exact h4 hs
  have h2 : ∀ {rc mx}, v2AdStage2 Γc st rt envRaw outErr P rc mx →
      v2AdStage2 Γc st rt envRaw outErr Q rc mx := fun {rc _} hs => by
    unfold v2AdStage2 at hs ⊢; by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢; exact v2Call1_mono hs fun _ _ h' => h3 h'
    · rw [ite_eq_right h0] at hs ⊢; exact h3 hs
  unfold v2AdPipeline at h ⊢; exact v2Call1_mono h fun _ _ hs => h2 hs

private theorem mq_nonzero_stages {Γc : Env} {rt pool st envRaw outErr : BitVec 64}
    {P Q : Post [i32]} (hDest : Γc.Has "lk_v2_ind_destroy" lkV2IndDestroySpec)
    (hImp : ∀ rc mx, rc ≠ 0#32 → P (rc, ()) mx → Q (rc, ()) mx) :
    (∀ rc mx, rc ≠ 0#32 → v2AdStage2 (lcp_exposeEnv Γc rt pool) st rt envRaw outErr P rc mx →
      v2AdStage2 Γc st rt envRaw outErr Q rc mx) ∧
    (∀ rc mx, rc ≠ 0#32 → v2AdStage3 (lcp_exposeEnv Γc rt pool) st rt envRaw outErr P rc mx →
      v2AdStage3 Γc st rt envRaw outErr Q rc mx) ∧
    (∀ rc mx, rc ≠ 0#32 → v2AdStage4 (lcp_exposeEnv Γc rt pool) st rt envRaw outErr P rc mx →
      v2AdStage4 Γc st rt envRaw outErr Q rc mx) ∧
    (∀ rc mx, rc ≠ 0#32 → v2AdStage5 (lcp_exposeEnv Γc rt pool) st rt envRaw outErr P rc mx →
      v2AdStage5 Γc st rt envRaw outErr Q rc mx) ∧
    (∀ rc mx, rc ≠ 0#32 → v2AdStage6 (lcp_exposeEnv Γc rt pool) st rt envRaw outErr P rc mx →
      v2AdStage6 Γc st rt envRaw outErr Q rc mx) := by
  have hFin : ∀ rc mx, rc ≠ 0#32 →
      v2AdFin (lcp_exposeEnv Γc rt pool) st rt envRaw outErr P rc mx →
      v2AdFin Γc st rt envRaw outErr Q rc mx := by
    intro rc mx hne hf; unfold v2AdFin at hf ⊢; rw [ite_eq_right hne] at hf ⊢
    obtain ⟨Qd, hQd, hkd⟩ := hf
    dsimp only [lcp_exposeEnv] at hQd
    rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩] at hQd
    refine ⟨_, hDest _ mx _ _ hQd, fun r m' hq => ?_⟩
    have hr := hkd r m' hq; dsimp only at hr ⊢; unfold v2AdRetErr at hr ⊢
    by_cases hoe : outErr ≠ 0#64
    · rw [ite_eq_left hoe] at hr ⊢
      obtain ⟨o, R, hm, hk⟩ := hr; exact ⟨o, R, hm, fun m'' hm'' => hImp rc m'' hne (hk m'' hm'')⟩
    · rw [ite_eq_right hoe] at hr ⊢; exact hImp rc m' hne hr
  refine ⟨fun rc mx hne h => ?_, fun rc mx hne h => ?_, fun rc mx hne h => ?_,
    fun rc mx hne h => ?_, fun rc mx hne h => ?_⟩
  · unfold v2AdStage2 v2AdStage3 v2AdStage4 v2AdStage5 v2AdStage6 at h ⊢
    rw [ite_eq_right hne, ite_eq_right hne, ite_eq_right hne, ite_eq_right hne,
      ite_eq_right hne] at h ⊢; exact hFin rc mx hne h
  · unfold v2AdStage3 v2AdStage4 v2AdStage5 v2AdStage6 at h ⊢
    rw [ite_eq_right hne, ite_eq_right hne, ite_eq_right hne, ite_eq_right hne] at h ⊢
    exact hFin rc mx hne h
  · unfold v2AdStage4 v2AdStage5 v2AdStage6 at h ⊢
    rw [ite_eq_right hne, ite_eq_right hne, ite_eq_right hne] at h ⊢; exact hFin rc mx hne h
  · unfold v2AdStage5 v2AdStage6 at h ⊢
    rw [ite_eq_right hne, ite_eq_right hne] at h ⊢; exact hFin rc mx hne h
  · unfold v2AdStage6 at h ⊢; rw [ite_eq_right hne] at h ⊢; exact hFin rc mx hne h

private theorem mq_stage456_finish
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
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenvC : LkEnv}
    {hasNat hasEqRefl : Bool} {stTab : V2PiLpiSymTab} {rt pool envRaw outErr st : BitVec 64}
    {declV : LkDecl}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {vCtors : List VInductCtor}
    {isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool}
    {m3 : Mem 64} {Q_safe : Post [i32]}
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenvC)
    (hRel : v2PiLpiLkEnvRel lkenv lkenvC) (hFreshC : EnvFreshAligned lkenvC env)
    (hNatInv : v2MiqNatInv hasNat budSub env lkenv)
    (hNoRfInv : v2MiqNoEqReflInv hasEqRefl lkenv)
    (hTab : v2PiLpiSymTabInv stTab budSub env lkenvC)
    (hQBud : v2PiLpiQuotBudInv lkenv budSub env)
    (hIndD : v2PiLitIndDecl hasNat hasEqRefl stTab.2
      (.inductDecl lps params.length [lkIt] false) = true)
    (hSafeOut : ∀ m4, Q_safe (0#32, ()) m4 →
      ∃ (H_s : LkHeapMap) (ext_s : AllocMap) (ed_s : LkDecodeEnvData) (R_s : Bag)
        (F_s : Mem 64 → Prop),
      sfSafeEnvInv (H_s, ext_s) envRaw ed_s ∧ v2HeapInv H_s (bagAdd ed_s.bag R_s) ∧
      (LkTwoZoneExtInv rt H_s LkPersistMap.empty ext_s ⋆ ed_s.mem (H_s, ext_s) envRaw ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr 0#32) ⋆ F_s) m4)
    (hDeclP : declV = .inductDecl lps params.length [lkIt] false)
    (hLpsNd : lps.Nodup) (hLeF : hasLEB = false)
    (hNatTy : v2MiqIsCanonNatDecl (.inductDecl lps params.length [lkIt] false) = true →
      indices = [] ∧ resLvl = .succ .zero)
    (h1Chk : v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl
      (v2Obs_okInd1 lps))
    (h2Chk : v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
      isNotZeroB)
    (h3Chk : v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl
      vCtors (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB hasLEB)
    (hEnv3Cell : loadVal m3 i64 (st + 16#64) = some envRaw)
    (hSt3 : V2IndObsWireSt3 env lkenv rt pool st lps lkIt params indices resLvl vCtors
      (v2Obs_okInd1 lps) isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m3)
    (hMeta3Out : ∀ envRaw' H3 ext3 ed3 R_c R_e,
      (cell64 (st + 16#64) envRaw' ⋆ R_c) m3 → sfSafeEnvInv (H3, ext3) envRaw' ed3 →
      (ed3.mem (H3, ext3) envRaw' ⋆ R_e) m3 → v2ObsEnvMetaMatch ed3 lkenv)
    (hS4_e : v2AdStage4 (lcp_exposeEnv (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      rt pool) st rt envRaw outErr Q_safe 0#32 m3) :
    v2AdStage4 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt envRaw outErr
      (fun r m4 => Q_safe r m4 ∧
        (r.1 = 0#32 → piPostOk env hasNat hasEqRefl stTab rt envRaw declV m4)) 0#32 m3 := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let Γe := lcp_exposeEnv Γc rt pool
  have hCl : env.Closed := htr.wf_cast.closed
  have hFresh := v2PiLpiLkEnvRel_envFreshAligned hRel hFreshC
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  have hDestSafe : Γc.Has "lk_v2_ind_destroy" lkV2IndDestroySpec :=
    (lcp_canon_has_extra_safe deps api hL2Sub ro rt pool hL1Le hB128).2.2.1
  have ⟨_, _, _, h5Nz, h6Nz⟩ := mq_nonzero_stages (rt := rt) (pool := pool) (st := st)
    (envRaw := envRaw) (outErr := outErr)
    (Q := fun r m4 => Q_safe r m4 ∧
      (r.1 = 0#32 → piPostOk env hasNat hasEqRefl stTab rt envRaw declV m4))
    hDestSafe (fun rc _ hne hq => ⟨hq, fun h0 => absurd h0 hne⟩)
  unfold v2AdStage4 at hS4_e ⊢; rw [ite_eq_left rfl] at hS4_e ⊢
  obtain ⟨Q4, hQ4_e, hk4⟩ := hS4_e
  dsimp only [Γe, lcp_exposeEnv] at hQ4_e
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
    ite_eq_right (by decide), dite_eq_left ⟨by decide, rfl, rfl⟩] at hQ4_e
  have hW4 := v2ObsWire_stage4_declare_ind_ctors deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
    hSt3 hQ4_e
  have hQi4 := v2LiveCore_stage4_qiBit_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
    hSt3 hMeta3Out
  refine ⟨_, hConj hW4 hQi4, fun ⟨rc4, ()⟩ m4 ⟨⟨⟨hEnv4Eq, hq4⟩, h4Ok⟩, hMeta4Out⟩ => ?_⟩
  have hS5_e := hk4 (rc4, ()) m4 hq4
  by_cases hrc4 : rc4 ≠ 0#32
  · exact h5Nz rc4 m4 hrc4 hS5_e
  have hrc4z : rc4 = 0#32 := Classical.not_not.mp hrc4; subst hrc4z
  have hEnv4 : loadVal m4 i64 (st + 16#64) = some envRaw := hEnv4Eq.trans hEnv3Cell
  have hSt4 := h4Ok rfl
  dsimp only at hS5_e ⊢; unfold v2AdStage5 at hS5_e ⊢; rw [ite_eq_left rfl] at hS5_e ⊢
  obtain ⟨Q5, hQ5_e, hk5⟩ := hS5_e
  dsimp only [Γe, lcp_exposeEnv] at hQ5_e
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
    ite_eq_right (by decide), dite_eq_left ⟨by decide, rfl, rfl⟩] at hQ5_e
  have ⟨⟨us0, hus0L, hus0Ok⟩, hResWf, _, _, _, hTeleAll⟩ := h1Chk
  have hEnvFreshInd : env.constants (lkNameToVName lkIt.name) = none := by
    simpa [vNameToLkName_lkNameToVName] using hFresh lkIt.name h1Chk.2.2.1
  have hEnvIndCl :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      (vd.addIndTypes env).Closed := by
    obtain ⟨_, hParWF0, hIdxWF0⟩ := hTeleAll us0 hus0L hus0Ok
    exact v2Obs_addIndTypes_closed_of_teleWFB (vIt := ⟨lkNameToVName lkIt.name, indices, vCtors⟩)
      rfl hCl hResWf hParWF0 hIdxWF0
  have hW5 := v2LiveCore_stage5_declare_rec_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM
    hSemA hEnvFreshInd hEnvIndCl hSt4 (hMeta4Out rfl) hQ5_e
  refine ⟨_, hW5, fun ⟨rc5, ()⟩ m5 ⟨⟨hEnv5Eq, hq5⟩, h5Ok⟩ => ?_⟩
  have hS6_e := hk5 (rc5, ()) m5 hq5
  by_cases hrc5 : rc5 ≠ 0#32
  · exact h6Nz rc5 m5 hrc5 hS6_e
  have hrc5z : rc5 = 0#32 := Classical.not_not.mp hrc5; subst hrc5z
  have hEnv5 : loadVal m5 i64 (st + 16#64) = some envRaw := hEnv5Eq.trans hEnv4
  obtain ⟨lkenv5, h6Decl, hAt5⟩ := h5Ok rfl
  subst hLeF
  obtain ⟨budSub', bud', oc', lkenvC', env', hwf', htr', hRel', hFr', hle', hLkI, hVI, hNat',
    hTab', hQBud'⟩ :=
    v2PiLpi_indStep_canonicalize htr hRel hFreshC hNatInv hTab hQBud hLpsNd hIndD h1Chk h2Chk h3Chk
      h6Decl hSt3.1.1.2.2.2.2.2.2.1
      (fun i hi1 hi2 => (hSt3.1.1.2.2.2.2.2.2.2 i _ _ (List.getElem?_eq_getElem hi1)
        (List.getElem?_eq_getElem hi2)).2)
      hNatTy
  have hNoRf' := mq_noEqRefl_step hNoRfInv h6Decl
  have hS6 := lcp_stage6_fin_of_expose deps api hL2Sub ro hL1Le hB128 hSafeOut hDestSafe hConj
    hEnv5 hAt5 hS6_e
  have hPostS6 : ∀ r m6, (Q_safe r m6 ∧
      (r.1 = 0#32 → ∃ H4 F4, (SfEnvLiveCore rt H4 envRaw lkenv5 ⋆ F4) m6)) →
      Q_safe r m6 ∧
        (r.1 = 0#32 → piPostOk env hasNat hasEqRefl stTab rt envRaw declV m6) := by
    intro r m6 ⟨hq, hcore⟩
    refine ⟨hq, fun h0 => ?_⟩
    obtain ⟨H4, F4, hCore4⟩ := hcore h0
    rw [hDeclP]
    exact ⟨budSub', bud', oc', lkenv5, lkenvC', env', H4, F4, hwf', htr', hRel', hFr', hle',
      hLkI, hVI, hNat', hNoRf', hTab', hQBud', hCore4⟩
  have hFinMono : ∀ {rc mx},
      v2AdFin Γc st rt envRaw outErr
        (fun r m6 => Q_safe r m6 ∧
          (r.1 = 0#32 → ∃ H4 F4, (SfEnvLiveCore rt H4 envRaw lkenv5 ⋆ F4) m6)) rc mx →
      v2AdFin Γc st rt envRaw outErr
        (fun r m6 => Q_safe r m6 ∧
          (r.1 = 0#32 → piPostOk env hasNat hasEqRefl stTab rt envRaw declV m6)) rc mx := by
    intro rc mx hf; unfold v2AdFin at hf ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hf ⊢
      exact v2Rd64_mono hf fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 =>
        v2Call_mono h2 fun _ _ ⟨Qd, hQd, hkd⟩ => ⟨Qd, hQd, fun r8 m8 hq => by
          have hr := hkd r8 m8 hq; dsimp only at hr ⊢; unfold v2AdRetErr at hr ⊢
          by_cases hoe : outErr ≠ 0#64
          · rw [ite_eq_left hoe] at hr ⊢
            obtain ⟨o, R, hm, hk⟩ := hr; exact ⟨o, R, hm, fun m' hm' => hPostS6 _ _ (hk m' hm')⟩
          · rw [ite_eq_right hoe] at hr ⊢; exact hPostS6 _ _ hr⟩
    · rw [ite_eq_right h0] at hf ⊢
      obtain ⟨Qd, hQd, hkd⟩ := hf
      exact ⟨Qd, hQd, fun r8 m8 hq => by
        have hr := hkd r8 m8 hq; dsimp only at hr ⊢; unfold v2AdRetErr at hr ⊢
        by_cases hoe : outErr ≠ 0#64
        · rw [ite_eq_left hoe] at hr ⊢
          obtain ⟨o, R, hm, hk⟩ := hr; exact ⟨o, R, hm, fun m' hm' => hPostS6 _ _ (hk m' hm')⟩
        · rw [ite_eq_right hoe] at hr ⊢; exact hPostS6 _ _ hr⟩
  dsimp only [v2AdStage6] at hS6 ⊢; rw [ite_eq_left rfl]
  exact v2Call1_mono hS6 fun _ _ hf => hFinMono hf

private theorem mq_pipeline_base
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
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenvC : LkEnv}
    {hasNat hasEqRefl : Bool} {stTab : V2PiLpiSymTab} {rt pool envRaw outErr st : BitVec 64}
    {declV : LkDecl}
    {lps : List LkName} {np : Nat} {lkIt : LkInductiveType} {m0 : Mem 64} {Q_safe : Post [i32]}
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenvC)
    (hRel : v2PiLpiLkEnvRel lkenv lkenvC) (hFreshC : EnvFreshAligned lkenvC env)
    (hNatInv : v2MiqNatInv hasNat budSub env lkenv)
    (hNoRfInv : v2MiqNoEqReflInv hasEqRefl lkenv)
    (hTab : v2PiLpiSymTabInv stTab budSub env lkenvC)
    (hQBud : v2PiLpiQuotBudInv lkenv budSub env)
    (hInd : v2All5ZeroHypIndDecl declV = true)
    (hSafeOut : ∀ m4, Q_safe (0#32, ()) m4 →
      ∃ (H_s : LkHeapMap) (ext_s : AllocMap) (ed_s : LkDecodeEnvData) (R_s : Bag)
        (F_s : Mem 64 → Prop),
      sfSafeEnvInv (H_s, ext_s) envRaw ed_s ∧ v2HeapInv H_s (bagAdd ed_s.bag R_s) ∧
      (LkTwoZoneExtInv rt H_s LkPersistMap.empty ext_s ⋆ ed_s.mem (H_s, ext_s) envRaw ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr 0#32) ⋆ F_s) m4)
    (hDeclEq : declV = .inductDecl lps np [lkIt] false)
    (hSt0 : v2All5ZeroHypSt0 lkenv rt pool envRaw st lps np lkIt m0)
    (hPipe_e : v2AdPipeline (lcp_exposeEnv (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      rt pool) st rt envRaw outErr Q_safe m0) :
    v2AdPipeline (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt envRaw outErr
      (fun r m4 => Q_safe r m4 ∧
        (r.1 = 0#32 → piPostOk env hasNat hasEqRefl stTab rt envRaw declV m4)) m0 := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let Γe := lcp_exposeEnv Γc rt pool
  have hCl : env.Closed := htr.wf_cast.closed
  have hFresh := v2PiLpiLkEnvRel_envFreshAligned hRel hFreshC
  have hCal2 := v2Obs_stage2Callees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hDestSafe : Γc.Has "lk_v2_ind_destroy" lkV2IndDestroySpec :=
    (lcp_canon_has_extra_safe deps api hL2Sub ro rt pool hL1Le hB128).2.2.1
  have ⟨h2Nz, h3Nz, h4Nz, _, _⟩ := mq_nonzero_stages (rt := rt) (pool := pool) (st := st)
    (envRaw := envRaw) (outErr := outErr)
    (Q := fun r m4 => Q_safe r m4 ∧
      (r.1 = 0#32 → piPostOk env hasNat hasEqRefl stTab rt envRaw declV m4))
    hDestSafe (fun rc _ hne hq => ⟨hq, fun h0 => absurd h0 hne⟩)
  have hIndEq : v2All5ZeroHypIndDecl (.inductDecl lps np [lkIt] false) = true := hDeclEq ▸ hInd
  unfold v2AdPipeline at hPipe_e ⊢
  obtain ⟨Q1, hQ1_e, hk1⟩ := hPipe_e
  dsimp only [Γe, lcp_exposeEnv] at hQ1_e
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
    ite_eq_right (by decide), dite_eq_left ⟨by decide, rfl, rfl⟩] at hQ1_e
  have hW1 := v2All5ZeroHyp_stage1_walk (budSub := budSub) deps api hL2Sub ro hL1Le hB128 hL1Wf
    hSemM hSemA hIndEq hFresh hCl hSt0 hQ1_e
  refine ⟨_, hW1, fun ⟨rc1, ()⟩ m1 ⟨⟨_, hq1⟩, h1Ok⟩ => ?_⟩
  have hS2_e := hk1 (rc1, ()) m1 hq1
  by_cases hrc1 : rc1 ≠ 0#32
  · exact h2Nz rc1 m1 hrc1 hS2_e
  have hrc1z : rc1 = 0#32 := Classical.not_not.mp hrc1; subst hrc1z
  obtain ⟨params, indices, resLvl, _, hParLen, h1Chk, hSt1, _⟩ := h1Ok rfl
  have hDeclP : declV = .inductDecl lps params.length [lkIt] false := hParLen ▸ hDeclEq
  have hIndP : v2All5ZeroHypIndDecl (.inductDecl lps params.length [lkIt] false) = true :=
    hDeclP ▸ hInd
  dsimp only at hS2_e ⊢; unfold v2AdStage2 at hS2_e ⊢; rw [ite_eq_left rfl] at hS2_e ⊢
  obtain ⟨Q2, hQ2_e, hk2⟩ := hS2_e
  have hQ2_c : Γc "lk_v2_ind_check_flags_and_elim" [i64] [i32] (st, ()) m1 Q2
      (fun _ _ _ _ => False) := by
    rwa [lcp_exposeEnv_eq_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)]
      at hQ2_e
  have hW2 := v2All5ZeroHyp_stage2_walk hCal2 h1Chk hSt1 hQ2_c
  refine ⟨_, hW2, fun ⟨rc2, ()⟩ m2 ⟨hq2, h2Ok⟩ => ?_⟩
  have hS3_e := hk2 (rc2, ()) m2 hq2
  by_cases hrc2 : rc2 ≠ 0#32
  · exact h3Nz rc2 m2 hrc2 hS3_e
  have hrc2z : rc2 = 0#32 := Classical.not_not.mp hrc2; subst hrc2z
  obtain ⟨isRecB, isImpredB, isKB, hasProjsB, hasEtaB, hasLEB, isNotZeroB, h2Chk, hSt2⟩ := h2Ok rfl
  dsimp only at hS3_e ⊢; unfold v2AdStage3 at hS3_e ⊢; rw [ite_eq_left rfl] at hS3_e ⊢
  obtain ⟨Q3, hQ3_e, hk3⟩ := hS3_e
  dsimp only [Γe, lcp_exposeEnv] at hQ3_e
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
    ite_eq_right (by decide), dite_eq_left ⟨by decide, rfl, rfl⟩] at hQ3_e
  have hW3 := v2All5ZeroHyp_stage3_walk (budSub := budSub) deps api hL2Sub ro hL1Le hB128 hL1Wf
    hSemM hSemA hIndP hFresh hCl hSt2 hQ3_e
  refine ⟨_, hW3, fun ⟨rc3, ()⟩ m3 ⟨⟨_, hq3⟩, h3Ok⟩ => ?_⟩
  have hS4_e := hk3 (rc3, ()) m3 hq3
  by_cases hrc3 : rc3 ≠ 0#32
  · exact h4Nz rc3 m3 hrc3 hS4_e
  have hrc3z : rc3 = 0#32 := Classical.not_not.mp hrc3; subst hrc3z
  obtain ⟨hEnv3Cell, ⟨vCtors, h3Chk, hSt3⟩, hMeta3Out⟩ := h3Ok rfl
  have hLeF : hasLEB = false := by
    have hPre0 := v2All5ZeroHyp_indDecl_pre hIndP
    have hLeEq : hasLEB = lkIt.hasLargeElim := by
      rcases hSt2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, hLEE, _⟩; exact hLEE
    exact hLeEq.trans hPre0.2.2.2.2.2.2.2.2.2.2.2.1
  exact mq_stage456_finish deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
    htr hRel hFreshC hNatInv hNoRfInv hTab hQBud
    (by simp [v2PiLitIndDecl, v2MiqIndDecl, hIndP]) hSafeOut hDeclP hSt0.1 hLeF
    (fun hN => by rw [mq_all5ZeroHyp_not_nat hIndP] at hN; cases hN)
    h1Chk h2Chk h3Chk hEnv3Cell hSt3 hMeta3Out hS4_e

private theorem mq_pipeline_extra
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
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenvC : LkEnv}
    {hasNat hasEqRefl : Bool} {stTab : V2PiLpiSymTab} {rt pool envRaw outErr st : BitVec 64}
    {declV : LkDecl}
    {lps : List LkName} {np : Nat} {lkIt : LkInductiveType} {m0 : Mem 64} {Q_safe : Post [i32]}
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenvC)
    (hRel : v2PiLpiLkEnvRel lkenv lkenvC) (hFreshC : EnvFreshAligned lkenvC env)
    (hNatInv : v2MiqNatInv hasNat budSub env lkenv)
    (hNoRfInv : v2MiqNoEqReflInv hasEqRefl lkenv)
    (hTab : v2PiLpiSymTabInv stTab budSub env lkenvC)
    (hQBud : v2PiLpiQuotBudInv lkenv budSub env)
    (hInd : v2MiqExtraIndDecl hasNat hasEqRefl declV = true)
    (hSafeOut : ∀ m4, Q_safe (0#32, ()) m4 →
      ∃ (H_s : LkHeapMap) (ext_s : AllocMap) (ed_s : LkDecodeEnvData) (R_s : Bag)
        (F_s : Mem 64 → Prop),
      sfSafeEnvInv (H_s, ext_s) envRaw ed_s ∧ v2HeapInv H_s (bagAdd ed_s.bag R_s) ∧
      (LkTwoZoneExtInv rt H_s LkPersistMap.empty ext_s ⋆ ed_s.mem (H_s, ext_s) envRaw ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr 0#32) ⋆ F_s) m4)
    (hDeclEq : declV = .inductDecl lps np [lkIt] false)
    (hSt0 : v2All5ZeroHypSt0 lkenv rt pool envRaw st lps np lkIt m0)
    (hPipe_e : v2AdPipeline (lcp_exposeEnv (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      rt pool) st rt envRaw outErr Q_safe m0) :
    v2AdPipeline (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt envRaw outErr
      (fun r m4 => Q_safe r m4 ∧
        (r.1 = 0#32 → piPostOk env hasNat hasEqRefl stTab rt envRaw declV m4)) m0 := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let Γe := lcp_exposeEnv Γc rt pool
  have hCl : env.Closed := htr.wf_cast.closed
  have hFresh := v2PiLpiLkEnvRel_envFreshAligned hRel hFreshC
  have hCal2 := v2Obs_stage2Callees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hDestSafe : Γc.Has "lk_v2_ind_destroy" lkV2IndDestroySpec :=
    (lcp_canon_has_extra_safe deps api hL2Sub ro rt pool hL1Le hB128).2.2.1
  have ⟨h2Nz, h3Nz, h4Nz, _, _⟩ := mq_nonzero_stages (rt := rt) (pool := pool) (st := st)
    (envRaw := envRaw) (outErr := outErr)
    (Q := fun r m4 => Q_safe r m4 ∧
      (r.1 = 0#32 → piPostOk env hasNat hasEqRefl stTab rt envRaw declV m4))
    hDestSafe (fun rc _ hne hq => ⟨hq, fun h0 => absurd h0 hne⟩)
  have hIndEq : v2MiqExtraIndDecl hasNat hasEqRefl (.inductDecl lps np [lkIt] false) = true :=
    hDeclEq ▸ hInd
  unfold v2AdPipeline at hPipe_e ⊢
  obtain ⟨Q1, hQ1_e, hk1⟩ := hPipe_e
  dsimp only [Γe, lcp_exposeEnv] at hQ1_e
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
    ite_eq_right (by decide), dite_eq_left ⟨by decide, rfl, rfl⟩] at hQ1_e
  have hW1 := v2Miq_extra_stage1_walk (budSub := budSub) deps api hL2Sub ro hL1Le hB128 hL1Wf
    hSemM hSemA hIndEq hFresh hCl hNatInv hNoRfInv hSt0 hQ1_e
  refine ⟨_, hW1, fun ⟨rc1, ()⟩ m1 ⟨⟨_, hq1⟩, h1Ok⟩ => ?_⟩
  have hS2_e := hk1 (rc1, ()) m1 hq1
  by_cases hrc1 : rc1 ≠ 0#32
  · exact h2Nz rc1 m1 hrc1 hS2_e
  have hrc1z : rc1 = 0#32 := Classical.not_not.mp hrc1; subst hrc1z
  obtain ⟨params, indices, resLvl, _, hParLen, hNatTy, h1Chk, hSt1, _⟩ := h1Ok rfl
  have hDeclP : declV = .inductDecl lps params.length [lkIt] false := hParLen ▸ hDeclEq
  have hIndP :
      v2MiqExtraIndDecl hasNat hasEqRefl (.inductDecl lps params.length [lkIt] false) = true :=
    hDeclP ▸ hInd
  dsimp only at hS2_e ⊢; unfold v2AdStage2 at hS2_e ⊢; rw [ite_eq_left rfl] at hS2_e ⊢
  obtain ⟨Q2, hQ2_e, hk2⟩ := hS2_e
  have hQ2_c : Γc "lk_v2_ind_check_flags_and_elim" [i64] [i32] (st, ()) m1 Q2
      (fun _ _ _ _ => False) := by
    rwa [lcp_exposeEnv_eq_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)]
      at hQ2_e
  have hW2 := v2All5ZeroHyp_stage2_walk hCal2 h1Chk hSt1 hQ2_c
  refine ⟨_, hW2, fun ⟨rc2, ()⟩ m2 ⟨hq2, h2Ok⟩ => ?_⟩
  have hS3_e := hk2 (rc2, ()) m2 hq2
  by_cases hrc2 : rc2 ≠ 0#32
  · exact h3Nz rc2 m2 hrc2 hS3_e
  have hrc2z : rc2 = 0#32 := Classical.not_not.mp hrc2; subst hrc2z
  obtain ⟨isRecB, isImpredB, isKB, hasProjsB, hasEtaB, hasLEB, isNotZeroB, h2Chk, hSt2⟩ := h2Ok rfl
  dsimp only at hS3_e ⊢; unfold v2AdStage3 at hS3_e ⊢; rw [ite_eq_left rfl] at hS3_e ⊢
  obtain ⟨Q3, hQ3_e, hk3⟩ := hS3_e
  dsimp only [Γe, lcp_exposeEnv] at hQ3_e
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
    ite_eq_right (by decide), dite_eq_left ⟨by decide, rfl, rfl⟩] at hQ3_e
  have hW3 := v2Miq_extra_stage3_walk (budSub := budSub) deps api hL2Sub ro hL1Le hB128 hL1Wf
    hSemM hSemA hIndP hFresh hCl hNatInv hNoRfInv hSt2 hQ3_e
  refine ⟨_, hW3, fun ⟨rc3, ()⟩ m3 ⟨⟨_, hq3⟩, h3Ok⟩ => ?_⟩
  have hS4_e := hk3 (rc3, ()) m3 hq3
  by_cases hrc3 : rc3 ≠ 0#32
  · exact h4Nz rc3 m3 hrc3 hS4_e
  have hrc3z : rc3 = 0#32 := Classical.not_not.mp hrc3; subst hrc3z
  obtain ⟨hEnv3Cell, ⟨vCtors, h3Chk, hSt3⟩, hMeta3Out⟩ := h3Ok rfl
  have hLeF : hasLEB = false := by
    have hPre0 := v2Miq_extraIndDecl_pre hIndP
    have hLeEq : hasLEB = lkIt.hasLargeElim := by
      rcases hSt2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, hLEE, _⟩; exact hLEE
    exact hLeEq.trans hPre0.2.2.2.2.2.2.2.2.2.2.2.1
  exact mq_stage456_finish deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
    htr hRel hFreshC hNatInv hNoRfInv hTab hQBud
    (by simp [v2PiLitIndDecl, v2MiqIndDecl, hIndP]) hSafeOut hDeclP hSt0.1 hLeF
    (hParLen ▸ hNatTy) h1Chk h2Chk h3Chk hEnv3Cell hSt3 hMeta3Out hS4_e

private theorem mq_pipeline_nbwp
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
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenvC : LkEnv}
    {hasNat hasEqRefl : Bool} {stTab : V2PiLpiSymTab} {rt pool envRaw outErr st : BitVec 64}
    {declV : LkDecl}
    {lps : List LkName} {np : Nat} {lkIt : LkInductiveType} {m0 : Mem 64} {Q_safe : Post [i32]}
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenvC)
    (hRel : v2PiLpiLkEnvRel lkenv lkenvC) (hFreshC : EnvFreshAligned lkenvC env)
    (hNatInv : v2MiqNatInv hasNat budSub env lkenv)
    (hNoRfInv : v2MiqNoEqReflInv hasEqRefl lkenv)
    (hTab : v2PiLpiSymTabInv stTab budSub env lkenvC)
    (hQBud : v2PiLpiQuotBudInv lkenv budSub env)
    (hDeps : v2LitHasNativeBinWpDepsTab stTab.2 = true)
    (hInd : v2PiLitIsNativeBinWpDecl declV = true)
    (hSafeOut : ∀ m4, Q_safe (0#32, ()) m4 →
      ∃ (H_s : LkHeapMap) (ext_s : AllocMap) (ed_s : LkDecodeEnvData) (R_s : Bag)
        (F_s : Mem 64 → Prop),
      sfSafeEnvInv (H_s, ext_s) envRaw ed_s ∧ v2HeapInv H_s (bagAdd ed_s.bag R_s) ∧
      (LkTwoZoneExtInv rt H_s LkPersistMap.empty ext_s ⋆ ed_s.mem (H_s, ext_s) envRaw ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr 0#32) ⋆ F_s) m4)
    (hDeclEq : declV = .inductDecl lps np [lkIt] false)
    (hSt0 : v2All5ZeroHypSt0 lkenv rt pool envRaw st lps np lkIt m0)
    (hPipe_e : v2AdPipeline (lcp_exposeEnv (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      rt pool) st rt envRaw outErr Q_safe m0) :
    v2AdPipeline (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt envRaw outErr
      (fun r m4 => Q_safe r m4 ∧
        (r.1 = 0#32 → piPostOk env hasNat hasEqRefl stTab rt envRaw declV m4)) m0 := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let Γe := lcp_exposeEnv Γc rt pool
  have hFresh := v2PiLpiLkEnvRel_envFreshAligned hRel hFreshC
  have hCal2 := v2Obs_stage2Callees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hDestSafe : Γc.Has "lk_v2_ind_destroy" lkV2IndDestroySpec :=
    (lcp_canon_has_extra_safe deps api hL2Sub ro rt pool hL1Le hB128).2.2.1
  have ⟨h2Nz, h3Nz, h4Nz, _, _⟩ := mq_nonzero_stages (rt := rt) (pool := pool) (st := st)
    (envRaw := envRaw) (outErr := outErr)
    (Q := fun r m4 => Q_safe r m4 ∧
      (r.1 = 0#32 → piPostOk env hasNat hasEqRefl stTab rt envRaw declV m4))
    hDestSafe (fun rc _ hne hq => ⟨hq, fun h0 => absurd h0 hne⟩)
  have hIndEq : v2PiLitIsNativeBinWpDecl (.inductDecl lps np [lkIt] false) = true :=
    hDeclEq ▸ hInd
  unfold v2AdPipeline at hPipe_e ⊢
  obtain ⟨Q1, hQ1_e, hk1⟩ := hPipe_e
  dsimp only [Γe, lcp_exposeEnv] at hQ1_e
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
    ite_eq_right (by decide), dite_eq_left ⟨by decide, rfl, rfl⟩] at hQ1_e
  have hW1 := v2PiLit_nbwp_stage1_walk (budSub := budSub) deps api hL2Sub ro hL1Le hB128 hL1Wf
    hSemM hSemA hIndEq hDeps hTab.1 hSt0 hQ1_e
  refine ⟨_, hW1, fun ⟨rc1, ()⟩ m1 ⟨⟨_, hq1⟩, h1Ok⟩ => ?_⟩
  have hS2_e := hk1 (rc1, ()) m1 hq1
  by_cases hrc1 : rc1 ≠ 0#32
  · exact h2Nz rc1 m1 hrc1 hS2_e
  have hrc1z : rc1 = 0#32 := Classical.not_not.mp hrc1; subst hrc1z
  obtain ⟨params, indices, resLvl, _, hParLen, h1Chk, hSt1, _⟩ := h1Ok rfl
  have hDeclP : declV = .inductDecl lps params.length [lkIt] false := hParLen ▸ hDeclEq
  have hIndP : v2PiLitIsNativeBinWpDecl (.inductDecl lps params.length [lkIt] false) = true :=
    hDeclP ▸ hInd
  dsimp only at hS2_e ⊢; unfold v2AdStage2 at hS2_e ⊢; rw [ite_eq_left rfl] at hS2_e ⊢
  obtain ⟨Q2, hQ2_e, hk2⟩ := hS2_e
  have hQ2_c : Γc "lk_v2_ind_check_flags_and_elim" [i64] [i32] (st, ()) m1 Q2
      (fun _ _ _ _ => False) := by
    rwa [lcp_exposeEnv_eq_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)]
      at hQ2_e
  have hW2 := v2All5ZeroHyp_stage2_walk hCal2 h1Chk hSt1 hQ2_c
  refine ⟨_, hW2, fun ⟨rc2, ()⟩ m2 ⟨hq2, h2Ok⟩ => ?_⟩
  have hS3_e := hk2 (rc2, ()) m2 hq2
  by_cases hrc2 : rc2 ≠ 0#32
  · exact h3Nz rc2 m2 hrc2 hS3_e
  have hrc2z : rc2 = 0#32 := Classical.not_not.mp hrc2; subst hrc2z
  obtain ⟨isRecB, isImpredB, isKB, hasProjsB, hasEtaB, hasLEB, isNotZeroB, h2Chk, hSt2⟩ := h2Ok rfl
  dsimp only at hS3_e ⊢; unfold v2AdStage3 at hS3_e ⊢; rw [ite_eq_left rfl] at hS3_e ⊢
  obtain ⟨Q3, hQ3_e, hk3⟩ := hS3_e
  dsimp only [Γe, lcp_exposeEnv] at hQ3_e
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
    ite_eq_right (by decide), dite_eq_left ⟨by decide, rfl, rfl⟩] at hQ3_e
  have hW3 := v2PiLit_nbwp_stage3_walk (budSub := budSub) deps api hL2Sub ro hL1Le hB128 hL1Wf
    hSemM hSemA hIndP hFresh hDeps hTab.1 hSt2 hQ3_e
  refine ⟨_, hW3, fun ⟨rc3, ()⟩ m3 ⟨⟨_, hq3⟩, h3Ok⟩ => ?_⟩
  have hS4_e := hk3 (rc3, ()) m3 hq3
  by_cases hrc3 : rc3 ≠ 0#32
  · exact h4Nz rc3 m3 hrc3 hS4_e
  have hrc3z : rc3 = 0#32 := Classical.not_not.mp hrc3; subst hrc3z
  obtain ⟨hEnv3Cell, ⟨vCtors, h3Chk, hSt3⟩, hMeta3Out⟩ := h3Ok rfl
  have hLeF : hasLEB = false := by
    have hPre0 := v2PiLit_nbwp_pre hIndP
    have hLeEq : hasLEB = lkIt.hasLargeElim := by
      rcases hSt2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, hLEE, _⟩; exact hLEE
    exact hLeEq.trans hPre0.2.2.2.2.2.2.2.2.2.2.2.1
  have hNotNat : v2MiqIsCanonNatDecl (.inductDecl lps params.length [lkIt] false) = false := by
    cases hN : v2MiqIsCanonNatDecl (.inductDecl lps params.length [lkIt] false) with
    | false => rfl
    | true =>
      exfalso; cases lps with | cons _ _ => cases hN | nil =>
      cases hp : params.length with | succ _ => rw [hp] at hN; cases hN | zero =>
      rw [hp] at hN hIndP
      simp only [v2MiqIsCanonNatDecl, Bool.and_eq_true] at hN
      simp only [v2PiLitIsNativeBinWpDecl, Bool.and_eq_true] at hIndP
      have h1 := v2All5ZeroHypNameEq_eq hN.1.1.1.1.1.1.1
      have h2 := v2All5ZeroHypNameEq_eq hIndP.1.1.1.1.1.1.1
      rw [h1] at h2
      have hF := congrArg (fun nm => v2All5ZeroHypNameEq nm (lkStrName1 "Nat")) h2
      simp only [show v2All5ZeroHypNameEq (lkStrName1 "Nat") (lkStrName1 "Nat") = true by
          t_kernel_rfl,
        show v2All5ZeroHypNameEq (lkStrName1 "NativeBinWp") (lkStrName1 "Nat") = false by
          t_kernel_rfl] at hF
      cases hF
  exact mq_stage456_finish deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
    htr hRel hFreshC hNatInv hNoRfInv hTab hQBud
    (by simp [v2PiLitIndDecl, hDeps, hIndP]) hSafeOut hDeclP hSt0.1 hLeF
    (fun hN => by rw [hNotNat] at hN; cases hN) h1Chk h2Chk h3Chk hEnv3Cell hSt3 hMeta3Out hS4_e

/-! ## 2. Switch-Environment Header Bridge & Public Unified Extraction Theorem -/

private def mq_swEnv (Γc : Env) (rt pool envRaw outErr : BitVec 64)
    (Q_safe Q_live : Post [i32]) : Env :=
  fun f as bs xs m Q _ =>
    if h : f = "lk_v2_ind_check_type" ∧ as = [i64] ∧ bs = [i32] then
      let st : BitVec 64 := (h.2.1 ▸ xs).1
      let K : Post [i32] := h.2.2 ▸ Q
      v2AdPipeline (lcp_exposeEnv Γc rt pool) st rt envRaw outErr Q_safe m ∧
      (¬ K (0#32, ()) ∅ → v2AdPipeline Γc st rt envRaw outErr Q_live m)
    else if h : f = "lk_v2_ind_check_rec" ∧ as = [i64] ∧ bs = [i32] then
      let st : BitVec 64 := (h.2.1 ▸ xs).1
      let K : Post [i32] := h.2.2 ▸ Q
      let mR : Mem 64 :=
        ((scalarToBytes i64 0#64).At (st + 8#64)).union ((scalarToBytes i64 0#64).At (st + 256#64))
      K (0#32, ()) mR
    else if h : (f = "lk_v2_ind_check_flags_and_elim" ∨ f = "lk_v2_ind_check_ctors" ∨
        f = "lk_v2_ind_declare_ind_ctors" ∨ f = "lk_v2_ind_declare_rec" ∨
        f = "lk_env_update_clean_induct_block") ∧ bs = [i32] then
      (h.2 ▸ Q) (0#32, ()) ∅
    else if h : f = "lk_v2_ind_destroy" ∧ bs = [] then
      let mD : Mem 64 := if outErr = 0#64 then ∅ else (scalarToBytes i32 0#32).At outErr
      (h.2 ▸ Q) () mD
    else Γc f as bs xs m Q (fun _ _ _ _ => False)

private theorem mq_swEnv_hdr_eq {Γc : Env} {rt pool envRaw outErr : BitVec 64}
    {Q_safe Q_live : Post [i32]} {f : Sym}
    (h1 : f ≠ "lk_v2_ind_check_type") (h2 : f ≠ "lk_v2_ind_check_flags_and_elim")
    (h3 : f ≠ "lk_v2_ind_check_ctors") (h4 : f ≠ "lk_v2_ind_declare_ind_ctors")
    (h5 : f ≠ "lk_v2_ind_declare_rec") (h6 : f ≠ "lk_v2_ind_check_rec")
    (h7 : f ≠ "lk_env_update_clean_induct_block") (h8 : f ≠ "lk_v2_ind_destroy") :
    ∀ as bs xs m Q,
      mq_swEnv Γc rt pool envRaw outErr Q_safe Q_live f as bs xs m Q (fun _ _ _ _ => False) =
        Γc f as bs xs m Q (fun _ _ _ _ => False) := by
  intro as bs xs m Q; unfold mq_swEnv
  rw [dite_eq_right (fun hc => h1 hc.1), dite_eq_right (fun hc => h6 hc.1),
    dite_eq_right (fun hc => by rcases hc.1 with h | h | h | h | h <;> contradiction),
    dite_eq_right (fun hc => h8 hc.1)]

private theorem mq_swEnv_callees {Γc : Env} {rt pool envRaw outErr : BitVec 64}
    {Q_safe Q_live : Post [i32]} (hXFree : EnvXFree Γc) (hCal : V2IndObsHeaderCallees Γc) :
    V2IndObsHeaderCallees (mq_swEnv Γc rt pool envRaw outErr Q_safe Q_live) := by
  obtain ⟨hM, hC, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hCal
  have hPostM : v2ObsEnvPostMono (mq_swEnv Γc rt pool envRaw outErr Q_safe Q_live) := by
    intro f as bs xs m Q1 Q2 X hle h; unfold mq_swEnv at h ⊢
    by_cases ha : f = "lk_v2_ind_check_type" ∧ as = [i64] ∧ bs = [i32]
    · rw [dite_eq_left ha] at h ⊢; rcases ha with ⟨rfl, rfl, rfl⟩
      exact ⟨h.1, fun hnot => h.2 fun h1 => hnot (hle (0#32, ()) ∅ h1)⟩
    · rw [dite_eq_right ha] at h ⊢
      by_cases hb : f = "lk_v2_ind_check_rec" ∧ as = [i64] ∧ bs = [i32]
      · rw [dite_eq_left hb] at h ⊢; rcases hb with ⟨rfl, rfl, rfl⟩; exact hle _ _ h
      · rw [dite_eq_right hb] at h ⊢
        by_cases hc : (f = "lk_v2_ind_check_flags_and_elim" ∨ f = "lk_v2_ind_check_ctors" ∨
            f = "lk_v2_ind_declare_ind_ctors" ∨ f = "lk_v2_ind_declare_rec" ∨
            f = "lk_env_update_clean_induct_block") ∧ bs = [i32]
        · rw [dite_eq_left hc] at h ⊢; rcases hc with ⟨_, rfl⟩; exact hle _ _ h
        · rw [dite_eq_right hc] at h ⊢
          by_cases hd : f = "lk_v2_ind_destroy" ∧ bs = []
          · rw [dite_eq_left hd] at h ⊢; rcases hd with ⟨_, rfl⟩; exact hle _ _ h
          · rw [dite_eq_right hd] at h ⊢; exact hM f as bs xs m Q1 Q2 _ hle h
  have hConj : v2ObsEnvConj (mq_swEnv Γc rt pool envRaw outErr Q_safe Q_live) := by
    intro f as bs xs m Q1 Q2 X h1 h2; unfold mq_swEnv at h1 h2 ⊢
    by_cases ha : f = "lk_v2_ind_check_type" ∧ as = [i64] ∧ bs = [i32]
    · rw [dite_eq_left ha] at h1 h2 ⊢; rcases ha with ⟨rfl, rfl, rfl⟩
      refine ⟨h1.1, fun hnot => ?_⟩
      by_cases hq1 : Q1 (0#32, ()) ∅
      · exact h2.2 fun hq2 => hnot ⟨hq1, hq2⟩
      · exact h1.2 hq1
    · rw [dite_eq_right ha] at h1 h2 ⊢
      by_cases hb : f = "lk_v2_ind_check_rec" ∧ as = [i64] ∧ bs = [i32]
      · rw [dite_eq_left hb] at h1 h2 ⊢; rcases hb with ⟨rfl, rfl, rfl⟩; exact ⟨h1, h2⟩
      · rw [dite_eq_right hb] at h1 h2 ⊢
        by_cases hc : (f = "lk_v2_ind_check_flags_and_elim" ∨ f = "lk_v2_ind_check_ctors" ∨
            f = "lk_v2_ind_declare_ind_ctors" ∨ f = "lk_v2_ind_declare_rec" ∨
            f = "lk_env_update_clean_induct_block") ∧ bs = [i32]
        · rw [dite_eq_left hc] at h1 h2 ⊢; rcases hc with ⟨_, rfl⟩; exact ⟨h1, h2⟩
        · rw [dite_eq_right hc] at h1 h2 ⊢
          by_cases hd : f = "lk_v2_ind_destroy" ∧ bs = []
          · rw [dite_eq_left hd] at h1 h2 ⊢; rcases hd with ⟨_, rfl⟩; exact ⟨h1, h2⟩
          · rw [dite_eq_right hd] at h1 h2 ⊢; exact hC h1 h2
  have hLd : ∀ {f : Sym} {as bs : List Ty} {S : Spec as bs},
      decide (f ≠ "lk_v2_ind_check_type" ∧ f ≠ "lk_v2_ind_check_flags_and_elim" ∧
        f ≠ "lk_v2_ind_check_ctors" ∧ f ≠ "lk_v2_ind_declare_ind_ctors" ∧
        f ≠ "lk_v2_ind_declare_rec" ∧ f ≠ "lk_v2_ind_check_rec" ∧
        f ≠ "lk_env_update_clean_induct_block" ∧ f ≠ "lk_v2_ind_destroy") = true →
      Γc.Has f S → (mq_swEnv Γc rt pool envRaw outErr Q_safe Q_live).Has f S := by
    intro f as bs S hd hG xs m Q X hs
    have ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := of_decide_eq_true hd
    have h0 : mq_swEnv Γc rt pool envRaw outErr Q_safe Q_live f as bs xs m Q X =
        mq_swEnv Γc rt pool envRaw outErr Q_safe Q_live f as bs xs m Q (fun _ _ _ _ => False) :=
      rfl
    rw [h0, mq_swEnv_hdr_eq a1 a2 a3 a4 a5 a6 a7 a8]
    exact hXFree _ _ _ _ _ _ _ _ (hG xs m Q X hs)
  exact ⟨hPostM, hConj,
    hLd rfl h1, hLd rfl h2, hLd rfl h3, hLd rfl h4, hLd rfl h5, hLd rfl h6, hLd rfl h7,
    hLd rfl h8, hLd rfl h9, hLd rfl h10, hLd rfl h11, hLd rfl h12, hLd rfl h13, hLd rfl h14,
    hLd rfl h15⟩

private theorem mq_sw_stage2_in {Γc : Env} {st rt pool envRaw outErr : BitVec 64}
    {Q_safe Q_live : Post [i32]} :
    v2AdStage2 (mq_swEnv Γc rt pool envRaw outErr Q_safe Q_live) st rt envRaw outErr
      (fun r m' => r.1 = 0#32 ∨ Q_safe r m') 0#32 ∅ := by
  let Γs := mq_swEnv Γc rt pool envRaw outErr Q_safe Q_live
  have hStep : ∀ (f : Sym) (k : BitVec 32 → Mem 64 → Prop),
      (f = "lk_v2_ind_check_flags_and_elim" ∨ f = "lk_v2_ind_check_ctors" ∨
       f = "lk_v2_ind_declare_ind_ctors" ∨ f = "lk_v2_ind_declare_rec") →
      k 0#32 ∅ → v2Call1 Γs f [i64] i32 (st, ()) k ∅ := fun f k hf hk => by
    refine ⟨fun r m' => k r.1 m', ?_, fun _ _ h => h⟩
    dsimp only [Γs, mq_swEnv]
    rw [dite_eq_right (fun hc => by rcases hf with rfl | rfl | rfl | rfl <;> cases hc.1),
      dite_eq_right (fun hc => by rcases hf with rfl | rfl | rfl | rfl <;> cases hc.1),
      dite_eq_left ⟨by rcases hf with h | h | h | h <;> simp [h], rfl⟩]
    exact hk
  unfold v2AdStage2; rw [ite_eq_left rfl]; refine hStep _ _ (Or.inl rfl) ?_
  unfold v2AdStage3; rw [ite_eq_left rfl]; refine hStep _ _ (Or.inr (Or.inl rfl)) ?_
  unfold v2AdStage4; rw [ite_eq_left rfl]; refine hStep _ _ (Or.inr (Or.inr (Or.inl rfl))) ?_
  unfold v2AdStage5; rw [ite_eq_left rfl]; refine hStep _ _ (Or.inr (Or.inr (Or.inr rfl))) ?_
  unfold v2AdStage6; rw [ite_eq_left rfl]
  let mA : Mem 64 := (scalarToBytes i64 0#64).At (st + 8#64)
  let mB : Mem 64 := (scalarToBytes i64 0#64).At (st + 256#64)
  have hDisjAB : mA.inter mB = ∅ := by
    simp only [ExtHashMap.eq_empty_iff_forall_not_mem, ExtHashMap.inter_eq,
      ExtHashMap.mem_inter_iff]
    intro p ⟨ha, hb⟩; dsimp only [mA, mB] at ha hb
    rw [mem_At_iff, scalarToBytes_length] at ha hb
    obtain ⟨i, hi, rfl⟩ := ha; obtain ⟨j, hj, heq⟩ := hb; change i < 8 at hi; change j < 8 at hj
    have hSub := congrArg (fun x => (x - (st + 8#64)).toNat) heq
    have hL : ((st + 8#64 + BitVec.ofNat 64 i) - (st + 8#64)).toNat = i := by
      have : st + 8#64 + BitVec.ofNat 64 i - (st + 8#64) = BitVec.ofNat 64 i := by bv_omega
      rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hR : ((st + 256#64 + BitVec.ofNat 64 j) - (st + 8#64)).toNat = 248 + j := by
      have : st + 256#64 + BitVec.ofNat 64 j - (st + 8#64) = BitVec.ofNat 64 (248 + j) := by
        have h1 : 248#64 + BitVec.ofNat 64 j = BitVec.ofNat 64 (248 + j) :=
          BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add])
        bv_omega
      rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hDisjBA : mB.inter mA = ∅ := by
    simp only [ExtHashMap.eq_empty_iff_forall_not_mem, ExtHashMap.inter_eq,
      ExtHashMap.mem_inter_iff]
    intro p ⟨hb, ha⟩; have hi : p ∈ mA.inter mB := ExtHashMap.mem_inter_iff.mpr ⟨ha, hb⟩
    rw [hDisjAB] at hi; exact absurd hi (by simp)
  have hUcomm : mB.union mA = mA.union mB := by
    rw [ExtHashMap.union_eq, ExtHashMap.union_eq]; apply ExtHashMap.ext_getElem?; intro p
    rw [ExtHashMap.getElem?_union, ExtHashMap.getElem?_union]
    cases ha : mA[p]? with
    | none => rw [Option.or_none, Option.none_or]
    | some a =>
      have hnb : p ∉ mB := fun hpb => by
        have hi : p ∈ mA.inter mB :=
          ExtHashMap.mem_inter_iff.mpr ⟨ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [ha]), hpb⟩
        rw [hDisjAB] at hi; exact absurd hi (by simp)
      rw [ExtHashMap.getElem?_eq_none hnb, Option.none_or, Option.or_none]
  refine ⟨fun r m' => v2AdFin Γs st rt envRaw outErr
      (fun r m' => r.1 = 0#32 ∨ Q_safe r m') r.1 m', ?_, fun _ _ h => h⟩
  dsimp only [Γs, mq_swEnv]
  rw [dite_eq_right (by intro hc; cases hc.1), dite_eq_left ⟨rfl, rfl, rfl⟩]
  unfold v2AdFin; rw [ite_eq_left rfl]
  refine ⟨0#64, Eq mB, sep_iff.mpr ⟨mA, mB, rfl, hDisjAB, rfl, rfl⟩,
    ⟨0#64, Eq mA, sep_iff.mpr ⟨mB, mA, hUcomm, hDisjBA, rfl, rfl⟩, ?_⟩⟩
  refine ⟨fun r m' => v2Call0 Γs "lk_v2_ind_destroy" [i64, i32] (st, 0#32, ())
      (v2AdRetErr outErr 0#32 (fun r m' => r.1 = 0#32 ∨ Q_safe r m')) m', ?_, fun _ _ h => h⟩
  dsimp only [Γs, mq_swEnv]
  rw [dite_eq_right (by intro hc; cases hc.1), dite_eq_right (by intro hc; cases hc.1),
    dite_eq_left ⟨by simp, rfl⟩]
  refine ⟨fun _ m' => v2AdRetErr outErr 0#32 (fun r m' => r.1 = 0#32 ∨ Q_safe r m') m', ?_,
    fun _ _ h => h⟩
  dsimp only [Γs, mq_swEnv]
  rw [dite_eq_right (by intro hc; cases hc.1), dite_eq_right (by intro hc; cases hc.1),
    dite_eq_right (by intro hc; rcases hc.1 with h | h | h | h | h <;> cases h),
    dite_eq_left ⟨rfl, rfl⟩]
  unfold v2AdRetErr
  by_cases hoe : outErr ≠ 0#64
  · rw [ite_eq_right hoe, ite_eq_left hoe]
    exact ⟨0#32, emp, by rw [sep_emp]; rfl, fun _ _ => Or.inl rfl⟩
  · have h0 : outErr = 0#64 := Classical.not_not.mp hoe
    rw [ite_eq_left h0, ite_eq_right hoe]; exact Or.inl rfl

private theorem mq_sw_stage2_out_false {Γc : Env} {st rt pool envRaw outErr : BitVec 64}
    {Q_safe Q_live : Post [i32]} :
    ¬ v2AdStage2 (mq_swEnv Γc rt pool envRaw outErr Q_safe Q_live) st rt envRaw outErr
      (fun r m' => (r.1 = 0#32 ∨ Q_safe r m') ∧ (r.1 = 0#32 → False)) 0#32 ∅ := by
  let Γs := mq_swEnv Γc rt pool envRaw outErr Q_safe Q_live
  intro h
  have hStep : ∀ {f : Sym} {k : BitVec 32 → Mem 64 → Prop} {mx : Mem 64},
      (f = "lk_v2_ind_check_flags_and_elim" ∨ f = "lk_v2_ind_check_ctors" ∨
       f = "lk_v2_ind_declare_ind_ctors" ∨ f = "lk_v2_ind_declare_rec" ∨
       f = "lk_env_update_clean_induct_block") →
      v2Call1 Γs f [i64] i32 (st, ()) k mx → k 0#32 ∅ := by
    intro f k mx hf ⟨Q0, hQ0, hk0⟩
    dsimp only [Γs, mq_swEnv] at hQ0
    rw [dite_eq_right (fun hc => by rcases hf with rfl | rfl | rfl | rfl | rfl <;> cases hc.1),
      dite_eq_right (fun hc => by rcases hf with rfl | rfl | rfl | rfl | rfl <;> cases hc.1),
      dite_eq_left ⟨hf, rfl⟩] at hQ0
    exact hk0 (0#32, ()) ∅ hQ0
  unfold v2AdStage2 at h; rw [ite_eq_left rfl] at h
  have h3 := hStep (Or.inl rfl) h; unfold v2AdStage3 at h3; rw [ite_eq_left rfl] at h3
  have h4 := hStep (Or.inr (Or.inl rfl)) h3; unfold v2AdStage4 at h4; rw [ite_eq_left rfl] at h4
  have h5 := hStep (Or.inr (Or.inr (Or.inl rfl))) h4
  unfold v2AdStage5 at h5; rw [ite_eq_left rfl] at h5
  have h6 := hStep (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h5
  unfold v2AdStage6 at h6; rw [ite_eq_left rfl] at h6
  obtain ⟨Q6, hQ6, hk6⟩ := h6; dsimp only [Γs, mq_swEnv] at hQ6
  rw [dite_eq_right (by intro hc; cases hc.1), dite_eq_left ⟨rfl, rfl, rfl⟩] at hQ6
  have hf := hk6 (0#32, ()) _ hQ6
  dsimp only at hf; unfold v2AdFin at hf; rw [ite_eq_left rfl] at hf
  obtain ⟨_, _, _, _, _, _, Qcl, hQcl, hkcl⟩ := hf; dsimp only [Γs, mq_swEnv] at hQcl
  rw [dite_eq_right (by intro hc; cases hc.1), dite_eq_right (by intro hc; cases hc.1),
    dite_eq_left ⟨by simp, rfl⟩] at hQcl
  obtain ⟨Qd, hQd, hkd⟩ := hkcl (0#32, ()) ∅ hQcl; dsimp only [Γs, mq_swEnv] at hQd
  rw [dite_eq_right (by intro hc; cases hc.1), dite_eq_right (by intro hc; cases hc.1),
    dite_eq_right (by intro hc; rcases hc.1 with h | h | h | h | h <;> cases h),
    dite_eq_left ⟨rfl, rfl⟩] at hQd
  have hr := hkd () _ hQd; dsimp only at hr; unfold v2AdRetErr at hr
  by_cases hoe : outErr ≠ 0#64
  · rw [ite_eq_left hoe] at hr
    obtain ⟨old, R, hm0, hk⟩ := hr; obtain ⟨mO, mR, _, hd0, hmO, hmR⟩ := sep_iff.mp hm0
    let mN : Mem 64 := (Int.toBytes 4 ((toBits i32 (0#32 : BitVec 32)).setWidth 32).toInt).At outErr
    have hDisj : mN.inter mR = ∅ := by
      simp only [ExtHashMap.eq_empty_iff_forall_not_mem, ExtHashMap.inter_eq,
        ExtHashMap.mem_inter_iff]
      intro p ⟨hn, hrm⟩
      have ho : p ∈ mO := by
        unfold cell at hmO; rw [hmO.symm, mem_At_iff, Int.toBytes_length]; dsimp only [mN] at hn
        rwa [mem_At_iff, Int.toBytes_length] at hn
      have hi : p ∈ mO.inter mR := ExtHashMap.mem_inter_iff.mpr ⟨ho, hrm⟩
      rw [hd0] at hi; exact absurd hi (by simp)
    exact (hk (mN.union mR) (sep_iff.mpr ⟨mN, mR, rfl, hDisj, rfl, hmR⟩)).2 rfl
  · rw [ite_eq_right hoe] at hr; exact hr.2 rfl

private theorem mq_header_map {Γ1 Γ2 : Env}
    {tcCtx rt pool envRaw decl outErr : BitVec 64} {Q1 Q2 : Post [i32]} {m : Mem 64}
    (hHdr : ∀ f as bs xs mx Qx Xx,
      f ≠ "lk_v2_ind_check_type" → f ≠ "lk_v2_ind_check_flags_and_elim" →
      f ≠ "lk_v2_ind_check_ctors" → f ≠ "lk_v2_ind_declare_ind_ctors" →
      f ≠ "lk_v2_ind_declare_rec" → f ≠ "lk_v2_ind_check_rec" →
      f ≠ "lk_env_update_clean_induct_block" → f ≠ "lk_v2_ind_destroy" →
      Γ1 f as bs xs mx Qx Xx → Γ2 f as bs xs mx Qx Xx)
    (hRet : ∀ rc mx, rc ≠ 0#32 → Q1 (rc, ()) mx → Q2 (rc, ()) mx)
    (hPipe : ∀ st mx, v2AdPipeline Γ1 st rt envRaw outErr Q1 mx →
      v2AdPipeline Γ2 st rt envRaw outErr Q2 mx)
    (hPre : v2AdAddInductiveSpec Γ1 (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q1
      (fun _ _ _ _ => False)) :
    v2AdAddInductiveSpec Γ2 (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q2
      (fun _ _ _ _ => False) := by
  have hRE : ∀ {rc mx}, rc ≠ 0#32 → v2AdRetErr outErr rc Q1 mx → v2AdRetErr outErr rc Q2 mx := by
    intro rc mx hne hr; unfold v2AdRetErr at hr ⊢
    by_cases hoe : outErr ≠ 0#64
    · rw [ite_eq_left hoe] at hr ⊢
      obtain ⟨old, R, hm, hk⟩ := hr; exact ⟨old, R, hm, fun m' hm' => hRet rc m' hne (hk m' hm')⟩
    · rw [ite_eq_right hoe] at hr ⊢; exact hRet rc mx hne hr
  have hC1 : ∀ {f : Sym} {as : List Ty} {b : Ty} {xs mx} {k1 k2 : Val b → Mem 64 → Prop},
      f ≠ "lk_v2_ind_check_type" → f ≠ "lk_v2_ind_check_flags_and_elim" →
      f ≠ "lk_v2_ind_check_ctors" → f ≠ "lk_v2_ind_declare_ind_ctors" →
      f ≠ "lk_v2_ind_declare_rec" → f ≠ "lk_v2_ind_check_rec" →
      f ≠ "lk_env_update_clean_induct_block" → f ≠ "lk_v2_ind_destroy" →
      v2Call1 Γ1 f as b xs k1 mx → (∀ r m', k1 r m' → k2 r m') → v2Call1 Γ2 f as b xs k2 mx :=
    fun a1 a2 a3 a4 a5 a6 a7 a8 ⟨Q0, hQ0, hk0⟩ hi =>
      ⟨Q0, hHdr _ _ _ _ _ _ _ a1 a2 a3 a4 a5 a6 a7 a8 hQ0, fun r m' hq => hi r.1 m' (hk0 r m' hq)⟩
  have hC0 : ∀ {f : Sym} {as : List Ty} {xs mx} {k1 k2 : Mem 64 → Prop},
      f ≠ "lk_v2_ind_check_type" → f ≠ "lk_v2_ind_check_flags_and_elim" →
      f ≠ "lk_v2_ind_check_ctors" → f ≠ "lk_v2_ind_declare_ind_ctors" →
      f ≠ "lk_v2_ind_declare_rec" → f ≠ "lk_v2_ind_check_rec" →
      f ≠ "lk_env_update_clean_induct_block" → f ≠ "lk_v2_ind_destroy" →
      v2Call0 Γ1 f as xs k1 mx → (∀ m', k1 m' → k2 m') → v2Call0 Γ2 f as xs k2 mx :=
    fun a1 a2 a3 a4 a5 a6 a7 a8 ⟨Q0, hQ0, hk0⟩ hi =>
      ⟨Q0, hHdr _ _ _ _ _ _ _ a1 a2 a3 a4 a5 a6 a7 a8 hQ0, fun r m' hq => hi m' (hk0 r m' hq)⟩
  have hW64 : ∀ {a v mx} {k1 k2 : Mem 64 → Prop},
      v2Wr64 a v k1 mx → (∀ m', k1 m' → k2 m') → v2Wr64 a v k2 mx :=
    fun ⟨o, R, hm, hk⟩ hi => ⟨o, R, hm, fun m' hm' => hi m' (hk m' hm')⟩
  have hW32 : ∀ {a v mx} {k1 k2 : Mem 64 → Prop},
      v2Wr32 a v k1 mx → (∀ m', k1 m' → k2 m') → v2Wr32 a v k2 mx :=
    fun ⟨o, R, hm, hk⟩ hi => ⟨o, R, hm, fun m' hm' => hi m' (hk m' hm')⟩
  have hR64 : ∀ {a mx} {k1 k2 : BitVec 64 → Mem 64 → Prop},
      v2Rd64 a k1 mx → (∀ v, k1 v mx → k2 v mx) → v2Rd64 a k2 mx :=
    fun ⟨v, R, hm, hk⟩ hi => ⟨v, R, hm, hi v hk⟩
  unfold v2AdAddInductiveSpec at hPre ⊢; dsimp only at hPre ⊢
  refine v2Obs_if_mono hPre (fun _ h => hRE (by decide) h) fun _ h => ?_
  refine hC1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h fun _ _ h => v2Obs_if_mono h (fun _ h => hRE (by decide) h) fun _ h => ?_
  refine hC1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h fun _ _ h => v2Obs_if_mono h (fun _ h => hRE (by decide) h) fun _ h => ?_
  refine hC1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h fun _ _ h => v2Obs_if_mono h (fun _ h => hRE (by decide) h) fun _ h => ?_
  refine hC1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h fun _ _ h => hC1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h fun _ _ h =>
    v2Obs_if_mono h (fun _ h => hRE (by decide) h) fun _ h => ?_
  refine hC1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h fun _ _ h => v2Obs_if_mono h (fun _ h => hRE (by decide) h) fun _ h => ?_
  refine hC1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h fun _ _ h => v2Obs_if_mono h (fun _ h => hRE (by decide) h) fun _ h => ?_
  refine hC1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h fun _ _ h => hC1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h fun _ _ h =>
    v2Obs_if_mono h (fun _ h => hRE (by decide) h) fun _ h => ?_
  refine hC1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h fun _ _ h => hC1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h fun _ _ h =>
    v2Obs_if_mono h (fun hne h => hRE hne h) fun _ h => ?_
  refine hC1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h fun _ _ h => hC1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h fun _ _ h => hC1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) h fun _ _ h =>
    v2Obs_if_mono h (fun _ h => hRE (by decide) h) fun _ h => ?_
  refine hR64 h fun _ h => v2Obs_if_mono h (fun _ h => hRE (by decide) h) fun _ h => ?_
  refine hC1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h fun st _ h => v2Obs_if_mono h (fun _ h => hRE (by decide) h) fun _ h => ?_
  unfold v2AdInitFields at h ⊢
  refine hW64 h fun _ h => hW64 h fun _ h => hW64 h fun _ h => hR64 h fun _ h =>
    hW64 h fun _ h => hR64 h fun _ h => hW64 h fun _ h => hW64 h fun _ h => hW64 h fun _ h =>
    hW64 h fun _ h => hC1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) h fun _ _ h => hW64 h fun _ h =>
    hC1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) h fun _ _ h => hW64 h fun _ h => hW64 h fun _ h => hW64 h fun _ h =>
    hW64 h fun _ h => hW64 h fun _ h => hW64 h fun _ h => hW64 h fun _ h => hW64 h fun _ h =>
    hW32 h fun _ h => hW32 h fun _ h => hW32 h fun _ h => hW32 h fun _ h => hW32 h fun _ h =>
    hW32 h fun _ h => hW32 h fun _ h => hW32 h fun _ h => ?_
  unfold v2AdInitTail at h ⊢
  exact hW64 h fun _ h => hW64 h fun _ h => hW64 h fun _ h => hW64 h fun _ h =>
    hW64 h fun _ h => hW64 h fun _ h => hW64 h fun _ h => hW64 h fun _ h => hR64 h fun _ h =>
    hW64 h fun _ h => hW64 h fun _ h => hW64 h fun _ h => hW64 h fun _ h => hW32 h fun _ h =>
    hW32 h fun _ h => hC0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) h fun _ h => hC1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) h fun _ _ h =>
    v2Obs_if_mono h (fun _ h => hC0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h fun _ h =>
      hC0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) h fun _ h => hRE (by decide) h) fun _ h => hPipe st _ h

public section

/-- **Unified Polymorphic-`oc` Multi-Inductive 6-Stage Extraction
(`v2PiLpi_ad_add_inductive_extract`):**
executes REAL compiled `sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"`
across ALL 6 stages + clean + destroy for ANY `v2PiLitIndDecl hasNat hasEqRefl stTab.2 declV = true`
(the full `v2All5ZeroHypIndDecl` family, canonical `Eq.{u}`, `Nat`, `String`, `ByteArray`, AND
4-index `NativeBinWp` via `v2PiLitIsNativeBinWpDecl`), advancing ANY prior
`(budSub, bud, env, oc, lkenv, lkenvC)` state and preserving
ALL loop invariants (`WFStd3CastB`, `TrEnvCastB`, `v2PiLpiLkEnvRel`, `EnvFreshAligned`, `env.LE`,
`LkEnvContainsDecl ∧ VEnvContainsDecl`, `v2MiqNatInv`, `v2MiqNoEqReflInv`, `v2PiLpiSymTabInv`,
`v2PiLpiQuotBudInv`, `SfEnvLiveCore`)! -/
theorem v2PiLpi_ad_add_inductive_extract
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
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenvC : LkEnv}
    {hasNat hasEqRefl : Bool} {stTab : V2PiLpiSymTab} {tcCtx rt pool envRaw decl outErr : BitVec 64}
    {declV : LkDecl}
    {m : Mem 64} {X : XPost}
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenvC)
    (hRel : v2PiLpiLkEnvRel lkenv lkenvC) (hFreshC : EnvFreshAligned lkenvC env)
    (hNatInv : v2MiqNatInv hasNat budSub env lkenv)
    (hNoRfInv : v2MiqNoEqReflInv hasEqRefl lkenv)
    (hTab : v2PiLpiSymTabInv stTab budSub env lkenvC)
    (hQBud : v2PiLpiQuotBudInv lkenv budSub env)
    (hInd : v2PiLitIndDecl hasNat hasEqRefl stTab.2 declV = true)
    (hEntry : v2All5ZeroHypEntryInv lkenv tcCtx rt pool envRaw decl outErr declV m) :
    sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
      [i64, i64, i64, i64, i64, i64] [i32] (tcCtx, rt, pool, envRaw, decl, outErr, ()) m
      (fun r m4 => r.1 = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' lkenvC' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenvC' ∧
          v2PiLpiLkEnvRel lkenv' lkenvC' ∧
          EnvFreshAligned lkenvC' env' ∧
          env.LE env' ∧
          LkEnvContainsDecl lkenvC' declV ∧
          VEnvContainsDecl env' declV ∧
          v2MiqNatInv (hasNat || v2MiqIsCanonNatDecl declV) budSub' env' lkenv' ∧
          v2MiqNoEqReflInv (hasEqRefl || v2MiqDeclDeclaresEqRefl declV) lkenv' ∧
          v2PiLpiSymTabInv (v2PiLpiUpdateFlagsInd stTab.1 declV,
            v2PiLitIndEntries declV ++ stTab.2) budSub' env' lkenvC' ∧
          v2PiLpiQuotBudInv lkenv' budSub' env' ∧
          (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4) X := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hMono : v2ObsEnvPostMono Γc := sfV2IndCanonPreEnv_postMono L1Mod L2PlainMod semL2Plain ro
    hSemM
  have hXFree : EnvXFree Γc := by
    dsimp only [Γc]; unfold sfV2IndCanonPreEnv; exact foldFnEnv_xFree _ _ _ _
  have hHdr := v2Obs_headerCallees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  let Q_safe : Post [i32] := fun (rc, ()) m4 =>
    ∃ (H_s : LkHeapMap) (ext_s : AllocMap) (ed_s : LkDecodeEnvData) (R_s : Bag)
      (F_s : Mem 64 → Prop),
      sfSafeEnvInv (H_s, ext_s) envRaw ed_s ∧ v2HeapInv H_s (bagAdd ed_s.bag R_s) ∧
      (LkTwoZoneExtInv rt H_s LkPersistMap.empty ext_s ⋆ ed_s.mem (H_s, ext_s) envRaw ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr rc) ⋆ F_s) m4
  let Q_live : Post [i32] := fun r m4 => Q_safe r m4 ∧
    (r.1 = 0#32 → piPostOk env hasNat hasEqRefl stTab rt envRaw declV m4)
  have hSafeSpec : lkSfV2AdAddInductiveSpec rt pool
      (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q_safe (fun _ _ _ _ => False) := by
    obtain ⟨stRaw, hooks, mrdP, fuelP, errP, padP, oe0, H0, ext0, ed0, td0, R0, F,
      hrtNe, htcNe, henvNe, hstRawNe, hdeclNe, hEnv0, hTc0, hAr0, hNg0, _,
      hDecl0, hDeclR0, hInv0, hSp0, hFr0, hm0, _, _, _⟩ := hEntry
    refine ⟨rfl, rfl, stRaw, hooks, mrdP, fuelP, errP, padP, oe0, H0, ext0, ed0, td0, declV, R0, F,
      hrtNe, htcNe, henvNe, hstRawNe, hdeclNe, hEnv0, hTc0, hAr0, hNg0, hDecl0, hDeclR0, hInv0,
      hSp0, hFr0, hm0, fun rc H' ext' ed' td' m' _ _ hEnv' _ _ _ hInv' ⟨mF', hmF', _, _, hm'⟩ => ?_⟩
    have hInvE : v2HeapInv H' (bagAdd ed'.bag (bagAdd td'.bag R0)) :=
      (show bagAdd ed'.bag (bagAdd td'.bag R0) = bagAdd td'.bag (bagAdd ed'.bag R0) from by
        funext q; simp only [bagAdd]; omega) ▸ hInv'
    have hm4 : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ ed'.mem (H', ext') envRaw ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr rc) ⋆
        (td'.mem (H', ext') stRaw rt pool envRaw ⋆
          sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆ F)) m' := by
      have h0 := sep_mono_r (fun _ hx => hx ▸ hmF') (by fperm hm' :
        ((LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
          td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed'.mem (H', ext') envRaw) ⋆ Eq mF') m')
      fperm h0
    exact ⟨H', ext', ed', bagAdd td'.bag R0, _, hEnv', hInvE, hm4⟩
  have hExp0 := lcp_expose_adAddIndSpec deps api hL2Sub ro hL1Le hB128 hSafeSpec
  let Γs := mq_swEnv Γc rt pool envRaw outErr Q_safe Q_live
  let Q_in : Post [i32] := fun r m' => r.1 = 0#32 ∨ Q_safe r m'
  have hPreSw : v2AdAddInductiveSpec Γs (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q_in
      (fun _ _ _ _ => False) := by
    refine mq_header_map (fun f as bs xs mx Qx Xx a1 a2 a3 a4 a5 a6 a7 a8 h => ?_)
      (fun _ _ _ hq => Or.inr hq) (fun st m43 hPipe => ?_) hExp0
    · dsimp only [lcp_exposeEnv] at h
      rw [dite_eq_right (fun hc => a6 hc.1), dite_eq_right (fun hc => a7 hc.1),
        dite_eq_right (fun hc => a8 hc.1)] at h
      have h0 : Γs f as bs xs mx Qx Xx = Γs f as bs xs mx Qx (fun _ _ _ _ => False) := rfl
      rw [h0]; dsimp only [Γs]; rw [mq_swEnv_hdr_eq a1 a2 a3 a4 a5 a6 a7 a8]
      by_cases hro : lcp_roFn f = true
      · rw [ite_eq_left hro] at h
        exact hXFree _ _ _ _ _ _ _ _ (hMono _ _ _ _ _ _ _ _ (fun _ _ hx => hx.2) h)
      · rw [ite_eq_right hro] at h
        have hnc : lcp_envCellFn f = false := by unfold lcp_envCellFn; simp [a1, a3, a4, a5]
        rw [dite_eq_right (fun hc => by simp [hnc] at hc)] at h; exact hXFree _ _ _ _ _ _ _ _ h
    · refine ⟨fun r m' => v2AdStage2 Γs st rt envRaw outErr Q_in r.1 m', ?_, fun _ _ h => h⟩
      dsimp only [Γs, mq_swEnv]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
      exact ⟨hPipe, fun hnot => absurd mq_sw_stage2_in hnot⟩
  have hOutSw : v2AdAddInductiveSpec Γs (tcCtx, rt, pool, envRaw, decl, outErr, ()) m
      (fun r m' => Q_in r m' ∧ (r.1 = 0#32 → False)) (fun _ _ _ _ => False) := by
    unfold v2PiLitIndDecl at hInd
    rcases Bool.or_eq_true_iff.mp hInd with hMiq | hNbwpB
    · unfold v2MiqIndDecl at hMiq
      rcases Bool.or_eq_true_iff.mp hMiq with hBase | hExtra
      · exact v2All5ZeroHyp_header_walk (mq_swEnv_callees hXFree hHdr) hBase hEntry
          (fun st lps np lkIt m43 hDeclEq _ hSt0 hPipeSw => by
            obtain ⟨Q0, hQ0, _⟩ := hPipeSw
            dsimp only [Γs, mq_swEnv] at hQ0; rw [dite_eq_left ⟨rfl, rfl, rfl⟩] at hQ0
            have hPipeLive := mq_pipeline_base deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
              htr hRel hFreshC hNatInv hNoRfInv hTab hQBud hBase (fun _ hq => hq) hDeclEq hSt0
              hQ0.1
            refine ⟨fun r m' => v2AdStage2 Γs st rt envRaw outErr
                (fun r m' => Q_in r m' ∧ (r.1 = 0#32 → False)) r.1 m', ?_, fun _ _ h => h⟩
            dsimp only [Γs, mq_swEnv]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
            exact ⟨hQ0.1, fun _ => hPipeLive⟩) hPreSw
      · exact v2Miq_extra_header_walk (mq_swEnv_callees hXFree hHdr) hExtra hEntry
          (fun st lps np lkIt m43 hDeclEq _ hSt0 hPipeSw => by
            obtain ⟨Q0, hQ0, _⟩ := hPipeSw
            dsimp only [Γs, mq_swEnv] at hQ0; rw [dite_eq_left ⟨rfl, rfl, rfl⟩] at hQ0
            have hPipeLive := mq_pipeline_extra deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
              htr hRel hFreshC hNatInv hNoRfInv hTab hQBud hExtra (fun _ hq => hq) hDeclEq hSt0
              hQ0.1
            refine ⟨fun r m' => v2AdStage2 Γs st rt envRaw outErr
                (fun r m' => Q_in r m' ∧ (r.1 = 0#32 → False)) r.1 m', ?_, fun _ _ h => h⟩
            dsimp only [Γs, mq_swEnv]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
            exact ⟨hQ0.1, fun _ => hPipeLive⟩) hPreSw
    · obtain ⟨hDeps, hNbwp⟩ := Bool.and_eq_true_iff.mp hNbwpB
      exact v2PiLit_nbwp_header_walk (mq_swEnv_callees hXFree hHdr) hNbwp hEntry
        (fun st lps np lkIt m43 hDeclEq _ hSt0 hPipeSw => by
          obtain ⟨Q0, hQ0, _⟩ := hPipeSw
          dsimp only [Γs, mq_swEnv] at hQ0; rw [dite_eq_left ⟨rfl, rfl, rfl⟩] at hQ0
          have hPipeLive := mq_pipeline_nbwp deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
            htr hRel hFreshC hNatInv hNoRfInv hTab hQBud hDeps hNbwp (fun _ hq => hq) hDeclEq hSt0
            hQ0.1
          refine ⟨fun r m' => v2AdStage2 Γs st rt envRaw outErr
              (fun r m' => Q_in r m' ∧ (r.1 = 0#32 → False)) r.1 m', ?_, fun _ _ h => h⟩
          dsimp only [Γs, mq_swEnv]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
          exact ⟨hQ0.1, fun _ => hPipeLive⟩) hPreSw
  have hFinal : v2AdAddInductiveSpec Γc (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q_live
      (fun _ _ _ _ => False) := by
    refine mq_header_map (fun f as bs xs mx Qx Xx a1 a2 a3 a4 a5 a6 a7 a8 h => by
        change Γs f as bs xs mx Qx Xx at h
        have h0 : Γs f as bs xs mx Qx Xx = Γs f as bs xs mx Qx (fun _ _ _ _ => False) := rfl
        rw [h0] at h; dsimp only [Γs] at h
        rw [mq_swEnv_hdr_eq a1 a2 a3 a4 a5 a6 a7 a8] at h
        exact hXFree _ _ _ _ _ _ _ _ h)
      (fun rc mx hne ⟨hin, _⟩ => ⟨hin.resolve_left hne, fun h0 => absurd h0 hne⟩)
      (fun st m43 ⟨Q0, hQ0, hk0⟩ => by
        dsimp only [Γs, mq_swEnv] at hQ0; rw [dite_eq_left ⟨rfl, rfl, rfl⟩] at hQ0
        exact hQ0.2 fun hq0 => mq_sw_stage2_out_false (hk0 (0#32, ()) ∅ hq0)) hOutSw
  have hFinalDrop := mq_header_map (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ hq => hq.2) (fun _ _ hP => mq_pipeline_mono (fun _ _ h => h.2) hP) hFinal
  exact sfV2IndCanonΓ_has_ad_add_inductive_canon L1Mod L2PlainMod semL2Plain ro
    (tcCtx, rt, pool, envRaw, decl, outErr, ()) m _ X hFinalDrop

end

#assert_std3 v2PiLpi_ad_add_inductive_extract

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiExtract
