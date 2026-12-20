/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormModels
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Headroom-7 `.inductDecl` Preservation Core (`SingleFile/UnivAddIndLoop7Base`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) core meta-state & contract layer
lifting Phase-1 inductive steps (`AddIndFaithfulB` / `AddIndFaithfulB7`) into full headroom-7
invariant preservation: `WFStd3CastB7 ∧ TrEnvCastB7 ∧ EnvFreshAligned ∧ SfMetaIndState7 ∧ GEnvInv`.

1. **Headroom-7 Monotonicity & Environment Invariants (`TrEnvCastB7`, `SfLoop7State`):**
   - Public `isDefEqB_mono_inBound_bud`, `inductWFB_mono_inBound_bud`, `addInductBudget_le_mono_78`.
   - `TrEnvCastB7`, `trEnvCastB7_empty`, `SfMetaIndState7.to_trEnvCastB7`,
     `trEnvCastB7_to_trEnvCastB8`, and `trEnvCastB7_addInduct_pres`.
   - Canonical `CicCrNorm` `SfGEnvCrNormCore` (`DefEqsSynInvB` + `GEnvModel`, ZERO unguarded-`Γ`
     hypotheses) with `sfGEnvCrNormCore_empty` and `sfGEnvCrNormCore_to_cr_bundle`.
   - `SfLoop7State`, `sfLoop7State_empty`, `SfLoop7State.consistent`,
     `SfLoop7State.pi_spine_bound`, `SfLoop7State.to_trEnvCastB8`, `SfIndLoop7MetaStep`,
     `SfIndLoop7StepOracle`, `SfIndLoop7StepOracle7`, and `sfLoop7State_step_induct`.
   - `DeclAddOutcomeCastB7`, `SfDeclLoopInvCastB7`, `sfDeclLoopInvCastB7_empty`,
     `sfDeclLoopInvCastB7_consistent`, `sfDeclLoopInvCastB7_to_castB8`.
2. **Parametric Phase-1 Inductive Soundness Contracts (`AddIndFaithfulP`, `AddIndFaithfulB7`):**
   - `AddIndFaithfulP` & `AddIndFaithfulB7` (direct headroom-7 `InductWFB InBound7`, embedding
     cleanly into `AddIndFaithfulB` via `addIndFaithfulB7_to_addIndFaithfulB`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Base

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs (SpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase (PiSpineBoundCastB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth (dDefault DEnvModel)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore (StdLitPreludeOk)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase (NatOpsEnvSoundCastB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileDeclLoop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepth (DOneCtorProjSem)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveInv (InductDefEqAllInv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormModels
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndLoop7Base leaked arch imports: {arch.toList}"

public section

/-! ## 1. Headroom-7 Monotonicity Helpers & `TrEnvCastB7` -/

/-- Monotonicity of 13-rule `IsDefEqB` in universe bound and budget. -/
theorem isDefEqB_mono_inBound_bud {InBound1 InBound2 : Nat → Prop}
    (hIB : ∀ k, InBound1 k → InBound2 k) {bud1 bud2 : VBudget} (hble : bud1.LE bud2)
    {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : IsDefEqB InBound1 bud1 env U v Γ e1 e2 A) :
    IsDefEqB InBound2 bud2 env U v Γ e1 e2 A := by
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq hb => exact .sortDF h1 h2 heq (hIB _ hb)
  | constDF hc h1 h2 w1 w2 heq hok => exact .constDF hc h1 h2 w1 w2 heq (hble.1 _ _ hok)
  | appDF _ _ ih1 ih2 => exact .appDF ih1 ih2
  | lamDF hb _ _ ih1 ih2 => exact .lamDF (hIB _ hb) ih1 ih2
  | forallEDF hb1 hb2 _ _ ih1 ih2 => exact .forallEDF (hIB _ hb1) (hIB _ hb2) ih1 ih2
  | defeq hb _ _ ih1 ih2 => exact .defeq (hIB _ hb) ih1 ih2
  | beta hb _ _ _ ih1 ih2 ih3 => exact .beta (hIB _ hb) ih1 ih2 ih3
  | eta hb _ _ ih1 ih2 => exact .eta (hIB _ hb) ih1 ih2
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
  | extra hd hl hw hok => exact .extra hd hl hw (hble.2 _ _ hok)

/-- Monotonicity of `InductWFB` in universe bound and budget. -/
theorem inductWFB_mono_inBound_bud {InBound1 InBound2 : Nat → Prop}
    (hIB : ∀ k, InBound1 k → InBound2 k) {bud1 bud2 : VBudget} (hble : bud1.LE bud2)
    {env : Spec.VEnv} {decl : VInductDecl} {okInd : List Nat → Prop}
    (hwfb : InductWFB InBound1 bud1 env decl okInd) :
    InductWFB InBound2 bud2 env decl okInd := by
  have hTele : ∀ {U v Γ tele}, VTelescopeWFB InBound1 bud1 env U v Γ tele →
      VTelescopeWFB InBound2 bud2 env U v Γ tele := by
    intro U v Γ tele h; induction h with
    | nil => exact .nil
    | cons hb hA _ ih => exact .cons (hIB _ hb) (isDefEqB_mono_inBound_bud hIB hble hA) ih
  have hIndLE : (addIndTypesBudget bud1 decl okInd).LE (addIndTypesBudget bud2 decl okInd) := by
    refine ⟨fun c us h => ?_, hble.2⟩
    simp only [addIndTypesBudget] at h ⊢
    by_cases hm : c ∈ decl.indNames
    · simpa [hm] using h
    · simpa [hm] using hble.1 c us (by simpa [hm] using h)
  have hFields : ∀ {v fi Γ fs ss},
      VCtorFieldsWFB InBound1 (addIndTypesBudget bud1 decl okInd) decl (decl.addIndTypes env)
        v fi Γ fs ss →
      VCtorFieldsWFB InBound2 (addIndTypesBudget bud2 decl okInd) decl (decl.addIndTypes env)
        v fi Γ fs ss := by
    intro v fi Γ fs ss h; induction h with
    | nil => exact .nil
    | cons h1 h2 hb hF hpos _ ih =>
      exact .cons h1 h2 (hIB _ hb) (isDefEqB_mono_inBound_bud hIB hIndLE hF) hpos ih
  have hIdx : ∀ {U P F v Γ prev args Js},
      VIndexArgsWFB InBound1 (addIndTypesBudget bud1 decl okInd) (decl.addIndTypes env)
        U P F v Γ prev args Js →
      VIndexArgsWFB InBound2 (addIndTypesBudget bud2 decl okInd) (decl.addIndTypes env)
        U P F v Γ prev args Js := by
    intro U P F v Γ prev args Js h; induction h with
    | nil => exact .nil
    | cons ha _ ih => exact .cons (isDefEqB_mono_inBound_bud hIB hIndLE ha) ih
  refine ⟨hwfb.wf, fun us hlen hok => ?_⟩
  obtain ⟨hL, hP, hI, hCts⟩ := hwfb.ok_valid us hlen hok
  exact ⟨hIB _ hL, hTele hP, fun it hit => hTele (hI it hit),
    fun it hit c hc => let ⟨hf, hi⟩ := hCts it hit c hc; ⟨hFields hf, hIdx hi⟩⟩

/-- Monotonicity of `addInductBudget` from headroom-7 (`InBound7`) to `InBound8`. -/
theorem addInductBudget_le_mono_78 {bud1 bud2 : VBudget} (hble : bud1.LE bud2)
    (decl : VInductDecl) (okInd : List Nat → Prop) :
    (addInductBudget (InBound := InBound7) bud1 decl okInd).LE
      (addInductBudget (InBound := InBound8) bud2 decl okInd) := by
  refine ⟨fun c us h => ?_, fun df us h => ?_⟩
  · simp only [addInductBudget] at h ⊢
    split at h
    · next h1 => simp only [h1]; exact h
    · next h1 =>
      simp only [h1]; split at h
      · next h2 => simp only [h2]; exact ⟨h.1, inBound7_to_inBound8 h.2⟩
      · next h2 => simp only [h2]; exact hble.1 c us h
  · simp only [addInductBudget] at h ⊢
    split at h
    · next h1 => simp only [h1]; exact ⟨h.1, inBound7_to_inBound8 h.2⟩
    · next h1 =>
      simp only [h1]; split at h
      · next h2 => simp only [h2]; exact h
      · next h2 => simp only [h2]; exact hble.2 df us h

/-- Headroom-7 environment translation invariant (`TrEnvCastB7`, Regime A `Sort 0..8`, `≤ std3`),
exact headroom-7 sibling of `TrEnvCastB (· ≤ 8)`. -/
structure TrEnvCastB7 (budSub bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) : Prop where
  wf7 : WFStd3CastB7 budSub bud env oc
  consts_tr :
    ∀ (nm : LkName) (ci : LkConstInfo),
      lkenv.find? nm = some ci →
      ∃ vc : VConstant,
        env.constants (lkNameToVName nm) = some vc ∧
        ci.toConstantVal.levelParams.Nodup ∧
        vc.uvars = ci.toConstantVal.levelParams.length ∧
        TrExprS env lkenv ci.toConstantVal.levelParams .empty ci.toConstantVal.type vc.type
  quot_tr : lkenv.quotInit = true → QuotInitialized env
  defns_tr :
    ∀ (nm : LkName) (dv : LkDefinitionVal),
      lkenv.findDefn? nm = some dv →
      dv.safety = .safeDef →
      ∃ (vc : VConstant) (val' : VExpr),
        env.constants (lkNameToVName nm) = some vc ∧
        TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val' ∧
        env.defeqs ⟨vc.uvars, .const (lkNameToVName nm) (VLevel.params vc.uvars), val', vc.type⟩

theorem trEnvCastB7_empty {budSub bud : VBudget}
    (hC : budSub.okConst = bud.okConst)
    (hD : ∀ df us, budSub.okDefEq df us → bud.okDefEq df us) :
    TrEnvCastB7 budSub bud Spec.VEnv.empty (fun _ _ _ _ _ _ => False) {} where
  wf7 := .empty hC hD
  consts_tr := fun _ _ hf => by simp [LkEnv.find?] at hf
  quot_tr := fun h => by simp at h
  defns_tr := fun _ _ hf => by simp [LkEnv.findDefn?, LkEnv.find?] at hf

theorem SfMetaIndState7.to_trEnvCastB7 {budSub bud env oc lkenv Msem}
    (S : SfMetaIndState7 budSub bud env oc lkenv Msem) :
    TrEnvCastB7 budSub bud env oc lkenv :=
  ⟨S.wf7, S.hConstsTr, S.hQuotTr, S.hDefnsTr⟩

/-- Embeds `TrEnvCastB7` monotonically into `TrEnvCastB (· ≤ 8)`. -/
theorem trEnvCastB7_to_trEnvCastB8 {budSub7 bud7 : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (htr : TrEnvCastB7 budSub7 bud7 env oc lkenv) :
    ∃ budSub8 bud8 : VBudget,
      budSub7.LE budSub8 ∧ bud7.LE bud8 ∧
      TrEnvCastB InBound8 budSub8 bud8 env oc lkenv := by
  obtain ⟨budSub8, bud8, hSubLE, hBudLE, hwf8⟩ := wfStd3CastB7_to_wfStd3CastB8 htr.wf7
  exact ⟨budSub8, bud8, hSubLE, hBudLE, ⟨hwf8, htr.consts_tr, htr.quot_tr, htr.defns_tr⟩⟩

/-- Headroom-7 `TrEnvCastB7` preservation across a Phase-1 domain-closed `AddInduct` step! -/
theorem trEnvCastB7_addInduct_pres {budSub bud : VBudget}
    {env env' : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv lkenv' : LkEnv} {lps : List LkName} {nparams : Nat} {types : List LkInductiveType}
    {vd : VInductDecl} {okInd : List Nat → Prop}
    (htr : TrEnvCastB7 budSub bud env oc lkenv)
    (hadd : AddInduct lkenv env lps nparams types false lkenv' env')
    (hdom : AddInductDomainClosed lkenv lkenv' types)
    (hEqEnv : env' = vd.addInduct env)
    (hwfb7 : InductWFB InBound7 budSub env vd okInd)
    (hstd : RespectsStdHooks (.induct vd)) :
    AddDeclCastB7 budSub bud env oc (.induct vd)
      (addInductBudget (InBound := InBound7) budSub vd okInd)
      (addInductBudget (InBound := InBound7) bud vd okInd) env' ∧
    TrEnvCastB7
      (addInductBudget (InBound := InBound7) budSub vd okInd)
      (addInductBudget (InBound := InBound7) bud vd okInd) env'
      (fun I np ni nf nrecs curIdx =>
        oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct vd) I np ni nf nrecs curIdx)
      lkenv' ∧ env.LE env' := by
  obtain ⟨budSub8, bud8, hSubLE, _, htr8⟩ := trEnvCastB7_to_trEnvCastB8 htr
  have hwfb8 : InductWFB InBound8 budSub8 env vd okInd :=
    inductWFB_mono_inBound_bud (fun _ => inBound7_to_inBound8) hSubLE hwfb7
  obtain ⟨_, htr8', hle⟩ := trEnvCastB_addInduct_pres htr8 hadd hdom hEqEnv hwfb8 hstd
  have hstep7 : AddDeclCastB7 budSub bud env oc (.induct vd)
      (addInductBudget (InBound := InBound7) budSub vd okInd)
      (addInductBudget (InBound := InBound7) bud vd okInd) env' := by
    rw [hEqEnv]; exact .induct hwfb7 hstd
  exact ⟨hstep7, ⟨.decl htr.wf7 hstep7, htr8'.consts_tr, htr8'.quot_tr, htr8'.defns_tr⟩, hle⟩

/-! ## 2. Canonical `#66 CicCrNorm` `GEnvInv` & Full Headroom-7 State (`SfLoop7State`) -/

/-- Canonical `#66 CicCrNorm` glued-model + syntactic-inversion `GEnvInv` instance at `Sort 0..8`
(ZERO unguarded-`Γ` hypotheses; any custom `GEnvInv` — e.g. 1-field struct `oc ≠ False` or
universal `GEnvInd` + `GEnvRecInd` — can be used in place of `SfGEnvCrNormCore`). -/
@[expose] def SfGEnvCrNormCore (_budSub bud : VBudget) (env : Spec.VEnv)
    (_oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (_lkenv : LkEnv) : Prop :=
  DefEqsSynInvB InBound8 bud env ∧
  ∀ (U : Nat) (v : Nat → Nat), (∀ i < U, 1 ≤ v i) →
    ∃ M : VName → List VLevel → boundedHierarchy8.Val,
      GEnvModel boundedHierarchy8 bud env U v M

theorem sfGEnvCrNormCore_empty :
    SfGEnvCrNormCore VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} :=
  ⟨defEqsSynInvB_empty InBound8 VBudget.empty,
   fun U v _ => ⟨_, gEnvModel_empty boundedHierarchy8 VBudget.empty U v⟩⟩

/-- Discharges all `CtxWfCastB`-guarded CR judgments (`CastBTypeTo13Wf`, `PiDomTransferCastBWf`,
`BetaOneSoundCastBWf`) directly from `SfGEnvCrNormCore` when `oc = False` (ZERO unguarded-`Γ`
`→ False` obligations!). -/
theorem sfGEnvCrNormCore_to_cr_bundle {budSub bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    (hcl : env.Closed)
    (hG : SfGEnvCrNormCore budSub bud env (fun _ _ _ _ _ _ => False) lkenv)
    {v : Nat → Nat} (hvPos : ∀ i, 1 ≤ v i) :
    CastBTypeTo13Wf InBound8 bud env (fun _ _ _ _ _ _ => False) v ∧
    PiDomTransferCastBWf InBound8 bud env (fun _ _ _ _ _ _ => False) v ∧
    BetaOneSoundCastBWf InBound8 bud env (fun _ _ _ _ _ _ => False) v :=
  have hM : ∀ U, ∃ M, GEnvModel boundedHierarchy8 bud env U v M :=
    fun U => hG.2 U v (fun i _ => hvPos i)
  ⟨castBTypeTo13Wf_of_gEnvModel boundedHierarchy8 hcl hvPos hM hG.1,
   piDomTransferCastBWf_of_gEnvModel boundedHierarchy8 hcl hvPos hM hG.1,
   betaOneSoundCastBWf_of_gEnvModel boundedHierarchy8 hcl hvPos hM hG.1⟩

/-- **Full Headroom-7 Inductive Loop Meta-State (`SfLoop7State`)**: bundles
`WFStd3CastB7 ∧ TrEnvCastB7 ∧ EnvFreshAligned ∧ SfMetaIndState7 ∧ GEnvInv`, parametrized cleanly
over ANY `GEnvInv` and ANY `oc` (supporting both `oc = False` and 1-field structs `oc ≠ False`!).
-/
structure SfLoop7State
    (GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop)
    (budSub bud : VBudget)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (env : Spec.VEnv)
    (Msem : VName → List Nat → boundedHierarchy8.Val) : Prop where
  wf7 : WFStd3CastB7 budSub bud env oc
  tr7 : TrEnvCastB7 budSub bud env oc lkenv
  fresh : EnvFreshAligned lkenv env
  meta7 : SfMetaIndState7 budSub bud env oc lkenv Msem
  genv : GEnvInv budSub bud env oc lkenv

theorem sfLoop7State_empty
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    (hG0 : GEnvInv VBudget.empty VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False) {}) :
    SfLoop7State GEnvInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False)
      {} Spec.VEnv.empty (fun _ _ => dDefault boundedHierarchy8) where
  wf7 := sfMetaIndState7_empty.wf7
  tr7 := SfMetaIndState7.to_trEnvCastB7 sfMetaIndState7_empty
  fresh := envFreshAligned_empty
  meta7 := sfMetaIndState7_empty
  genv := hG0

theorem SfLoop7State.consistent {GEnvInv budSub bud oc lkenv env Msem}
    (S : SfLoop7State GEnvInv budSub bud oc lkenv env Msem)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ¬ ∃ t, HasTypeCastB InBound8 bud env oc 0 (fun _ => 0) [] t (.const stdFalseName []) :=
  S.meta7.consistent hFalse

theorem SfLoop7State.pi_spine_bound {GEnvInv budSub bud oc lkenv env Msem}
    (S : SfLoop7State GEnvInv budSub bud oc lkenv env Msem)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {T : VExpr} :
    ∃ d : Nat, PiSpineBoundCastB InBound8 bud env oc U v d Γ T :=
  S.meta7.pi_spine_bound

theorem SfLoop7State.to_trEnvCastB8 {GEnvInv budSub bud oc lkenv env Msem}
    (S : SfLoop7State GEnvInv budSub bud oc lkenv env Msem) :
    ∃ budSub8 bud8 : VBudget,
      budSub.LE budSub8 ∧ bud.LE bud8 ∧
      TrEnvCastB InBound8 budSub8 bud8 env oc lkenv :=
  trEnvCastB7_to_trEnvCastB8 S.tr7

/-- **Per-Inductive Headroom-7 Preservation Witness (`SfIndLoop7MetaStep`)**:
packages the exact headroom-7 (`uElim ≤ 7`) `InductWFB InBound7`, `InductDefEqAllInv`,
`DEnvModel`, `DOneCtorProjSem` (allowing `oc ≠ False` for 1-field structs like
`String`/`ByteArray`!), `LkEnvRecWfStrong`, `OneCtorNonMutNonRec`, `NatOpsEnvSoundCastB`,
`StdLitPreludeOk`, and `GEnvInv` step obligations for a Phase-1 inductive `(lps, np, tys)`
extending `(lkenv, env)` to `(lkenv', vd.addInduct env)`. -/
structure SfIndLoop7MetaStep
    (GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop)
    (budSub bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv' : LkEnv) (vd : VInductDecl)
    (okInd7 : List Nat → Prop)
    (Msem' : VName → List Nat → boundedHierarchy8.Val) : Prop where
  hwfb7 : InductWFB InBound7 budSub env vd okInd7
  hAllInv : InductDefEqAllInv InBound8
    (addInductBudget (InBound := InBound7) bud vd okInd7) (vd.addInduct env)
    (fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct vd) I np ni nf nrecs curIdx) vd
  hDModel' : DEnvModel boundedHierarchy8
    (addInductBudget (InBound := InBound7) bud vd okInd7) (vd.addInduct env) Msem'
  hD1c' : DOneCtorProjSem boundedHierarchy8 Msem'
    (fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct vd) I np ni nf nrecs curIdx)
  hNewRecWf : LkEnvRecWfStrong InBound8
    (addInductBudget (InBound := InBound7) bud vd okInd7) (vd.addInduct env) lkenv'
  hNewOneCtor : OneCtorNonMutNonRec (vd.addInduct env) lkenv'
  hNatOps' : NatOpsEnvSoundCastB InBound8
    (addInductBudget (InBound := InBound7) bud vd okInd7) (vd.addInduct env)
    (fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct vd) I np ni nf nrecs curIdx)
  hLit' : StdLitPreludeOk
    (addInductBudget (InBound := InBound7) bud vd okInd7) (vd.addInduct env)
  hGEnv' : GEnvInv
    (addInductBudget (InBound := InBound7) budSub vd okInd7)
    (addInductBudget (InBound := InBound7) bud vd okInd7)
    (vd.addInduct env)
    (fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct vd) I np ni nf nrecs curIdx)
    lkenv'

/-- **Headroom-7 Inductive Step Oracle from `#63`'s `InductWFB InBound8` (`SfIndLoop7StepOracle`)**:
discharges `SfIndLoop7MetaStep` for any Phase-1 inductive step `(lkenv', vd, okInd)` returned by
`AddIndFaithfulB` / `SfIndPhase1CompiledBridge` (ideal for concrete streams like `bs_kissat` /
`SF-E6-StructEta` as well as headroom-7 tightening). -/
@[expose] def SfIndLoop7StepOracle
    (GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop)
    (budSub bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType) : Prop :=
  ∀ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
    AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) →
    AddInductDomainClosed lkenv lkenv' tys →
    InductWFB InBound8 budSub env vd okInd →
    RespectsStdHooks (.induct vd) →
    ∃ okInd7 Msem', SfIndLoop7MetaStep GEnvInv budSub bud env oc lkenv' vd okInd7 Msem'

/-- **Direct Headroom-7 Inductive Step Oracle (`SfIndLoop7StepOracle7`)**:
discharges `SfIndLoop7MetaStep` directly from `InductWFB InBound7 budSub env vd okInd` (ZERO loss
of headroom-7 `uElim ≤ 7`; ideal for universal `AddIndCore` + `GEnvInd` + `GEnvRecInd`!). -/
@[expose] def SfIndLoop7StepOracle7
    (GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop)
    (budSub bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType) : Prop :=
  ∀ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
    AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) →
    AddInductDomainClosed lkenv lkenv' tys →
    InductWFB InBound7 budSub env vd okInd →
    RespectsStdHooks (.induct vd) →
    ∃ okInd7 Msem', SfIndLoop7MetaStep GEnvInv budSub bud env oc lkenv' vd okInd7 Msem'

/-- **Core Headroom-7 `.inductDecl` State Preservation Theorem (`sfLoop7State_step_induct`)**:
advances `WFStd3CastB7 ∧ TrEnvCastB7 ∧ EnvFreshAligned ∧ SfMetaIndState7 ∧ GEnvInv` across ANY
Phase-1 non-nested inductive (including `False`, `Nat`, 1-field structs `String`/`ByteArray` with
`oc ≠ False`, `Eq.{u}`, and 4-index `NativeBinWp.{u}`!). -/
theorem sfLoop7State_step_induct
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv lkenv' : LkEnv} {env : Spec.VEnv}
    {Msem : VName → List Nat → boundedHierarchy8.Val}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {vd : VInductDecl}
    {okInd7 : List Nat → Prop} {Msem' : VName → List Nat → boundedHierarchy8.Val}
    (S : SfLoop7State GEnvInv budSub bud oc lkenv env Msem)
    (hadd : AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env))
    (hdom : AddInductDomainClosed lkenv lkenv' tys)
    (hstd : RespectsStdHooks (.induct vd))
    (step : SfIndLoop7MetaStep GEnvInv budSub bud env oc lkenv' vd okInd7 Msem') :
    let budSub' := addInductBudget (InBound := InBound7) budSub vd okInd7
    let bud' := addInductBudget (InBound := InBound7) bud vd okInd7
    let env' := vd.addInduct env
    let oc' := fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct vd) I np ni nf nrecs curIdx
    SfLoop7State GEnvInv budSub' bud' oc' lkenv' env' Msem' ∧
    AddDeclCastB7 budSub bud env oc (.induct vd) budSub' bud' env' ∧
    env.LE env' := by
  have hMeta' := sfMetaIndState7_step_induct S.meta7 hadd hdom step.hwfb7 hstd
    step.hAllInv step.hDModel' step.hD1c' step.hNewRecWf step.hNewOneCtor step.hNatOps' step.hLit'
  have hStep7 : AddDeclCastB7 budSub bud env oc (.induct vd)
      (addInductBudget (InBound := InBound7) budSub vd okInd7)
      (addInductBudget (InBound := InBound7) bud vd okInd7) (vd.addInduct env) :=
    .induct step.hwfb7 hstd
  exact ⟨⟨hMeta'.wf7, SfMetaIndState7.to_trEnvCastB7 hMeta', envFreshAligned_addInduct S.fresh hadd,
      hMeta', step.hGEnv'⟩, hStep7, VInductDecl.le_addInduct step.hwfb7.wf⟩

/-! ## 3. Headroom-7 Loop Outcome & Invariant (`DeclAddOutcomeCastB7`, `SfDeclLoopInvCastB7`) -/

/-- Headroom-7 (`WFStd3CastB7 ∧ TrEnvCastB7 ∧ EnvFreshAligned ∧ SfMetaIndState7 ∧ GEnvInv`)
single-declaration semantic outcome across all `7/7` `LkDecl` kinds! -/
@[expose] def DeclAddOutcomeCastB7
    (GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop)
    (budSub bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (decl : LkDecl)
    (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
    (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop) : Prop :=
  WFStd3CastB7 budSub' bud' env' oc' ∧
  TrEnvCastB7 budSub' bud' env' oc' lkenv' ∧
  EnvFreshAligned lkenv' env' ∧
  (∃ Msem', SfMetaIndState7 budSub' bud' env' oc' lkenv' Msem') ∧
  GEnvInv budSub' bud' env' oc' lkenv' ∧
  env.LE env' ∧
  match decl with
  | .axDecl av =>
      oc' = oc ∧ av.isUnsafe = false ∧ av.toConstantVal.levelParams.Nodup ∧
      lkenv.addConst (.axInfo av) = some lkenv' ∧
      ∃ ty', TrExprS env lkenv av.toConstantVal.levelParams .empty av.toConstantVal.type ty' ∧
        AddDeclCastB7 budSub bud env oc
          (.ax (lkNameToVName av.toConstantVal.name) av.toConstantVal.levelParams.length ty')
          budSub' bud' env'
  | .defnDecl dv =>
      oc' = oc ∧ dv.safety = .safeDef ∧ dv.toConstantVal.levelParams.Nodup ∧
      lkenv.addConst (.defnInfo dv) = some lkenv' ∧
      ∃ ty' val',
        TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.toConstantVal.type ty' ∧
        TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val' ∧
        AddDeclCastB7 budSub bud env oc
          (.defn (lkNameToVName dv.toConstantVal.name) dv.toConstantVal.levelParams.length ty' val')
          budSub' bud' env'
  | .thmDecl tv =>
      oc' = oc ∧ tv.toConstantVal.levelParams.Nodup ∧
      lkenv.addConst (.thmInfo tv) = some lkenv' ∧
      ∃ ty' val',
        TrExprS env lkenv tv.toConstantVal.levelParams .empty tv.toConstantVal.type ty' ∧
        TrExprS env lkenv tv.toConstantVal.levelParams .empty tv.value val' ∧
        AddDeclCastB7 budSub bud env oc
          (.thm (lkNameToVName tv.toConstantVal.name) tv.toConstantVal.levelParams.length ty' val')
          budSub' bud' env'
  | .opaqueDecl ov =>
      oc' = oc ∧ ov.isUnsafe = false ∧ ov.toConstantVal.levelParams.Nodup ∧
      lkenv.addConst (.opaqueInfo ov) = some lkenv' ∧
      ∃ ty' val',
        TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.toConstantVal.type ty' ∧
        TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.value val' ∧
        AddDeclCastB7 budSub bud env oc
          (.defn (lkNameToVName ov.toConstantVal.name) ov.toConstantVal.levelParams.length ty' val')
          budSub' bud' env'
  | .quotDecl =>
      (lkenv.quotInit = true ∧ lkenv' = lkenv ∧ env' = env ∧
        budSub' = budSub ∧ bud' = bud ∧ oc' = oc) ∨
      (lkenv.quotInit = false ∧ oc' = oc ∧ AddQuot lkenv env lkenv' env' ∧
        AddDeclCastB7 budSub bud env oc .quot budSub' bud' env')
  | .mutualDefnDecl _ => False
  | .inductDecl lps np tys _ =>
      ∃ vd : VInductDecl,
        oc' = (fun I np ni nf nrecs curIdx =>
          oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct vd) I np ni nf nrecs curIdx) ∧
        AddInduct lkenv env lps np tys false lkenv' env' ∧
        AddDeclCastB7 budSub bud env oc (.induct vd) budSub' bud' env'

/-- **Headroom-7 Threaded Loop Invariant (`SfDeclLoopInvCastB7`)**:
exact headroom-7 lift of `SfDeclLoopInvCastB` threading
`WFStd3CastB7 ∧ TrEnvCastB7 ∧ EnvFreshAligned ∧ (∃ Msem, SfMetaIndState7) ∧ GEnvInv`
alongside `Spec.VEnv.empty.LE env`, `LkLiveHeapInv`, and `SfLiveEnvMem`! -/
@[expose] def SfDeclLoopInvCastB7
    (GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop)
    (rt envPtr : BitVec 64)
    (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (env : Spec.VEnv) (H : LkHeapMap) (m : Mem 64) : Prop :=
  WFStd3CastB7 budSub bud env oc ∧
  TrEnvCastB7 budSub bud env oc lkenv ∧
  EnvFreshAligned lkenv env ∧
  (∃ Msem, SfMetaIndState7 budSub bud env oc lkenv Msem) ∧
  GEnvInv budSub bud env oc lkenv ∧
  Spec.VEnv.empty.LE env ∧
  LkLiveHeapInv rt H m ∧
  SfLiveEnvMem (lkConcreteHeapDen rt) H envPtr lkenv m

theorem sfDeclLoopInvCastB7_empty
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {rt envPtr : BitVec 64} {H : LkHeapMap} {F : Mem 64 → Prop} {m0 : Mem 64}
    (hG0 : GEnvInv VBudget.empty VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False) {})
    (hm0 : (LkLiveHeapInvCore rt H ⋆ lkEnvLiveMem H envPtr {} ⋆ F) m0) :
    SfDeclLoopInvCastB7 GEnvInv rt envPtr VBudget.empty VBudget.empty
      (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty H m0 := by
  have hlive : SfLiveEnvMem (lkConcreteHeapDen rt) H envPtr {} m0 := ⟨F, hm0⟩
  have hS0 := sfLoop7State_empty hG0
  exact ⟨hS0.wf7, hS0.tr7, hS0.fresh, ⟨_, hS0.meta7⟩, hS0.genv, Spec.VEnv.le_refl _,
    sfLiveEnvMem_to_heapInv hlive, hlive⟩

theorem sfDeclLoopInvCastB7_consistent
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {rt envPtr : BitVec 64} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H : LkHeapMap} {m : Mem 64}
    (h : SfDeclLoopInvCastB7 GEnvInv rt envPtr budSub bud oc lkenv env H m)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ¬ ∃ t, HasTypeCastB InBound8 bud env oc 0 (fun _ => 0) [] t (.const stdFalseName []) :=
  wfStd3CastB7_consistent h.1 hFalse

theorem sfDeclLoopInvCastB7_to_castB8
    {GEnvInv : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop}
    {rt envPtr : BitVec 64} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H : LkHeapMap} {m : Mem 64}
    (h : SfDeclLoopInvCastB7 GEnvInv rt envPtr budSub bud oc lkenv env H m) :
    ∃ budSub8 bud8 : VBudget,
      budSub.LE budSub8 ∧ bud.LE bud8 ∧
      SfDeclLoopInvCastB rt envPtr budSub8 bud8 oc lkenv env H m := by
  obtain ⟨budSub8, bud8, hSubLE, hBudLE, htr8⟩ := trEnvCastB7_to_trEnvCastB8 h.2.1
  exact ⟨budSub8, bud8, hSubLE, hBudLE,
    ⟨htr8.wf_cast, htr8, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩⟩

/-! ## 4. Parametric Freeing-Safe `lkSfAdAddInductiveSpec` Walker & `AddIndFaithfulB7` -/

/-- General Phase-1 inductive soundness contract parametric in an arbitrary `PostInd : LkEnv → Prop`
so BOTH `#63`'s `AddIndFaithfulB` (`InductWFB InBound8`) AND direct headroom-7 `AddIndFaithfulB7`
(`InductWFB InBound7`) flow through populated-cache `lkSfAdAddInductiveSpec` without loss! -/
structure AddIndFaithfulP (S_addInd : Spec [i64, i64, i64, i64, i64] [i32])
    (den : Env.InductiveCicBridge.LkHeapDen) (DenIndDecl : Mem 64 → BitVec 64 → Prop)
    (env : Spec.VEnv) (lkenv : LkEnv)
    (rt pool envPtr declPtr indOpsPtr : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType)
    (PostInd : LkEnv → Prop) : Prop where
  ind_step_p :
    ∀ {m : Mem 64} {Q : Post [i32]},
      den.denEnv m envPtr lkenv →
      DenIndDecl m declPtr →
      lkInductPhase1NonNested tys = true →
      LkInductHookSafe lkenv env lps np tys →
      S_addInd (rt, pool, envPtr, declPtr, indOpsPtr, ()) m Q (fun _ _ _ _ => False) →
      S_addInd (rt, pool, envPtr, declPtr, indOpsPtr, ()) m
        (fun (irc, ()) m' =>
          Q (irc, ()) m' ∧
          (irc = 0#32 → ∃ lkenv' : LkEnv, den.denEnv m' envPtr lkenv' ∧ PostInd lkenv'))
        (fun _ _ _ _ => False)

/-- Direct headroom-7 (`InductWFB InBound7`, `uElim ≤ 7`) counterpart of `AddIndFaithfulB`. -/
structure AddIndFaithfulB7 (bud : VBudget) (S_addInd : Spec [i64, i64, i64, i64, i64] [i32])
    (den : Env.InductiveCicBridge.LkHeapDen) (DenIndDecl : Mem 64 → BitVec 64 → Prop)
    (env : Spec.VEnv) (lkenv : LkEnv)
    (rt pool envPtr declPtr indOpsPtr : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType) : Prop where
  ind_step_b7 :
    ∀ {m : Mem 64} {Q : Post [i32]},
      den.denEnv m envPtr lkenv →
      DenIndDecl m declPtr →
      lkInductPhase1NonNested tys = true →
      LkInductHookSafe lkenv env lps np tys →
      S_addInd (rt, pool, envPtr, declPtr, indOpsPtr, ()) m Q (fun _ _ _ _ => False) →
      S_addInd (rt, pool, envPtr, declPtr, indOpsPtr, ()) m
        (fun (irc, ()) m' =>
          Q (irc, ()) m' ∧
          (irc = 0#32 →
            ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
              den.denEnv m' envPtr lkenv' ∧
              AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
              AddInductDomainClosed lkenv lkenv' tys ∧
              InductWFB InBound7 bud env vd okInd ∧
              RespectsStdHooks (.induct vd)))
        (fun _ _ _ _ => False)

/-- Every direct headroom-7 `AddIndFaithfulB7` embeds monotonically into `#63`'s `AddIndFaithfulB`.
-/
theorem addIndFaithfulB7_to_addIndFaithfulB {bud : VBudget}
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    {den : Env.InductiveCicBridge.LkHeapDen} {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr indOpsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hMono : SpecMono S_addInd)
    (h7 : AddIndFaithfulB7 bud S_addInd den DenIndDecl env lkenv rt pool envPtr declPtr indOpsPtr
      lps np tys) :
    AddIndFaithfulB bud S_addInd den DenIndDecl env lkenv rt pool envPtr declPtr indOpsPtr
      lps np tys where
  ind_step_b := fun hDen hDecl hNN hHook hPre =>
    hMono _ _ _ _ _ _ (h7.ind_step_b7 hDen hDecl hNN hHook hPre) fun ⟨irc, ⟨⟩⟩ m' ⟨hq, hok⟩ =>
      ⟨hq, fun h0 => by
        obtain ⟨lkenv', vd, okInd, hD', hA, hDom, hW7, hSh⟩ := hok h0
        exact ⟨lkenv', vd, okInd, hD', hA, hDom,
          inductWFB_mono_inBound_bud (fun _ => inBound7_to_inBound8)
            ⟨fun _ _ h => h, fun _ _ h => h⟩ hW7, hSh⟩⟩

theorem addIndFaithfulB7_to_P {bud : VBudget}
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    {den : Env.InductiveCicBridge.LkHeapDen} {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr indOpsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hMono : SpecMono S_addInd)
    (h7 : AddIndFaithfulB7 bud S_addInd den DenIndDecl env lkenv rt pool envPtr declPtr indOpsPtr
      lps np tys) :
    AddIndFaithfulP S_addInd den DenIndDecl env lkenv rt pool envPtr declPtr indOpsPtr
      lps np tys (fun lkenv' =>
        ∃ (vd : VInductDecl) (okInd : List Nat → Prop),
          AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
          AddInductDomainClosed lkenv lkenv' tys ∧
          InductWFB InBound7 bud env vd okInd ∧
          RespectsStdHooks (.induct vd)) where
  ind_step_p := fun hDen hDecl hNN hHook hPre =>
    hMono _ _ _ _ _ _ (h7.ind_step_b7 hDen hDecl hNN hHook hPre) fun ⟨irc, ⟨⟩⟩ m' ⟨hq, hok⟩ =>
      ⟨hq, fun h0 => by
        obtain ⟨lkenv', vd, okInd, hD', hA, hDom, hW7, hSh⟩ := hok h0
        exact ⟨lkenv', hD', vd, okInd, hA, hDom, hW7, hSh⟩⟩

theorem addIndFaithfulB_to_P {bud : VBudget}
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    {den : Env.InductiveCicBridge.LkHeapDen} {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr indOpsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hMono : SpecMono S_addInd)
    (h8 : AddIndFaithfulB bud S_addInd den DenIndDecl env lkenv rt pool envPtr declPtr indOpsPtr
      lps np tys) :
    AddIndFaithfulP S_addInd den DenIndDecl env lkenv rt pool envPtr declPtr indOpsPtr
      lps np tys (fun lkenv' =>
        ∃ (vd : VInductDecl) (okInd : List Nat → Prop),
          AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
          AddInductDomainClosed lkenv lkenv' tys ∧
          InductWFB InBound8 bud env vd okInd ∧
          RespectsStdHooks (.induct vd)) where
  ind_step_p := fun hDen hDecl hNN hHook hPre =>
    hMono _ _ _ _ _ _ (h8.ind_step_b hDen hDecl hNN hHook hPre) fun ⟨irc, ⟨⟩⟩ m' ⟨hq, hok⟩ =>
      ⟨hq, fun h0 => by
        obtain ⟨lkenv', vd, okInd, hD', hA, hDom, hW8, hSh⟩ := hok h0
        exact ⟨lkenv', hD', vd, okInd, hA, hDom, hW8, hSh⟩⟩

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 isDefEqB_mono_inBound_bud
#assert_std3 inductWFB_mono_inBound_bud
#assert_std3 addInductBudget_le_mono_78
#assert_std3 TrEnvCastB7
#assert_std3 trEnvCastB7_empty
#assert_std3 SfMetaIndState7.to_trEnvCastB7
#assert_std3 trEnvCastB7_to_trEnvCastB8
#assert_std3 trEnvCastB7_addInduct_pres
#assert_std3 SfGEnvCrNormCore
#assert_std3 sfGEnvCrNormCore_empty
#assert_std3 sfGEnvCrNormCore_to_cr_bundle
#assert_std3 SfLoop7State
#assert_std3 sfLoop7State_empty
#assert_std3 SfLoop7State.consistent
#assert_std3 SfLoop7State.pi_spine_bound
#assert_std3 SfLoop7State.to_trEnvCastB8
#assert_std3 SfIndLoop7MetaStep
#assert_std3 SfIndLoop7StepOracle
#assert_std3 SfIndLoop7StepOracle7
#assert_std3 sfLoop7State_step_induct
#assert_std3 DeclAddOutcomeCastB7
#assert_std3 SfDeclLoopInvCastB7
#assert_std3 sfDeclLoopInvCastB7_empty
#assert_std3 sfDeclLoopInvCastB7_consistent
#assert_std3 sfDeclLoopInvCastB7_to_castB8
#assert_std3 AddIndFaithfulP
#assert_std3 AddIndFaithfulB7
#assert_std3 addIndFaithfulB7_to_addIndFaithfulB
#assert_std3 addIndFaithfulB7_to_P
#assert_std3 addIndFaithfulB_to_P

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Base
