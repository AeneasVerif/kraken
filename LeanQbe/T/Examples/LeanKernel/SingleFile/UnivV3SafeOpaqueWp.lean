/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAddDeclBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAddDeclHelpers
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndDecl
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpOps
import LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
import LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
import LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridgeCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
/-!
# V3 Safe Typechecked `LK_DECL_OPAQUE` Total-Safety & Soundness (`SingleFile/UnivV3SafeOpaqueWp`)
Arch-free (`0` ISA imports, `framecalc.check`, `autoImplicit false`, `XPost := False`, `<= std3`,
`100%` `#assert_std3`): safe opaque gate (`M = 0`), non-unfolding soundness, V2 total safety, WP.
-/
set_option autoImplicit false
set_option framecalc.check true
namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3SafeOpaqueWp
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab Kernel KernelV2 Wp
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Core.Abstract Core.Spec Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsDecl Env.ProofsEnv Env.ProofsUpstreamBase Env.AddDecl
open Env.QuotProofs hiding SpecMono wp_call_m
open Env.AddDeclProofs Env.InductiveNestedWp2 Env.AddDeclFullCert Env.InductiveCicBridge
open Env.DeclCicBridge Env.Std3CleanCacheC0 TypeChecker.EngineWpFullCic
open TypeChecker.EngineWpState hiding lkCps
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency UnivDecodeSpec UnivDecodeHelpersWp
open UnivHeapDen hiding LkHeapDen
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivArenaTotalSafetyWpBase UnivTcCicRuntimeWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeEnvBase UnivDeclStepTotalSafeEnv
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeAddDeclBase UnivDeclStepTotalSafeAddDeclHelpers
open UnivTcFullCicBase UnivTcFullCicCastEnv UnivGEnvIndBase UnivGEnvIndSound UnivGEnvIndDecl
open UnivV2Std3GateWpBase UnivV2Std3GateWpSc UnivV2Std3GateWpTop
#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m => let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then throwError "UnivV3SafeOpaqueWp leaked arch imports: {arch.toList}"
public section
/-! ## 1. Safe Opaque Policy (`LkSafeOpaqueOk`, `LkDeclStd3GateV3Ok`) & Bridges -/

/-- Safe opaque predicate: `isUnsafe = false`, non-`Quot*`/non-hook name, depth-bounded `M = 0`. -/
@[expose] def LkSafeOpaqueOk (maxDepth : Nat) (ov : LkOpaqueVal) : Prop :=
  ov.isUnsafe = false ∧ LkNameNotStdQuot ov.toConstantVal.name ∧
  ov.toConstantVal.name ≠ lkStrName1 "Eq" ∧ ov.toConstantVal.name ≠ lkStrName1 "Iff" ∧
  ov.toConstantVal.name ≠ lkStrName1 "Nonempty" ∧ ov.toConstantVal.name ≠ lkStrName1 "False" ∧
  LkDeclGuardOk maxDepth (.opaqueDecl ov)
/-- V3 canonical-environment gate extending `LkDeclStd3GateOk` with safe `LK_DECL_OPAQUE`. -/
@[expose] def LkDeclStd3GateV3Ok (maxDepth : Nat) (H : LkHeapMap) (envD : LkDecodeEnvData) :
    LkDecl → Prop
  | .opaqueDecl ov => LkSafeOpaqueOk maxDepth ov
  | d => LkDeclStd3GateOk H envD d
/-- Safe opaques satisfy `M = 0` (`lkMDataDepth = 0`, `LkExprEmptyMData`) on type and value. -/
theorem lkSafeOpaqueOk_no_mdata {maxDepth : Nat} {ov : LkOpaqueVal}
    (h : LkSafeOpaqueOk maxDepth ov) :
    lkMDataDepth ov.toConstantVal.type = 0 ∧ LkExprEmptyMData ov.toConstantVal.type ∧
    lkMDataDepth ov.value = 0 ∧ LkExprEmptyMData ov.value :=
  let hG := h.2.2.2.2.2.2
  ⟨lkExprGuardOk_mdata_zero hG.2.1.2.2, lkExprGuardOk_empty_mdata hG.2.1.2.2,
   lkExprGuardOk_mdata_zero hG.2.2, lkExprGuardOk_empty_mdata hG.2.2⟩
private theorem lkSafeOpaqueOk_respects_single {maxDepth : Nat} {ov : LkOpaqueVal} {d : VDecl}
    (h : LkSafeOpaqueOk maxDepth ov)
    (hNm : declDeclaredNames d = [lkNameToVName ov.toConstantVal.name]) : RespectsStdHooks d := by
  obtain ⟨_, hNQ, hEq, hIff, hNe, hF, _⟩ := h; obtain ⟨hQ, hMk, _⟩ := lkNameNotStdQuot_to_vName hNQ
  have neV : ∀ s, ov.toConstantVal.name ≠ lkStrName1 s →
      lkNameToVName ov.toConstantVal.name ≠ VName.mkStr1 s :=
    fun s hne heq => hne (lkNameToVName_inj (heq.trans (lkNameToVName_lkStrName1 s).symm))
  have go : ∀ {P : Prop} (x : VName), lkNameToVName ov.toConstantVal.name ≠ x →
      x ∈ declDeclaredNames d → P :=
    fun _ hne hm => absurd (List.mem_singleton.mp (hNm ▸ hm)).symm hne
  exact ⟨go _ (neV "Eq" hEq), go _ (neV "Iff" hIff), go _ (neV "Nonempty" hNe),
    go _ hQ, go _ hMk, go _ (neV "False" hF)⟩
/-- Non-`Quot*`/non-hook safe opaques respect all standard hooks as non-unfolding `.thm` decls. -/
theorem lkSafeOpaqueOk_respectsStdHooks_thm {maxDepth : Nat} {ov : LkOpaqueVal}
    (h : LkSafeOpaqueOk maxDepth ov) (ty' val' : VExpr) :
    RespectsStdHooks (.thm (lkNameToVName ov.toConstantVal.name)
      ov.toConstantVal.levelParams.length ty' val') := lkSafeOpaqueOk_respects_single h rfl
/-- Non-`Quot*`/non-hook safe opaques satisfy `RespectsStdHooks (.defn ...)` (`Std3DeclPolicy`). -/
theorem lkSafeOpaqueOk_respectsStdHooks_defn {maxDepth : Nat} {ov : LkOpaqueVal}
    (h : LkSafeOpaqueOk maxDepth ov) (ty' val' : VExpr) :
    RespectsStdHooks (.defn (lkNameToVName ov.toConstantVal.name)
      ov.toConstantVal.levelParams.length ty' val') := lkSafeOpaqueOk_respects_single h rfl
/-- `LkSafeOpaqueOk` directly discharges `Std3DeclPolicy env lkenv (.opaqueDecl ov)`. -/
theorem lkSafeOpaqueOk_implies_std3DeclPolicy {maxDepth : Nat} {env : Spec.VEnv} {lkenv : LkEnv}
    {ov : LkOpaqueVal} (h : LkSafeOpaqueOk maxDepth ov) :
    Std3DeclPolicy env lkenv (.opaqueDecl ov) := ⟨h.1, lkSafeOpaqueOk_respectsStdHooks_defn h⟩
/-- `LkDeclStd3GateV3Ok` rejects unsafe opaques, `Quot*` opaques, mutual/unsafe defns/inductives. -/
theorem lkDeclStd3GateV3Ok_rejects_unsafe {maxDepth : Nat} {H : LkHeapMap}
    {envD : LkDecodeEnvData} :
    (∀ ov, ov.isUnsafe = true → ¬ LkDeclStd3GateV3Ok maxDepth H envD (.opaqueDecl ov)) ∧
    (∀ ov, ¬ LkNameNotStdQuot ov.toConstantVal.name →
      ¬ LkDeclStd3GateV3Ok maxDepth H envD (.opaqueDecl ov)) ∧
    (∀ vs, ¬ LkDeclStd3GateV3Ok maxDepth H envD (.mutualDefnDecl vs)) ∧
    (∀ dv, dv.safety ≠ .safeDef → ¬ LkDeclStd3GateV3Ok maxDepth H envD (.defnDecl dv)) ∧
    (∀ lps np tys, ¬ LkDeclStd3GateV3Ok maxDepth H envD (.inductDecl lps np tys true)) :=
  let hR := lkDeclStd3GateOk_rejects_unsafe (H := H) (envD := envD)
  ⟨(fun _ hu h => by dsimp only [LkDeclStd3GateV3Ok, LkSafeOpaqueOk] at h; rw [hu] at h; cases h.1),
   fun _ hq h => hq h.2.1, hR.2.1, hR.2.2.1, hR.2.2.2⟩
/-! ## 2. Exact Non-Unfolding Semantic Soundness (`WFStd3CastB`, `EnvModel`, `GEnvIndState`) -/
/-- Exact budget extension for a fresh non-unfolding opaque constant (defeq budget unchanged). -/
@[expose] def budSafeOpaque (bud : VBudget) (nm : VName) (okVal : List Nat → Prop) : VBudget where
  okConst := fun c us => if c = nm then okVal us else bud.okConst c us
  okDefEq := bud.okDefEq
/-- Non-unfolding `AddDeclCastB` step for a safe opaque (`env.addConstRaw`, 0 delta defeqs). -/
theorem addDeclCastB_safeOpaque {InBound : Nat → Prop} {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {nm : VName} {uv : Nat} {ty' val' : VExpr}
    {okVal : List Nat → Prop}
    (hSubLE : budSub.okConst = bud.okConst ∧ ∀ df us, budSub.okDefEq df us → bud.okDefEq df us)
    (hFreshV : env.constants nm = none) (hHooks : RespectsStdHooks (.thm nm uv ty' val'))
    (hTyWf : ty'.WF uv 0) (hValWf : val'.WF uv 0)
    (hTyUses : ty'.hasConst (fun n => (env.constants n).isNone) = false)
    (hValUses : val'.hasConst (fun n => (env.constants n).isNone) = false)
    (hValB : ∀ us, us.length = uv → okVal us →
      HasTypeCastB InBound bud env oc uv (fun i => us.getD i 0) [] val' ty') :
    AddDeclCastB InBound budSub bud env oc (.thm nm uv ty' val')
      (budSafeOpaque budSub nm okVal) (budSafeOpaque bud nm okVal)
      (env.addConstRaw nm ⟨uv, ty'⟩) :=
  .thm hFreshV hHooks hTyWf hValWf hTyUses hValUses
    (by funext c us; simp only [budSafeOpaque, hSubLE.1]) hSubLE.2
    (fun c us hne hok => by dsimp only [budSafeOpaque] at hok; rwa [ite_eq_right hne] at hok)
    (fun _ _ hok => hok) (fun _ _ hok => hok)
    (fun us hlen hok => hValB us hlen (by dsimp only [budSafeOpaque] at hok; simpa using hok))
private theorem envFreshAligned_addOpaque_so {lkenv lkenv' : LkEnv} {env : Spec.VEnv}
    {ov : LkOpaqueVal} {ty' : VExpr}
    (hal : EnvFreshAligned lkenv env) (hadd : lkenv.addConst (.opaqueInfo ov) = some lkenv') :
    EnvFreshAligned lkenv' (env.addConstRaw (lkNameToVName ov.toConstantVal.name)
      ⟨ov.toConstantVal.levelParams.length, ty'⟩) := fun nm hf => by
  obtain ⟨_, _, _, hNew, hPres, _⟩ := lkEnv_addConst_props hadd
  have hne : nm ≠ ov.toConstantVal.name := fun heq => by
    subst heq; simp only [LkConstInfo.name, LkConstInfo.toConstantVal] at hNew; simp [hNew] at hf
  have hOld : lkenv.find? nm = none := by
    cases h0 : lkenv.find? nm with | none => rfl | some ci => rw [hPres nm ci h0] at hf; cases hf
  dsimp only [Spec.VEnv.addConstRaw]; rw [ite_eq_right (fun h => hne (lkNameToVName_inj h))]
  exact hal nm hOld
/-- **Pure Semantic Soundness & `Sort 0..8` Consistency for Safe `LK_DECL_OPAQUE`**. -/
theorem wfStd3CastB_addSafeOpaque {maxDepth : Nat} {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenv' : LkEnv} {ov : LkOpaqueVal}
    {ty' val' : VExpr} {okVal : List Nat → Prop}
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv) (hal : EnvFreshAligned lkenv env)
    (hSafe : LkSafeOpaqueOk maxDepth ov) (hadd : lkenv.addConst (.opaqueInfo ov) = some lkenv')
    (hnd : ov.toConstantVal.levelParams.Nodup)
    (htrTy : TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.toConstantVal.type ty')
    (hTyWf : ty'.WF ov.toConstantVal.levelParams.length 0)
    (hValWf : val'.WF ov.toConstantVal.levelParams.length 0)
    (hTyUses : ty'.hasConst (fun n => (env.constants n).isNone) = false)
    (hValUses : val'.hasConst (fun n => (env.constants n).isNone) = false)
    (hValB : ∀ us, us.length = ov.toConstantVal.levelParams.length → okVal us →
      HasTypeCastB (fun k => k ≤ 8) bud env oc ov.toConstantVal.levelParams.length
        (fun i => us.getD i 0) [] val' ty') :
    let nm := lkNameToVName ov.toConstantVal.name; let uv := ov.toConstantVal.levelParams.length
    let env' := env.addConstRaw nm ⟨uv, ty'⟩
    let budSub' := budSafeOpaque budSub nm okVal; let bud' := budSafeOpaque bud nm okVal
    AddDeclCastB (fun k => k ≤ 8) budSub bud env oc (.thm nm uv ty' val') budSub' bud' env' ∧
    WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc ∧
    TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc lkenv' ∧ EnvFreshAligned lkenv' env' ∧
    (∃ M', EnvModel boundedHierarchy8 bud' env' M') ∧
    (env.constants stdFalseName = some ⟨0, .sort .zero⟩ →
      ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc 0 (fun _ => 0) [] t
        (.const stdFalseName [])) := by
  obtain ⟨hFresh, _⟩ := lkEnv_addConst_props hadd
  have hStep := addDeclCastB_safeOpaque htr.wf_cast.sub_le
    (hal _ (by simpa [LkConstInfo.name, LkConstInfo.toConstantVal] using hFresh))
    (lkSafeOpaqueOk_respectsStdHooks_thm hSafe ty' val') hTyWf hValWf hTyUses hValUses hValB
  have hoc : (fun I np ni nf nrecs curIdx => oc I np ni nf nrecs curIdx ∨
      DeclOneCtorField (.thm (lkNameToVName ov.toConstantVal.name)
        ov.toConstantVal.levelParams.length ty' val') I np ni nf nrecs curIdx) = oc := by
    funext _ _ _ _ _ _; exact propext ⟨fun h => h.elim id (fun hc => by cases hc), Or.inl⟩
  have hwf' : WFStd3CastB (fun k => k ≤ 8) _ _ _ oc := hoc ▸ WFStd3CastB.decl htr.wf_cast hStep
  have htr' := trEnvCastB_addConst_cic htr hwf' hStep.le hadd hnd htrTy
    (by simp [Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
    (fun _ hc => by cases hc)
  obtain ⟨_, _, _, M', hM', _⟩ := wfStd3CastB_model_exists_cast boundedHierarchy8 hwf'
  exact ⟨hStep, hwf', htr', envFreshAligned_addOpaque_so hal hadd, ⟨M', hM'⟩,
    fun hF => wfStd3CastB_consistent_bounded hwf' (hStep.le.1 _ _ hF)⟩
/-- **Direct `Spec/ModelQuot.lean: envModel_addThmOrOpaq` Bridge for Safe `LK_DECL_OPAQUE`**. -/
theorem envModel_addSafeOpaque_sound {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {maxDepth : Nat} {bud bud' : VBudget} {env : Spec.VEnv} {M : ConstInterp H}
    {ov : LkOpaqueVal} {ty' val' : VExpr}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hSafe : LkSafeOpaqueOk maxDepth ov)
    (hFresh : env.constants (lkNameToVName ov.toConstantVal.name) = none)
    (hbudC : ∀ c us, c ≠ lkNameToVName ov.toConstantVal.name → bud'.okConst c us → bud.okConst c us)
    (hbudD : ∀ df us, bud'.okDefEq df us → bud.okDefEq df us)
    (hTyWf : ty'.WF ov.toConstantVal.levelParams.length 0)
    (hTyUses : ty'.hasConst (fun n => (env.constants n).isNone) = false)
    (hValTy : ∀ us, us.length = ov.toConstantVal.levelParams.length →
      bud'.okConst (lkNameToVName ov.toConstantVal.name) us →
      HasTypeB InBound bud env ov.toConstantVal.levelParams.length
        (fun i => us.getD i 0) [] val' ty') :
    let nm := lkNameToVName ov.toConstantVal.name; let uv := ov.toConstantVal.levelParams.length
    let env' := env.addConstRaw nm ⟨uv, ty'⟩
    let M' := M.update nm (fun us => evalExpr H M (fun i => us.getD i 0) [] val')
    EnvModel H bud' env' M' ∧ RespectsStdHooks (.thm nm uv ty' val') ∧
    (env.constants stdFalseName = some ⟨0, .sort .zero⟩ → M.val stdFalseName [] = H.propFalse →
      ¬ ∃ t, HasTypeB InBound bud' env' 0 (fun _ => 0) [] t (.const stdFalseName [])) := by
  have hM' := envModel_addThmOrOpaq hcl huses hM hFresh hbudC hbudD hTyUses hValTy
  refine ⟨hM', lkSafeOpaqueOk_respectsStdHooks_thm hSafe ty' val', fun hF hCanF ⟨t, ht⟩ => ?_⟩
  have hNeF : stdFalseName ≠ lkNameToVName ov.toConstantVal.name :=
    fun h => by simp [h, hFresh] at hF
  have hsd := ht.sound (⟨fun c ci hc => by
      dsimp only [Spec.VEnv.addConstRaw] at hc; split at hc
      · cases hc; exact hTyWf
      · exact hcl.1 c ci hc, hcl.2⟩ : (env.addConstRaw _ _).Closed) hM' .nil
  have hMem := hsd.2.1.sEq_mem_left hsd.2.2
  simp only [evalExpr, List.map, ConstInterp.update, hNeF, ↓reduceIte, hCanF,
    SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at hMem
  exact H.not_mem_empty _ hMem
/-- **Direct `UnivGEnvIndDecl.lean: gEnvIndState_addOpaque` Bridge for Safe `LK_DECL_OPAQUE`**. -/
theorem gEnvIndState_addSafeOpaque_sound {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {maxDepth : Nat} {bud bud' : VBudget} {env : Spec.VEnv} (S : GEnvIndState H bud env)
    {ov : LkOpaqueVal} {ty' val' : VExpr} (hSafe : LkSafeOpaqueOk maxDepth ov)
    (hFresh : env.constants (lkNameToVName ov.toConstantVal.name) = none)
    (hTyWf : ty'.WF ov.toConstantVal.levelParams.length 0)
    (hValWf : val'.WF ov.toConstantVal.levelParams.length 0)
    (hTyUses : ty'.hasConst (fun n => (env.constants n).isNone) = false)
    (hValUses : val'.hasConst (fun n => (env.constants n).isNone) = false)
    (hNotIndTy : ∀ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
      (decl.types[d]'hd).name = lkNameToVName ov.toConstantVal.name →
      ty' ≠ decl.indTypeExpr (decl.types[d]'hd))
    (hBudOldC : ∀ c ci us, env.constants c = some ci → (bud'.okConst c us ↔ bud.okConst c us))
    (hBudOldD : ∀ df us, env.defeqs df → (bud'.okDefEq df us ↔ bud.okDefEq df us))
    (hValTy : ∀ us, us.length = ov.toConstantVal.levelParams.length →
      bud'.okConst (lkNameToVName ov.toConstantVal.name) us →
      HasTypeB InBound bud env ov.toConstantVal.levelParams.length
        (fun i => us.getD i 0) [] val' ty')
    (hTySort : ∀ us, us.length = ov.toConstantVal.levelParams.length →
      bud'.okConst (lkNameToVName ov.toConstantVal.name) us →
      ∃ u, u.WF ov.toConstantVal.levelParams.length ∧ InBound (u.eval (fun i => us.getD i 0)) ∧
        HasTypeSynB InBound bud env ov.toConstantVal.levelParams.length
          (fun i => us.getD i 0) [] ty' (.sort u)) :
    let nm := lkNameToVName ov.toConstantVal.name; let uv := ov.toConstantVal.levelParams.length
    let env' := env.addConstRaw nm ⟨uv, ty'⟩
    Nonempty (GEnvIndState H bud' env') ∧
    (∀ M : ConstInterp H, EnvModel H bud env M →
      (∀ c us, c ≠ nm → bud'.okConst c us → bud.okConst c us) →
      (∀ df us, bud'.okDefEq df us → bud.okDefEq df us) →
      EnvModel H bud' env'
        (M.update nm (fun us => evalExpr H M (fun i => us.getD i 0) [] val')) ∧
      (env.constants stdFalseName = some ⟨0, .sort .zero⟩ → M.val stdFalseName [] = H.propFalse →
        ¬ ∃ t, HasTypeB InBound bud' env' 0 (fun _ => 0) [] t (.const stdFalseName []))) :=
  ⟨⟨gEnvIndState_addOpaque S hFresh (lkNameNotStdQuot_to_vName hSafe.2.1).1 hTyWf hValWf
    hTyUses hValUses hNotIndTy hBudOldC hBudOldD hValTy hTySort⟩, fun _ hM hbudC hbudD =>
    let ⟨hM', _, hC⟩ := envModel_addSafeOpaque_sound S.closed S.uses_only hM hSafe hFresh
      hbudC hbudD hTyWf hTyUses hValTy; ⟨hM', hC⟩⟩
/-! ## 3. Compiled V2 Callback WPs & Safe `LK_DECL_OPAQUE` Total Memory Safety -/
/-- Direct FrameCalc WP for compiled `lk_sf_v2_ad_check` (`KernelV2`). -/
theorem lk_sf_v2_ad_check_wp_so (Γ : Env) {S_alloc : Spec [i64, i64, i64, i32] [i64]}
    {S_op : Spec [i64, i64, i64] [i64]} {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free)
    (hAlloc : Γ.Has "lk_sf_v2_alloc_tc" S_alloc) (hOp : Γ.Has "lk_tc_check" S_op)
    (hMap : Γ.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hFree : Γ.Has "lk_sf_v2_free_tc" S_free) :
    ∀ xs m Q X, lkSfAdExprCbSpec S_alloc S_op S_free 13#32 xs m Q X →
      Func.wp Γ lk_sf_v2_ad_check.body xs m Q X := by
  dsimp [lk_sf_v2_ad_check]; rintro ⟨ctx, env, safety, e, lps, outErr, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_v2_ad_check_body; dsimp only [lkSfAdExprCbSpec] at h
  refine wp_call_m hAlloc hAlM h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1; subst htc; dsimp only [sfWriteOptU32] at h1
    by_cases hoe : outErr = 0#64
    · rw [ite_eq_left hoe] at h1; subst hoe; sym => fsteps
    · rw [ite_eq_right hoe] at h1; rcases h1 with ⟨_, _, _, _⟩; sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right htc] at h1; sym => fsteps; ftactic =>
      refine wp_call_m hOp hOpM h1 fun ⟨r, ⟨⟩⟩ m2 ⟨te, _, _, h3⟩ => ?_
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hMap; dsimp only [vals, Arg.val, lkSfTcErrToAdErrSpec]
        let e0 := lkSfTcErrToAdErr te
        change sfWriteOptU32 outErr (if r = 0#64 ∧ e0 = 0#32 then 13#32 else e0) m2 _ at h3
        by_cases hr0 : r = 0#64 <;> first
          | (subst hr0; by_cases he0 : e0 = 0#32 <;>
              simp only [he0, and_self, and_false, ↓reduceIte, sfWriteOptU32] at h3)
          | simp only [hr0, false_and, ↓reduceIte, sfWriteOptU32] at h3
        all_goals
          by_cases hoe : outErr = 0#64
          · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps; ftactic =>
              exact wp_call_m hFree hFrM h3 fun () _ _ => by sym => fsteps
          · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨_, _, _, hk⟩; sym => fsteps; ftactic =>
              rename_i m3 hm3; exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                fun () _ _ => by sym => fsteps
/-- Direct FrameCalc WP for compiled `lk_sf_v2_ad_ensure_sort` (`KernelV2`). -/
theorem lk_sf_v2_ad_ensure_sort_wp_so (Γ : Env) {S_alloc : Spec [i64, i64, i64, i32] [i64]}
    {S_op : Spec [i64, i64, i64] [i64]} {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free)
    (hAlloc : Γ.Has "lk_sf_v2_alloc_tc" S_alloc) (hOp : Γ.Has "lk_tc_ensure_sort" S_op)
    (hMap : Γ.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hFree : Γ.Has "lk_sf_v2_free_tc" S_free) :
    ∀ xs m Q X, lkSfAdExprCbSpec S_alloc S_op S_free 7#32 xs m Q X →
      Func.wp Γ lk_sf_v2_ad_ensure_sort.body xs m Q X := by
  dsimp [lk_sf_v2_ad_ensure_sort]; rintro ⟨ctx, env, safety, e, s, outErr, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_v2_ad_ensure_sort_body; dsimp only [lkSfAdExprCbSpec] at h
  refine wp_call_m hAlloc hAlM h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1; subst htc; dsimp only [sfWriteOptU32] at h1
    by_cases hoe : outErr = 0#64
    · rw [ite_eq_left hoe] at h1; subst hoe; sym => fsteps
    · rw [ite_eq_right hoe] at h1; rcases h1 with ⟨_, _, _, _⟩; sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right htc] at h1; sym => fsteps; ftactic =>
      refine wp_call_m hOp hOpM h1 fun ⟨r, ⟨⟩⟩ m2 ⟨te, _, _, h3⟩ => ?_
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hMap; dsimp only [vals, Arg.val, lkSfTcErrToAdErrSpec]
        let e0 := lkSfTcErrToAdErr te
        change sfWriteOptU32 outErr (if r = 0#64 ∧ e0 = 0#32 then 7#32 else e0) m2 _ at h3
        by_cases hr0 : r = 0#64 <;> first
          | (subst hr0; by_cases he0 : e0 = 0#32 <;>
              simp only [he0, and_self, and_false, ↓reduceIte, sfWriteOptU32] at h3)
          | simp only [hr0, false_and, ↓reduceIte, sfWriteOptU32] at h3
        all_goals
          by_cases hoe : outErr = 0#64
          · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps; ftactic =>
              exact wp_call_m hFree hFrM h3 fun () _ _ => by sym => fsteps
          · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨_, _, _, hk⟩; sym => fsteps; ftactic =>
              rename_i m3 hm3; exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                fun () _ _ => by sym => fsteps
/-- Direct FrameCalc WP for compiled `lk_sf_v2_ad_is_def_eq` (`KernelV2`). -/
theorem lk_sf_v2_ad_is_def_eq_wp_so (Γ : Env) {S_alloc : Spec [i64, i64, i64, i32] [i64]}
    {S_op : Spec [i64, i64, i64] [i32]} {S_free : Spec [i64] []}
    (hAlM : SpecMono S_alloc) (hOpM : SpecMono S_op) (hFrM : SpecMono S_free)
    (hAlloc : Γ.Has "lk_sf_v2_alloc_tc" S_alloc) (hOp : Γ.Has "lk_tc_is_def_eq" S_op)
    (hMap : Γ.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hFree : Γ.Has "lk_sf_v2_free_tc" S_free) :
    ∀ xs m Q X, lkSfAdIsDefEqSpec S_alloc S_op S_free xs m Q X →
      Func.wp Γ lk_sf_v2_ad_is_def_eq.body xs m Q X := by
  dsimp [lk_sf_v2_ad_is_def_eq]; rintro ⟨ctx, env, safety, t, s, outErr, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_v2_ad_is_def_eq_body; dsimp only [lkSfAdIsDefEqSpec] at h
  refine wp_call_m hAlloc hAlM h fun ⟨tc, ⟨⟩⟩ m1 h1 => ?_
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h1; subst htc; dsimp only [sfWriteOptU32] at h1
    by_cases hoe : outErr = 0#64
    · rw [ite_eq_left hoe] at h1; subst hoe; sym => fsteps
    · rw [ite_eq_right hoe] at h1; rcases h1 with ⟨_, _, _, _⟩; sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right htc] at h1; sym => fsteps; ftactic =>
      refine wp_call_m hOp hOpM h1 fun ⟨r, ⟨⟩⟩ m2 h2 => ?_
      by_cases hr2 : r = 2#32
      · rw [ite_eq_left hr2] at h2; subst hr2; rcases h2 with ⟨te, _, _, h3⟩
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hMap; dsimp only [vals, Arg.val, lkSfTcErrToAdErrSpec]
          let e0 := lkSfTcErrToAdErr te
          change sfWriteOptU32 outErr (if e0 = 0#32 then 13#32 else e0) m2 _ at h3
          by_cases he0 : e0 = 0#32 <;>
          · simp only [he0, ↓reduceIte, sfWriteOptU32] at h3
            by_cases hoe : outErr = 0#64
            · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps; ftactic =>
                exact wp_call_m hFree hFrM h3 fun () _ _ => by sym => fsteps
            · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨_, _, _, hk⟩; sym => fsteps; ftactic =>
                rename_i m3 hm3; exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                  fun () _ _ => by sym => fsteps
      · rw [ite_eq_right hr2] at h2; dsimp only [sfWriteOptU32] at h2
        by_cases hr1 : r = 1#32 <;>
        · simp only [hr1, ↓reduceIte] at h2
          by_cases hoe : outErr = 0#64
          · rw [ite_eq_left hoe] at h2; subst hoe; sym => fsteps; ftactic =>
              exact wp_call_m hFree hFrM h2 fun () _ _ => by sym => fsteps
          · rw [ite_eq_right hoe] at h2; rcases h2 with ⟨_, _, _, hk⟩; sym => fsteps; ftactic =>
              rename_i m3 hm3; exact wp_call_m hFree hFrM (hk m3 (by framecalc using hm3))
                fun () _ _ => by sym => fsteps
/-- Core heap + env + tc-state + ctx memory slice for safe opaque execution (`0` structures). -/
@[expose] def sfV3OpaqueCoreMem (rt envRaw stRaw ctxRaw : BitVec 64) (st : DecodeSt) (ex : Bag)
    (envData : LkDecodeEnvData) (td : LkDecodeTcStateData) (r0 : Bag) : Mem 64 → Prop :=
  lkDecodeModel.inv rt st (bagAdd ex (bagAdd envData.bag (bagAdd td.bag r0))) ⋆
  envData.mem st envRaw ⋆ td.mem st stRaw rt 0#64 envRaw ⋆
  lkSfCtxMem ctxRaw stRaw 0#64 0#64 0#64 0#32 0#32
/-- Live runtime memory bundle for safe `LK_DECL_OPAQUE` execution (`0` open structures). -/
@[expose] def sfV3OpaqueRunMem (rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64)
    (rest : Bag) (F_out : Mem 64 → Prop) (st : DecodeSt) (ex : Bag) (envData : LkDecodeEnvData)
    (tcData : LkDecodeTcStateData) (errSlot : BitVec 32) (m : Mem 64) : Prop :=
  sfSafeEnvInv st envRaw envData ∧ sfSafeTcInv st stRaw envRaw tcData ∧
  (sfV3OpaqueCoreMem rt envRaw stRaw ctxRaw st ex envData tcData rest ⋆
   lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out) m
/-- Plain `∀` total-safety contract for `lk_sf_v2_alloc_tc` + `lk_sf_v2_free_tc`. -/
@[expose] def sfV3OpaqueAllocSafe (rt envRaw stRaw ctxRaw : BitVec 64) (envData : LkDecodeEnvData)
    (S_alloc : Spec [i64, i64, i64, i32] [i64]) (S_free : Spec [i64] []) : Prop :=
  let keep (F : Mem 64 → Prop) : BitVec 64 → Prop :=
    fun q => q = envRaw ∨ q = stRaw ∨ q = ctxRaw ∨ ∀ mf, F mf → q ∈ mf
  ∀ r0 st0 ex0 td0 F0 m0 Q0, sfSafeEnvInv st0 envRaw envData → sfSafeTcInv st0 stRaw envRaw td0 →
    (sfV3OpaqueCoreMem rt envRaw stRaw ctxRaw st0 ex0 envData td0 r0 ⋆ F0) m0 →
    (∀ st1 ex1 td1 m1, LkDecodePreservesReach st0 st1 r0 (keep F0) →
      sfSafeEnvInv st1 envRaw envData → sfSafeTcInv st1 stRaw envRaw td1 →
      (sfV3OpaqueCoreMem rt envRaw stRaw ctxRaw st1 ex1 envData td1 r0 ⋆ F0) m1 →
      Q0 (0#64, ()) m1) →
    (∀ tc st1 ex1 td1 Ftc m1, tc ≠ 0#64 → LkDecodePreservesReach st0 st1 r0 (keep F0) →
      sfSafeEnvInv st1 envRaw envData → sfSafeTcInv st1 stRaw envRaw td1 →
      (sfV3OpaqueCoreMem rt envRaw stRaw ctxRaw st1 ex1 envData td1 r0 ⋆ Ftc ⋆ F0) m1 →
      (∀ rF Fop st2 ex2 td2 m2 Qf,
        sfSafeEnvInv st2 envRaw envData → sfSafeTcInv st2 stRaw envRaw td2 →
        (sfV3OpaqueCoreMem rt envRaw stRaw ctxRaw st2 ex2 envData td2 rF ⋆ Ftc ⋆ Fop) m2 →
        (∀ st3 ex3 m3, LkDecodePreservesReach st2 st3 rF (keep Fop) →
          sfSafeEnvInv st3 envRaw envData → sfSafeTcInv st3 stRaw envRaw td2 →
          (sfV3OpaqueCoreMem rt envRaw stRaw ctxRaw st3 ex3 envData td2 rF ⋆ Fop) m3 → Qf () m3) →
        lkCps S_free (tc, ()) Qf m2) → Q0 (tc, ()) m1) →
    lkCps S_alloc (ctxRaw, envRaw, 0#64, 1#32, ()) Q0 m0
/-- Plain `∀` total-safety contract for `lk_tc_check` / `lk_tc_ensure_sort`. -/
@[expose] def sfV3OpaqueExprOpSafe (rt envRaw stRaw ctxRaw : BitVec 64) (envData : LkDecodeEnvData)
    (P1 : LkHeapMap → BitVec 64 → Prop) (S_op : Spec [i64, i64, i64] [i64]) : Prop :=
  let keep (F : Mem 64 → Prop) : BitVec 64 → Prop :=
    fun q => q = envRaw ∨ q = stRaw ∨ q = ctxRaw ∨ ∀ mf, F mf → q ∈ mf
  ∀ r0 tc a0 a1 eV st0 ex0 td0 Ftc F0 m0 Q0, tc ≠ 0#64 → LiveExprIn st0.1 a0 eV → P1 st0.1 a1 →
    sfSafeEnvInv st0 envRaw envData → sfSafeTcInv st0 stRaw envRaw td0 →
    (sfV3OpaqueCoreMem rt envRaw stRaw ctxRaw st0 ex0 envData td0 r0 ⋆ Ftc ⋆ F0) m0 →
    (∀ te st1 ex1 td1 R1 m1, LkDecodePreservesReach st0 st1 r0 (keep F0) →
      sfSafeEnvInv st1 envRaw envData → sfSafeTcInv st1 stRaw envRaw td1 →
      (cell (t := i32) (tc + 72#64) te ⋆ R1) m1 →
      (sfV3OpaqueCoreMem rt envRaw stRaw ctxRaw st1 ex1 envData td1 r0 ⋆ Ftc ⋆ F0) m1 →
      Q0 (0#64, ()) m1) →
    (∀ r rv te st1 ex1 td1 R1 m1, r ≠ 0#64 → LiveExprIn st1.1 r rv →
      LkDecodePreservesReach st0 st1 r0 (keep F0) →
      sfSafeEnvInv st1 envRaw envData → sfSafeTcInv st1 stRaw envRaw td1 →
      (cell (t := i32) (tc + 72#64) te ⋆ R1) m1 →
      (sfV3OpaqueCoreMem rt envRaw stRaw ctxRaw st1 ex1 envData td1
        (bagAdd (bagSingle r) r0) ⋆ Ftc ⋆ F0) m1 → Q0 (r, ()) m1) →
    lkCps S_op (tc, a0, a1, ()) Q0 m0
/-- Plain `∀` total-safety contract for `lk_tc_is_def_eq`. -/
@[expose] def sfV3OpaqueDeqSafe (rt envRaw stRaw ctxRaw : BitVec 64) (envData : LkDecodeEnvData)
    (S_deq : Spec [i64, i64, i64] [i32]) : Prop :=
  ∀ r0 tc tP sP tV sV st0 ex0 td0 Ftc F0 m0 Q0,
    tc ≠ 0#64 → LiveExprIn st0.1 tP tV → LiveExprIn st0.1 sP sV →
    sfSafeEnvInv st0 envRaw envData → sfSafeTcInv st0 stRaw envRaw td0 →
    (sfV3OpaqueCoreMem rt envRaw stRaw ctxRaw st0 ex0 envData td0 r0 ⋆ Ftc ⋆ F0) m0 →
    (∀ r te st1 ex1 td1 R1 m1, LkDecodePreservesReach st0 st1 r0
        (fun q => q = envRaw ∨ q = stRaw ∨ q = ctxRaw ∨ ∀ mf, F0 mf → q ∈ mf) →
      sfSafeEnvInv st1 envRaw envData → sfSafeTcInv st1 stRaw envRaw td1 →
      (r = 2#32 → (cell (t := i32) (tc + 72#64) te ⋆ R1) m1) →
      (sfV3OpaqueCoreMem rt envRaw stRaw ctxRaw st1 ex1 envData td1 r0 ⋆ Ftc ⋆ F0) m1 →
      Q0 (r, ()) m1) → lkCps S_deq (tc, tP, sP, ()) Q0 m0
/-- Plain `∀` total-safety contract for `lk_expr_check_structural`. -/
@[expose] def sfV3OpaqueStSafe (rt : BitVec 64) (S_st : Spec [i64, i64] [i32]) : Prop :=
  ∀ {st0 : DecodeSt} {roots0 : Bag} {eP : BitVec 64} {eV : LkExpr}
      {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q0 : Post [i32]},
    LiveExprIn st0.1 eP eV → (lkDecodeModel.inv rt st0 roots0 ⋆ F0) m0 →
    (∀ rc st1 ex1 m1, LkDecodePreservesReach st0 st1 roots0 (fun q => ∀ mf, F0 mf → q ∈ mf) →
      (lkDecodeModel.inv rt st1 (bagAdd ex1 roots0) ⋆ F0) m1 → Q0 (rc, ()) m1) →
    lkCps S_st (rt, eP, ()) Q0 m0
/-- Plain `∀` total-safety contract for `lk_env_update_clean_single`. -/
@[expose] def sfV3OpaqueUpdSafe (rt envRaw : BitVec 64)
    (S_upd : Spec [i64, i64, i64, i64] [i32]) : Prop :=
  ∀ {st0 : DecodeSt} {roots0 : Bag} {ed0 : LkDecodeEnvData} {ciP : BitVec 64} {ciV : LkConstInfo}
      {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q0 : Post [i32]},
    sfSafeEnvInv st0 envRaw ed0 → LiveCInfoIn st0.1 ciP ciV →
    (lkDecodeModel.inv rt st0 (bagAdd ed0.bag roots0) ⋆ ed0.mem st0 envRaw ⋆ F0) m0 →
    (∀ rc st1 ex1 ed1 m1,
      LkDecodePreservesReach st0 st1 roots0 (fun q => q = envRaw ∨ ∀ mf, F0 mf → q ∈ mf) →
      sfSafeEnvInv st1 envRaw ed1 →
      (lkDecodeModel.inv rt st1 (bagAdd ex1 (bagAdd ed1.bag roots0)) ⋆ ed1.mem st1 envRaw ⋆ F0) m1 →
      Q0 (rc, ()) m1) → lkCps S_upd (rt, 0#64, envRaw, ciP, ()) Q0 m0
/-- Total-safety postcondition preserving env/tc invariants, heap, frame, and `M = 0`. -/
@[expose] def sfV3OpaquePost (rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64)
    (cCap oCap : Nat) (ov : LkOpaqueVal) (st : DecodeSt) (restRoots : Bag)
    (F_frame : Mem 64 → Prop) : Post [i32] :=
  fun (_rc, ()) m' =>
    ov.isUnsafe = false ∧ lkMDataDepth ov.toConstantVal.type = 0 ∧ lkMDataDepth ov.value = 0 ∧
    ∃ st' ex' envData' tcData' errSlot',
      LkDecodePreservesOn st st' restRoots
        (fun q => q = envRaw ∨ q = stRaw ∨ q = ctxRaw ∨ q = opsRaw ∨ ∀ mF, F_frame mF → q ∈ mF) ∧
      sfSafeEnvInv st' envRaw envData' ∧ sfSafeTcInv st' stRaw envRaw tcData' ∧
      (sfV3OpaqueCoreMem rt envRaw stRaw ctxRaw st' ex' envData' tcData' restRoots ⋆
        lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot' 0#32 ⋆
        lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame) m'
/-- Unwrapped `lean__add_decl` ext spec matching `lkEnvAddDeclExtSpec`. -/
@[expose] def sfV3OpaqueLeanAddDeclSpec (Ψ : CodeSpecEnv)
    (S_st : Spec [i64, i64] [i32]) (S_upd : Spec [i64, i64, i64, i64] [i32])
    (S_quot : Spec [i64, i64, i64] [i32]) : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  let S_store := lkEnvStoreConstSpec lkSfEnvAddConstLocalSpec (fun _ _ _ _ => False) S_upd
  let S_cv := lkLeanCheckConstantValExtSpec Ψ S_st
  let S_vt := lkLeanCheckValHasTypeExtSpec Ψ S_st
  lkLeanAddDeclExtSpec Ψ S_quot (lkLeanAddAxiomGenSpec S_cv S_store)
    (lkLeanAddDefnGenSpec S_cv S_vt S_store lkEnvEraseExtSpec)
    (lkLeanAddThmGenSpec Ψ S_cv S_vt S_store) (lkLeanAddOpaqueGenSpec S_cv S_vt S_store)
    (lkLeanAddMutualExtSpec S_cv S_vt S_store)
section SafeOpaquePriv
variable {Ψ : CodeSpecEnv} {S_alloc : Spec [i64, i64, i64, i32] [i64]}
  {S_chk S_es : Spec [i64, i64, i64] [i64]} {S_deq : Spec [i64, i64, i64] [i32]}
  {S_free : Spec [i64] []} {S_st : Spec [i64, i64] [i32]} {S_upd : Spec [i64, i64, i64, i64] [i32]}
  {rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
  {envData : LkDecodeEnvData} {tcData : LkDecodeTcStateData} {F_out : Mem 64 → Prop}
local notation "SoCoreM" => sfV3OpaqueCoreMem rt envRaw stRaw ctxRaw
local notation "SoRunM" => sfV3OpaqueRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
local notation "SoKeepM" => SfAdKeep envRaw stRaw ctxRaw opsRaw F_out
local notation "SoOpsM" => lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw
local notation "SoCtxM" => lkSfCtxMem ctxRaw stRaw 0#64 0#64 0#64 0#32 0#32

private theorem bagAdd_r {a b c : Bag} : bagAdd a (bagAdd b c) = bagAdd b (bagAdd a c) := by
  funext q; dsimp only [bagAdd]; omega
private theorem bagAdd_al {a b c : Bag} : bagAdd a (bagAdd b c) = bagAdd (bagAdd a b) c := by
  funext q; dsimp only [bagAdd]; omega
private theorem pr_dropL {st1 st2 : DecodeSt} {p : BitVec 64} {r : Bag} {K : BitVec 64 → Prop}
    (hp : LkDecodePreservesReach st1 st2 (bagAdd (bagSingle p) r) K) :
    LkDecodePreservesReach st1 st2 r K := hp.mono (fun _ hq => bagAdd_pos_right hq) (fun _ h => h)
private theorem cell64_base_so {a v : BitVec 64} {m : Mem 64} (hc : cell64 a v m) : a ∈ m :=
  region_mem_base (by decide) (cell_to_region (b := 8) hc)
private theorem sepL4 {A B C D E : Mem 64 → Prop} {m : Mem 64} {q : BitVec 64}
    (h : ((((A ⋆ B) ⋆ C) ⋆ D) ⋆ E) m) (hq : ∀ mA, A mA → q ∈ mA) : q ∈ m :=
  sep_mem_of_left h fun _ h => sep_mem_of_left h fun _ h =>
    sep_mem_of_left h fun _ h => sep_mem_of_left h hq
private theorem liveNameIn_ne_zero_so {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : p ≠ 0#64 := by
  cases nm with | anonymous => rw [h]; decide | _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1
private theorem envMem_base_so {st : DecodeSt} {d : LkDecodeEnvData} {m : Mem 64}
    (hEnv : sfSafeEnvInv st envRaw d) (hm : d.mem st envRaw m) : envRaw ∈ m := by
  unfold LkDecodeEnvData.mem at hm; by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hm; unfold lkEnvFullMem lkEnvStructMem at hm
    exact sepL4 hm.2.2 fun _ h => sepL4 h fun _ hc => cell64_base_so hc
  · rw [ite_eq_right hes, (hEnv.2.2 hes).2.2.2.2.2.1] at hm
    unfold lkEnvFullMem lkEnvStructMem at hm
    exact sepL4 hm.2.2 fun _ h => sepL4 h fun _ h =>
      sep_mem_of_left h fun _ h => sep_mem_of_left h fun _ hc => cell64_base_so hc
private theorem lkDecode_exprData_sep_so {e : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {eV : LkExpr}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m) (he : LiveExprIn st.1 e eV) :
    e ≠ 0#64 ∧ isTaggedScalar e = false ∧ ∃ (hdr : LeanObjHdr) (F : Mem 64 → Prop),
      hdr.tag.toNat ≤ 11 ∧ ¬ (hdr.csSz.toNat < 16 + hdr.other.toNat * 8) ∧
      (LeanObjHdr.bytesRep.atPtr e hdr ⋆
        cell64 (e + 8#64 + (hdr.other.setWidth 64 <<< 3)) eV.data ⋆ F) m := by
  have mk0 : ∀ t os, t ≤ 11 → os.length ≤ 4 →
      LkTwoZoneCtor st.1 LkPersistMap.empty e t os (scalarToBytes i64 eV.data) →
      ∃ tag os tl, tag ≤ 11 ∧ os.length ≤ 4 ∧ tl.length ≤ 1 ∧
        LkTwoZoneCtor st.1 LkPersistMap.empty e tag os (scalarToBytes i64 eV.data ++ tl) :=
    fun t os ht ho hc => ⟨t, os, [], ht, ho, by decide, by simpa using hc⟩
  have hCtor : ∃ tag os tl, tag ≤ 11 ∧ os.length ≤ 4 ∧ tl.length ≤ 1 ∧
      LkTwoZoneCtor st.1 LkPersistMap.empty e tag os (scalarToBytes i64 eV.data ++ tl) := by
    cases eV with
    | bvar _ => exact let ⟨a, c, _⟩ := he; mk0 0 [a] (by decide) (by simp) c
    | fvar _ => exact let ⟨a, c, _⟩ := he; mk0 1 [a] (by decide) (by simp) c
    | mvar _ => exact let ⟨a, c, _⟩ := he; mk0 2 [a] (by decide) (by simp) c
    | sort _ => exact let ⟨a, c, _⟩ := he; mk0 3 [a] (by decide) (by simp) c
    | const _ _ => exact let ⟨a, b, c, _⟩ := he; mk0 4 [a, b] (by decide) (by simp) c
    | app _ _ => exact let ⟨a, b, c, _⟩ := he; mk0 5 [a, b] (by decide) (by simp) c
    | lam _ _ _ bi => rcases he with ⟨a, b, c, hc, _⟩; exact ⟨6, [a, b, c],
        [bi.toU8.toNat.toUInt8], by decide, by simp, by simp, hc⟩
    | forallE _ _ _ bi => rcases he with ⟨a, b, c, hc, _⟩; exact ⟨7, [a, b, c],
        [bi.toU8.toNat.toUInt8], by decide, by simp, by simp, hc⟩
    | letE _ _ _ _ nd => rcases he with ⟨a, b, c, d, hc, _⟩; exact ⟨8, [a, b, c, d],
        [if nd then 1 else 0], by decide, by simp, by simp, hc⟩
    | lit _ => exact let ⟨a, c, _⟩ := he; mk0 9 [a] (by decide) (by simp) c
    | mdata _ _ => exact let ⟨a, b, c, _⟩ := he; mk0 10 [a, b] (by decide) (by simp) c
    | proj _ _ _ => exact let ⟨a, b, c, hc, _⟩ := he; mk0 11 [a, b, c] (by decide) (by simp) hc
  obtain ⟨tag, objs, tail, htagLe, hlenLe, htailLe, heNe, heNs, hhc⟩ := hCtor
  rcases hhc with ⟨o, ho, htag, hoth, hpay⟩ | ⟨_, hp0, _⟩
  · obtain ⟨F0, hF0⟩ := lkDecodeInv_obj_sep hm ho
    obtain ⟨_, _, _, _, ⟨w, _, _, _, _⟩, _⟩ := sep_iff.mp hm
    have hcs := (w.objWf e o (Or.inl ho)).2.2.2.2.2.2.1 objs
      (scalarToBytes i64 eV.data ++ tail) hpay
    have hlenS : (scalarToBytes i64 eV.data).length = 8 := scalarToBytes_length i64 eV.data
    have hcsLt : _ < 65536 := o.hdr.csSz.isLt; have hothLt : _ < 256 := o.hdr.other.isLt
    dsimp only [LkHeapObj.atPtr] at hF0; rw [hpay] at hF0; dsimp only [LkObjPayload.atPtr] at hF0
    have hsp : bytes (e + BitVec.ofNat 64 (8 + objs.length * 8))
        (scalarToBytes i64 eV.data ++ tail) =
        (cell64 (e + BitVec.ofNat 64 (8 + objs.length * 8)) eV.data ⋆
         bytes (e + BitVec.ofNat 64 (8 + objs.length * 8) + 8#64) tail) := by
      have h0 := Mem.At_append_sep (scalarToBytes i64 eV.data) tail
        (e + BitVec.ofNat 64 (8 + objs.length * 8)) (by omega); rwa [hlenS] at h0
    rw [hsp] at hF0
    have haddr : e + BitVec.ofNat 64 (8 + objs.length * 8) =
        e + 8#64 + (o.hdr.other.setWidth 64 <<< 3) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
        BitVec.toNat_setWidth, show (8#64 : BitVec 64).toNat = 8 from rfl]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), hoth]
      simp only [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : objs.length < 2 ^ 64)]
      rw [Nat.mod_eq_of_lt (by omega : objs.length * 2 ^ 3 < 2 ^ 64)]
    rw [haddr] at hF0
    exact ⟨heNe, heNs, o.hdr, _, by omega, by simp [List.length_append, hlenS] at hcs; omega,
      by fperm hF0⟩
  · cases hp0
private def sfV3OpaqueRo (pChk pES pIP pDE pAI : BitVec 64) : RoState :=
  { addr := fun _ => none, mem := ∅, codeAddr := fun s =>
      if s = "lk_sf_ad_check" then some pChk else if s = "lk_sf_ad_ensure_sort" then some pES
      else if s = "lk_sf_ad_is_prop" then some pIP else if s = "lk_sf_ad_is_def_eq" then some pDE
      else if s = "lk_sf_ad_add_inductive" then some pAI else none }
private def sfV3OpaqueAddrs (pChk pES pIP pDE pAI : BitVec 64) :
    SfAdCbAddrs (sfV3OpaqueRo pChk pES pIP pDE pAI) :=
  ⟨pChk, pES, pIP, pDE, pAI, rfl, rfl, rfl, rfl, rfl⟩
local notation "SoRo" => sfV3OpaqueRo pChk pES pIP pDE pAI
local notation "SoAddrs" => sfV3OpaqueAddrs pChk pES pIP pDE pAI
private theorem sfV3Opaque_keep_mem {st : DecodeSt} {errSlot : BitVec 32}
    (hEnv : sfSafeEnvInv st envRaw envData) :
    ∀ q, SoKeepM q → ∀ mF, (envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆ SoCtxM ⋆
      SoOpsM errSlot 0#32 ⋆ F_out) mF → q ∈ mF := fun q hq _ hM =>
  (sfAdKeep_of_env_F (addrs := SoAddrs) (tcData := tcData) (st := st) (rt := rt) (le := 0#32)
    (errSlot := errSlot) (F_out := F_out) q hq).elim
    (fun heq => heq ▸ sepL4 hM fun _ hE => envMem_base_so hEnv hE)
    (fun hR => mem_of_sep_r_ad (by fperm hM : (envData.mem st envRaw ⋆ _) _) hR)
private theorem sfV3Opaque_keep_ops {es : BitVec 32} :
    ∀ q, SoKeepM q →
      q = envRaw ∨ q = stRaw ∨ q = ctxRaw ∨ ∀ mf, (SoOpsM es 0#32 ⋆ F_out) mf → q ∈ mf :=
  fun _ hq => hq.elim Or.inl fun hq => hq.elim (Or.inr ∘ Or.inl) fun hq =>
    hq.elim (Or.inr ∘ Or.inr ∘ Or.inl) fun hq => Or.inr (Or.inr (Or.inr (hq.elim
      (fun heq _ hM => heq ▸ sep_mem_of_left hM fun _ hO => by
        unfold lkAddDeclTcOpsMem at hO
        exact sepL4 hO fun _ h => sep_mem_of_left h fun _ h =>
          sep_mem_of_left h fun _ h => sep_mem_of_left h fun _ hc => cell64_base_so hc)
      (fun hF _ hM => mem_of_sep_r_ad hM hF))))
private theorem sfV3Opaque_lift_env_mem {st st' : DecodeSt} {errSlot : BitVec 32}
    (hEnv : sfSafeEnvInv st envRaw envData)
    (hRaw : ∀ p sz tk, (∀ mF, (envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆
        SoCtxM ⋆ SoOpsM errSlot 0#32 ⋆ F_out) mF → p ∈ mF) →
      lkDecodeModel.rawLive st p sz tk → lkDecodeModel.rawLive st' p sz tk) :
    ∀ mx, envData.mem st envRaw mx → envData.mem st' envRaw mx := fun _ hE => by
  unfold LkDecodeEnvData.mem at hE ⊢
  by_cases hes : envData.es = 0#64
  · rw [ite_eq_left hes] at hE ⊢; exact hE
  · obtain ⟨_, _, hclt, _, _, htok, hsl, _⟩ := hEnv.2.2 hes
    rw [ite_eq_right hes, htok] at hE ⊢
    refine ⟨hE.1, hRaw _ _ _ (fun _ hM => sepL4 hM fun _ hm0 => by
        unfold LkDecodeEnvData.mem at hm0; rw [ite_eq_right hes, htok] at hm0
        exact sep_mem_of_left (by fperm hm0.2.2 :
          ((lkEnvSlots envData.es envData.slots ⋆ lkDecodeModel.rawSlack envData.es
            (envData.cap.toNat * 32) (allocCap (envData.cap.toNat * 32))) ⋆
            lkEnvFullMem envRaw envData.es envData.cap envData.len envData.tombs envData.qi
              envData.tl envData.ver 0#64 envData.upGen) _) fun _ hS =>
            lkDecodeRawLive_region_mem_base hm0.2.1 (sep_mono (fun _ hs => by
              have hr := lkEnvSlots_to_region envData.es envData.slots (by omega) hs
              rwa [hsl] at hr) hS)) hE.2.1, hE.2.2⟩
private theorem sfV3Opaque_decPtr_step {p : BitVec 64} {rest ex : Bag} {st : DecodeSt}
    {errSlot : BitVec 32} {m : Mem 64} {Q : Post [i32]}
    (hRun : SoRunM (bagAdd (bagSingle p) rest) F_out st ex envData tcData errSlot m)
    (hCont : ∀ rc st' ex' m', LkDecodePreservesReach st st' rest SoKeepM →
      SoRunM rest F_out st' ex' envData tcData errSlot m' → Q (rc, ()) m') :
    lkDecReachSpec (rt, p, ()) m Q (fun _ _ _ _ => False) :=
  sfAd_decPtr_step (ro := SoRo) (addrs := SoAddrs) ⟨hRun.1, hRun.2.1, by
      have h := hRun.2.2; unfold sfV3OpaqueCoreMem at h; dsimp only [sfV3OpaqueAddrs]; fperm h⟩
    fun rc st' ex' m' hp hR => hCont rc st' ex' m' hp ⟨hR.1, hR.2.1, by
      have h := hR.2.2; dsimp only [sfV3OpaqueAddrs] at h; unfold sfV3OpaqueCoreMem; fperm h⟩
private theorem sfV3Opaque_hm_split {rest ex : Bag} {st : DecodeSt} {es0 : BitVec 32} {m : Mem 64}
    (hRun : SoRunM rest F_out st ex envData tcData es0 m) :
    (lkDecodeModel.inv rt st (bagAdd ex (bagAdd envData.bag (bagAdd tcData.bag rest))) ⋆
      (envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆ SoCtxM ⋆
       SoOpsM es0 0#32 ⋆ F_out)) m := by have h := hRun.2.2; unfold sfV3OpaqueCoreMem at h; fperm h
private theorem sfV3Opaque_writeErr_free {tc : BitVec 64} {err : BitVec 32} {rF : Bag}
    {stB : DecodeSt} {exB : Bag} {tdB : LkDecodeTcStateData} {Ftc : Mem 64 → Prop} {mB : Mem 64}
    {Qf : Post []} (hOutNe : opsRaw + 48#64 ≠ 0#64)
    (hEnvB : sfSafeEnvInv stB envRaw envData) (hTcB : sfSafeTcInv stB stRaw envRaw tdB)
    (hmB : (SoCoreM stB exB envData tdB rF ⋆ Ftc ⋆ (SoOpsM 0#32 0#32 ⋆ F_out)) mB)
    (hFreeA : ∀ rF Fop st2 ex2 td2 m2 Qf, sfSafeEnvInv st2 envRaw envData →
      sfSafeTcInv st2 stRaw envRaw td2 → (SoCoreM st2 ex2 envData td2 rF ⋆ Ftc ⋆ Fop) m2 →
      (∀ st3 ex3 m3, LkDecodePreservesReach st2 st3 rF
          (fun q => q = envRaw ∨ q = stRaw ∨ q = ctxRaw ∨ ∀ mf, Fop mf → q ∈ mf) →
        sfSafeEnvInv st3 envRaw envData → sfSafeTcInv st3 stRaw envRaw td2 →
        (SoCoreM st3 ex3 envData td2 rF ⋆ Fop) m3 → Qf () m3) → lkCps S_free (tc, ()) Qf m2)
    (hCont : ∀ stC exC mC, LkDecodePreservesReach stB stC rF SoKeepM →
      SoRunM rF F_out stC exC envData tdB err mC → Qf () mC) :
    sfWriteOptU32 (opsRaw + 48#64) err mB (fun mW => lkCps S_free (tc, ()) Qf mW) := by
  dsimp only [sfWriteOptU32]; rw [ite_eq_right hOutNe]
  refine ⟨0#32, _, by unfold lkAddDeclTcOpsMem at hmB; fperm hmB, fun mW hmW => ?_⟩
  exact hFreeA rF (SoOpsM err 0#32 ⋆ F_out) stB exB tdB mW Qf hEnvB hTcB
    (by unfold lkAddDeclTcOpsMem; fperm hmW) fun stC exC mC hpC hEnvC hTcC hmC =>
    hCont stC exC mC (hpC.mono (fun _ h => h) sfV3Opaque_keep_ops) ⟨hEnvC, hTcC, by fperm hmC⟩
private theorem sfV3Opaque_exprChecks_step {eP : BitVec 64} {eV : LkExpr} {rest ex : Bag}
    {st : DecodeSt} {es0 : BitVec 32} {m : Mem 64} {Qerr : BitVec 32 → Mem 64 → Prop}
    {Qok : Mem 64 → Prop} (hStSafe : sfV3OpaqueStSafe rt S_st) (he : LiveExprIn st.1 eP eV)
    (heR : HeapReach st.1 (fun q => 0 < rest q) eP)
    (hRun : SoRunM rest F_out st ex envData tcData es0 m)
    (hErr : ∀ err st' ex' m', LkDecodePreservesReach st st' rest SoKeepM →
      SoRunM rest F_out st' ex' envData tcData es0 m' → Qerr err m')
    (hK : ∀ st' ex' m', LkDecodePreservesReach st st' rest SoKeepM →
      SoRunM rest F_out st' ex' envData tcData es0 m' → Qok m') :
    lkCps S_st (rt, eP, ()) (fun (e1s, ()) => lkExpVoidCps lkExpectOkRcSpec (rt, e1s, ()) Qerr
      (lkCps lkCheckNoMVarNoFVarSpec (eP, ()) (fun (e1, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e1, ()) Qerr (lkCps lkCheckNoLooseBVarsSpec (eP, ())
      (fun (e2, ()) => lkExpVoidCps lkExpectOkRcSpec (rt, e2, ()) Qerr Qok))))) m := by
  refine hStSafe he (sfV3Opaque_hm_split hRun) fun rcS st1 ex1 m1 hp1 hm1 => ?_
  have hEnv1 := sfSafeEnvInv_preserve hRun.1
    (hp1.1.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)) (fun _ h => False.elim h))
    (lkDecodeInv_to_twoZoneExt_rc (by fperm hm1)).2.2.1
  have hTc1 := sfSafeTcInv_preserve hRun.2.1
    (hp1.1.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq)))
      (fun _ h => False.elim h))
  have hp1R := hp1.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))
    (sfV3Opaque_keep_mem hRun.1)
  have hTdM := sfAd_lift_td_mem_ad (ro := SoRo) (addrs := SoAddrs) (tcData := tcData) (le := 0#32)
    (errSlot := es0) (F_out := F_out) (hp1.1.mono (fun _ h => h) fun q hq => by
      dsimp only [sfV3OpaqueAddrs] at hq
      exact hq.elim (fun heq => heq ▸ sfV3Opaque_keep_mem hRun.1 envRaw (Or.inl rfl))
        fun hqF _ hM => mem_of_sep_r_ad (by fperm hM : (envData.mem st envRaw ⋆ _) _) hqF)
  rw [bagAdd_al] at hm1
  have hRun1 : SoRunM rest F_out st1 (bagAdd ex1 ex) envData tcData es0 m1 := ⟨hEnv1, hTc1, by
    have h2 := sep_mono (sfV3Opaque_lift_env_mem hRun.1 hp1.1.2)
      (by fperm (sep_mono hTdM (by fperm hm1))); unfold sfV3OpaqueCoreMem; fperm h2⟩
  have hOkRc : ∀ (rc : BitVec 32) (P : Mem 64 → Prop), (rc = 0#32 → P m1) →
      lkExpVoidCps lkExpectOkRcSpec (rt, rc, ()) Qerr P m1 := fun rc P hP => by
    dsimp only [lkCps, lkExpVoidCps, lkExpectOkRcSpec]
    by_cases h : rc ≠ 0#32
    · rw [ite_eq_left h]; simp only [↓reduceIte]; exact hErr rc st1 _ m1 hp1R hRun1
    · rw [ite_eq_right h]; simp only [Bool.true_eq_false, ↓reduceIte]
      exact hP (Classical.not_not.mp h)
  refine hOkRc rcS _ fun _ => ?_
  obtain ⟨heNe, heNs, hdr, _, htagLe, hge16, hF⟩ :=
    lkDecode_exprData_sep_so hm1 (liveExprIn_mono_on hp1R.2 (heapClosed_reach st.1 _) heR he)
  have hNoTag : ¬ (eP = 0#64 ∨ isTaggedScalar eP = true) := not_or.mpr ⟨heNe, by rw [heNs]; decide⟩
  have hMv : ∀ rcMv : BitVec 32, lkExpVoidCps lkExpectOkRcSpec (rt, rcMv, ()) Qerr
      (lkCps lkCheckNoLooseBVarsSpec (eP, ()) (fun (e2, ()) =>
        lkExpVoidCps lkExpectOkRcSpec (rt, e2, ()) Qerr Qok)) m1 := fun rcMv =>
    hOkRc rcMv _ fun _ => by
      dsimp only [lkCps, lkCheckNoLooseBVarsSpec]; rw [ite_eq_right hNoTag]
      refine ⟨hdr, _, by fperm hF, ?_⟩
      by_cases ht0 : hdr.tag.setWidth 32 = 0#32 ∨
          (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
      · rw [ite_eq_left ht0]; exact hOkRc _ _ fun _ => hK st1 _ m1 hp1R hRun1
      · rw [ite_eq_right ht0, ite_eq_right hge16]
        exact ⟨eV.data, _, by fperm hF, hOkRc _ _ fun _ => hK st1 _ m1 hp1R hRun1⟩
  dsimp only [lkCps, lkCheckNoMVarNoFVarSpec]; rw [ite_eq_right hNoTag]
  refine ⟨hdr, _, by fperm hF, ?_⟩
  by_cases ht2 : hdr.tag.setWidth 32 = 2#32
  · rw [ite_eq_left ht2]; exact hMv _
  rw [ite_eq_right ht2]
  have hng : (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_setWidth,
      show (11#32 : BitVec 32).toNat = 11 from rfl]
    have hlt8 := hdr.tag.isLt; rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [hng]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ite_eq_right hge16]
  exact ⟨eV.data, _, by fperm hF, hMv _⟩
private theorem sfV3Opaque_allocFail {roots exA : Bag} {st stA : DecodeSt}
    {tdA : LkDecodeTcStateData} {mA : Mem 64} {P : Mem 64 → Prop} (hOutNe : opsRaw + 48#64 ≠ 0#64)
    (hpA : LkDecodePreservesReach st stA roots
      (fun q => q = envRaw ∨ q = stRaw ∨ q = ctxRaw ∨ ∀ mf, (SoOpsM 0#32 0#32 ⋆ F_out) mf → q ∈ mf))
    (hEnvA : sfSafeEnvInv stA envRaw envData) (hTcA : sfSafeTcInv stA stRaw envRaw tdA)
    (hmA : (SoCoreM stA exA envData tdA roots ⋆ (SoOpsM 0#32 0#32 ⋆ F_out)) mA)
    (hK : ∀ m2, LkDecodePreservesReach st stA roots SoKeepM →
      SoRunM roots F_out stA exA envData tdA 15#32 m2 → P m2) :
    sfWriteOptU32 (opsRaw + 48#64) 15#32 mA P := by
  dsimp only [sfWriteOptU32]; rw [ite_eq_right hOutNe]
  exact ⟨0#32, _, by unfold lkAddDeclTcOpsMem at hmA; fperm hmA, fun m2 hm2 =>
    hK m2 (hpA.mono (fun _ h => h) sfV3Opaque_keep_ops)
      ⟨hEnvA, hTcA, by unfold lkAddDeclTcOpsMem; fperm hm2⟩⟩
private theorem sfV3Opaque_v2_exprCb_step {S_op : Spec [i64, i64, i64] [i64]} {fb : BitVec 32}
    {P1 : LkHeapMap → BitVec 64 → Prop} {off pFn a0 a1 : BitVec 64} {eV : LkExpr} {es0 : BitVec 32}
    {roots ex : Bag} {st : DecodeSt} {m : Mem 64}
    {Qerr : BitVec 32 → Mem 64 → Prop} {Qok : BitVec 64 → Mem 64 → Prop}
    (hOutNe : opsRaw + 48#64 ≠ 0#64)
    (hOff : (off = 0#64 ∧ pFn = pChk) ∨ (off = 8#64 ∧ pFn = pES))
    (hΨFn : ∀ xs m0 Q0 X0, lkSfAdExprCbSpec S_alloc S_op S_free fb xs m0 Q0 X0 →
      Ψ pFn [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hRun : SoRunM roots F_out st ex envData tcData es0 m)
    (hAllocSafe : sfV3OpaqueAllocSafe rt envRaw stRaw ctxRaw envData S_alloc S_free)
    (hOpSafe : sfV3OpaqueExprOpSafe rt envRaw stRaw ctxRaw envData P1 S_op)
    (hA0 : LiveExprIn st.1 a0 eV) (hA0R : HeapReach st.1 (fun q => 0 < roots q) a0)
    (hP1 : ∀ stA, LkDecodePreservesReach st stA roots SoKeepM → P1 stA.1 a1)
    (hErr : ∀ err st' ex' td' es' m', LkDecodePreservesReach st st' roots SoKeepM →
      SoRunM roots F_out st' ex' envData td' es' m' → Qerr err m')
    (hOk : ∀ r rv st' ex' td' es' m', r ≠ 0#64 → LiveExprIn st'.1 r rv →
      LkDecodePreservesReach st st' roots SoKeepM →
      SoRunM (bagAdd (bagSingle r) roots) F_out st' ex' envData td' es' m' → Qok r m') :
    lkExpValCps (lkTcExprCallExtSpec Ψ off fb) (rt, opsRaw, envRaw, 1#32, a0, a1, ())
      Qerr Qok m := by
  dsimp only [lkExpValCps, lkCps, lkTcExprCallExtSpec]
  let Fops (es : BitVec 32) : Mem 64 → Prop := SoOpsM es 0#32 ⋆ F_out
  have hCell : ∃ R1, (cell64 (opsRaw + off) pFn ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
      cell (t := i32) (opsRaw + 48#64) es0 ⋆ R1) m ∧
      ∀ mw, (cell64 (opsRaw + off) pFn ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
        cell (t := i32) (opsRaw + 48#64) 0#32 ⋆ R1) mw →
        (SoCoreM st ex envData tcData roots ⋆ Fops 0#32) mw := by
    have hm := hRun.2.2; dsimp only [Fops]; unfold lkAddDeclTcOpsMem at hm ⊢
    rcases hOff with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [BitVec.add_zero]; exact ⟨_, by fperm hm, fun _ hmw => by fperm hmw⟩
    · exact ⟨_, by fperm hm, fun _ hmw => by fperm hmw⟩
  obtain ⟨R1, hm1, hmw1⟩ := hCell; refine ⟨pFn, ctxRaw, es0, R1, hm1, fun mw hmw =>
    ⟨fun (r, ()) m1 => ∃ st1 ex1 td1 es1, LkDecodePreservesReach st st1 roots SoKeepM ∧
      (r = 0#64 → SoRunM roots F_out st1 ex1 envData td1 es1 m1) ∧
      (r ≠ 0#64 → ∃ rv, LiveExprIn st1.1 r rv ∧
        SoRunM (bagAdd (bagSingle r) roots) F_out st1 ex1 envData td1 es1 m1), ?_, ?_⟩⟩
  · refine hΨFn _ _ _ _ (hAllocSafe roots st ex tcData (Fops 0#32) mw _ hRun.1 hRun.2.1
      (hmw1 mw hmw) (fun stA exA tdA mA hpA hEnvA hTcA hmA => by
        simp only [↓reduceIte]
        exact sfV3Opaque_allocFail hOutNe hpA hEnvA hTcA hmA fun m2 hp2 hR2 =>
          ⟨stA, exA, tdA, 15#32, hp2, fun _ => hR2, fun h => absurd rfl h⟩)
      fun tc stA exA tdA Ftc mA htc hpA hEnvA hTcA hmA hFreeA => ?_)
    dsimp only; rw [ite_eq_right htc]; have hpAR := hpA.mono (fun _ h => h) sfV3Opaque_keep_ops
    exact hOpSafe roots tc a0 a1 eV stA exA tdA Ftc (Fops 0#32) mA _ htc
      (liveExprIn_mono_on hpAR.2 (heapClosed_reach st.1 _) hA0R hA0) (hP1 stA hpAR) hEnvA hTcA hmA
      (fun te stB exB tdB Rte mB hpB hEnvB hTcB hTe hmB =>
        ⟨te, Rte, hTe, sfV3Opaque_writeErr_free hOutNe hEnvB hTcB hmB hFreeA
          fun stC exC mC hpC hRunC => ⟨stC, exC, tdB, _,
            (hpAR.trans (hpB.mono (fun _ h => h) sfV3Opaque_keep_ops)).trans hpC,
            fun _ => hRunC, fun h => absurd rfl h⟩⟩)
      fun r rv te stB exB tdB Rte mB hr hrv hpB hEnvB hTcB hTe hmB =>
        ⟨te, Rte, hTe, sfV3Opaque_writeErr_free hOutNe hEnvB hTcB hmB hFreeA
          fun stC exC mC hpC hRunC => ⟨stC, exC, tdB, _,
            (hpAR.trans (hpB.mono (fun _ h => h) sfV3Opaque_keep_ops)).trans (pr_dropL hpC),
            fun h0 => absurd h0 hr, fun _ => ⟨rv, liveExprIn_mono_on hpC.2
              (heapClosed_reach stB.1 _)
              (TwoZoneReach.root (by dsimp only [bagAdd, bagSingle]; simp; omega)) hrv, hRunC⟩⟩⟩
  · rintro r m1 ⟨st1, ex1, td1, es1, hp1, hR0, hRNe⟩; by_cases hr : r = 0#64
    · subst hr; have hRun1 := hR0 rfl
      refine ⟨es1, _, by have hm1 := hRun1.2.2; unfold lkAddDeclTcOpsMem at hm1; fperm hm1, ?_⟩
      rw [ite_eq_left (Or.inr rfl), ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
      simp only [↓reduceIte]; exact hErr _ st1 ex1 td1 es1 m1 hp1 hRun1
    · obtain ⟨rv, hrv, hRun1⟩ := hRNe hr
      refine ⟨es1, _, by have hm1 := hRun1.2.2; unfold lkAddDeclTcOpsMem at hm1; fperm hm1, ?_⟩
      by_cases he1 : es1 ≠ 0#32 ∨ r = 0#64
      · rw [ite_eq_left he1, ite_eq_left hr]
        exact sfV3Opaque_decPtr_step hRun1 fun _ st2 ex2 m2 hp2 hR2 => by
          simp only [↓reduceIte]; exact hErr _ st2 ex2 td1 es1 m2 (hp1.trans hp2) hR2
      · rw [ite_eq_right he1]; simp only [Bool.true_eq_false, ↓reduceIte]
        exact hOk r rv st1 ex1 td1 es1 m1 hr hrv hp1 hRun1
private theorem sfV3Opaque_v2_isDefEq_step {tP sP : BitVec 64} {tV sV : LkExpr} {es0 : BitVec 32}
    {roots ex : Bag} {st : DecodeSt} {m : Mem 64} {Qerr : BitVec 32 → Mem 64 → Prop}
    {Qok : Bool → Mem 64 → Prop} (hOutNe : opsRaw + 48#64 ≠ 0#64)
    (hΨDE : ∀ xs m0 Q0 X0, lkSfAdIsDefEqSpec S_alloc S_deq S_free xs m0 Q0 X0 →
      Ψ pDE [i64, i64, i32, i64, i64, i64] [i32] xs m0 Q0 X0)
    (hRun : SoRunM roots F_out st ex envData tcData es0 m)
    (hAllocSafe : sfV3OpaqueAllocSafe rt envRaw stRaw ctxRaw envData S_alloc S_free)
    (hDeqSafe : sfV3OpaqueDeqSafe rt envRaw stRaw ctxRaw envData S_deq)
    (hT : LiveExprIn st.1 tP tV) (hTR : HeapReach st.1 (fun q => 0 < roots q) tP)
    (hS : LiveExprIn st.1 sP sV) (hSR : HeapReach st.1 (fun q => 0 < roots q) sP)
    (hErr : ∀ err st' ex' td' es' m', LkDecodePreservesReach st st' roots SoKeepM →
      SoRunM roots F_out st' ex' envData td' es' m' → Qerr err m')
    (hOk : ∀ deq st' ex' td' es' m', LkDecodePreservesReach st st' roots SoKeepM →
      SoRunM roots F_out st' ex' envData td' es' m' → Qok deq m') :
    lkExpBoolCps (lkTcIsDefEqExtSpec Ψ) (rt, opsRaw, envRaw, 1#32, tP, sP, ()) Qerr Qok m := by
  dsimp only [lkExpBoolCps, lkCps, lkTcIsDefEqExtSpec]
  let Fops (es : BitVec 32) : Mem 64 → Prop := SoOpsM es 0#32 ⋆ F_out
  refine ⟨pDE, ctxRaw, es0, _, by have hm := hRun.2.2; unfold lkAddDeclTcOpsMem at hm; fperm hm,
    fun mw hmw => ⟨fun (_r, ()) m1 => ∃ st1 ex1 td1 es1, LkDecodePreservesReach st st1 roots SoKeepM
      ∧ SoRunM roots F_out st1 ex1 envData td1 es1 m1, ?_, ?_⟩⟩
  · refine hΨDE _ _ _ _ (hAllocSafe roots st ex tcData (Fops 0#32) mw _ hRun.1 hRun.2.1
      (by dsimp only [Fops]; unfold lkAddDeclTcOpsMem; fperm hmw)
      (fun stA exA tdA mA hpA hEnvA hTcA hmA => by
        simp only [↓reduceIte]
        exact sfV3Opaque_allocFail hOutNe hpA hEnvA hTcA hmA fun m2 hp2 hR2 =>
          ⟨stA, exA, tdA, 15#32, hp2, hR2⟩)
      fun tc stA exA tdA Ftc mA htc hpA hEnvA hTcA hmA hFreeA => ?_)
    dsimp only; rw [ite_eq_right htc]; have hpAR := hpA.mono (fun _ h => h) sfV3Opaque_keep_ops
    refine hDeqSafe roots tc tP sP tV sV stA exA tdA Ftc (Fops 0#32) mA _ htc
      (liveExprIn_mono_on hpAR.2 (heapClosed_reach st.1 _) hTR hT)
      (liveExprIn_mono_on hpAR.2 (heapClosed_reach st.1 _) hSR hS) hEnvA hTcA hmA
      fun r te stB exB tdB Rte mB hpB hEnvB hTcB hTe hmB => by
        have hpBR := hpB.mono (fun _ h => h) sfV3Opaque_keep_ops
        by_cases hr2 : r = 2#32
        · rw [ite_eq_left hr2]; exact ⟨te, Rte, hTe hr2,
            sfV3Opaque_writeErr_free hOutNe hEnvB hTcB hmB hFreeA fun stC exC mC hpC hRunC =>
              ⟨stC, exC, tdB, _, (hpAR.trans hpBR).trans hpC, hRunC⟩⟩
        · rw [ite_eq_right hr2]; exact sfV3Opaque_writeErr_free hOutNe hEnvB hTcB hmB hFreeA
            fun stC exC mC hpC hRunC => ⟨stC, exC, tdB, 0#32, (hpAR.trans hpBR).trans hpC, hRunC⟩
  · rintro r m1 ⟨st1, ex1, td1, es1, hp1, hRun1⟩
    refine ⟨es1, _, by have hm1 := hRun1.2.2; unfold lkAddDeclTcOpsMem at hm1; fperm hm1, ?_⟩
    by_cases hes : es1 ≠ 0#32
    · rw [ite_eq_left hes]; simp only [↓reduceIte]; exact hErr es1 st1 ex1 td1 es1 m1 hp1 hRun1
    · rw [ite_eq_right hes]; simp only [Bool.true_eq_false, ↓reduceIte]
      exact hOk (decide (r ≠ 0#32)) st1 ex1 td1 es1 m1 hp1 hRun1
private theorem sfV3Opaque_envStoreConst_step {ci : BitVec 64} {es0 : BitVec 32}
    {ciV : LkConstInfo} {rest ex : Bag} {st : DecodeSt} {m : Mem 64} {Q : Post [.bool, i32]}
    (hrtNe : rt ≠ 0#64) (hCi : LiveCInfoIn st.1 ci ciV)
    (hCiR : HeapReach st.1 (fun q => 0 < rest q) ci) (hUpdSafe : sfV3OpaqueUpdSafe rt envRaw S_upd)
    (hRun : SoRunM rest F_out st ex envData tcData es0 m)
    (hCont : ∀ ok err st' ex' envData' m', LkDecodePreservesReach st st' rest SoKeepM →
      SoRunM rest F_out st' ex' envData' tcData es0 m' → Q (ok, err, ()) m') :
    lkEnvStoreConstSpec lkSfEnvAddConstLocalSpec (fun _ _ _ _ => False) S_upd
      (rt, 0#64, envRaw, ci, 1#32, ()) m Q (fun _ _ _ _ => False) := by
  rcases hRun with ⟨hEnv, hTc, hm⟩; unfold sfV3OpaqueCoreMem at hm
  dsimp only [lkEnvStoreConstSpec]; rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  rw [bagAdd_r] at hm
  have hStep : ∀ {stA stB : DecodeSt} {rA : Bag}, sfSafeTcInv stA stRaw envRaw tcData →
      LkDecodePreservesReach stA stB (bagAdd rA (bagAdd tcData.bag rest))
        (fun q => q = envRaw ∨ ∀ mF, (tcData.mem stA stRaw rt 0#64 envRaw ⋆ SoCtxM ⋆
          SoOpsM es0 0#32 ⋆ F_out) mF → q ∈ mF) →
      sfSafeTcInv stB stRaw envRaw tcData ∧
      (∀ mx, tcData.mem stA stRaw rt 0#64 envRaw mx → tcData.mem stB stRaw rt 0#64 envRaw mx) ∧
      LkDecodePreservesReach stA stB rest SoKeepM := fun hTcA hp =>
    ⟨sfSafeTcInv_preserve hTcA
      (hp.1.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)) (fun _ h => False.elim h)),
     sfAd_lift_td_mem_ad (ro := SoRo) (addrs := SoAddrs) (tcData := tcData) (le := 0#32)
      (errSlot := es0) (F_out := F_out) (hp.1.mono (fun _ h => h) fun q hq => by
        dsimp only [sfV3OpaqueAddrs] at hq; exact hq.elim Or.inl fun hF => Or.inr hF),
     hp.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) fun q hq =>
      sfAdKeep_of_env_F (addrs := SoAddrs) (tcData := tcData) (le := 0#32) (errSlot := es0)
        (F_out := F_out) q hq⟩
  refine sfSafeEnv_addConst_step hrtNe hEnv hCi (by fperm hm) fun rc st1 ed1 m1 hp1 hEnv1 hm1 => ?_
  obtain ⟨hTc1, hTdM1, hp1R⟩ := hStep hTc (hp1.mono (fun _ h => h) fun q hq =>
    hq.elim Or.inl fun hF => Or.inr fun _ hmF => hF _ (by fperm hmF))
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc]; rw [bagAdd_r] at hm1
    exact hCont false (lkQuotErrOfEnvRc rc) st1 ex ed1 m1 hp1R
      ⟨hEnv1, hTc1, by unfold sfV3OpaqueCoreMem; fperm (sep_mono hTdM1 (by fperm hm1))⟩
  · rw [ite_eq_right hrc, ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    have hCi1 : LiveCInfoIn st1.1 ci ciV :=
      (lkDecodeDenNz_mono_on (st := st) (st' := st1) hp1R.2 (heapClosed_reach st.1 _)
        hCiR (v := .cinfo ciV) ⟨by cases ciV with
          | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _
          | inductInfo _ | ctorInfo _ | recInfo _ => rcases hCi with ⟨_, hc, _⟩; exact hc.1, hCi⟩).2
    refine hUpdSafe hEnv1 hCi1 (by fperm (sep_mono hTdM1 (by fperm hm1)))
      fun _ st2 ex2 ed2 m2 hp2 hEnv2 hm2 => ?_
    obtain ⟨hTc2, hTdM2, hp2R⟩ := hStep hTc1 (hp2.mono (fun _ h => h) fun q hq =>
      hq.elim Or.inl fun hF => Or.inr fun _ hmF => hF _ (by fperm hmF))
    rw [bagAdd_r (a := ed2.bag), bagAdd_al] at hm2
    exact hCont true 0#32 st2 (bagAdd ex2 ex) ed2 m2 (hp1R.trans hp2R)
      ⟨hEnv2, hTc2, by unfold sfV3OpaqueCoreMem; fperm (sep_mono hTdM2 (by fperm hm2))⟩
section CheckSteps
variable (hrtNe : rt ≠ 0#64) (henvNe : envRaw ≠ 0#64) (hOpsNe : opsRaw ≠ 0#64)
  (hOutNe : opsRaw + 48#64 ≠ 0#64)
  (hΨChk : ∀ xs m0 Q0 X0, lkSfAdExprCbSpec S_alloc S_chk S_free 13#32 xs m0 Q0 X0 →
    Ψ pChk [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0 X0)
  (hAllocSafe : sfV3OpaqueAllocSafe rt envRaw stRaw ctxRaw envData S_alloc S_free)
  (hChkSafe : sfV3OpaqueExprOpSafe rt envRaw stRaw ctxRaw envData
    (fun H p => ∃ lps, LiveLpsIn H p lps) S_chk) (hStSafe : sfV3OpaqueStSafe rt S_st)
include hrtNe henvNe hOpsNe hOutNe hΨChk hAllocSafe hChkSafe hStSafe
private theorem sfV3Opaque_checkConstantVal_step {cval : BitVec 64} {cv : LkConstantVal}
    {rest ex : Bag} {st : DecodeSt} {es0 : BitVec 32} {m : Mem 64} {Q : Post [.bool, i32]}
    (hΨES : ∀ xs m0 Q0 X0, lkSfAdExprCbSpec S_alloc S_es S_free 7#32 xs m0 Q0 X0 →
      Ψ pES [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hEsSafe : sfV3OpaqueExprOpSafe rt envRaw stRaw ctxRaw envData
      (fun H p => ∃ e, LiveExprIn H p e) S_es)
    (hCv : cv.Realizes st.1 LkPersistMap.empty cval)
    (hCvR : HeapReach st.1 (fun q => 0 < rest q) cval)
    (hRun : SoRunM rest F_out st ex envData tcData es0 m)
    (hCont : ∀ ok err st' ex' td' es' m', LkDecodePreservesReach st st' rest SoKeepM →
      SoRunM rest F_out st' ex' envData td' es' m' → Q (ok, err, ()) m') :
    lkLeanCheckConstantValExtSpec Ψ S_st (rt, 0#64, envRaw, cval, 1#32, opsRaw, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases cv with ⟨nm, lps, ty⟩; rcases hCv with ⟨np, lp, tp, hcvC, hnm, hlps, hty⟩
  have hlpR := reach_ctor_child_ad hCvR hcvC (List.mem_cons_of_mem _ List.mem_cons_self)
  have htpR := reach_ctor_child_ad hCvR hcvC
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hFail0 : ∀ e, Q (false, e, ()) m :=
    fun e => hCont false e st ex tcData es0 m (LkDecodePreservesReach.refl _ _ _) hRun
  have hOkRc0 : ∀ (rc : BitVec 32) (P : Mem 64 → Prop), (rc = 0#32 → P m) →
      lkExpVoidCps lkExpectOkRcSpec (rt, rc, ()) (fun e m' => Q (false, e, ()) m') P m :=
    fun rc P hP => by
      dsimp only [lkCps, lkExpVoidCps, lkExpectOkRcSpec]
      by_cases h : rc ≠ 0#32
      · rw [ite_eq_left h]; simp only [↓reduceIte]; exact hFail0 rc
      · rw [ite_eq_right h]; simp only [Bool.true_eq_false, ↓reduceIte]
        exact hP (Classical.not_not.mp h)
  dsimp only [lkLeanCheckConstantValExtSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe,
    not_or.mpr ⟨hcvC.1, by rw [hcvC.2.1]; decide⟩⟩⟩), ite_eq_right hOpsNe]
  refine ⟨pChk, pES, _, by have h := hRun.2.2; unfold lkAddDeclTcOpsMem at h; fperm h, ?_⟩
  by_cases hcb : pChk = 0#64 ∨ pES = 0#64
  · rw [ite_eq_left hcb]; exact hFail0 13#32
  rw [ite_eq_right hcb]; have hm0 := sfV3Opaque_hm_split hRun
  refine lkDecode_fieldGet0_ctor_ad hm0 hcvC ?_; refine lkDecode_fieldGet1_ctor_ad hm0 hcvC ?_
  refine lkDecode_fieldGet2_ctor_ad hm0 hcvC ?_; dsimp only [lkCps, lkCheckNameLocalSpec]
  rw [ite_eq_right (not_or.mpr ⟨henvNe, liveNameIn_ne_zero_so hnm⟩)]
  refine sfSafeEnv_contains_step hRun.1 hnm (by
      have h := hm0; rw [bagAdd_r] at h; exact (by fperm h :
        (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd ex (bagAdd tcData.bag rest))) ⋆
         envData.mem st envRaw ⋆ (tcData.mem st stRaw rt 0#64 envRaw ⋆ SoCtxM ⋆
          SoOpsM es0 0#32 ⋆ F_out)) m)) fun rcNm _ => hOkRc0 _ _ fun _ => ?_
  dsimp only [lkCps, lkCheckDupUnivParamsSpec]; rw [ite_eq_right (liveLpsIn_ne_zero_ad hlps)]
  refine ⟨lps, lkDecodeInv_liveLps_to_upNameListAt_ad hm0 hlps, hOkRc0 _ _ fun _ => ?_⟩
  refine sfV3Opaque_exprChecks_step hStSafe hty htpR hRun
    (fun err st1 ex1 m1 hp1 hRun1 => hCont false err st1 ex1 tcData es0 m1 hp1 hRun1)
    fun st1 ex1 m1 hp1 hRun1 => ?_
  refine sfV3Opaque_v2_exprCb_step hOutNe (Or.inl ⟨rfl, rfl⟩) hΨChk hRun1 hAllocSafe hChkSafe
    (liveExprIn_mono_on hp1.2 (heapClosed_reach st.1 _) htpR hty) (lkHeapLeOn_reach_mono hp1.2 htpR)
    (fun stA hpA => ⟨lps, (lkDecodeDenNz_mono_on (st := st) (st' := stA) (hp1.trans hpA).2
      (heapClosed_reach st.1 _) hlpR (v := .nameList lps) ⟨liveLpsIn_ne_zero_ad hlps, hlps⟩).2⟩)
    (fun err st2 ex2 td2 es2 m2 hp2 hRun2 =>
      hCont false err st2 ex2 td2 es2 m2 (hp1.trans hp2) hRun2)
    fun sortE sortV st2 ex2 td2 es2 m2 _ hSe2 hp2 hRun2 => ?_
  have hp02 := hp1.trans hp2
  have hty2 := liveExprIn_mono_on hp02.2 (heapClosed_reach st.1 _) htpR hty
  have htpR2 : HeapReach st2.1 (fun q => 0 < bagAdd (bagSingle sortE) rest q) tp :=
    heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) (lkHeapLeOn_reach_mono hp02.2 htpR)
  refine sfV3Opaque_v2_exprCb_step hOutNe (Or.inr ⟨rfl, rfl⟩) hΨES hRun2 hAllocSafe hEsSafe hSe2
    (TwoZoneReach.root (by dsimp only [bagAdd, bagSingle]; simp; omega))
    (fun stA hpA => ⟨ty, liveExprIn_mono_on hpA.2 (heapClosed_reach st2.1 _) htpR2 hty2⟩)
    (fun err st3 ex3 td3 es3 m3 hp3 hR3 => sfV3Opaque_decPtr_step hR3 fun _ st4 ex4 m4 hp4 hR4 =>
      hCont false err st4 ex4 td3 es3 m4 (hp02.trans ((pr_dropL hp3).trans hp4)) hR4)
    fun ens _ st3 ex3 td3 es3 m3 _ _ hp3 hRun3 =>
      sfV3Opaque_decPtr_step hRun3 fun _ st4 ex4 m4 hp4 hRun4 =>
      sfV3Opaque_decPtr_step hRun4 fun _ st5 ex5 m5 hp5 hRun5 => hCont true 0#32 st5 ex5 td3 es3 m5
        (hp02.trans ((pr_dropL hp3).trans ((pr_dropL hp4).trans hp5))) hRun5
private theorem sfV3Opaque_checkValHasType_step {cval valp : BitVec 64} {cv : LkConstantVal}
    {val : LkExpr} {rest ex : Bag} {st : DecodeSt} {es0 : BitVec 32} {m : Mem 64}
    {Q : Post [.bool, i32]}
    (hΨDE : ∀ xs m0 Q0 X0, lkSfAdIsDefEqSpec S_alloc S_deq S_free xs m0 Q0 X0 →
      Ψ pDE [i64, i64, i32, i64, i64, i64] [i32] xs m0 Q0 X0)
    (hDeqSafe : sfV3OpaqueDeqSafe rt envRaw stRaw ctxRaw envData S_deq)
    (hCv : cv.Realizes st.1 LkPersistMap.empty cval)
    (hCvR : HeapReach st.1 (fun q => 0 < rest q) cval)
    (hVal : LiveExprIn st.1 valp val) (hValR : HeapReach st.1 (fun q => 0 < rest q) valp)
    (hRun : SoRunM rest F_out st ex envData tcData es0 m)
    (hCont : ∀ ok err st' ex' td' es' m', LkDecodePreservesReach st st' rest SoKeepM →
      SoRunM rest F_out st' ex' envData td' es' m' → Q (ok, err, ()) m') :
    lkLeanCheckValHasTypeExtSpec Ψ S_st (rt, envRaw, cval, valp, 1#32, opsRaw, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases cv with ⟨nm, lps, ty⟩; rcases hCv with ⟨np, lp, tp, hcvC, _, hlps, hty⟩
  have hlpR := reach_ctor_child_ad hCvR hcvC (List.mem_cons_of_mem _ List.mem_cons_self)
  have htpR := reach_ctor_child_ad hCvR hcvC
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  dsimp only [lkLeanCheckValHasTypeExtSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe,
    not_or.mpr ⟨hcvC.1, by rw [hcvC.2.1]; decide⟩⟩⟩), ite_eq_right hOpsNe]
  refine ⟨pChk, pDE, _, by have h := hRun.2.2; unfold lkAddDeclTcOpsMem at h; fperm h, ?_⟩
  by_cases hcb : pChk = 0#64 ∨ pDE = 0#64
  · rw [ite_eq_left hcb]
    exact hCont false 13#32 st ex tcData es0 m (LkDecodePreservesReach.refl _ _ _) hRun
  rw [ite_eq_right hcb]
  refine sfV3Opaque_exprChecks_step hStSafe hVal hValR hRun
    (fun err st1 ex1 m1 hp1 hRun1 => hCont false err st1 ex1 tcData es0 m1 hp1 hRun1)
    fun st1 ex1 m1 hp1 hRun1 => ?_
  have hm1 := sfV3Opaque_hm_split hRun1
  have hcvC1 := lkTwoZoneCtor_monoOn hp1.2.to_lkHeapMonoOn hCvR hcvC
  refine lkDecode_fieldGet1_ctor_ad hm1 hcvC1 ?_; refine lkDecode_fieldGet2_ctor_ad hm1 hcvC1 ?_
  refine sfV3Opaque_v2_exprCb_step hOutNe (Or.inl ⟨rfl, rfl⟩) hΨChk hRun1 hAllocSafe hChkSafe
    (liveExprIn_mono_on hp1.2 (heapClosed_reach st.1 _) hValR hVal)
    (lkHeapLeOn_reach_mono hp1.2 hValR)
    (fun stA hpA => ⟨lps, (lkDecodeDenNz_mono_on (st := st) (st' := stA) (hp1.trans hpA).2
      (heapClosed_reach st.1 _) hlpR (v := .nameList lps) ⟨liveLpsIn_ne_zero_ad hlps, hlps⟩).2⟩)
    (fun err st2 ex2 td2 es2 m2 hp2 hRun2 =>
      hCont false err st2 ex2 td2 es2 m2 (hp1.trans hp2) hRun2)
    fun valTy _ st2 ex2 td2 es2 m2 _ hVt2 hp2 hRun2 =>
      let hp02 := hp1.trans hp2
      sfV3Opaque_v2_isDefEq_step hOutNe hΨDE hRun2 hAllocSafe hDeqSafe hVt2
        (TwoZoneReach.root (by dsimp only [bagAdd, bagSingle]; simp; omega))
        (liveExprIn_mono_on hp02.2 (heapClosed_reach st.1 _) htpR hty)
        (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) (lkHeapLeOn_reach_mono hp02.2 htpR))
        (fun err s3 x3 d3 e3 m3 p3 r3 => sfV3Opaque_decPtr_step r3 fun _ s4 x4 m4 p4 r4 =>
          hCont false err s4 x4 d3 e3 m4 (hp02.trans ((pr_dropL p3).trans p4)) r4)
        fun deq s3 x3 d3 e3 m3 p3 r3 => sfV3Opaque_decPtr_step r3 fun _ s4 x4 m4 p4 r4 =>
          let hp04 := hp02.trans ((pr_dropL p3).trans p4)
          match deq with
          | false => by simp only [↓reduceIte]; exact hCont false 3#32 s4 x4 d3 e3 m4 hp04 r4
          | true => by simp only [Bool.true_eq_false, ↓reduceIte]
                       exact hCont true 0#32 s4 x4 d3 e3 m4 hp04 r4
end CheckSteps
private theorem lkEnvStoreConstSpec_mono_so {S_add S_upd : Spec [i64, i64, i64, i64] [i32]}
    (hA : SpecMono S_add) (hU : SpecMono S_upd) :
    SpecMono (lkEnvStoreConstSpec S_add (fun _ _ _ _ => False) S_upd) := by
  rintro ⟨rt, pool, env, ci, chk, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkEnvStoreConstSpec] at h ⊢
  by_cases hc : chk ≠ 0#32
  · rw [ite_eq_left hc] at h ⊢; refine hA _ _ _ _ _ _ h fun ⟨rc, ⟨⟩⟩ m1 h1 => ?_
    by_cases hrc : rc ≠ 0#32
    · rw [ite_eq_left hrc] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right hrc, ite_eq_left hc] at h1 ⊢; exact hU _ _ _ _ _ _ h1 fun _ _ h2 => hi _ _ h2
  · rw [ite_eq_right hc] at h ⊢; exact False.elim h
end SafeOpaquePriv
section TotalSafeSafeOpaque
variable {maxDepth : Nat} {Ψ : CodeSpecEnv} {S_alloc : Spec [i64, i64, i64, i32] [i64]}
  {S_chk S_es : Spec [i64, i64, i64] [i64]} {S_deq : Spec [i64, i64, i64] [i32]}
  {S_free : Spec [i64] []} {S_st : Spec [i64, i64] [i32]} {S_upd : Spec [i64, i64, i64, i64] [i32]}
  {S_quot : Spec [i64, i64, i64] [i32]}
  {rt envRaw stRaw declPtr ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64} {cCap oCap : Nat}
  {ov : LkOpaqueVal} {st : DecodeSt} {restRoots : Bag} {envData : LkDecodeEnvData}
  {tcData : LkDecodeTcStateData} {F_frame : Mem 64 → Prop} {m : Mem 64}
  (hrtNe : rt ≠ 0#64) (henvNe : envRaw ≠ 0#64) (hSafe : LkSafeOpaqueOk maxDepth ov)
  (hEnv : sfSafeEnvInv st envRaw envData) (hTc : sfSafeTcInv st stRaw envRaw tcData)
  (hden : lkDecodeModel.denDecl st declPtr (.opaqueDecl ov)) (hrootD : 0 < restRoots declPtr)
  (hopsLive : lkDecodeModel.rawLive st opsRaw 56 oCap)
  (hAllocSafe : sfV3OpaqueAllocSafe rt envRaw stRaw ctxRaw envData S_alloc S_free)
  (hChkSafe : sfV3OpaqueExprOpSafe rt envRaw stRaw ctxRaw envData
    (fun H p => ∃ lps, LiveLpsIn H p lps) S_chk)
  (hEsSafe : sfV3OpaqueExprOpSafe rt envRaw stRaw ctxRaw envData
    (fun H p => ∃ e, LiveExprIn H p e) S_es)
  (hDeqSafe : sfV3OpaqueDeqSafe rt envRaw stRaw ctxRaw envData S_deq)
  (hStSafe : sfV3OpaqueStSafe rt S_st) (hUpdSafe : sfV3OpaqueUpdSafe rt envRaw S_upd)
  (hm : (sfV3OpaqueCoreMem rt envRaw stRaw ctxRaw st bagEmpty envData tcData restRoots ⋆
    lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
    lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame) m)
include hrtNe henvNe hSafe hEnv hTc hden hrootD hopsLive
  hAllocSafe hChkSafe hEsSafe hDeqSafe hStSafe hUpdSafe hm
/-- **Total Memory Safety of `lk_env_add_decl` on Safe `LK_DECL_OPAQUE` (`XPost := False`)**. -/
theorem lk_env_add_decl_safe_opaque_v2_ext_total_safe
    (hΨChk : ∀ xs m0 Q0 X0, lkSfAdExprCbSpec S_alloc S_chk S_free 13#32 xs m0 Q0 X0 →
      Ψ pChk [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hΨES : ∀ xs m0 Q0 X0, lkSfAdExprCbSpec S_alloc S_es S_free 7#32 xs m0 Q0 X0 →
      Ψ pES [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hΨDE : ∀ xs m0 Q0 X0, lkSfAdIsDefEqSpec S_alloc S_deq S_free xs m0 Q0 X0 →
      Ψ pDE [i64, i64, i32, i64, i64, i64] [i32] xs m0 Q0 X0) :
    lkCps (lkEnvAddDeclExtSpec Ψ S_st S_upd S_quot) (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ())
      (sfV3OpaquePost rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        cCap oCap ov st restRoots F_frame) m := by
  let F_out : Mem 64 → Prop :=
    lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆ lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame
  have hOpsNe := hopsLive.2.1; have hOutNe := ops_add48_ne_zero_ad hopsLive
  have hDeclR : HeapReach st.1 (fun q => 0 < restRoots q) declPtr := TwoZoneReach.root hrootD
  have hM0 := lkSafeOpaqueOk_no_mdata hSafe
  have hRun0 : sfV3OpaqueRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      restRoots F_out st bagEmpty envData tcData 0#32 m := ⟨hEnv, hTc, by dsimp [F_out]; fperm hm⟩
  have hFin : ∀ {rc : BitVec 32} {st' ex' ed' td' es' m'},
      LkDecodePreservesReach st st' restRoots (SfAdKeep envRaw stRaw ctxRaw opsRaw F_out) →
      sfV3OpaqueRunMem rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        restRoots F_out st' ex' ed' td' es' m' →
      sfV3OpaquePost rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        cCap oCap ov st restRoots F_frame (rc, ()) m' := fun hp hR =>
    ⟨hSafe.1, hM0.1, hM0.2.2.1, _, _, _, _, _, hp.1.mono (fun _ h => h) fun q hq =>
      hq.elim Or.inl fun hq => hq.elim (Or.inr ∘ Or.inl) fun hq =>
        hq.elim (Or.inr ∘ Or.inr ∘ Or.inl) fun hq =>
        hq.elim (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl)
          (fun hF => Or.inr (Or.inr (Or.inr (Or.inr fun _ hmOut => mem_of_sep_r_ad hmOut hF)))),
      hR.1, hR.2.1, by have hm' := hR.2.2; dsimp only [F_out] at hm'; fperm hm'⟩
  have hdeclNe := hden.1; rcases ov with ⟨cv, val, isU, all⟩
  rcases hden.2 with ⟨vp, hdeclC, cvp, valp, ap, hvC, hcv, hval, hall⟩
  have hvpR := reach_ctor_child_ad hDeclR hdeclC List.mem_cons_self
  have hcvR := reach_ctor_child_ad hvpR hvC List.mem_cons_self
  have hvalR := reach_ctor_child_ad hvpR hvC (List.mem_cons_of_mem _ List.mem_cons_self)
  have hm0 := sfV3Opaque_hm_split hRun0
  dsimp only [lkCps, lkEnvAddDeclExtSpec, lkCWrapVoidSpec, lkLeanAddDeclExtSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe, hdeclNe⟩⟩)]
  refine lkDecode_objTag_ctor_ad (by simp) hm0 hdeclC ?_; dsimp only
  rw [ite_eq_right (by decide : (3#32 : BitVec 32) ≠ 4#32),
    ite_eq_right (by rw [hdeclC.2.1]; decide), ite_eq_right (by decide : (3#32 : BitVec 32) ≠ 0#32),
    ite_eq_right (by decide : (3#32 : BitVec 32) ≠ 1#32),
    ite_eq_right (by decide : (3#32 : BitVec 32) ≠ 2#32), ite_eq_left rfl]
  dsimp only [lkLeanAddOpaqueGenSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe,
    not_or.mpr ⟨hdeclNe, by rw [hdeclC.2.1]; decide⟩⟩⟩)]
  refine lkDecode_objTag_ctor_ad (by simp) hm0 hdeclC ?_; dsimp only
  rw [ite_eq_right (by decide : ¬ (3#32 : BitVec 32) ≠ 3#32)]
  refine lkDecode_fieldGet0_ctor_ad hm0 hdeclC ?_; dsimp only
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  refine lkDecode_ctorGet0_ctor_ad hm0 hvC ?_; refine lkDecode_fieldGet1_ctor_ad hm0 hvC ?_
  dsimp only [lkCps, lkExpVoidCps]
  refine sfV3Opaque_checkConstantVal_step hrtNe henvNe hOpsNe hOutNe hΨChk hAllocSafe hChkSafe
    hStSafe hΨES hEsSafe hcv hcvR hRun0 fun ok1 _ st1 ex1 td1 es1 m1 hp1 hRun1 => ?_
  cases ok1
  · simp only [↓reduceIte]; exact hFin hp1 hRun1
  simp only [Bool.true_eq_false, ↓reduceIte]
  refine sfV3Opaque_checkValHasType_step hrtNe henvNe hOpsNe hOutNe hΨChk hAllocSafe hChkSafe
    hStSafe hΨDE hDeqSafe (liveCValIn_mono_on hp1.2 (heapClosed_reach st.1 _) hcvR hcv)
    (lkHeapLeOn_reach_mono hp1.2 hcvR)
    (liveExprIn_mono_on hp1.2 (heapClosed_reach st.1 _) hvalR hval)
    (lkHeapLeOn_reach_mono hp1.2 hvalR) hRun1 fun ok2 _ st2 ex2 td2 es2 m2 hp2 hRun2 => ?_
  have hp02 := hp1.trans hp2; cases ok2
  · simp only [↓reduceIte]; exact hFin hp02 hRun2
  simp only [Bool.true_eq_false, ↓reduceIte]
  have hCi2 : LiveCInfoIn st2.1 declPtr (.opaqueInfo ⟨cv, val, isU, all⟩) :=
    (lkDecodeDenNz_mono_on (st := st) (st' := st2) hp02.2 (heapClosed_reach st.1 _)
      hDeclR (v := .cinfo (.opaqueInfo ⟨cv, val, isU, all⟩))
      ⟨hdeclNe, vp, hdeclC, cvp, valp, ap, hvC, hcv, hval, hall⟩).2
  exact sfV3Opaque_envStoreConst_step hrtNe hCi2 (lkHeapLeOn_reach_mono hp02.2 hDeclR)
    hUpdSafe hRun2 fun _ _ st3 ex3 ed3 m3 hp3 hRun3 => hFin (hp02.trans hp3) hRun3
/-- **Compiled `lk_env_add_decl.body` + V2 Callbacks Total-Safety Theorem on Safe Opaque**. -/
theorem lk_env_add_decl_body_safe_opaque_v2_total_safe (ro : RoState) (Γ : Env)
    (hAlM : SpecMono S_alloc) (hChkM : SpecMono S_chk) (hEsM : SpecMono S_es)
    (hDeqM : SpecMono S_deq) (hFrM : SpecMono S_free) (hStM : SpecMono S_st)
    (hUpdM : SpecMono S_upd) (hQM : SpecMono S_quot)
    (hAlloc : Γ.Has "lk_sf_v2_alloc_tc" S_alloc) (hChk : Γ.Has "lk_tc_check" S_chk)
    (hEs : Γ.Has "lk_tc_ensure_sort" S_es) (hDeq : Γ.Has "lk_tc_is_def_eq" S_deq)
    (hMap : Γ.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec)
    (hFree : Γ.Has "lk_sf_v2_free_tc" S_free)
    (hLean : Γ.Has "lean__add_decl" (sfV3OpaqueLeanAddDeclSpec Ψ S_st S_upd S_quot))
    (hΨChkBody : ∀ xs m0 Q0 X0, Func.wp Γ lk_sf_v2_ad_check.body xs m0 Q0 X0 →
      Ψ pChk [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hΨESBody : ∀ xs m0 Q0 X0, Func.wp Γ lk_sf_v2_ad_ensure_sort.body xs m0 Q0 X0 →
      Ψ pES [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hΨDEBody : ∀ xs m0 Q0 X0, Func.wp Γ lk_sf_v2_ad_is_def_eq.body xs m0 Q0 X0 →
      Ψ pDE [i64, i64, i32, i64, i64, i64] [i32] xs m0 Q0 X0) :
    Func.wpRoInd ro Γ Ψ lk_env_add_decl.body (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) m
      (sfV3OpaquePost rt envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        cCap oCap ov st restRoots F_frame) (fun _ _ _ _ => False) := by
  have hcvM := lkLeanCheckConstantValExtSpec_mono Ψ hStM
  have hvtM := lkLeanCheckValHasTypeExtSpec_mono Ψ hStM
  have hSM := lkEnvStoreConstSpec_mono_so lkSfEnvAddConstLocalSpec_mono hUpdM
  exact lk_env_add_decl_wp ro Γ Ψ _
    (lkLeanAddDeclExtSpec_mono Ψ hQM (lkLeanAddAxiomGenSpec_mono hcvM hSM)
      (lkLeanAddDefnGenSpec_mono hcvM hvtM hSM lkEnvEraseExtSpec_mono)
      (lkLeanAddThmGenSpec_mono Ψ hcvM hvtM hSM) (lkLeanAddOpaqueGenSpec_mono hcvM hvtM hSM)
      (lkLeanAddMutualExtSpec_mono hcvM hvtM hSM)) hLean _ _ _ _
    (lk_env_add_decl_safe_opaque_v2_ext_total_safe hrtNe henvNe hSafe hEnv hTc hden hrootD
      hopsLive hAllocSafe hChkSafe hEsSafe hDeqSafe hStSafe hUpdSafe hm
      (fun xs m0 Q0 X0 hs => hΨChkBody xs m0 Q0 X0
        (lk_sf_v2_ad_check_wp_so Γ hAlM hChkM hFrM hAlloc hChk hMap hFree xs m0 Q0 X0 hs))
      (fun xs m0 Q0 X0 hs => hΨESBody xs m0 Q0 X0
        (lk_sf_v2_ad_ensure_sort_wp_so Γ hAlM hEsM hFrM hAlloc hEs hMap hFree xs m0 Q0 X0 hs))
      (fun xs m0 Q0 X0 hs => hΨDEBody xs m0 Q0 X0
        (lk_sf_v2_ad_is_def_eq_wp_so Γ hAlM hDeqM hFrM hAlloc hDeq hMap hFree xs m0 Q0 X0 hs)))
end TotalSafeSafeOpaque
/-! ## 4. Compiled `lk_env_add_decl` Functional Soundness for Safe `LK_DECL_OPAQUE` -/
/-- Exact non-unfolding semantic outcome of accepting a safe `LK_DECL_OPAQUE`. -/
@[expose] def sfV3OpaqueCastBPost (budSub bud : VBudget)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (den : LkHeapDen)
    (env : Spec.VEnv) (lkenv : LkEnv) (envPtr : BitVec 64) (ov : LkOpaqueVal)
    (okVal : List Nat → Prop) (m' : Mem 64) : Prop :=
  let nm := lkNameToVName ov.toConstantVal.name; let uv := ov.toConstantVal.levelParams.length
  ∃ (lkenv' : LkEnv) (ty' val' : VExpr) (M' : ConstInterp boundedHierarchy8),
    let env' := env.addConstRaw nm ⟨uv, ty'⟩
    let budSub' := budSafeOpaque budSub nm okVal; let bud' := budSafeOpaque bud nm okVal
    den.denEnv m' envPtr lkenv' ∧ lkenv.addConst (.opaqueInfo ov) = some lkenv' ∧
    TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.toConstantVal.type ty' ∧
    TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.value val' ∧
    AddDeclCastB (fun k => k ≤ 8) budSub bud env oc (.thm nm uv ty' val') budSub' bud' env' ∧
    WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc ∧
    TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc lkenv' ∧
    EnvFreshAligned lkenv' env' ∧ EnvModel boundedHierarchy8 bud' env' M' ∧
    (env.constants stdFalseName = some ⟨0, .sort .zero⟩ →
      ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc 0 (fun _ => 0) [] t
        (.const stdFalseName []))
private theorem cSpec_mono_so {Γ : Env} {f : Sym} {as bs : List Ty} :
    SpecMono (cSpec Γ f as bs) :=
  fun _ _ _ _ _ _ ⟨Q', h', hq'⟩ hi => ⟨Q', h', fun r m' hx => hi r m' (hq' r m' hx)⟩
private theorem addStoreConst_so_walk {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : LkHeapDen} {rt pool envPtr declPtr : BitVec 64} {lkenv : LkEnv} {ci : LkConstInfo}
    {m1 : Mem 64} {Q2 Q2' : Post [.bool, i32]}
    (hAddF : AddConstFaithful den rt pool envPtr declPtr lkenv ci)
    (hUpdF : CleanUpdFaithful den
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32])
      rt pool envPtr declPtr)
    (hEnv1 : den.denEnv m1 envPtr lkenv) (hFresh : lkenv.find? ci.name = none)
    (hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m')
    (hOk : ∀ lkenv' m', den.denEnv m' envPtr lkenv' → lkenv.addConst ci = some lkenv' →
      Q2 (true, 0#32, ()) m' → Q2' (true, 0#32, ()) m')
    (hSpec : lkEnvStoreConstSpec
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32])
      (rt, pool, envPtr, declPtr, 1#32, ()) m1 Q2 (fun _ _ _ _ => False)) :
    lkEnvStoreConstSpec
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32])
      (rt, pool, envPtr, declPtr, 1#32, ()) m1 Q2' (fun _ _ _ _ => False) := by
  dsimp only [lkEnvStoreConstSpec, lkCps, cSpec, cCall] at hSpec ⊢
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)] at hSpec ⊢
  rcases hSpec with ⟨Qb, hAdd, hQb⟩
  obtain ⟨Q3, hIns, hQ3⟩ := lkFullLayer3Base_unwrap_add_const hAdd
  refine ⟨_, lkFullLayer3Base_enter_add_const (hAddF hEnv1 hFresh hIns),
    fun ⟨rc, ⟨⟩⟩ m2 ⟨hq3, hr⟩ => ?_⟩
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc]; exact hErr _ m2 (lkQuotErrOfEnvRc_ne_zero hrc)
      (by simpa only [ite_eq_left hrc] using hQb (rc, ()) m2 (hQ3 (rc, ()) m2 hq3))
  · have h0 : rc = 0#32 := Classical.not_not.mp hrc; subst h0
    rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32),
      ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    obtain ⟨lkenv', hDen', hAddLk⟩ := hr rfl
    exact cSpec_mono_so _ _ _ _ _ (fun _ _ _ _ => False) (hUpdF hDen' (by
      simpa only [cSpec, cCall, ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32),
        ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
        using hQb (0#32, ()) m2 (hQ3 (0#32, ()) m2 hq3)))
      fun _ m3 ⟨hq2, hDen3⟩ => hOk lkenv' m3 hDen3 hAddLk hq2
section FunctionalSoundSafeOpaque
variable {maxDepth : Nat} {budSub bud : VBudget}
  {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {Γext : Env} {Ψ : RoState → CodeSpecEnv}
  (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
  (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
  {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
  {rt pool envPtr declPtr opsPtr : BitVec 64} {ov : LkOpaqueVal} {m : Mem 64} {Q : Post [i32]}
  {okVal : List Nat → Prop}
  (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv) (hal : EnvFreshAligned lkenv env)
  (hSafe : LkSafeOpaqueOk maxDepth ov)
  (htc : TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal den addrs (Ψ ro) lkenv envPtr)
  (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal (.opaqueDecl ov))
  (hpay : AddDeclPayloadCastB budSub Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr opsPtr
    (.opaqueDecl ov) m) (hDen : den.denEnv m envPtr lkenv)
  (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl" [i64, i64, i64, i64, i32, i64] [i32]
    (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False))
include hΨm hcs htr hal hSafe htc hLvlB hpay hDen hPre
/-- **Compiled `lk_env_add_decl.body` Exact Non-Unfolding Soundness for Safe `LK_DECL_OPAQUE`**. -/
theorem lk_env_add_decl_safe_opaque_castB_sound :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' => Q (rc, ()) m' ∧
        (rc = 0#32 → sfV3OpaqueCastBPost budSub bud oc den env lkenv envPtr ov okVal m'))
      (fun _ _ _ _ => False) := by
  obtain ⟨Q2, hDecl, hQ2⟩ := lkAddDeclIndFullEnv_unwrap_add_decl hPre
  refine lk_env_add_decl_full_wpRoInd Γext Ψ hΨm ro hcs (lkAddDeclIndFullEnv_enter_add_decl ?_)
  let Q2' : Post [.bool, i32] := fun (ok, err, ()) m' => Q (if ok then 0#32 else err, ()) m' ∧
    ((if ok then 0#32 else err) = 0#32 →
      sfV3OpaqueCastBPost budSub bud oc den env lkenv envPtr ov okVal m')
  have hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m' :=
    fun e m' he hq => ⟨hQ2 false e m' hq, fun h => absurd h he⟩
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec, lkCps, lkObjTagSpec] at hDecl ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64
  · rw [ite_eq_left h0] at hDecl ⊢; exact hErr 13#32 m (by decide) hDecl
  rw [ite_eq_right h0] at hDecl ⊢; obtain ⟨hns, htag, hfields, hAddF, hUpdF⟩ := hpay
  rw [hns] at hDecl ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
  rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  rw [htag hdr Rh hmH, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_left (by decide)] at hbr ⊢
  rcases hbr with ⟨Qb, hFold, hQb⟩; rw [lkQuotAddDeclCoreSteps_take22_20] at hFold ⊢
  obtain ⟨Q3, hOp, hQ3⟩ := envFold_extract_at (lkQuotAddDeclCoreSteps_take22_20_ni _ _) hFold
  refine ⟨Q2', envFold_bind_at (lkQuotAddDeclCoreSteps_take22_20_ni _ _) ?_, fun _ _ hx => hx⟩
  dsimp only [lkLeanAddOpaqueSpec, lkCps, lkObjTagSpec, lkFieldGetSpec, lkCtorGetSpec] at hOp ⊢
  have hErr' : ∀ e m', e ≠ 0#32 → Q3 (false, e, ()) m' → Q2' (false, e, ()) m' :=
    fun e m' he hq => hErr e m' he (hQb _ _ (hQ3 _ _ hq))
  by_cases h0' : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true
  · rw [ite_eq_left h0'] at hOp ⊢; exact hErr' 13#32 m (by decide) hOp
  rw [ite_eq_right h0', hns] at hOp ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hOp ⊢
  rcases hOp with ⟨hdr2, Rh2, hmH2, hbr2⟩; refine ⟨hdr2, Rh2, hmH2, ?_⟩
  rw [htag hdr2 Rh2 hmH2,
    ite_eq_right (by decide : ¬ (3#8 : BitVec 8).setWidth 32 ≠ 3#32)] at hbr2 ⊢
  rcases hbr2 with ⟨v, Rv, hmv, hbr3⟩; refine ⟨v, Rv, hmv, ?_⟩
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)] at hbr3 ⊢
  rcases hbr3 with ⟨cv, Rcv, hmcv, val, Rval, hmval, hCv⟩
  obtain ⟨hVal0, hfh⟩ := hfields v Rv cv Rcv val Rval hmv hmcv hmval
  refine ⟨cv, Rcv, hmcv, val, Rval, hmval, ?_⟩; dsimp only [lkExpVoidCps, lkCps] at hCv ⊢
  refine lkLeanCheckConstantValSpec_err_ne_zero htc.codeSpec_mono cSpec_mono_so
    (fun e m' he ⟨hq, _, _⟩ => by simp only [↓reduceIte] at hq ⊢; exact hErr' e m' he hq)
    (fun m1 ⟨h1, _, hres1⟩ => ?_) (lkLeanCheckConstantValSpec_castB_sound cSpec_mono_so okVal htc
      hfh (fun us hl hok => (hLvlB us hl hok).1) hDen hCv)
  simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
  obtain ⟨hFresh, hnd, _, hEnv1, ty', u, htrTy, hTyWf, hTyUses, hHasTy⟩ := hres1 rfl
  refine lkLeanCheckValHasTypeSpec_mono_cic htc.codeSpec_mono cSpec_mono_so _ _ _ _ _ _
    (lkLeanCheckValHasTypeSpec_castB_sound cSpec_mono_so okVal htc hfh hnd htrTy hHasTy
      (fun us hl hok => (hLvlB us hl hok).2) hEnv1 (hVal0 m1 hEnv1) h1) ?_
  rintro ⟨ok2, e2, ⟨⟩⟩ m2 ⟨hq2, he2, hres2⟩; cases ok2
  · simp only [↓reduceIte] at hq2 ⊢; exact hErr' e2 m2 (he2 rfl) hq2
  simp only [Bool.true_eq_false, ↓reduceIte] at hq2 ⊢
  obtain ⟨hEnv2, val', htrVal, hValWf, hValUses, hValB⟩ := hres2 rfl
  refine addStoreConst_so_walk hAddF hUpdF hEnv2 hFresh hErr'
    (fun lkenv' m3 hDen' hadd hq3 => ?_) hq2
  obtain ⟨hStep, hwf', htr', hal', ⟨M', hM'⟩, hCons⟩ :=
    wfStd3CastB_addSafeOpaque htr hal hSafe hadd hnd htrTy hTyWf hValWf hTyUses hValUses hValB
  exact ⟨hQ2 true 0#32 m3 (hQb _ _ (hQ3 _ _ hq3)), fun _ =>
    ⟨lkenv', ty', val', M', hDen', hadd, htrTy, htrVal, hStep, hwf', htr', hal', hM', hCons⟩⟩
/-- **Combined Compiled `lk_env_add_decl.body` + `GEnvIndState` + `EnvModel` Soundness**. -/
theorem lk_env_add_decl_safe_opaque_gEnvInd_sound (S : GEnvIndState boundedHierarchy8 bud env)
    {M : ConstInterp boundedHierarchy8} (hM : EnvModel boundedHierarchy8 bud env M)
    (hNotIndTy : ∀ ty',
      TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.toConstantVal.type ty' →
      ∀ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        (decl.types[d]'hd).name = lkNameToVName ov.toConstantVal.name →
        ty' ≠ decl.indTypeExpr (decl.types[d]'hd))
    (hBCheck : ∀ ty' val',
      TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.toConstantVal.type ty' →
      TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.value val' →
      (∀ us, us.length = ov.toConstantVal.levelParams.length → okVal us →
        HasTypeB (fun k => k ≤ 8) bud env ov.toConstantVal.levelParams.length
          (fun i => us.getD i 0) [] val' ty') ∧
      (∀ us, us.length = ov.toConstantVal.levelParams.length → okVal us →
        ∃ u, u.WF ov.toConstantVal.levelParams.length ∧ u.eval (fun i => us.getD i 0) ≤ 8 ∧
          HasTypeSynB (fun k => k ≤ 8) bud env ov.toConstantVal.levelParams.length
            (fun i => us.getD i 0) [] ty' (.sort u))) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' => Q (rc, ()) m' ∧
        (rc = 0#32 →
          let nm := lkNameToVName ov.toConstantVal.name
          let uv := ov.toConstantVal.levelParams.length
          ∃ (lkenv' : LkEnv) (ty' val' : VExpr),
            let env' := env.addConstRaw nm ⟨uv, ty'⟩
            let budSub' := budSafeOpaque budSub nm okVal; let bud' := budSafeOpaque bud nm okVal
            let M' := M.update nm (fun us =>
              evalExpr boundedHierarchy8 M (fun i => us.getD i 0) [] val')
            den.denEnv m' envPtr lkenv' ∧ lkenv.addConst (.opaqueInfo ov) = some lkenv' ∧
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc lkenv' ∧
            Nonempty (GEnvIndState boundedHierarchy8 bud' env') ∧
            EnvModel boundedHierarchy8 bud' env' M' ∧
            (env.constants stdFalseName = some ⟨0, .sort .zero⟩ →
              M.val stdFalseName [] = boundedHierarchy8.propFalse →
              ¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
                (.const stdFalseName [])))) (fun _ _ _ _ => False) := by
  refine wpRoInd_mono (fun ⟨rc, ⟨⟩⟩ m' ⟨hq, hok⟩ => ⟨hq, fun hrc => ?_⟩) (fun _ _ _ _ h => h) _ _
    (lk_env_add_decl_safe_opaque_castB_sound hΨm hcs htr hal hSafe htc hLvlB hpay hDen hPre)
  obtain ⟨lkenv', ty', val', _, hDen', hadd, htrTy, htrVal, hStep, hwf', htr', _, _, _⟩ := hok hrc
  cases hStep with
  | thm hFresh _ hTyWf hValWf hTyUses hValUses _ _ hbudC hbudD _ _ =>
    obtain ⟨hValB, hTySyn⟩ := hBCheck ty' val' htrTy htrVal
    obtain ⟨hG', hMProp⟩ := gEnvIndState_addSafeOpaque_sound
      (bud' := budSafeOpaque bud (lkNameToVName ov.toConstantVal.name) okVal) S hSafe hFresh hTyWf
      hValWf hTyUses hValUses (hNotIndTy ty' htrTy) (fun c ci us hc => by
        have hne : c ≠ lkNameToVName ov.toConstantVal.name := fun h => by simp [h, hFresh] at hc
        simp [budSafeOpaque, hne]) (fun _ _ _ => Iff.rfl)
      (fun us hl hok => hValB us hl (by simpa [budSafeOpaque] using hok))
      (fun us hl hok => hTySyn us hl (by simpa [budSafeOpaque] using hok))
    obtain ⟨hM', hConsB⟩ := hMProp M hM hbudC hbudD
    exact ⟨lkenv', ty', val', hDen', hadd, hwf', htr', hG', hM', hConsB⟩
end FunctionalSoundSafeOpaque
end
/-! ## 5. Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/
#assert_std3 LkSafeOpaqueOk
#assert_std3 LkDeclStd3GateV3Ok
#assert_std3 lkSafeOpaqueOk_no_mdata
#assert_std3 lkSafeOpaqueOk_respectsStdHooks_thm
#assert_std3 lkSafeOpaqueOk_respectsStdHooks_defn
#assert_std3 lkSafeOpaqueOk_implies_std3DeclPolicy
#assert_std3 lkDeclStd3GateV3Ok_rejects_unsafe
#assert_std3 budSafeOpaque
#assert_std3 addDeclCastB_safeOpaque
#assert_std3 wfStd3CastB_addSafeOpaque
#assert_std3 envModel_addSafeOpaque_sound
#assert_std3 gEnvIndState_addSafeOpaque_sound
#assert_std3 lk_sf_v2_ad_check_wp_so
#assert_std3 lk_sf_v2_ad_ensure_sort_wp_so
#assert_std3 lk_sf_v2_ad_is_def_eq_wp_so
#assert_std3 sfV3OpaqueCoreMem
#assert_std3 sfV3OpaqueRunMem
#assert_std3 sfV3OpaqueAllocSafe
#assert_std3 sfV3OpaqueExprOpSafe
#assert_std3 sfV3OpaqueDeqSafe
#assert_std3 sfV3OpaqueStSafe
#assert_std3 sfV3OpaqueUpdSafe
#assert_std3 sfV3OpaquePost
#assert_std3 sfV3OpaqueLeanAddDeclSpec
#assert_std3 lk_env_add_decl_safe_opaque_v2_ext_total_safe
#assert_std3 lk_env_add_decl_body_safe_opaque_v2_total_safe
#assert_std3 sfV3OpaqueCastBPost
#assert_std3 lk_env_add_decl_safe_opaque_castB_sound
#assert_std3 lk_env_add_decl_safe_opaque_gEnvInd_sound
end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3SafeOpaqueWp
