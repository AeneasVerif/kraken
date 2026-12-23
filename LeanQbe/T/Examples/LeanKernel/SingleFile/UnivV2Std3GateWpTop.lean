/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeCtors
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeDec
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
# V2 Runtime Depth/`M = 0` & `<= std3` Gate Master Total-Safety & `WFStd3CastB` Soundness
(`SingleFile/UnivV2Std3GateWpTop`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` custom axioms,
`0` `unsafe`, `0` `maxHeartbeats`, `0` new open hypothesis structures) master top-level assembly
closing BOTH V2 runtime declaration gates over real compiled `sfCanonΓL1 lkSfRtLiveMod ro` +
`foldFnEnv`:
1. **`lk_sf_v2_decl_depth_no_mdata`** (`UnivV2Std3GateWpBase`): total memory safety (`0` leaks,
   `DecodeSt` unchanged) + `M = 0` (`lkMDataDepth = 0`, `LkExprEmptyMData`) + `roExprNamesDepthOk`.
2. **`lk_sf_v2_check_std3_decl`** (`KernelV2.lkSfV2Std3Src_fns`): total memory safety (`0` leaks,
   strictly read-only on all non-`.quotDecl` decls; exact `lkDecodeModel` tracked allocation +
   `lk_dec` on `.quotDecl`) + `LkDeclStd3GateOk` canonical-env/safe-decl soundness directly
   discharging `WFStd3CastB` (`propext`, `Classical.choice`, `Quot.sound`, `Quot`), non-shadowing
   of `Quot*`, and rejection of unsafe/partial defns, opaques, mutual defns, and unsafe inductives!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpTop

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Abstract Core.Spec Core.ProofsTwoZone Core.ProofsCoreAlgCommon
open Env.Spec Env.Decl Env.ProofsDecl Env.ProofsEnv Env.ProofsUpstreamBase Env.Std3CleanCacheC0
open Accel.Hook.ProofGateSpec TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Model
open Kernel KernelV2 SimpleInductV2 Wp FullWpCanon FullWpL1Env
open UnivHeapDen UnivCanonAxiomsWpBase UnivTcCicRuntimeWpBase
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivModeVTotalSafeRo
open UnivLeafUpdQuotSafeUpdRo UnivArenaTotalSafetyWpBase
open UnivAddDeclLeafTotalSafeBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeDec UnivLeafQuotSafeCtors UnivArenaDriverWpModeV
open UnivTcFullCicBase UnivTcFullCicCastEnv
open UnivV2Std3GateWpBase UnivV2Std3GateWpSc UnivV2Std3GateWpEnv
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  let arch := env.header.moduleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Std3GateWpTop leaked arch imports: {arch.toList}"

public section

/-! ## 1. Pure `LkDeclStd3GateOk` & `WFStd3CastB` Canonical-Env / Safe-Decl Soundness -/

/-- Exact predicate asserting `nm` is none of the 4 kernel-reserved std3 type names
(`Eq`, `Iff`, `Nonempty`, `False`) that `DEFN`/`THM` must not shadow. -/
@[expose] def LkNameNotStd3Reserved (nm : LkName) : Prop :=
  nm ≠ lkStrName1 "Eq" ∧ nm ≠ lkStrName1 "Iff" ∧
  nm ≠ lkStrName1 "Nonempty" ∧ nm ≠ lkStrName1 "False"

/-- Exact canonical-environment & safe-declaration property certified by
`lk_sf_v2_check_std3_decl` when returning `1#32`. -/
@[expose] def LkDeclStd3GateOk (H : LkHeapMap) (envD : LkDecodeEnvData) : LkDecl → Prop
  | .quotDecl => LkEnvHasCanonEq H envD
  | .axDecl av =>
    LkAxiomIsCanonStd3Any av ∧
    ((av.toConstantVal.name = lkStrName1 "propext" ∧
      LkEnvHasCanonEq H envD ∧ LkEnvHasCanonIff H envD) ∨
     (av.toConstantVal.name = lkStrName2 "Classical" "choice" ∧
      LkEnvHasCanonNonempty H envD) ∨
     (av.toConstantVal.name = lkStrName2 "Quot" "sound" ∧
      LkEnvHasCanonEq H envD ∧
      LkEnvHasCanonQuotTypes H envD (lkStrName1 "Quot") (lkStrName2 "Quot" "mk")))
  | .defnDecl dv =>
    dv.safety = .safeDef ∧ LkNameNotStdQuot dv.toConstantVal.name ∧
    LkNameNotStd3Reserved dv.toConstantVal.name
  | .thmDecl tv =>
    LkNameNotStdQuot tv.toConstantVal.name ∧ LkNameNotStd3Reserved tv.toConstantVal.name
  | .inductDecl _ _ tys iu =>
    iu = false ∧
    ∀ it ∈ tys, LkNameNotStdQuot it.name ∧ ∀ c ∈ it.ctors, LkNameNotStdQuot c.name
  | .opaqueDecl _ => False
  | .mutualDefnDecl _ => False

/-- Runtime environment table `envD` agrees with abstract `lkenv` on every live entry. -/
@[expose] def LkEnvDataReflectsLkEnv (H : LkHeapMap) (envD : LkDecodeEnvData)
    (lkenv : LkEnv) : Prop :=
  ∀ nm ci, LkEnvHasEntry H envD nm ci → lkenv.find? nm = some ci

private theorem trS_bvar {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {Δ : VLCtx}
    {i : Nat} {e' : VExpr} (h : TrExprS env lkenv lps Δ (.bvar i) e') :
    Δ.lookupBVar i = some e' := by cases h; assumption
private theorem trS_sort {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {Δ : VLCtx}
    {u : LkLevel} {e' : VExpr} (h : TrExprS env lkenv lps Δ (.sort u) e') :
    ∃ u', lkLevelToVLevel lps u = some u' ∧ e' = .sort u' := by
  cases h with | sort hl => exact ⟨_, hl, rfl⟩
private theorem trS_const {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {Δ : VLCtx}
    {nm : LkName} {us : List LkLevel} {e' : VExpr} (h : TrExprS env lkenv lps Δ (.const nm us) e') :
    ∃ us', lkLevelsToVLevels lps us = some us' ∧ e' = .const (lkNameToVName nm) us' := by
  cases h with | const hl => exact ⟨_, hl, rfl⟩
private theorem trS_app {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {Δ : VLCtx}
    {f a : LkExpr} {e' : VExpr} (h : TrExprS env lkenv lps Δ (.app f a) e') :
    ∃ f' a', TrExprS env lkenv lps Δ f f' ∧ TrExprS env lkenv lps Δ a a' ∧ e' = .app f' a' := by
  cases h with | app hf ha => exact ⟨_, _, hf, ha, rfl⟩
private theorem trS_forallE {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {Δ : VLCtx}
    {nm : LkName} {ty body : LkExpr} {bi : LkBinderInfo} {e' : VExpr}
    (h : TrExprS env lkenv lps Δ (.forallE nm ty body bi) e') :
    ∃ ty' body', TrExprS env lkenv lps Δ ty ty' ∧
      TrExprS env lkenv lps (Δ.pushLam none ty') body body' ∧ e' = .forallE ty' body' := by
  cases h with | forallE ht hb => exact ⟨_, _, ht, hb, rfl⟩
private theorem lvl_param0 (u : LkName) : lkLevelToVLevel [u] (.param u) = some (.param 0) := by
  simp [lkLevelToVLevel, lkLookupParamIdx]
private theorem lvls_param0 (u : LkName) : lkLevelsToVLevels [u] [.param u] = some [.param 0] := by
  simp [lkLevelsToVLevels, lvl_param0]
private theorem ne_str1_str2 (a p s : String) : lkStrName1 a ≠ lkStrName2 p s := fun he => by
  have hv := congrArg lkNameToVName he
  simp [lkNameToVName_lkStrName1, lkNameToVName_lkStrName2, VName.mkStr1, VName.mkStr2] at hv
private theorem ne_choice_qsound :
    lkStrName2 "Classical" "choice" ≠ lkStrName2 "Quot" "sound" := fun he => by
  have hv := congrArg lkNameToVName he
  simp only [lkNameToVName_lkStrName2, VName.mkStr2, VName.mkStr1, VName.str.injEq] at hv
  have hne : "Classical".toUTF8.toList ≠ "Quot".toUTF8.toList := by
    rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList,
      LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide
  exact hne hv.1.2
private theorem oc_or_false (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (d : VDecl)
    (h : ∀ I np ni nf nrecs curIdx, ¬ ModelCastBase.DeclOneCtorField d I np ni nf nrecs curIdx) :
    (fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨ ModelCastBase.DeclOneCtorField d I np ni nf nrecs curIdx) = oc :=
  funext fun I => funext fun np => funext fun ni => funext fun nf => funext fun nr =>
    funext fun ci => propext ⟨fun hx => hx.elim id fun hf => False.elim (h I np ni nf nr ci hf),
      Or.inl⟩

local macro "bvEq" h:ident : tactic =>
  `(tactic| (have hb := trS_bvar $h
             simp [VLCtx.lookupBVar, VLCtx.pushLam, vLCtxLookupBVar, VExpr.liftN] at hb; subst hb))

/-- Canonical `Eq` + `Eq.refl` runtime check guarantees exact `vEqType` and `vEqReflType`
bindings in any `TrEnvCastB`-related declarative `Spec.VEnv`. -/
theorem lkEnvHasCanonEq_to_vEnv {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {H : LkHeapMap} {envD : LkDecodeEnvData}
    (hEq : LkEnvHasCanonEq H envD) (hRef : LkEnvDataReflectsLkEnv H envD lkenv)
    (hTr : TrEnvCastB InBound budSub bud env oc lkenv) :
    env.constants vNameEq = some ⟨1, vEqType⟩ ∧
    env.constants vNameEqRefl = some ⟨1, vEqReflType⟩ := by
  rcases hEq with ⟨⟨iv, hIvE, hIv⟩, ⟨rcv, hCvE, hCv⟩⟩
  constructor
  · obtain ⟨⟨uv, ty⟩, hvc, _, huv, hty⟩ := hTr.consts_tr _ _ (hRef _ _ hIvE)
    rcases hIv with ⟨_, _, _, _, _, _, u, n0, n1, n2, bi0, bi1, bi2, hlps, hTyEq⟩
    dsimp [LkConstInfo.toConstantVal] at huv hty; rw [hlps] at huv hty; rw [hTyEq] at hty
    obtain ⟨t0, b1, ht0, hb1, rfl⟩ := trS_forallE hty
    obtain ⟨u0, hu0, rfl⟩ := trS_sort ht0; rw [lvl_param0] at hu0; cases hu0
    obtain ⟨t1, b2, ht1, hb2, rfl⟩ := trS_forallE hb1; bvEq ht1
    obtain ⟨t2, r0, ht2, hr0, rfl⟩ := trS_forallE hb2; bvEq ht2
    obtain ⟨uz, huz, rfl⟩ := trS_sort hr0; cases huz
    have huv1 : uv = 1 := huv; subst huv1
    simpa [lkNameToVName_lkStrName1, vNameEq, vEqType] using hvc
  · obtain ⟨⟨uv, ty⟩, hvc, _, huv, hty⟩ := hTr.consts_tr _ _ (hRef _ _ hCvE)
    rcases hCv with ⟨_, _, _, _, _, _, u, n0, n1, bi0, bi1, hlps, hTyEq⟩
    dsimp [LkConstInfo.toConstantVal] at huv hty; rw [hlps] at huv hty; rw [hTyEq] at hty
    obtain ⟨t0, b1, ht0, hb1, rfl⟩ := trS_forallE hty
    obtain ⟨u0, hu0, rfl⟩ := trS_sort ht0; rw [lvl_param0] at hu0; cases hu0
    obtain ⟨t1, ret, ht1, hret, rfl⟩ := trS_forallE hb1; bvEq ht1
    obtain ⟨e2, a2, he2, ha2, rfl⟩ := trS_app hret; bvEq ha2
    obtain ⟨e1, a1, he1, ha1, rfl⟩ := trS_app he2; bvEq ha1
    obtain ⟨hd, a0, hhd, ha0, rfl⟩ := trS_app he1; bvEq ha0
    obtain ⟨us, hus, rfl⟩ := trS_const hhd; rw [lvls_param0] at hus; cases hus
    have huv1 : uv = 1 := huv; subst huv1
    simpa [lkNameToVName_lkStrName1, lkNameToVName_lkStrName2, vNameEq, vNameEqRefl,
      vEqReflType, VExpr.apps] using hvc
/-- Canonical `Iff` + `Iff.intro` runtime check guarantees canonical `vNameIff` binding. -/
theorem lkEnvHasCanonIff_to_vEnv {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {H : LkHeapMap} {envD : LkDecodeEnvData}
    (hIff : LkEnvHasCanonIff H envD) (hRef : LkEnvDataReflectsLkEnv H envD lkenv)
    (hTr : TrEnvCastB InBound budSub bud env oc lkenv) :
    env.constants vNameIff =
      some ⟨0, .forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero))⟩ := by
  rcases hIff with ⟨⟨iv, hIvE, hIv⟩, _⟩
  obtain ⟨⟨uv, ty⟩, hvc, _, huv, hty⟩ := hTr.consts_tr _ _ (hRef _ _ hIvE)
  rcases hIv with ⟨_, _, _, _, _, _, hlps, n0, n1, bi0, bi1, hTyEq⟩
  dsimp [LkConstInfo.toConstantVal] at huv hty; rw [hlps] at huv hty; rw [hTyEq] at hty
  obtain ⟨t0, b1, ht0, hb1, rfl⟩ := trS_forallE hty
  obtain ⟨u0, hu0, rfl⟩ := trS_sort ht0; cases hu0
  obtain ⟨t1, r0, ht1, hr0, rfl⟩ := trS_forallE hb1
  obtain ⟨u1, hu1, rfl⟩ := trS_sort ht1; cases hu1
  obtain ⟨u2, hu2, rfl⟩ := trS_sort hr0; cases hu2
  have huv0 : uv = 0 := huv; subst huv0; simpa [lkNameToVName_lkStrName1, vNameIff] using hvc
/-- Canonical `Nonempty` + `Nonempty.intro` runtime check guarantees canonical `vNameNonempty`. -/
theorem lkEnvHasCanonNonempty_to_vEnv {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {H : LkHeapMap} {envD : LkDecodeEnvData}
    (hNe : LkEnvHasCanonNonempty H envD) (hRef : LkEnvDataReflectsLkEnv H envD lkenv)
    (hTr : TrEnvCastB InBound budSub bud env oc lkenv) :
    env.constants vNameNonempty = some ⟨1, .forallE (.sort (.param 0)) (.sort .zero)⟩ := by
  rcases hNe with ⟨⟨iv, hIvE, hIv⟩, _⟩
  obtain ⟨⟨uv, ty⟩, hvc, _, huv, hty⟩ := hTr.consts_tr _ _ (hRef _ _ hIvE)
  rcases hIv with ⟨_, _, _, _, _, _, u, n0, bi0, hlps, hTyEq⟩
  dsimp [LkConstInfo.toConstantVal] at huv hty; rw [hlps] at huv hty; rw [hTyEq] at hty
  obtain ⟨t0, r0, ht0, hr0, rfl⟩ := trS_forallE hty
  obtain ⟨u0, hu0, rfl⟩ := trS_sort ht0; rw [lvl_param0] at hu0; cases hu0
  obtain ⟨u1, hu1, rfl⟩ := trS_sort hr0; cases hu1
  have huv1 : uv = 1 := huv; subst huv1; simpa [lkNameToVName_lkStrName1, vNameNonempty] using hvc
/-- Canonical `Quot` + `Quot.mk` runtime check guarantees `vNameQuot` and `vNameQuotMk` bound. -/
theorem lkEnvHasCanonQuotTypes_to_vEnv {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {H : LkHeapMap} {envD : LkDecodeEnvData}
    (hQ : LkEnvHasCanonQuotTypes H envD (lkStrName1 "Quot") (lkStrName2 "Quot" "mk"))
    (hRef : LkEnvDataReflectsLkEnv H envD lkenv)
    (hTr : TrEnvCastB InBound budSub bud env oc lkenv) :
    env.constants vNameQuot ≠ none ∧ env.constants vNameQuotMk ≠ none := by
  rcases hQ with ⟨⟨_, hQE, _⟩, ⟨_, hME, _⟩⟩
  obtain ⟨vcQ, hvcQ, _⟩ := hTr.consts_tr _ _ (hRef _ _ hQE)
  obtain ⟨vcM, hvcM, _⟩ := hTr.consts_tr _ _ (hRef _ _ hME)
  rw [lkNameToVName_lkStrName1] at hvcQ; rw [lkNameToVName_lkStrName2] at hvcM
  exact ⟨by simp [vNameQuot, hvcQ], by simp [vNameQuotMk, hvcM]⟩

/-- Direct **`WFStd3CastB`** preservation for `LK_DECL_QUOT` from `LkDeclStd3GateOk`. -/
theorem wfStd3CastB_of_gateOk_quot {InBound : Nat → Prop} {budSub bud budSub' bud' : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {H : LkHeapMap} {envD : LkDecodeEnvData} (hGate : LkDeclStd3GateOk H envD .quotDecl)
    (hRef : LkEnvDataReflectsLkEnv H envD lkenv) (hTr : TrEnvCastB InBound budSub bud env oc lkenv)
    (hFQ : env.constants vNameQuot = none) (hFMk : env.constants vNameQuotMk = none)
    (hFL : env.constants vNameQuotLift = none) (hFI : env.constants vNameQuotInd = none)
    (hEqC : budSub'.okConst = bud'.okConst)
    (hSubD : ∀ df us, budSub'.okDefEq df us → bud'.okDefEq df us)
    (hC : ∀ c us, c ≠ vNameQuot → c ≠ vNameQuotMk → c ≠ vNameQuotLift → c ≠ vNameQuotInd →
      bud'.okConst c us → bud.okConst c us)
    (hD : ∀ df us, df ≠ vQuotLiftDefEq → df ≠ vQuotIndDefEq →
      bud'.okDefEq df us → bud.okDefEq df us)
    (hDS : ∀ df us, df ≠ vQuotLiftDefEq → df ≠ vQuotIndDefEq →
      budSub'.okDefEq df us → budSub.okDefEq df us)
    (hU1 : ∀ u, bud'.okConst vNameQuot [u] ∨ bud'.okConst vNameQuotMk [u] ∨
      bud'.okConst vNameQuotInd [u] ∨ bud'.okDefEq vQuotIndDefEq [u] → InBound u)
    (hU2 : ∀ u w, bud'.okConst vNameQuotLift [u, w] ∨ bud'.okDefEq vQuotLiftDefEq [u, w] →
      InBound u ∧ InBound w) :
    QuotPrecond env ∧ WFStd3CastB InBound budSub' bud' env.addQuot oc := by
  obtain ⟨hEq, hRefl⟩ := lkEnvHasCanonEq_to_vEnv hGate hRef hTr
  have hPre : QuotPrecond env := ⟨hEq, hRefl, hFQ, hFMk, hFL, hFI⟩; refine ⟨hPre, ?_⟩
  have hW := WFStd3CastB.decl hTr.wf_cast (AddDeclCastB.quot hPre hEqC hSubD hC hD hDS hU1 hU2)
  rwa [oc_or_false oc .quot (fun _ _ _ _ _ _ h => by cases h)] at hW
/-- Direct **`WFStd3CastB`** preservation for `propext` from `LkDeclStd3GateOk`. -/
theorem wfStd3CastB_of_gateOk_propext {InBound : Nat → Prop} {budSub bud budSub' bud' : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {H : LkHeapMap} {envD : LkDecodeEnvData} {av : LkAxiomVal}
    (hGate : LkDeclStd3GateOk H envD (.axDecl av))
    (hNm : av.toConstantVal.name = lkStrName1 "propext")
    (hRef : LkEnvDataReflectsLkEnv H envD lkenv) (hTr : TrEnvCastB InBound budSub bud env oc lkenv)
    (hFresh : env.constants vNamePropext = none) (hEqC : budSub'.okConst = bud'.okConst)
    (hSubD : ∀ df us, budSub'.okDefEq df us → bud'.okDefEq df us)
    (hC : ∀ c us, c ≠ vNamePropext → bud'.okConst c us → bud.okConst c us)
    (hD : ∀ df us, bud'.okDefEq df us → bud.okDefEq df us)
    (hDS : ∀ df us, budSub'.okDefEq df us → budSub.okDefEq df us) :
    WFStd3CastB InBound budSub' bud' (env.addConstRaw vNamePropext ⟨0, vPropextType⟩) oc := by
  rcases hGate with ⟨_, ⟨_, hEq, hIff⟩ | ⟨hBad, _⟩ | ⟨hBad, _⟩⟩
  · have hEqV := (lkEnvHasCanonEq_to_vEnv hEq hRef hTr).1
    have hIffV := lkEnvHasCanonIff_to_vEnv hIff hRef hTr
    have hW := WFStd3CastB.decl hTr.wf_cast
      (AddDeclCastB.axPropext hFresh (by simp [hEqV]) (by simp [hIffV]) hEqC hSubD hC hD hDS)
    rwa [oc_or_false oc _ (fun _ _ _ _ _ _ h => by cases h)] at hW
  · exact absurd (hNm.symm.trans hBad) (ne_str1_str2 _ _ _)
  · exact absurd (hNm.symm.trans hBad) (ne_str1_str2 _ _ _)
/-- Direct **`WFStd3CastB`** preservation for `Classical.choice` from `LkDeclStd3GateOk`. -/
theorem wfStd3CastB_of_gateOk_choice {InBound : Nat → Prop} {budSub bud budSub' bud' : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {H : LkHeapMap} {envD : LkDecodeEnvData} {av : LkAxiomVal}
    (hGate : LkDeclStd3GateOk H envD (.axDecl av))
    (hNm : av.toConstantVal.name = lkStrName2 "Classical" "choice")
    (hRef : LkEnvDataReflectsLkEnv H envD lkenv) (hTr : TrEnvCastB InBound budSub bud env oc lkenv)
    (hFresh : env.constants vNameClassicalChoice = none) (hEqC : budSub'.okConst = bud'.okConst)
    (hSubD : ∀ df us, budSub'.okDefEq df us → bud'.okDefEq df us)
    (hC : ∀ c us, c ≠ vNameClassicalChoice → bud'.okConst c us → bud.okConst c us)
    (hD : ∀ df us, bud'.okDefEq df us → bud.okDefEq df us)
    (hDS : ∀ df us, budSub'.okDefEq df us → budSub.okDefEq df us)
    (hU : ∀ u, bud'.okConst vNameClassicalChoice [u] → InBound u) :
    WFStd3CastB InBound budSub' bud'
      (env.addConstRaw vNameClassicalChoice ⟨1, vClassicalChoiceType⟩) oc := by
  rcases hGate with ⟨_, ⟨hBad, _⟩ | ⟨_, hNe⟩ | ⟨hBad, _⟩⟩
  · exact absurd (hBad.symm.trans hNm) (ne_str1_str2 _ _ _)
  · have hNeV := lkEnvHasCanonNonempty_to_vEnv hNe hRef hTr
    have hW := WFStd3CastB.decl hTr.wf_cast
      (AddDeclCastB.axClassicalChoice hFresh (by simp [hNeV]) hEqC hSubD hC hD hDS hU)
    rwa [oc_or_false oc _ (fun _ _ _ _ _ _ h => by cases h)] at hW
  · exact absurd (hNm.symm.trans hBad) ne_choice_qsound
/-- Direct **`WFStd3CastB`** preservation for `Quot.sound` from `LkDeclStd3GateOk`. -/
theorem wfStd3CastB_of_gateOk_quotSound {InBound : Nat → Prop} {budSub bud budSub' bud' : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {H : LkHeapMap} {envD : LkDecodeEnvData} {av : LkAxiomVal}
    (hGate : LkDeclStd3GateOk H envD (.axDecl av))
    (hNm : av.toConstantVal.name = lkStrName2 "Quot" "sound")
    (hRef : LkEnvDataReflectsLkEnv H envD lkenv) (hTr : TrEnvCastB InBound budSub bud env oc lkenv)
    (hFresh : env.constants vNameQuotSound = none) (hEqC : budSub'.okConst = bud'.okConst)
    (hSubD : ∀ df us, budSub'.okDefEq df us → bud'.okDefEq df us)
    (hC : ∀ c us, c ≠ vNameQuotSound → bud'.okConst c us → bud.okConst c us)
    (hD : ∀ df us, bud'.okDefEq df us → bud.okDefEq df us)
    (hDS : ∀ df us, budSub'.okDefEq df us → budSub.okDefEq df us)
    (hU : ∀ u, bud'.okConst vNameQuotSound [u] → InBound u) :
    WFStd3CastB InBound budSub' bud'
      (env.addConstRaw vNameQuotSound ⟨1, vQuotSoundType⟩) oc := by
  rcases hGate with ⟨_, ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨_, hEq, hQ⟩⟩
  · exact absurd (hBad.symm.trans hNm) (ne_str1_str2 _ _ _)
  · exact absurd (hBad.symm.trans hNm) ne_choice_qsound
  · have hEqV := (lkEnvHasCanonEq_to_vEnv hEq hRef hTr).1
    obtain ⟨hQV, hMV⟩ := lkEnvHasCanonQuotTypes_to_vEnv hQ hRef hTr
    have hW := WFStd3CastB.decl hTr.wf_cast
      (AddDeclCastB.axQuotSound hFresh (by simp [hEqV]) hQV hMV hEqC hSubD hC hD hDS hU)
    rwa [oc_or_false oc _ (fun _ _ _ _ _ _ h => by cases h)] at hW
/-- `LkNameNotStdQuot` guarantees non-shadowing of all 4 `Quot` kernel hook names in `VName`. -/
theorem lkNameNotStdQuot_to_vName {nm : LkName} (h : LkNameNotStdQuot nm) :
    lkNameToVName nm ≠ vNameQuot ∧ lkNameToVName nm ≠ vNameQuotMk ∧
    lkNameToVName nm ≠ vNameQuotLift ∧ lkNameToVName nm ≠ vNameQuotInd :=
  ⟨fun he => h.1 (lkNameToVName_inj he), fun he => h.2.1 (lkNameToVName_inj he),
   fun he => h.2.2.1 (lkNameToVName_inj he), fun he => h.2.2.2 (lkNameToVName_inj he)⟩
/-- `LkDeclStd3GateOk` unconditionally rejects opaques, mutual defns, non-safe defns, and
unsafe inductives. -/
theorem lkDeclStd3GateOk_rejects_unsafe {H : LkHeapMap} {envD : LkDecodeEnvData} :
    (∀ ov, ¬ LkDeclStd3GateOk H envD (.opaqueDecl ov)) ∧
    (∀ vs, ¬ LkDeclStd3GateOk H envD (.mutualDefnDecl vs)) ∧
    (∀ dv, dv.safety ≠ .safeDef → ¬ LkDeclStd3GateOk H envD (.defnDecl dv)) ∧
    (∀ lps np tys, ¬ LkDeclStd3GateOk H envD (.inductDecl lps np tys true)) :=
  ⟨fun _ h => h, fun _ h => h, fun _ hne h => hne h.1, fun _ _ _ h => by cases h.1⟩
/-- Direct `M = 0` `no_mdata` + depth consequence of `LkDeclGuardOk` on all decl expressions. -/
theorem lkDeclGuardOk_no_mdata_all {maxDepth : Nat} {d : LkDecl} (h : LkDeclGuardOk maxDepth d) :
    ∀ e ∈ lkDeclAllExprs d, lkMDataDepth e = 0 ∧ LkExprEmptyMData e ∧
      (maxDepth ≤ 64 → roExprNamesDepthOk (lkExprToRo e)) := lkDeclGuardOk_all_exprs h

/-! ## 2. `lk_v2_ind_mk_short_str` & `lk_v2_ind_mk_short_name` (`"Eq"`) WPs -/

private theorem eqStr_utf8Len : univUtf8Len [0x45, 0x71] = 2 := by decide
private theorem eqStr_toUTF8_eq : "Eq".toUTF8.toList = [0x45, 0x71] := by
  rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide
private theorem bytes_cons_cell_t {a : BitVec 64} {u : UInt8} {bs : List UInt8}
    (hfit : bs.length + 1 ≤ 2 ^ 64) :
    bytes a (u :: bs) = (cell (t := i8) a u.toBitVec ⋆ bytes (a + 1#64) bs) := by
  have c2b : cell (t := i8) a u.toBitVec = bytes a [u] := by
    rw [LeanQbe.T.FC.cell_i8_eq_bytes]; congr 1; dsimp only [Int.toBytes]
    cases u with | ofBitVec bv =>
      show [UInt8.ofNat (bv.toInt.take 8).toNat] = [UInt8.ofBitVec bv]
      congr 1; rw [UInt8.ofNat]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]; unfold Int.take; rw [BitVec.toInt_eq_toNat_cond]
      have := bv.isLt; split <;> omega
  rw [c2b]; unfold bytes; exact Mem.At_append_sep [u] bs a (by simp; omega)
private theorem region3_to_cells8 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 3 ⋆ R) m) :
    ∃ b0 b1 b2 : BitVec 8,
      (cell (t := i8) p b0 ⋆ cell (t := i8) (p + 1#64) b1 ⋆
       cell (t := i8) (p + 2#64) b2 ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨bs, hl, hbs0⟩, hR⟩
  have hbs : (bytes p bs ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hbs0.symm, hR⟩
  rcases bs with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | _⟩⟩⟩ <;> first | (simp at hl) | skip
  rw [bytes_cons_cell_t (by simp), bytes_cons_cell_t (by simp), bytes_cons_cell_t (by simp),
    bytes_nil, BitVec.add_assoc, show (1#64 : BitVec 64) + 1#64 = 2#64 by decide] at hbs
  exact ⟨u0.toBitVec, u1.toBitVec, u2.toBitVec, by framecalc using hbs⟩
private theorem cells8_to_bytes_eq {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell (t := i8) p 0x45#8 ⋆ cell (t := i8) (p + 1#64) 0x71#8 ⋆
          cell (t := i8) (p + 2#64) 0#8 ⋆ R) m) :
    (bytes p ([0x45, 0x71] ++ [0]) ⋆ R) m := by
  change (bytes p [0x45, 0x71, 0] ⋆ R) m
  rw [bytes_cons_cell_t (by simp), bytes_cons_cell_t (by simp), bytes_cons_cell_t (by simp),
    bytes_nil, BitVec.add_assoc, show (1#64 : BitVec 64) + 1#64 = 2#64 by decide]
  framecalc using h
private theorem finish_short_str_eq {rt s : BitVec 64} {st : DecodeSt} {roots : Bag}
    {P R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64} (hsNe : s ≠ 0#64)
    (hFinish : ∀ (R2 : Mem 64 → Prop) (m'' : Mem 64),
      (bytes (s + 32#64) ([0x45, 0x71] ++ [0]) ⋆ P ⋆ R2) m'' →
      ∃ st', lkDecodeModel.PreservesRoots st st' roots ∧ (st.1 ⊆_heap st'.1) ∧
        lkDecodeModel.denStr st' s [0x45, 0x71] ∧
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle s) roots) ⋆ R2) m'')
    (hok : ∀ s st' m', s ≠ 0#64 → lkDecodeModel.PreservesRoots st st' roots → (st.1 ⊆_heap st'.1) →
      lkDecodeModel.denStr st' s [0x45, 0x71] →
      (lkDecodeModel.inv rt st' (bagAdd (bagSingle s) roots) ⋆ R) m' → Q (s, ()) m')
    (hCells : (cell (t := i8) (s + 32#64) 0x45#8 ⋆ cell (t := i8) (s + 32#64 + 1#64) 0x71#8 ⋆
      cell (t := i8) (s + 32#64 + 2#64) 0#8 ⋆ (P ⋆ R)) m') : Q (s, ()) m' := by
  obtain ⟨st', hp', hle', hd', hmFin⟩ :=
    hFinish R m' (by have hBy := cells8_to_bytes_eq hCells; framecalc using hBy)
  exact hok s st' m' hsNe hp' hle' hd' hmFin

/-- Total-safety & exact-soundness WP contract for `lk_v2_ind_mk_short_str(rt, 0x7145, 2)`. -/
@[expose] def lkV2IndMkShortStrEqSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, wLe, len, ()) m Q _ =>
    wLe = 0x7145#64 ∧ len = 2#64 ∧
    ∃ (st : DecodeSt) (roots : Bag) (R : Mem 64 → Prop),
      (lkDecodeModel.inv rt st roots ⋆ R) m ∧
      (∀ m', (lkDecodeModel.inv rt st roots ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ s st' m', s ≠ 0#64 →
        lkDecodeModel.PreservesRoots st st' roots → (st.1 ⊆_heap st'.1) →
        lkDecodeModel.denStr st' s [0x45, 0x71] →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle s) roots) ⋆ R) m' → Q (s, ()) m')

theorem lkV2IndMkShortStrEqSpec_mono :
    ∀ xs m Q1 Q2 X1 X2, lkV2IndMkShortStrEqSpec xs m Q1 X1 →
      (∀ r m', Q1 r m' → Q2 r m') → lkV2IndMkShortStrEqSpec xs m Q2 X2 := by
  rintro ⟨rt, wLe, len, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hw, hl, st, roots, R, hm, hoom, hok⟩ hi
  exact ⟨hw, hl, st, roots, R, hm, fun m' hm' => hi _ _ (hoom m' hm'),
    fun s st' m' hs hp hle hd hm' => hi _ _ (hok s st' m' hs hp hle hd hm')⟩

theorem lk_v2_ind_mk_short_str_eq_wp (Γ : Env)
    (hAlloc : Γ.Has "lk_alloc_string" lkAllocStringReachSpec) :
    ∀ xs m Q X, lkV2IndMkShortStrEqSpec xs m Q X →
      Func.wp Γ lk_v2_ind_mk_short_str.body xs m Q X := by
  dsimp [lk_v2_ind_mk_short_str]
  rintro ⟨rt, wLe, len, ⟨⟩⟩ m Q X ⟨rfl, rfl, st, roots, R, hm, hoom, hok⟩
  unfold Func.wp lk_v2_ind_mk_short_str_body
  c0_hsteps; apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocStringReachSpec]
  refine ⟨[0x45, 0x71], st, roots, R, rfl, rfl, by rw [eqStr_utf8Len], by decide, hm,
    fun m1 hm1 => by c0_hsteps; exact hoom m1 hm1,
    fun s P m1 hsNe hmReg hFinish => ?_⟩
  have hmReg3 : (region (s + 32#64) 3 ⋆ (P ⋆ R)) m1 := by framecalc using hmReg
  obtain ⟨b0, b1, b2, hmC⟩ := region3_to_cells8 hmReg3
  c0_hsteps
  refine wp_while_record (ts := [i64]) (α := BitVec 64)
    (fun i => (i, ())) (fun i => 2 - i.toNat) (fun i => i = 0#64 ∨ i = 1#64 ∨ i = 2#64)
    (fun i m2 =>
      (i = 0#64 ∧ (cell (t := i8) (s + 32#64) b0 ⋆ cell (t := i8) (s + 32#64 + 1#64) b1 ⋆
        cell (t := i8) (s + 32#64 + 2#64) b2 ⋆ (P ⋆ R)) m2) ∨
      (i = 1#64 ∧ (cell (t := i8) (s + 32#64) 0x45#8 ⋆ cell (t := i8) (s + 32#64 + 1#64) b1 ⋆
        cell (t := i8) (s + 32#64 + 2#64) b2 ⋆ (P ⋆ R)) m2) ∨
      (i = 2#64 ∧ (cell (t := i8) (s + 32#64) 0x45#8 ⋆ cell (t := i8) (s + 32#64 + 1#64) 0x71#8 ⋆
        cell (t := i8) (s + 32#64 + 2#64) b2 ⋆ (P ⋆ R)) m2))
    emp (fun _L hL => hL 0#64 m1 (Or.inl rfl) (by rw [sep_emp]; exact Or.inl ⟨rfl, hmC⟩))
    fun _L i m2 _ hinv ih => ?_
  rw [sep_emp] at hinv
  rcases hinv with ⟨rfl, hm2⟩ | ⟨rfl, hm2⟩ | ⟨rfl, hm2⟩
  · have hm2a : (cell (t := i8) (s + 32#64 + 0#64) b0 ⋆ cell (t := i8) (s + 32#64 + 1#64) b1 ⋆
        cell (t := i8) (s + 32#64 + 2#64) b2 ⋆ (P ⋆ R)) m2 := by rw [BitVec.add_zero]; exact hm2
    sym =>
      fsteps
      · ftactic => decide
      · ftactic => exact Or.inr (Or.inl rfl)
      · ftactic => rw [sep_emp]; right; left; refine ⟨rfl, ?_⟩; rw [BitVec.add_zero] at *; framecalc
  · sym =>
      fsteps
      · ftactic => decide
      · ftactic => exact Or.inr (Or.inr rfl)
      · ftactic => rw [sep_emp]; right; right; exact ⟨rfl, by framecalc⟩
  · sym => fsteps; ftactic => exact finish_short_str_eq hsNe hFinish hok (by framecalc)

/-- Total-safety & exact-soundness WP contract for `lk_v2_ind_mk_short_name(rt, 0x7145, 2)`. -/
@[expose] def lkV2IndMkShortNameEqSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, wLe, len, ()) m Q _ =>
    wLe = 0x7145#64 ∧ len = 2#64 ∧
    ∃ (st : DecodeSt) (roots : Bag) (R : Mem 64 → Prop),
      (lkDecodeModel.inv rt st roots ⋆ R) m ∧
      (∀ st' extra m',
        lkDecodeModel.PreservesRoots st st' roots →
        LkHeapLeOn (HeapReach st.1 (fun q => 0 < roots q)) st.1 st'.1 →
        (lkDecodeModel.inv rt st' (bagAdd extra roots) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ nm st' m', nm ≠ 0#64 →
        lkDecodeModel.PreservesRoots st st' roots → (st.1 ⊆_heap st'.1) →
        LiveNameIn st'.1 nm (lkStrName1 "Eq") →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle nm) roots) ⋆ R) m' → Q (nm, ()) m')

theorem lkV2IndMkShortNameEqSpec_mono :
    ∀ xs m Q1 Q2 X1 X2, lkV2IndMkShortNameEqSpec xs m Q1 X1 →
      (∀ r m', Q1 r m' → Q2 r m') → lkV2IndMkShortNameEqSpec xs m Q2 X2 := by
  rintro ⟨rt, wLe, len, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hw, hl, st, roots, R, hm, hoom, hok⟩ hi
  exact ⟨hw, hl, st, roots, R, hm, fun st' ex m' hp hle hm' => hi _ _ (hoom st' ex m' hp hle hm'),
    fun nm st' m' hnm hp hle hd hm' => hi _ _ (hok nm st' m' hnm hp hle hd hm')⟩

private theorem heapReach_mono_heap {H1 H2 : LkHeapMap} {S : BitVec 64 → Prop}
    (hle : H1 ⊆_heap H2) {q : BitVec 64} (hr : HeapReach H1 S q) : HeapReach H2 S q := by
  induction hr with
  | root h => exact .root h
  | step _ he ih =>
    refine .step ih ?_
    rcases he with ⟨t, objs, sc, hc, hmem⟩ | ⟨elems, ha, hmem⟩
    · exact Or.inl ⟨t, objs, sc, lkTwoZoneCtor_mono hle.to_lkHeapMono hc, hmem⟩
    · refine Or.inr ⟨elems, ⟨ha.1, ha.2.1, ha.2.2.imp (fun ⟨e, hc, he, ht, hp⟩ => ?_) id⟩, hmem⟩
      obtain ⟨e', he', ht', _, hp'⟩ := hle.to_lkHeapMono _ e he
      exact ⟨e', hc, he', by rw [ht']; exact ht, hp'.trans hp⟩
private theorem lkHeapLeOn_trans_sub {H0 H1 H2 : LkHeapMap} {S : BitVec 64 → Prop}
    (h01 : H0 ⊆_heap H1) (h12 : LkHeapLeOn (HeapReach H1 S) H1 H2) :
    LkHeapLeOn (HeapReach H0 S) H0 H2 :=
  (h01.to_on).trans (h12.anti fun _ hp => heapReach_mono_heap h01 hp)
private theorem lkDecodeInv_add_anon {rt : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (lkDecodeModel.inv rt st roots ⋆ R) m) :
    lkDecodeModel.den st 1#64 (.name .anonymous) ∧
    (lkDecodeModel.inv rt st (bagAdd (bagSingle 1#64) roots) ⋆ R) m := by
  have hsc : isTaggedScalar 1#64 = true := by decide
  refine ⟨⟨by decide, rfl⟩, sep_mono (fun _ ⟨w, hrl, hnd, hrc, hmem⟩ => ?_) hm⟩
  refine ⟨w, fun q hq => ?_, hnd, fun q o ho => ?_, hmem⟩
  · dsimp only [bagAdd, bagSingle] at hq
    by_cases hq1 : q = 1#64
    · subst hq1; exact Or.inr (Or.inl hsc)
    · rw [ite_eq_right hq1, Nat.zero_add] at hq; exact hrl q hq
  · have hns := (w.objWf q o (Or.inl ho)).2.1
    have hne : q ≠ 1#64 := fun he => by rw [he, hsc] at hns; cases hns
    simpa only [bagAdd, bagSingle, ite_eq_right hne, Nat.zero_add] using hrc q o ho

theorem lk_v2_ind_mk_short_name_eq_wp (Γ : Env)
    (hStr : Γ.Has "lk_v2_ind_mk_short_str" lkV2IndMkShortStrEqSpec)
    (hAnon : Γ.Has "lk_name_anon" lkNameAnonSpec)
    (hMkStr : Γ.Has "lk_name_mk_str"
      (lkCtor2ReachSpec (fun a b c =>
        ∃ nm s, a = .name nm ∧ b = .str s ∧ c = .name (.str nm s)))) :
    ∀ xs m Q X, lkV2IndMkShortNameEqSpec xs m Q X →
      Func.wp Γ lk_v2_ind_mk_short_name.body xs m Q X := by
  dsimp [lk_v2_ind_mk_short_name]
  rintro ⟨rt, wLe, len, ⟨⟩⟩ m Q X ⟨rfl, rfl, st, roots, R, hm, hoom, hok⟩
  unfold Func.wp lk_v2_ind_mk_short_name_body
  apply wp_call_of_spec; apply hStr; dsimp only [vals, Arg.val, lkV2IndMkShortStrEqSpec]
  refine ⟨rfl, rfl, st, roots, R, hm, fun m1 hm1 => ?_, fun s st1 m1 hsNe hp1 hle1 hd1 hm1 => ?_⟩
  · c0_hsteps
    exact hoom st bagEmpty m1 (DecodeModel.PreservesRoots.refl _ _)
      (LkHeapLeOn.refl _ _) (by simpa only [bagAdd_empty_left] using hm1)
  · c0_hsteps
    apply wp_call_of_spec; apply hAnon; dsimp only [vals, Arg.val, lkNameAnonSpec]
    obtain ⟨hdenA, hm1a⟩ := lkDecodeInv_add_anon hm1
    apply wp_call_of_spec; apply hMkStr; dsimp only [vals, Arg.val, lkCtor2ReachSpec]
    refine ⟨st1, roots, .name .anonymous, .str [0x45, 0x71],
      .name (.str .anonymous [0x45, 0x71]), R,
      ⟨.anonymous, [0x45, 0x71], rfl, rfl, rfl⟩, hdenA, hd1, hm1a,
      fun st2 ex2 m2 hp2 hle2 hm2 => ?_, fun nm st2 m2 hnmNe hp2 hle2 hd2 hm2 => ?_⟩
    · c0_hsteps; exact hoom st2 ex2 m2 (hp1.trans hp2) (lkHeapLeOn_trans_sub hle1 hle2) hm2
    · c0_hsteps
      have hNmEq : LiveNameIn st2.1 nm (lkStrName1 "Eq") := by
        rw [lkStrName1, eqStr_toUTF8_eq]; exact hd2.2
      exact hok nm st2 m2 hnmNe (hp1.trans hp2) (hle1.trans hle2) hNmEq hm2

/-! ## 3. `lkSfV2CheckStd3DeclSpec` & Real-Compiled `lk_sf_v2_check_std3_decl_wp` -/

/-- Master total-safety & canonical-env / safe-decl WP contract for `lk_sf_v2_check_std3_decl`. -/
@[expose] def lkSfV2CheckStd3DeclSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, envRaw, decl, ()) m Q _ =>
    if rt = 0#64 ∨ envRaw = 0#64 ∨ decl = 0#64 then Q (0#32, ()) m
    else
      ∃ (st : DecodeSt) (roots : Bag) (envD : LkDecodeEnvData) (d : LkDecl)
        (R : Mem 64 → Prop),
        sfSafeEnvInv st envRaw envD ∧ LiveDeclIn st.1 decl d ∧
        (lkDecodeModel.inv rt st (bagAdd envD.bag roots) ⋆ envD.mem st envRaw ⋆ R) m ∧
        ∀ (rc : BitVec 32) (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
          (rc = 0#32 ∨ rc = 1#32 ∨ rc = 2#32) →
          (d ≠ .quotDecl → rc ≠ 2#32 ∧ st' = st ∧ extra = bagEmpty ∧ m' = m) →
          lkDecodeModel.PreservesRoots st st' (bagAdd envD.bag roots) →
          LkHeapLeOn (HeapReach st.1 (fun q => 0 < bagAdd envD.bag roots q)) st.1 st'.1 →
          sfSafeEnvInv st' envRaw envD →
          (rc = 1#32 → LkDeclStd3GateOk st.1 envD d ∧ LkDeclStd3GateOk st'.1 envD d) →
          (lkDecodeModel.inv rt st' (bagAdd extra (bagAdd envD.bag roots)) ⋆
            envD.mem st' envRaw ⋆ R) m' →
          Q (rc, ()) m'

theorem lkSfV2CheckStd3DeclSpec_mono :
    ∀ xs m Q1 Q2 X1 X2, lkSfV2CheckStd3DeclSpec xs m Q1 X1 →
      (∀ r m', Q1 r m' → Q2 r m') → lkSfV2CheckStd3DeclSpec xs m Q2 X2 := by
  rintro ⟨rt, pool, envRaw, decl, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfV2CheckStd3DeclSpec] at h ⊢
  by_cases hbad : rt = 0#64 ∨ envRaw = 0#64 ∨ decl = 0#64
  · rw [ite_eq_left hbad] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hbad] at h ⊢
    rcases h with ⟨st, roots, envD, d, R, hEnv, hDecl, hm, hQ⟩
    exact ⟨st, roots, envD, d, R, hEnv, hDecl, hm, fun rc st' ex m' h1 h2 h3 h4 h5 h6 h7 =>
      hi _ _ (hQ rc st' ex m' h1 h2 h3 h4 h5 h6 h7)⟩
private theorem env_ro_objs_t {rt envRaw : BitVec 64} {st : DecodeSt} {roots : Bag}
    {d : LkDecodeEnvData} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m) :
    ∃ mObj Robj, LkDecodeObjsRo st.1 mObj ∧ (Eq mObj ⋆ Robj) m := by
  obtain ⟨_, mObj, hRo, _, _, _, hmSp, _⟩ := lkDecodeInv_split_mObj (by framecalc using hm :
    (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ (d.mem st envRaw ⋆ R)) m)
  exact ⟨mObj, _, hRo, by framecalc using hmSp⟩

private theorem bagOfEnvSlots_pos_t {ss : List LkEnvSlot} {s : LkEnvSlot}
    (hs : s ∈ ss) (hu : (s.state &&& 3#64) = 1#64) :
    0 < bagOfEnvSlots ss s.name ∧ 0 < bagOfEnvSlots ss s.cinfo := by
  induction ss with
  | nil => cases hs
  | cons a rest ih =>
    unfold bagOfEnvSlots
    rcases List.mem_cons.mp hs with rfl | hmem
    · simp only [hu, ↓reduceIte, bagAdd, bagSingle]; omega
    · obtain ⟨h1, h2⟩ := ih hmem; split
      · dsimp only [bagAdd]; omega
      · exact ⟨h1, h2⟩
private theorem envData_mem_pres {st st' : DecodeSt} {envRaw : BitVec 64} {d : LkDecodeEnvData}
    (hraw : ∀ p sz a, lkDecodeModel.rawLive st p sz a → lkDecodeModel.rawLive st' p sz a)
    {m : Mem 64} (hm : d.mem st envRaw m) : d.mem st' envRaw m := by
  unfold LkDecodeEnvData.mem at hm ⊢
  by_cases hes : d.es = 0#64
  · simpa [hes] using hm
  · simp only [hes, ↓reduceIte] at hm ⊢
    cases htok : d.tokEs with
    | none => simp [htok] at hm
    | some a => simp only [htok] at hm ⊢; exact ⟨hm.1, hraw _ _ _ hm.2.1, hm.2.2⟩
private theorem envData_mem_lift {P R : Mem 64 → Prop} {st st' : DecodeSt} {envRaw : BitVec 64}
    {d : LkDecodeEnvData} {m : Mem 64}
    (hraw : ∀ p sz a, lkDecodeModel.rawLive st p sz a → lkDecodeModel.rawLive st' p sz a)
    (hm : (P ⋆ (d.mem st envRaw ⋆ R)) m) : (P ⋆ d.mem st' envRaw ⋆ R) m := by
  have ht : (d.mem st envRaw ⋆ (P ⋆ R)) m := by framecalc using hm
  have ht' : (d.mem st' envRaw ⋆ (P ⋆ R)) m := sep_mono (fun _ hx => envData_mem_pres hraw hx) ht
  framecalc using ht'
private theorem lkDecodeInv_heapWf {rt : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (lkDecodeModel.inv rt st roots ⋆ R) m) :
    LkHeapWf st.1 := by
  obtain ⟨_, _, _, _, ⟨w, _, _, _, _⟩, _⟩ := sep_iff.mp hm
  intro p o hp; exact ⟨(w.objWf p o (Or.inl hp)).1, (w.objWf p o (Or.inl hp)).2.1⟩
private theorem liveName_ne0_t {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : p ≠ 0#64 := by
  cases nm with
  | anonymous => rw [LiveNameIn, LkName.Realizes] at h; rw [h]; decide
  | str _ _ | num _ _ => rcases h with ⟨_, _, hC, _⟩; exact (liveCtor_extract_lt hC).1
private theorem liveCInfo_ne0_t {H : LkHeapMap} {p : BitVec 64} {ci : LkConstInfo}
    (h : LiveCInfoIn H p ci) : p ≠ 0#64 := by
  cases ci <;> (rcases h with ⟨_, hC, _⟩; exact (liveCtor_extract_lt hC).1)
private theorem lkEnvHasEntry_fwd {stA stB : DecodeSt} {envD : LkDecodeEnvData}
    {nm : LkName} {ci : LkConstInfo}
    (hp : lkDecodeModel.PreservesRoots stA stB envD.bag)
    (hE : LkEnvHasEntry stA.1 envD nm ci) : LkEnvHasEntry stB.1 envD nm ci := by
  rcases hE with ⟨s, hs, hu, hnm, hci, hcn⟩; obtain ⟨hnB, hcB⟩ := bagOfEnvSlots_pos_t hs hu
  exact ⟨s, hs, hu, (hp.1 s.name (.name nm) hnB ⟨liveName_ne0_t hnm, hnm⟩).2,
    (hp.1 s.cinfo (.cinfo ci) hcB ⟨liveCInfo_ne0_t hci, hci⟩).2, hcn⟩
private theorem lkEnvHasEntry_bwd {stA stB : DecodeSt} {envRaw : BitVec 64}
    {envD : LkDecodeEnvData} {nm : LkName} {ci : LkConstInfo}
    (hEnv : sfSafeEnvInv stA envRaw envD)
    (hp : lkDecodeModel.PreservesRoots stA stB envD.bag) (hwfB : LkHeapWf stB.1)
    (hE : LkEnvHasEntry stB.1 envD nm ci) : LkEnvHasEntry stA.1 envD nm ci := by
  rcases hE with ⟨s, hs, hu, hnmB, hciB, hcn⟩
  have hes : envD.es ≠ 0#64 := fun h0 => by
    have := (hEnv.2.1 h0).2.2.2.1; rw [this] at hs; cases hs
  obtain ⟨nm0, ci0, hnm0, _, hci0, hcn0⟩ := (hEnv.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 s hs hu
  obtain ⟨hnB, hcB⟩ := bagOfEnvSlots_pos_t hs hu
  have hnm0B := (hp.1 s.name (.name nm0) hnB ⟨liveName_ne0_t hnm0, hnm0⟩).2
  have hci0B := (hp.1 s.cinfo (.cinfo ci0) hcB ⟨liveCInfo_ne0_t hci0, hci0⟩).2
  have hEqNm : nm0 = nm := liveNameIn_func hwfB hnm0B hnmB
  have hEqCi : ci0 = ci := liveCInfoIn_func hwfB hci0B hciB
  subst hEqNm hEqCi; exact ⟨s, hs, hu, hnm0, hci0, hcn0⟩
private theorem lkEnvHasCanonEq_fwd {stA stB : DecodeSt} {envD : LkDecodeEnvData}
    (hp : lkDecodeModel.PreservesRoots stA stB envD.bag)
    (h : LkEnvHasCanonEq stA.1 envD) : LkEnvHasCanonEq stB.1 envD :=
  ⟨let ⟨iv, hE, hI⟩ := h.1; ⟨iv, lkEnvHasEntry_fwd hp hE, hI⟩,
   let ⟨cv, hE, hC⟩ := h.2; ⟨cv, lkEnvHasEntry_fwd hp hE, hC⟩⟩
private theorem lkEnvHasCanonEq_bwd {stA stB : DecodeSt} {envRaw : BitVec 64}
    {envD : LkDecodeEnvData} (hEnv : sfSafeEnvInv stA envRaw envD)
    (hp : lkDecodeModel.PreservesRoots stA stB envD.bag) (hwfB : LkHeapWf stB.1)
    (h : LkEnvHasCanonEq stB.1 envD) : LkEnvHasCanonEq stA.1 envD :=
  ⟨let ⟨iv, hE, hI⟩ := h.1; ⟨iv, lkEnvHasEntry_bwd hEnv hp hwfB hE, hI⟩,
   let ⟨cv, hE, hC⟩ := h.2; ⟨cv, lkEnvHasEntry_bwd hEnv hp hwfB hE, hC⟩⟩
private theorem ctor_ne_zero_ne_scalar {H : LkHeapMap} {p : BitVec 64} {t : Nat}
    {ps : List (BitVec 64)} {sc : List UInt8}
    (hC : LkTwoZoneCtor H LkPersistMap.empty p t ps sc) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p ≠ 9#64 := by
  obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC
  exact ⟨hne, hns, fun h9 => by rw [h9] at hns; simp [isTaggedScalar] at hns⟩
private theorem liveDecl_ne9_of_ctor {H : LkHeapMap} {p : BitVec 64} {d : LkDecl}
    (hd : LiveDeclIn H p d) (hne : d ≠ .quotDecl) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p ≠ 9#64 := by
  cases d with
  | quotDecl => exact absurd rfl hne
  | axDecl _ | defnDecl _ | thmDecl _ | opaqueDecl _ | mutualDefnDecl _ =>
    rcases hd with ⟨_, hC, _⟩; exact ctor_ne_zero_ne_scalar hC
  | inductDecl _ _ _ _ => rcases hd with ⟨_, _, _, hC, _⟩; exact ctor_ne_zero_ne_scalar hC
private theorem ro_field_get_k {H : LkHeapMap} {mObj m : Mem 64} {p : BitVec 64} {t : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj) (hC : LkTwoZoneCtor H LkPersistMap.empty p t objs sc)
    (hm : (Eq mObj ⋆ R) m) (k : Nat) (hk : k < objs.length) (hk32 : k < 2 ^ 30)
    (hQ : Q (objs[k]'hk, ()) m) : lkFieldGetSpec k (p, ()) m Q X := by
  rcases ro_ctor_get (X := X) hRo hC hm k hk (by omega) hQ with ⟨v, Rf, hmf, hQf⟩
  have hoff : p + 8#64 + (BitVec.ofNat 32 k).setWidth 64 <<< 3 =
      p + BitVec.ofNat 64 (8 + k * 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
  exact ⟨v, Rf, by rwa [hoff] at hmf, hQf⟩
private theorem ro_field_get0 {H : LkHeapMap} {mObj m : Mem 64} {p v0 : BitVec 64}
    {t : Nat} {tl : List (BitVec 64)} {sc : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]}
    {X : XPost} (hRo : LkDecodeObjsRo H mObj)
    (hC : LkTwoZoneCtor H LkPersistMap.empty p t (v0 :: tl) sc) (hm : (Eq mObj ⋆ R) m)
    (hQ : Q (v0, ()) m) : lkFieldGetSpec 0 (p, ()) m Q X :=
  ro_field_get_k hRo hC hm 0 (Nat.zero_lt_succ _) (by decide) hQ
private theorem ro_field_get2 {H : LkHeapMap} {mObj m : Mem 64} {p v0 v1 v2 : BitVec 64}
    {t : Nat} {tl : List (BitVec 64)} {sc : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]}
    {X : XPost} (hRo : LkDecodeObjsRo H mObj)
    (hC : LkTwoZoneCtor H LkPersistMap.empty p t (v0 :: v1 :: v2 :: tl) sc) (hm : (Eq mObj ⋆ R) m)
    (hQ : Q (v2, ()) m) : lkFieldGetSpec 2 (p, ()) m Q X :=
  ro_field_get_k hRo hC hm 2 (by simp) (by decide) hQ
private theorem ro_ctor_get_u8_defSafety {H : LkHeapMap} {mObj m : Mem 64}
    {p cvp vp hp ap : BitVec 64} {sf : LkDefSafety} {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj)
    (hC : LkTwoZoneCtor H LkPersistMap.empty p 0 [cvp, vp, hp, ap] [sf.toU8.toNat.toUInt8])
    (hm : (Eq mObj ⋆ R) m) (hQ : Q (sf.toU8.setWidth 32, ()) m) :
    lkCtorGetU8Spec (p, 32#32, ()) m Q X := by
  refine ro_ctor_get_u8 hRo hC hm 0 (by simp) (by simp) (by simp) ?_; cases sf <;> exact hQ
private theorem ro_decl_is_unsafe_induct {H : LkHeapMap} {mObj m : Mem 64}
    {p lp npp tp : BitVec 64} {iu : Bool} {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj)
    (hC : LkTwoZoneCtor H LkPersistMap.empty p 6 [lp, npp, tp] [if iu then 1 else 0])
    (hm : (Eq mObj ⋆ R) m) (hQ : Q (if iu then 1#32 else 0#32, ()) m) :
    lkDeclIsUnsafeInductSpec (p, ()) m Q X := by
  obtain ⟨_, hns, _⟩ := liveCtor_extract_lt hC
  have hTag : lkObjTagSpec (p, ()) m (fun r _ => r.1 = 6#32) X := ro_ctor_tag hRo hC hm rfl
  dsimp only [lkObjTagSpec] at hTag; rw [ite_eq_right (by simp [hns])] at hTag
  rcases hTag with ⟨hdr, Rh, hmh, htag6⟩
  have hU8 : lkCtorGetU8Spec (p, 24#32, ()) m Q X :=
    ro_ctor_get_u8 hRo hC hm 0 (by simp) (by simp) (by simp) (by cases iu <;> exact hQ)
  rcases hU8 with ⟨u, Ru, hmu, hQu⟩
  have h32 : p + 8#64 + (24#32 : BitVec 32).setWidth 64 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  have hhdr6 : hdr.tag = 6#8 := by
    apply BitVec.eq_of_toNat_eq; have h1 := congrArg BitVec.toNat htag6
    have h6 : (6#32 : BitVec 32).toNat = 6 := rfl; simp only [BitVec.toNat_setWidth, h6] at h1
    have hlt : hdr.tag.toNat < 256 := hdr.tag.isLt; change hdr.tag.toNat = 6; omega
  exact ⟨hns, hdr, Rh, hmh, by rw [ite_eq_left hhdr6]; exact ⟨u, Ru, by rwa [h32] at hmu, hQu⟩⟩
private theorem pb_quot_t :
    packedBytes (5#64 : BitVec 64).toNat 0x00000000746F7551#64 0#64 =
      "Quot".toUTF8.toList ++ [0] := by
  rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide
private theorem pb_propext :
    roNameIsStr1Pure (lkNameToRo (lkStrName1 "propext")) (8 : BitVec 64)
      (0x00747865706F7270 : BitVec 64) (0 : BitVec 64) = true :=
  (sc_roNameIsStr1Pure_iff (s := "propext") (by decide) (by decide) sc_pb_propext).mpr rfl
private theorem pb_choice :
    roNameIsStr2Pure (lkNameToRo (lkStrName2 "Classical" "choice")) (10 : BitVec 64)
      (0x6163697373616C43 : BitVec 64) (0x000000000000006C : BitVec 64)
      (7 : BitVec 64) (0x00006563696F6863 : BitVec 64) = true :=
  (sc_roNameIsStr2Pure_iff (p := "Classical") (s := "choice")
    (by decide) (by decide) sc_pb_classical (by decide) (by decide) sc_pb_choice).mpr rfl
private theorem pb_qsound :
    roNameIsStr2Pure (lkNameToRo (lkStrName2 "Quot" "sound")) (5 : BitVec 64)
      (0x00000000746F7551 : BitVec 64) (0 : BitVec 64)
      (6 : BitVec 64) (0x000000646E756F73 : BitVec 64) = true :=
  (sc_roNameIsStr2Pure_iff (p := "Quot") (s := "sound")
    (by decide) (by decide) pb_quot_t (by decide) (by decide) sc_pb_sound).mpr rfl
private theorem pb_choice_not_propext :
    roNameIsStr1Pure (lkNameToRo (lkStrName2 "Classical" "choice")) (8 : BitVec 64)
      (0x00747865706F7270 : BitVec 64) (0 : BitVec 64) = false := by
  rw [Bool.eq_false_iff]; intro h
  exact absurd ((sc_roNameIsStr1Pure_iff (s := "propext") (by decide) (by decide)
    sc_pb_propext).mp h).symm (ne_str1_str2 _ _ _)
private theorem pb_qsound_not_propext :
    roNameIsStr1Pure (lkNameToRo (lkStrName2 "Quot" "sound")) (8 : BitVec 64)
      (0x00747865706F7270 : BitVec 64) (0 : BitVec 64) = false := by
  rw [Bool.eq_false_iff]; intro h
  exact absurd ((sc_roNameIsStr1Pure_iff (s := "propext") (by decide) (by decide)
    sc_pb_propext).mp h).symm (ne_str1_str2 _ _ _)
private theorem pb_qsound_not_choice :
    roNameIsStr2Pure (lkNameToRo (lkStrName2 "Quot" "sound")) (10 : BitVec 64)
      (0x6163697373616C43 : BitVec 64) (0x000000000000006C : BitVec 64)
      (7 : BitVec 64) (0x00006563696F6863 : BitVec 64) = false := by
  rw [Bool.eq_false_iff]; intro h
  exact absurd ((sc_roNameIsStr2Pure_iff (p := "Classical") (s := "choice")
    (by decide) (by decide) sc_pb_classical (by decide) (by decide) sc_pb_choice).mp h).symm
    ne_choice_qsound

local macro "roGet" hGet:ident lem:ident hRo:ident hC:ident hM:ident : tactic =>
  `(tactic| (apply wp_call_of_spec; apply $hGet; dsimp only [vals, Arg.val]
             refine $lem $hRo $hC $hM ?_))

local macro "roScF" hSc:ident hNs:ident : tactic =>
  `(tactic| (c0_hsteps; apply wp_call_of_spec; apply $hSc
             dsimp only [vals, Arg.val, lkIsScalarSpec]
             rw [ite_eq_right (by simp [$hNs:ident])]; c0_hsteps))

private theorem lk_sf_v2_check_std3_decl_ax_wp (Γ : Env)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec) (hDk : Γ.Has "lk_decl_kind" lkObjTagSpec)
    (hCanon : Γ.Has "lk_sc_check_canon_std3_axiom" lkScCheckCanonStd3AxiomSoundSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" lkScNameIsStr1SoundSpec)
    (hS2 : Γ.Has "lk_sc_name_is_str2" lkScNameIsStr2SoundSpec)
    (hEq : Γ.Has "lk_sf_v2_env_has_canon_eq" lkSfV2EnvHasCanonEqSpec)
    (hIff : Γ.Has "lk_sf_v2_env_has_canon_iff" lkSfV2EnvHasCanonIffSpec)
    (hNe : Γ.Has "lk_sf_v2_env_has_canon_nonempty" lkSfV2EnvHasCanonNonemptySpec)
    (hQt : Γ.Has "lk_sf_v2_env_has_canon_quot_types" lkSfV2EnvHasCanonQuotTypesSpec)
    {rt pool envRaw decl : BitVec 64} {st : DecodeSt} {roots : Bag}
    {envD : LkDecodeEnvData} {av : LkAxiomVal} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hrtNe : rt ≠ 0#64) (hevNe : envRaw ≠ 0#64) (hdNe : decl ≠ 0#64)
    (hEnv : sfSafeEnvInv st envRaw envD) (hDecl : LiveDeclIn st.1 decl (.axDecl av))
    (hm : (lkDecodeModel.inv rt st (bagAdd envD.bag roots) ⋆ envD.mem st envRaw ⋆ R) m)
    (hQ : ∀ rc : BitVec 32, (rc = 0#32 ∨ rc = 1#32) →
      (rc = 1#32 → LkDeclStd3GateOk st.1 envD (.axDecl av)) → Q (rc, ()) m) :
    Func.wp Γ lk_sf_v2_check_std3_decl.body (rt, pool, envRaw, decl, ()) m Q X := by
  dsimp [lk_sf_v2_check_std3_decl]; unfold Func.wp lk_sf_v2_check_std3_decl_body
  have hZ : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨_, hdNs, hdNe9⟩ := liveDecl_ne9_of_ctor hDecl (fun h => by cases h)
  obtain ⟨mObj, Robj, hRo, hM⟩ := env_ro_objs_t hm
  rcases hDecl with ⟨avp, hCdecl, hAvR⟩
  roScF hSc hdNs; roGet hDk ro_ctor_tag hRo hCdecl hM; c0_hsteps
  apply wp_call_of_spec; apply hCanon
  dsimp only [vals, Arg.val, lkScCheckCanonStd3AxiomSoundSpec]
  refine ⟨st.1, mObj, .axInfo av, Robj, hRo, ⟨avp, hCdecl, hAvR⟩, hM, fun rc hrc hAx => ?_⟩
  rcases hrc with rfl | rfl
  · c0_hsteps; exact hZ
  · obtain ⟨av', hEqAv, hStd3⟩ := hAx rfl
    injection hEqAv with hEqAv; subst hEqAv
    rcases av with ⟨⟨nm, lps, ty⟩, isu⟩
    rcases hAvR with ⟨cvp, hCav, nmp, lpp, typ, hCcv, hNmR, _, hTyR⟩
    c0_hsteps
    roGet hGet ro_ctor_get0 hRo hCdecl hM; roGet hGet ro_ctor_get0 hRo hCav hM
    roGet hGet ro_ctor_get0 hRo hCcv hM; roGet hGet ro_ctor_get2 hRo hCcv hM
    rcases hStd3 with ⟨hSafe, ⟨hNmEq, hLpsEq, hPe⟩ | ⟨u, hu, hNmEq, hLpsEq, hQs⟩ |
      ⟨u, hu, hNmEq, hLpsEq, hCh⟩⟩
    · dsimp only at hNmEq hLpsEq hPe; subst hNmEq
      apply wp_call_of_spec; apply hS1; dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
      refine ⟨st.1, mObj, lkStrName1 "propext", Robj, hRo, hNmR, hM, ?_⟩
      rw [pb_propext]; simp only [↓reduceIte]; c0_hsteps
      rcases hPe with ⟨n0, n1, n2, bi0, bi1, bi2, hTyEq⟩; subst hTyEq
      rcases hTyR with ⟨_, _, b1p, hCt0, _, _, _, _, b2p, hCb1, _, _, _, i0p, e0p, hCb2,
        _, hi0, he0⟩
      rcases hi0 with ⟨i1p, _, hCi0, ⟨i2p, _, hCi1, ⟨iffNp, _, hCiff, hIffNm, _⟩, _⟩, _⟩
      rcases he0 with ⟨e1p, _, hCe0, ⟨e2p, _, hCe1, ⟨e3p, _, hCe2,
        ⟨eqNp, _, hCeq, hEqNm, _⟩, _⟩, _⟩, _⟩
      roGet hGet ro_ctor_get2 hRo hCt0 hM; roGet hGet ro_ctor_get2 hRo hCb1 hM
      roGet hGet ro_ctor_get1 hRo hCb2 hM; roGet hGet ro_ctor_get0 hRo hCi0 hM
      roGet hGet ro_ctor_get0 hRo hCi1 hM; roGet hGet ro_ctor_get2 hRo hCb2 hM
      roGet hGet ro_ctor_get0 hRo hCe0 hM; roGet hGet ro_ctor_get0 hRo hCe1 hM
      roGet hGet ro_ctor_get0 hRo hCe2 hM; roGet hGet ro_ctor_get0 hRo hCeq hM
      apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, lkSfV2EnvHasCanonEqSpec]
      refine ⟨rt, st, roots, envD, lkStrName1 "Eq", R, hEnv, hEqNm, hm, fun rEq hrEq hOkEq => ?_⟩
      rcases hrEq with rfl | rfl
      · c0_hsteps; exact hZ
      · c0_hsteps; roGet hGet ro_ctor_get0 hRo hCiff hM
        apply wp_call_of_spec; apply hIff; dsimp only [vals, Arg.val, lkSfV2EnvHasCanonIffSpec]
        refine ⟨rt, st, roots, envD, lkStrName1 "Iff", R, hEnv, hIffNm, hm, fun rI hrI hOkI => ?_⟩
        c0_hsteps
        exact hQ rI hrI fun h1 =>
          ⟨⟨hSafe, Or.inl ⟨rfl, hLpsEq, n0, n1, n2, bi0, bi1, bi2, rfl⟩⟩,
           Or.inl ⟨rfl, (hOkEq rfl).2, (hOkI h1).2⟩⟩
    · dsimp only at hNmEq hLpsEq hQs; subst hNmEq
      apply wp_call_of_spec; apply hS1; dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
      refine ⟨st.1, mObj, lkStrName2 "Quot" "sound", Robj, hRo, hNmR, hM, ?_⟩
      rw [pb_qsound_not_propext]; simp only [Bool.false_eq_true, ↓reduceIte]; c0_hsteps
      apply wp_call_of_spec; apply hS2; dsimp only [vals, Arg.val, lkScNameIsStr2SoundSpec]
      refine ⟨st.1, mObj, lkStrName2 "Quot" "sound", Robj, hRo, hNmR, hM, ?_⟩
      rw [pb_qsound_not_choice]; simp only [Bool.false_eq_true, ↓reduceIte]; c0_hsteps
      apply wp_call_of_spec; apply hS2; dsimp only [vals, Arg.val, lkScNameIsStr2SoundSpec]
      refine ⟨st.1, mObj, lkStrName2 "Quot" "sound", Robj, hRo, hNmR, hM, ?_⟩
      rw [pb_qsound]; simp only [↓reduceIte]; c0_hsteps
      rcases hQs with ⟨eqL, hEqL, n0, n1, nr0, nr1, n2, n3, n4, bi0, bi1, bir0, bir1, bi2, bi3, bi4,
        hTyEq⟩
      dsimp only at hTyEq; subst hTyEq
      rcases hTyR with ⟨_, _, q1p, hCq0, _, _, _, _, q2p, hCq1, _, _, _, _, q3p, hCq2, _, _,
        _, _, b4p, hCq3, _, _, _, _, retp, hCb4, _, _, hret⟩
      rcases hret with ⟨e0p, m1p, hCret, ⟨eq1p, _, hCe0, ⟨eqCp, qt1p, hCeq1,
        ⟨eqNp, _, hCeq, hEqNm, _⟩, ⟨qt2p, _, hCqt1, ⟨qtCp, _, hCqt2,
          ⟨qtNp, _, hCqt, hQtNm, _⟩, _⟩, _⟩⟩, _⟩,
        ⟨m2p, _, hCm1, ⟨m3p, _, hCm2, ⟨qmkCp, _, hCm3, ⟨qmkNp, _, hCqmk, hQmkNm, _⟩, _⟩, _⟩, _⟩⟩
      roGet hGet ro_ctor_get2 hRo hCq0 hM; roGet hGet ro_ctor_get2 hRo hCq1 hM
      roGet hGet ro_ctor_get2 hRo hCq2 hM; roGet hGet ro_ctor_get2 hRo hCq3 hM
      roGet hGet ro_ctor_get2 hRo hCb4 hM; roGet hGet ro_ctor_get1 hRo hCret hM
      roGet hGet ro_ctor_get0 hRo hCm1 hM; roGet hGet ro_ctor_get0 hRo hCm2 hM
      roGet hGet ro_ctor_get0 hRo hCm3 hM; roGet hGet ro_ctor_get0 hRo hCret hM
      roGet hGet ro_ctor_get0 hRo hCe0 hM; roGet hGet ro_ctor_get0 hRo hCeq1 hM
      roGet hGet ro_ctor_get1 hRo hCeq1 hM; roGet hGet ro_ctor_get0 hRo hCqt1 hM
      roGet hGet ro_ctor_get0 hRo hCqt2 hM; roGet hGet ro_ctor_get0 hRo hCeq hM
      apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, lkSfV2EnvHasCanonEqSpec]
      refine ⟨rt, st, roots, envD, lkStrName1 "Eq", R, hEnv, hEqNm, hm, fun rEq hrEq hOkEq => ?_⟩
      rcases hrEq with rfl | rfl
      · c0_hsteps; exact hZ
      · c0_hsteps; roGet hGet ro_ctor_get0 hRo hCqt hM; roGet hGet ro_ctor_get0 hRo hCqmk hM
        apply wp_call_of_spec; apply hQt
        dsimp only [vals, Arg.val, lkSfV2EnvHasCanonQuotTypesSpec]
        refine ⟨rt, st, roots, envD, lkStrName1 "Quot", lkStrName2 "Quot" "mk", R,
          hEnv, hQtNm, hQmkNm, hm, fun rQ hrQ hOkQ => ?_⟩
        c0_hsteps
        exact hQ rQ hrQ fun h1 =>
          ⟨⟨hSafe, Or.inr (Or.inl ⟨u, hu, rfl, hLpsEq, eqL, hEqL, n0, n1, nr0, nr1, n2, n3, n4,
            bi0, bi1, bir0, bir1, bi2, bi3, bi4, rfl⟩)⟩,
           Or.inr (Or.inr ⟨rfl, (hOkEq rfl).2, hOkQ h1⟩)⟩
    · dsimp only at hNmEq hLpsEq hCh; subst hNmEq
      apply wp_call_of_spec; apply hS1; dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
      refine ⟨st.1, mObj, lkStrName2 "Classical" "choice", Robj, hRo, hNmR, hM, ?_⟩
      rw [pb_choice_not_propext]; simp only [Bool.false_eq_true, ↓reduceIte]; c0_hsteps
      apply wp_call_of_spec; apply hS2; dsimp only [vals, Arg.val, lkScNameIsStr2SoundSpec]
      refine ⟨st.1, mObj, lkStrName2 "Classical" "choice", Robj, hRo, hNmR, hM, ?_⟩
      rw [pb_choice]; simp only [↓reduceIte]; c0_hsteps
      rcases hCh with ⟨n0, n1, bi0, bi1, hTyEq⟩; subst hTyEq
      rcases hTyR with ⟨_, _, c1p, hCc0, _, _, _, c2p, _, hCc1, _,
        ⟨neCp, _, hCc2, ⟨neNp, _, hCne, hNeNm, _⟩, _⟩, _⟩
      roGet hGet ro_ctor_get2 hRo hCc0 hM; roGet hGet ro_ctor_get1 hRo hCc1 hM
      roGet hGet ro_ctor_get0 hRo hCc2 hM; roGet hGet ro_ctor_get0 hRo hCne hM
      apply wp_call_of_spec; apply hNe; dsimp only [vals, Arg.val, lkSfV2EnvHasCanonNonemptySpec]
      refine ⟨rt, st, roots, envD, lkStrName1 "Nonempty", R, hEnv, hNeNm, hm, fun rN hrN hOkN => ?_⟩
      c0_hsteps
      exact hQ rN hrN fun h1 =>
        ⟨⟨hSafe, Or.inr (Or.inr ⟨u, hu, rfl, hLpsEq, n0, n1, bi0, bi1, rfl⟩)⟩,
         Or.inr (Or.inl ⟨rfl, (hOkN h1).2⟩)⟩

private theorem lk_sf_v2_check_std3_decl_induct_wp (Γ : Env)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec) (hDk : Γ.Has "lk_decl_kind" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hQTag : Γ.Has "lk_sc_std_quot_tag" lkScStdQuotTagSoundSpec)
    (hUnsInd : Γ.Has "lk_decl_is_unsafe_induct" lkDeclIsUnsafeInductSpec)
    (hIndTs : Γ.Has "lk_decl_induct_types" (lkFieldGetSpec 2))
    (hItNm : Γ.Has "lk_indtype_name" (lkFieldGetSpec 0))
    (hItCs : Γ.Has "lk_indtype_ctors" (lkFieldGetSpec 2))
    (hCdNm : Γ.Has "lk_ctor_decl_name" (lkFieldGetSpec 0))
    {rt pool envRaw decl : BitVec 64} {st : DecodeSt} {roots : Bag}
    {envD : LkDecodeEnvData} {lps : List LkName} {np : Nat} {tys0 : List LkInductiveType}
    {iu : Bool} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hrtNe : rt ≠ 0#64) (hevNe : envRaw ≠ 0#64) (hdNe : decl ≠ 0#64)
    (hDecl : LiveDeclIn st.1 decl (.inductDecl lps np tys0 iu))
    (hm : (lkDecodeModel.inv rt st (bagAdd envD.bag roots) ⋆ envD.mem st envRaw ⋆ R) m)
    (hQ : ∀ rc : BitVec 32, (rc = 0#32 ∨ rc = 1#32) →
      (rc = 1#32 → LkDeclStd3GateOk st.1 envD (.inductDecl lps np tys0 iu)) → Q (rc, ()) m) :
    Func.wp Γ lk_sf_v2_check_std3_decl.body (rt, pool, envRaw, decl, ()) m Q X := by
  dsimp [lk_sf_v2_check_std3_decl]; unfold Func.wp lk_sf_v2_check_std3_decl_body
  have hZ : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨_, hdNs, hdNe9⟩ := liveDecl_ne9_of_ctor hDecl (fun h => by cases h)
  obtain ⟨mObj, Robj, hRo, hM⟩ := env_ro_objs_t hm
  rcases hDecl with ⟨lpp, npp, ts0, hCdecl, _, _, hTs0⟩
  roScF hSc hdNs; roGet hDk ro_ctor_tag hRo hCdecl hM; c0_hsteps
  roGet hUnsInd ro_decl_is_unsafe_induct hRo hCdecl hM
  cases iu with
  | true => simp only [↓reduceIte]; c0_hsteps; exact hZ
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]; c0_hsteps
    roGet hIndTs ro_field_get2 hRo hCdecl hM
    refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkInductiveType)
      (fun s => (s.1, ())) (fun s => s.2.length)
      (fun s => LkListRealizes st.1 LkPersistMap.empty
        (LkInductiveType.Realizes st.1 LkPersistMap.empty) s.2 s.1 ∧
        ((∀ it ∈ s.2, LkNameNotStdQuot it.name ∧ ∀ c ∈ it.ctors, LkNameNotStdQuot c.name) →
         ∀ it ∈ tys0, LkNameNotStdQuot it.name ∧ ∀ c ∈ it.ctors, LkNameNotStdQuot c.name))
      (fun _ m' => m' = m) emp
      (fun _L hL => hL (ts0, tys0) m ⟨hTs0, fun h => h⟩ (by rw [sep_emp]))
      fun _L ⟨ts, tys⟩ m' ⟨hTsR, hCont⟩ hm' ihT => ?_
    rw [sep_emp] at hm'; subst m'
    cases tys with
    | nil =>
      rw [LkListRealizes] at hTsR; subst hTsR; clear ihT
      c0_hsteps; apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
      rw [ite_eq_left (by decide)]; c0_hsteps
      exact hQ 1#32 (Or.inr rfl) fun _ => ⟨rfl, hCont fun _ hx => by cases hx⟩
    | cons it tys' =>
      rcases hTsR with ⟨itp, ts', hCts, hItR, hTsR'⟩
      obtain ⟨hts0, htsNs, _⟩ := ctor_ne_zero_ne_scalar hCts
      rcases it with ⟨itNm, itTy, itCs, imp, ik, hp, he, hle⟩
      rcases hItR with ⟨itNmp, _, itCsp, hCit, hItNmR, _, hCsR⟩
      obtain ⟨hit0, hitNs, _⟩ := ctor_ne_zero_ne_scalar hCit
      roScF hSc htsNs; roGet hGet ro_ctor_get0 hRo hCts hM
      roScF hSc hitNs; roGet hItNm ro_field_get0 hRo hCit hM
      apply wp_call_of_spec; apply hQTag; dsimp only [vals, Arg.val, lkScStdQuotTagSoundSpec]
      refine ⟨st.1, mObj, itNm, Robj, hRo, hItNmR, hM, fun tag hTagIff => ?_⟩
      by_cases ht0 : tag = 0#32
      · subst ht0; have hItOk := hTagIff.mp rfl
        c0_hsteps; roGet hItCs ro_field_get2 hRo hCit hM
        refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkConstructor)
          (fun s => (s.1, ())) (fun s => s.2.length)
          (fun s => LkListRealizes st.1 LkPersistMap.empty
            (LkConstructor.Realizes st.1 LkPersistMap.empty) s.2 s.1 ∧
            ((∀ c ∈ s.2, LkNameNotStdQuot c.name) → ∀ c ∈ itCs, LkNameNotStdQuot c.name))
          (fun _ m'' => m'' = m) emp
          (fun _L hL => hL (itCsp, itCs) m ⟨hCsR, fun h => h⟩ (by rw [sep_emp]))
          fun _L ⟨cs, csL⟩ m'' ⟨hCsL, hContC⟩ hm'' ihC => ?_
        rw [sep_emp] at hm''; subst m''
        cases csL with
        | nil =>
          rw [LkListRealizes] at hCsL; subst hCsL; clear ihC
          c0_hsteps; apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
          rw [ite_eq_left (by decide)]; c0_hsteps; roGet hGet ro_ctor_get1 hRo hCts hM
          c0_hsteps
          exact ihT (ts', tys') m (by simp) ⟨hTsR', fun htl => hCont fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨hItOk, hContC fun _ hc => by cases hc⟩
            · exact htl x hx'⟩ (by rw [sep_emp])
        | cons c csL' =>
          rcases hCsL with ⟨cp, cs', hCcs, hCR, hCsR'⟩
          obtain ⟨hcs0, hcsNs, _⟩ := ctor_ne_zero_ne_scalar hCcs
          rcases c with ⟨cNm, cTy⟩; rcases hCR with ⟨cNmp, _, hCc, hCNmR, _⟩
          obtain ⟨hc0, hcNs, _⟩ := ctor_ne_zero_ne_scalar hCc
          roScF hSc hcsNs; roGet hGet ro_ctor_get0 hRo hCcs hM
          roScF hSc hcNs; roGet hCdNm ro_field_get0 hRo hCc hM
          apply wp_call_of_spec; apply hQTag; dsimp only [vals, Arg.val, lkScStdQuotTagSoundSpec]
          refine ⟨st.1, mObj, cNm, Robj, hRo, hCNmR, hM, fun ctag hCtagIff => ?_⟩
          by_cases hct0 : ctag = 0#32
          · subst hct0; have hCOk := hCtagIff.mp rfl
            c0_hsteps; roGet hGet ro_ctor_get1 hRo hCcs hM; c0_hsteps
            exact ihC (cs', csL') m (by simp) ⟨hCsR', fun htl => hContC fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hCOk
              · exact htl x hx'⟩ (by rw [sep_emp])
          · clear ihC ihT; c0_hsteps; exact hZ
      · clear ihT; c0_hsteps; exact hZ

theorem lk_sf_v2_check_std3_decl_wp (Γ : Env)
    (hMkNm : Γ.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hEq : Γ.Has "lk_sf_v2_env_has_canon_eq" lkSfV2EnvHasCanonEqSpec)
    (hIff : Γ.Has "lk_sf_v2_env_has_canon_iff" lkSfV2EnvHasCanonIffSpec)
    (hNe : Γ.Has "lk_sf_v2_env_has_canon_nonempty" lkSfV2EnvHasCanonNonemptySpec)
    (hQt : Γ.Has "lk_sf_v2_env_has_canon_quot_types" lkSfV2EnvHasCanonQuotTypesSpec)
    (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec) (hDk : Γ.Has "lk_decl_kind" lkObjTagSpec)
    (hCanon : Γ.Has "lk_sc_check_canon_std3_axiom" lkScCheckCanonStd3AxiomSoundSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" lkScNameIsStr1SoundSpec)
    (hS2 : Γ.Has "lk_sc_name_is_str2" lkScNameIsStr2SoundSpec)
    (hQTag : Γ.Has "lk_sc_std_quot_tag" lkScStdQuotTagSoundSpec)
    (hUnsInd : Γ.Has "lk_decl_is_unsafe_induct" lkDeclIsUnsafeInductSpec)
    (hIndTs : Γ.Has "lk_decl_induct_types" (lkFieldGetSpec 2))
    (hItNm : Γ.Has "lk_indtype_name" (lkFieldGetSpec 0))
    (hItCs : Γ.Has "lk_indtype_ctors" (lkFieldGetSpec 2))
    (hCdNm : Γ.Has "lk_ctor_decl_name" (lkFieldGetSpec 0)) :
    ∀ xs m Q X, lkSfV2CheckStd3DeclSpec xs m Q X →
      Func.wp Γ lk_sf_v2_check_std3_decl.body xs m Q X := by
  rintro ⟨rt, pool, envRaw, decl, ⟨⟩⟩ m Q X hspec
  dsimp only [lkSfV2CheckStd3DeclSpec] at hspec
  by_cases hbad : rt = 0#64 ∨ envRaw = 0#64 ∨ decl = 0#64
  · rw [ite_eq_left hbad] at hspec
    dsimp [lk_sf_v2_check_std3_decl]; unfold Func.wp lk_sf_v2_check_std3_decl_body
    rcases hbad with rfl | rfl | rfl
    · c0_hsteps; exact hspec
    · by_cases hrt : rt = 0#64 <;> (try subst hrt) <;> (c0_hsteps; exact hspec)
    · by_cases hrt : rt = 0#64 <;> (try subst hrt)
      · c0_hsteps; exact hspec
      · by_cases hev : envRaw = 0#64 <;> (try subst hev) <;> (c0_hsteps; exact hspec)
  rw [ite_eq_right hbad] at hspec
  have hrtNe : rt ≠ 0#64 := fun h => hbad (Or.inl h)
  have hevNe : envRaw ≠ 0#64 := fun h => hbad (Or.inr (Or.inl h))
  have hdNe : decl ≠ 0#64 := fun h => hbad (Or.inr (Or.inr h))
  rcases hspec with ⟨st, roots, envD, d, R, hEnv, hDecl, hm, hQ⟩
  have hQro : ∀ (hneQ : d ≠ .quotDecl) (rc : BitVec 32), (rc = 0#32 ∨ rc = 1#32) →
      (rc = 1#32 → LkDeclStd3GateOk st.1 envD d) → Q (rc, ()) m := fun _ rc hrc hok =>
    hQ rc st bagEmpty m (hrc.imp id Or.inl)
      (fun _ => ⟨by rcases hrc with rfl | rfl <;> decide, rfl, rfl, rfl⟩)
      (DecodeModel.PreservesRoots.refl _ _) (LkHeapLeOn.refl _ _) hEnv
      (fun h1 => ⟨hok h1, hok h1⟩) (by simpa only [bagAdd_empty_left] using hm)
  cases d with
  | axDecl av =>
    exact lk_sf_v2_check_std3_decl_ax_wp Γ hSc hDk hCanon hGet hS1 hS2 hEq hIff hNe hQt
      hrtNe hevNe hdNe hEnv hDecl hm (hQro (fun h => by cases h))
  | inductDecl lps np tys iu =>
    exact lk_sf_v2_check_std3_decl_induct_wp Γ hSc hDk hGet hQTag hUnsInd hIndTs hItNm hItCs hCdNm
      hrtNe hevNe hdNe hDecl hm (hQro (fun h => by cases h))
  | quotDecl =>
    dsimp [lk_sf_v2_check_std3_decl]; unfold Func.wp lk_sf_v2_check_std3_decl_body
    rw [LiveDeclIn, LkDecl.Realizes] at hDecl; subst hDecl; c0_hsteps
    apply wp_call_of_spec; apply hMkNm; dsimp only [vals, Arg.val, lkV2IndMkShortNameEqSpec]
    refine ⟨rfl, rfl, st, bagAdd envD.bag roots, envD.mem st envRaw ⋆ R,
      by framecalc using hm, fun st1 ex1 m1 hp1 hle1 hm1 => ?_,
      fun eqNm st1 m1 hEqNe hp1 hle1 hEqNmR hm1 => ?_⟩
    · c0_hsteps
      have hwf1 := lkDecodeInv_heapWf hm1
      have hEnv1 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
        ⟨fun _ _ hq => hp1.1 _ _ (bagAdd_pos_left hq), fun _ _ _ _ => hp1.2 _ _ _⟩ hwf1
      exact hQ 2#32 st1 ex1 m1 (Or.inr (Or.inr rfl)) (fun h => absurd rfl h) hp1 hle1 hEnv1
        (fun h => absurd h (by decide)) (envData_mem_lift hp1.2 hm1)
    · c0_hsteps
      have hwf1 := lkDecodeInv_heapWf hm1
      have hEnv1 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
        ⟨fun _ _ hq => hp1.1 _ _ (bagAdd_pos_left hq), fun _ _ _ _ => hp1.2 _ _ _⟩ hwf1
      have hBagSw : bagAdd (bagSingle eqNm) (bagAdd envD.bag roots) =
          bagAdd envD.bag (bagAdd (bagSingle eqNm) roots) := by funext q; dsimp only [bagAdd]; omega
      have hm1' := envData_mem_lift hp1.2 (by rwa [hBagSw] at hm1)
      apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, lkSfV2EnvHasCanonEqSpec]
      refine ⟨rt, st1, bagAdd (bagSingle eqNm) roots, envD, lkStrName1 "Eq", R,
        hEnv1, hEqNmR, hm1', fun ok hok hCanon1 => ?_⟩
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val, lkDecReachSpec]
      refine ⟨st1, bagAdd envD.bag roots, envD.mem st1 envRaw ⋆ R,
        by rw [hBagSw]; framecalc using hm1', fun _ st2 ex2 m2 hp2 hle2 hm2 => ?_⟩
      c0_hsteps
      have hwf2 := lkDecodeInv_heapWf hm2
      have hEnv2 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv1
        ⟨fun _ _ hq => hp2.1 _ _ (bagAdd_pos_left hq), fun _ _ _ _ => hp2.2 _ _ _⟩ hwf2
      exact hQ ok st2 ex2 m2 (hok.imp id Or.inl) (fun h => absurd rfl h) (hp1.trans hp2)
        (lkHeapLeOn_trans_sub hle1 hle2) hEnv2
        (fun h1 =>
          ⟨lkEnvHasCanonEq_bwd hEnv (hp1.mono fun _ h => bagAdd_pos_left h) hwf1 (hCanon1 h1).2,
           lkEnvHasCanonEq_fwd (hp2.mono fun _ h => bagAdd_pos_left h) (hCanon1 h1).2⟩)
        (envData_mem_lift hp2.2 hm2)
  | defnDecl dv =>
    dsimp [lk_sf_v2_check_std3_decl]; unfold Func.wp lk_sf_v2_check_std3_decl_body
    obtain ⟨_, hdNs, hdNe9⟩ := liveDecl_ne9_of_ctor hDecl (fun h => by cases h)
    obtain ⟨mObj, Robj, hRo, hM⟩ := env_ro_objs_t hm
    rcases hDecl with ⟨vp, hCdecl, cvp, _, _, _, hCdv, ⟨nmp, _, _, hCcv, hNmR, _, _⟩, _, _, _⟩
    obtain ⟨hv0, hvNs, _⟩ := ctor_ne_zero_ne_scalar hCdv
    obtain ⟨hcv0, hcvNs, _⟩ := ctor_ne_zero_ne_scalar hCcv
    roScF hSc hdNs; roGet hDk ro_ctor_tag hRo hCdecl hM; c0_hsteps
    roGet hGet ro_ctor_get0 hRo hCdecl hM; roScF hSc hvNs
    roGet hU8 ro_ctor_get_u8_defSafety hRo hCdv hM
    rcases dv with ⟨⟨nm, lps, ty⟩, val, hints, safety, all⟩
    cases safety with
    | unsafeDef | partialDef =>
      dsimp only [LkDefSafety.toU8]; c0_hsteps
      exact hQro (fun h => by cases h) 0#32 (Or.inl rfl) (fun h => absurd h (by decide))
    | safeDef =>
      dsimp only [LkDefSafety.toU8]; c0_hsteps
      roGet hGet ro_ctor_get0 hRo hCdv hM; roScF hSc hcvNs; roGet hGet ro_ctor_get0 hRo hCcv hM
      apply wp_call_of_spec; apply hQTag; dsimp only [vals, Arg.val, lkScStdQuotTagSoundSpec]
      refine ⟨st.1, mObj, nm, Robj, hRo, hNmR, hM, fun tag hTagIff => ?_⟩
      by_cases ht0 : tag = 0#32
      · subst ht0; have hNQ : LkNameNotStdQuot nm := hTagIff.mp rfl
        have hPbFalse : packedBytes (6 : BitVec 64).toNat 0x00000065736C6146 0 =
            "False".toUTF8.toList ++ [0] := by
          rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide
        c0_hsteps; apply wp_call_of_spec; apply hS1
        dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
        refine ⟨st.1, mObj, nm, Robj, hRo, hNmR, hM, ?_⟩
        by_cases hEq : roNameIsStr1Pure (lkNameToRo nm) (3 : BitVec 64)
            (0x0000000000007145 : BitVec 64) (0 : BitVec 64) = true
        · rw [ite_eq_left hEq]; c0_hsteps
          exact hQro (fun h => by cases h) 0#32 (Or.inl rfl) (fun h => absurd h (by decide))
        · rw [ite_eq_right hEq]
          have hNeEq : nm ≠ lkStrName1 "Eq" := fun h =>
            hEq ((sc_roNameIsStr1Pure_iff (by decide) (by decide) sc_pb_eq).mpr h)
          c0_hsteps; apply wp_call_of_spec; apply hS1
          dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
          refine ⟨st.1, mObj, nm, Robj, hRo, hNmR, hM, ?_⟩
          by_cases hIff : roNameIsStr1Pure (lkNameToRo nm) (4 : BitVec 64)
              (0x0000000000666649 : BitVec 64) (0 : BitVec 64) = true
          · rw [ite_eq_left hIff]; c0_hsteps
            exact hQro (fun h => by cases h) 0#32 (Or.inl rfl) (fun h => absurd h (by decide))
          · rw [ite_eq_right hIff]
            have hNeIff : nm ≠ lkStrName1 "Iff" := fun h =>
              hIff ((sc_roNameIsStr1Pure_iff (by decide) (by decide) sc_pb_iff).mpr h)
            c0_hsteps; apply wp_call_of_spec; apply hS1
            dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
            refine ⟨st.1, mObj, nm, Robj, hRo, hNmR, hM, ?_⟩
            by_cases hNe : roNameIsStr1Pure (lkNameToRo nm) (9 : BitVec 64)
                (0x7974706D656E6F4E : BitVec 64) (0 : BitVec 64) = true
            · rw [ite_eq_left hNe]; c0_hsteps
              exact hQro (fun h => by cases h) 0#32 (Or.inl rfl) (fun h => absurd h (by decide))
            · rw [ite_eq_right hNe]
              have hNeNe : nm ≠ lkStrName1 "Nonempty" := fun h =>
                hNe ((sc_roNameIsStr1Pure_iff (by decide) (by decide) sc_pb_nonempty).mpr h)
              c0_hsteps; apply wp_call_of_spec; apply hS1
              dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
              refine ⟨st.1, mObj, nm, Robj, hRo, hNmR, hM, ?_⟩
              by_cases hFl : roNameIsStr1Pure (lkNameToRo nm) (6 : BitVec 64)
                  (0x00000065736C6146 : BitVec 64) (0 : BitVec 64) = true
              · rw [ite_eq_left hFl]; c0_hsteps
                exact hQro (fun h => by cases h) 0#32 (Or.inl rfl) (fun h => absurd h (by decide))
              · rw [ite_eq_right hFl]
                have hNeFl : nm ≠ lkStrName1 "False" := fun h =>
                  hFl ((sc_roNameIsStr1Pure_iff (by decide) (by decide) hPbFalse).mpr h)
                c0_hsteps
                exact hQro (fun h => by cases h) 1#32 (Or.inr rfl) fun _ =>
                  ⟨rfl, hNQ, hNeEq, hNeIff, hNeNe, hNeFl⟩
      · c0_hsteps
        exact hQro (fun h => by cases h) 0#32 (Or.inl rfl) (fun h => absurd h (by decide))
  | thmDecl tv =>
    dsimp [lk_sf_v2_check_std3_decl]; unfold Func.wp lk_sf_v2_check_std3_decl_body
    obtain ⟨_, hdNs, hdNe9⟩ := liveDecl_ne9_of_ctor hDecl (fun h => by cases h)
    obtain ⟨mObj, Robj, hRo, hM⟩ := env_ro_objs_t hm
    rcases hDecl with ⟨vp, hCdecl, cvp, _, _, hCtv, ⟨nmp, _, _, hCcv, hNmR, _, _⟩, _, _⟩
    obtain ⟨hv0, hvNs, _⟩ := ctor_ne_zero_ne_scalar hCtv
    obtain ⟨hcv0, hcvNs, _⟩ := ctor_ne_zero_ne_scalar hCcv
    roScF hSc hdNs; roGet hDk ro_ctor_tag hRo hCdecl hM; c0_hsteps
    roGet hGet ro_ctor_get0 hRo hCdecl hM; roScF hSc hvNs
    roGet hGet ro_ctor_get0 hRo hCtv hM; roScF hSc hcvNs; roGet hGet ro_ctor_get0 hRo hCcv hM
    apply wp_call_of_spec; apply hQTag; dsimp only [vals, Arg.val, lkScStdQuotTagSoundSpec]
    refine ⟨st.1, mObj, tv.toConstantVal.name, Robj, hRo, hNmR, hM, fun tag hTagIff => ?_⟩
    by_cases ht0 : tag = 0#32
    · subst ht0; have hNQ : LkNameNotStdQuot tv.toConstantVal.name := hTagIff.mp rfl
      have hPbFalse : packedBytes (6 : BitVec 64).toNat 0x00000065736C6146 0 =
          "False".toUTF8.toList ++ [0] := by
        rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide
      c0_hsteps; apply wp_call_of_spec; apply hS1
      dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
      refine ⟨st.1, mObj, tv.toConstantVal.name, Robj, hRo, hNmR, hM, ?_⟩
      by_cases hEq : roNameIsStr1Pure (lkNameToRo tv.toConstantVal.name) (3 : BitVec 64)
          (0x0000000000007145 : BitVec 64) (0 : BitVec 64) = true
      · rw [ite_eq_left hEq]; c0_hsteps
        exact hQro (fun h => by cases h) 0#32 (Or.inl rfl) (fun h => absurd h (by decide))
      · rw [ite_eq_right hEq]
        have hNeEq : tv.toConstantVal.name ≠ lkStrName1 "Eq" := fun h =>
          hEq ((sc_roNameIsStr1Pure_iff (by decide) (by decide) sc_pb_eq).mpr h)
        c0_hsteps; apply wp_call_of_spec; apply hS1
        dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
        refine ⟨st.1, mObj, tv.toConstantVal.name, Robj, hRo, hNmR, hM, ?_⟩
        by_cases hIff : roNameIsStr1Pure (lkNameToRo tv.toConstantVal.name) (4 : BitVec 64)
            (0x0000000000666649 : BitVec 64) (0 : BitVec 64) = true
        · rw [ite_eq_left hIff]; c0_hsteps
          exact hQro (fun h => by cases h) 0#32 (Or.inl rfl) (fun h => absurd h (by decide))
        · rw [ite_eq_right hIff]
          have hNeIff : tv.toConstantVal.name ≠ lkStrName1 "Iff" := fun h =>
            hIff ((sc_roNameIsStr1Pure_iff (by decide) (by decide) sc_pb_iff).mpr h)
          c0_hsteps; apply wp_call_of_spec; apply hS1
          dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
          refine ⟨st.1, mObj, tv.toConstantVal.name, Robj, hRo, hNmR, hM, ?_⟩
          by_cases hNe : roNameIsStr1Pure (lkNameToRo tv.toConstantVal.name) (9 : BitVec 64)
              (0x7974706D656E6F4E : BitVec 64) (0 : BitVec 64) = true
          · rw [ite_eq_left hNe]; c0_hsteps
            exact hQro (fun h => by cases h) 0#32 (Or.inl rfl) (fun h => absurd h (by decide))
          · rw [ite_eq_right hNe]
            have hNeNe : tv.toConstantVal.name ≠ lkStrName1 "Nonempty" := fun h =>
              hNe ((sc_roNameIsStr1Pure_iff (by decide) (by decide) sc_pb_nonempty).mpr h)
            c0_hsteps; apply wp_call_of_spec; apply hS1
            dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
            refine ⟨st.1, mObj, tv.toConstantVal.name, Robj, hRo, hNmR, hM, ?_⟩
            by_cases hFl : roNameIsStr1Pure (lkNameToRo tv.toConstantVal.name) (6 : BitVec 64)
                (0x00000065736C6146 : BitVec 64) (0 : BitVec 64) = true
            · rw [ite_eq_left hFl]; c0_hsteps
              exact hQro (fun h => by cases h) 0#32 (Or.inl rfl) (fun h => absurd h (by decide))
            · rw [ite_eq_right hFl]
              have hNeFl : tv.toConstantVal.name ≠ lkStrName1 "False" := fun h =>
                hFl ((sc_roNameIsStr1Pure_iff (by decide) (by decide) hPbFalse).mpr h)
              c0_hsteps
              exact hQro (fun h => by cases h) 1#32 (Or.inr rfl) fun _ =>
                ⟨hNQ, hNeEq, hNeIff, hNeNe, hNeFl⟩
    · c0_hsteps
      exact hQro (fun h => by cases h) 0#32 (Or.inl rfl) (fun h => absurd h (by decide))
  | opaqueDecl _ | mutualDefnDecl _ =>
    dsimp [lk_sf_v2_check_std3_decl]; unfold Func.wp lk_sf_v2_check_std3_decl_body
    obtain ⟨_, hdNs, hdNe9⟩ := liveDecl_ne9_of_ctor hDecl (fun h => by cases h)
    obtain ⟨mObj, Robj, hRo, hM⟩ := env_ro_objs_t hm; rcases hDecl with ⟨_, hCdecl, _⟩
    roScF hSc hdNs; roGet hDk ro_ctor_tag hRo hCdecl hM; c0_hsteps
    exact hQro (fun h => by cases h) 0#32 (Or.inl rfl) (fun h => absurd h (by decide))

/-! ## 4. Closed Real-Compiled `sfV2Std3GateEnv` & Master Assembly -/

private theorem sfCanonΓL1_xFree_t (ro : RoState) : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
  unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
attribute [local irreducible] sfCanonΓL1
/-- Exact `11`-fn real-compiled V2 depth/`M = 0` + `<= std3` gate bundle layered over
`sfCanonΓL1 lkSfRtLiveMod ro`. Every function is in `KernelV2.lkSfV2AdLayerMod.fns`. -/
@[expose] def sfV2Std3GateFns : List Fn :=
  lkSfV2GuardSrc_fns ++ [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name] ++ lkSfV2Std3Src_fns
/-- Closed real-compiled semantic environment for BOTH `lk_sf_v2_decl_depth_no_mdata` and
`lk_sf_v2_check_std3_decl` (plus all 9 helpers) over `sfCanonΓL1 lkSfRtLiveMod ro`. -/
@[expose] def sfV2Std3GateEnv (ro : RoState) (Ψ : CodeSpecEnv) : Env :=
  foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro) sfV2Std3GateFns
private theorem top_lift_L1 {ro : RoState} {Ψ : CodeSpecEnv} {fs : List Fn}
    {g : Sym} {as bs : List Ty} {S : Spec as bs}
    (hg : (sfCanonΓL1 lkSfRtLiveMod ro).Has g S) (hnin : g ∉ fs.map Fn.name) :
    (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro) fs).Has g S := fun xs m Q X hs => by
  rw [foldFnEnv_eq_of_not_mem hnin]; exact sfCanonΓL1_xFree_t ro _ _ _ _ _ _ X _ (hg xs m Q X hs)
private theorem top_lift_pre {ro : RoState} {Ψ : CodeSpecEnv} {pre post : List Fn}
    {g : Sym} {as bs : List Ty} {S : Spec as bs}
    (hg : (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro) pre).Has g S)
    (hnin : g ∉ post.map Fn.name) :
    (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro) (pre ++ post)).Has g S := fun xs m Q X hs => by
  rw [foldFnEnv_append ro Ψ (sfCanonΓL1_xFree_t ro), foldFnEnv_eq_of_not_mem hnin]
  exact foldFnEnv_xFree ro Ψ _ pre _ _ _ _ _ _ X _ (hg xs m Q X hs)
private theorem top_step {ro : RoState} {Ψ : CodeSpecEnv} {pre : List Fn} {f : Fn}
    {S : Spec f.as f.rs} (hxf : ∀ xs m Q X1 X2, S xs m Q X1 → S xs m Q X2)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro) pre) f.body xs m Q
        (fun _ _ _ _ => False)) :
    (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro) (pre ++ [f])).Has f.name S :=
  foldFnEnv_has_of_wpRoInd_split (pre := pre) (f := f) (post := []) (sfCanonΓL1_xFree_t ro)
    (by simp) (fun xs m Q hs => func_wp_to_wpRoInd (hwp xs m Q hs)) hxf

/-- Every function in `sfV2Std3GateFns` belongs to `KernelV2.lkSfV2AdLayerMod.fns`. -/
theorem sfV2Std3GateFns_subset_adLayer :
    ∀ f ∈ sfV2Std3GateFns, f ∈ lkSfV2AdLayerMod.fns := by
  have inSimple : ∀ f ∈ lkSfV2IndHelperSrc_fns, f ∈ lkSfV2AdLayerMod.fns := fun f hf => by
    dsimp only [lkSfV2AdLayerMod, lkSfV2AdLayer_fns, lkSfV2SimpleInd_fns]
    repeat first | exact List.mem_append_right _ hf | apply List.mem_append_left
  intro f hf; dsimp only [sfV2Std3GateFns] at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with (hG | (rfl | rfl)) | hS
  · dsimp only [lkSfV2AdLayerMod, lkSfV2AdLayer_fns]
    repeat first | exact List.mem_append_right _ hG | apply List.mem_append_left
  · exact inSimple _ (by have hk : 1 < lkSfV2IndHelperSrc_fns.length := by decide
                         have heq : lkSfV2IndHelperSrc_fns[1]'hk = lk_v2_ind_mk_short_str := rfl
                         exact heq ▸ List.getElem_mem hk)
  · exact inSimple _ (by have hk : 2 < lkSfV2IndHelperSrc_fns.length := by decide
                         have heq : lkSfV2IndHelperSrc_fns[2]'hk = lk_v2_ind_mk_short_name := rfl
                         exact heq ▸ List.getElem_mem hk)
  · dsimp only [lkSfV2AdLayerMod, lkSfV2AdLayer_fns]
    exact List.mem_append_left _ (List.mem_append_right _ hS)
local macro "l1" h:term : term => `(top_lift_L1 $h (by decide))

/-- **Master Real-Compiled `sfV2Std3GateEnv` Certification**:
discharges BOTH **`lk_sf_v2_decl_depth_no_mdata`** (`lkSfV2DeclDepthNoMDataSpec`) AND
**`lk_sf_v2_check_std3_decl`** (`lkSfV2CheckStd3DeclSpec`) — plus all 4 `lk_sf_v2_env_has_canon_*`
helpers — on the real compiled `sfV2Std3GateEnv ro Ψ` with `0` mocks and `XPost := False`. -/
theorem sfV2Std3GateEnv_has_all (ro : RoState) (Ψ : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfV2Std3GateEnv ro Ψ).Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec ∧
    (sfV2Std3GateEnv ro Ψ).Has "lk_sf_v2_env_has_canon_eq" lkSfV2EnvHasCanonEqSpec ∧
    (sfV2Std3GateEnv ro Ψ).Has "lk_sf_v2_env_has_canon_iff" lkSfV2EnvHasCanonIffSpec ∧
    (sfV2Std3GateEnv ro Ψ).Has "lk_sf_v2_env_has_canon_nonempty" lkSfV2EnvHasCanonNonemptySpec ∧
    (sfV2Std3GateEnv ro Ψ).Has "lk_sf_v2_env_has_canon_quot_types"
      lkSfV2EnvHasCanonQuotTypesSpec ∧
    (sfV2Std3GateEnv ro Ψ).Has "lk_sf_v2_check_std3_decl" lkSfV2CheckStd3DeclSpec := by
  have hGuard := (sfV2GuardEnv_has_all ro Ψ hnd).2.2.2; unfold sfV2GuardEnv at hGuard
  have hSc := sfCanonΓL1_has_sc_std3_sound ro hnd
  have hFind := sfCanonΓL1_has_sf_env_find_local ro hnd
  have hIsSc := sfCanonΓL1_has_is_scalar ro hnd; have hTag := sfCanonΓL1_has_obj_tag ro hnd
  have hGet := sfCanonΓL1_has_ctor_get ro hnd; have hU8 := sfCanonΓL1_has_ctor_get_u8 ro hnd
  have hSeq : lkSfV2Std3Src_fns = [lk_sf_v2_env_has_canon_eq, lk_sf_v2_env_has_canon_iff,
      lk_sf_v2_env_has_canon_nonempty, lk_sf_v2_env_has_canon_quot_types,
      lk_sf_v2_check_std3_decl] := rfl
  let p0 := lkSfV2GuardSrc_fns; let p1 := p0 ++ [lk_v2_ind_mk_short_str]
  let p2 := p1 ++ [lk_v2_ind_mk_short_name]; let p3 := p2 ++ [lk_sf_v2_env_has_canon_eq]
  let p4 := p3 ++ [lk_sf_v2_env_has_canon_iff]; let p5 := p4 ++ [lk_sf_v2_env_has_canon_nonempty]
  let p6 := p5 ++ [lk_sf_v2_env_has_canon_quot_types]
  have hFull : sfV2Std3GateFns = p6 ++ [lk_sf_v2_check_std3_decl] := by
    simp only [sfV2Std3GateFns, hSeq, p6, p5, p4, p3, p2, p1, p0, List.append_assoc]; rfl
  have hStr : (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro) p1).Has
      "lk_v2_ind_mk_short_str" lkV2IndMkShortStrEqSpec :=
    top_step (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_v2_ind_mk_short_str_eq_wp _ (l1 (sfCanonΓL1_has_alloc_string_reach ro hnd)) xs m Q _ hs
  have hNm : (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro) p2).Has
      "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec :=
    top_step (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_v2_ind_mk_short_name_eq_wp _ hStr (l1 (sfCanonΓL1_has_name_anon ro hnd))
        (l1 (sfCanonΓL1_has_name_mk_str_reach ro hnd)) xs m Q _ hs
  have hEq : (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro) p3).Has
      "lk_sf_v2_env_has_canon_eq" lkSfV2EnvHasCanonEqSpec :=
    top_step (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_sf_v2_env_has_canon_eq_wp _ (l1 hFind) (l1 hIsSc) (l1 hTag) (l1 hGet) (l1 hU8)
        (l1 hSc.1) (l1 hSc.2.1) (l1 hSc.2.2.2.1) (l1 hSc.2.2.2.2.1)
        (l1 hSc.2.2.2.2.2.1) (l1 hSc.2.2.2.2.2.2.1) xs m Q _ hs
  have hIff : (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro) p4).Has
      "lk_sf_v2_env_has_canon_iff" lkSfV2EnvHasCanonIffSpec :=
    top_step (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_sf_v2_env_has_canon_iff_wp _ (l1 hFind) (l1 hIsSc) (l1 hTag) (l1 hGet) (l1 hU8)
        (l1 hSc.1) (l1 hSc.2.1) (l1 hSc.2.2.2.2.1) (l1 hSc.2.2.2.2.2.1) xs m Q _ hs
  have hNe : (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro) p5).Has
      "lk_sf_v2_env_has_canon_nonempty" lkSfV2EnvHasCanonNonemptySpec :=
    top_step (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_sf_v2_env_has_canon_nonempty_wp _ (l1 hFind) (l1 hIsSc) (l1 hTag) (l1 hGet) (l1 hU8)
        (l1 hSc.1) (l1 hSc.2.1) (l1 hSc.2.2.2.1) (l1 hSc.2.2.2.2.1)
        (l1 hSc.2.2.2.2.2.1) (l1 hSc.2.2.2.2.2.2.1) xs m Q _ hs
  have hQt : (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro) p6).Has
      "lk_sf_v2_env_has_canon_quot_types" lkSfV2EnvHasCanonQuotTypesSpec :=
    top_step (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_sf_v2_env_has_canon_quot_types_wp _ (l1 hFind) (l1 hIsSc) (l1 hTag) (l1 hGet) (l1 hU8)
        xs m Q _ hs
  have hChk : (sfV2Std3GateEnv ro Ψ).Has "lk_sf_v2_check_std3_decl" lkSfV2CheckStd3DeclSpec := by
    unfold sfV2Std3GateEnv; rw [hFull]
    exact top_step (fun _ _ _ _ _ h => h) fun xs m Q hs => lk_sf_v2_check_std3_decl_wp _
      (top_lift_pre (post := [lk_sf_v2_env_has_canon_eq, lk_sf_v2_env_has_canon_iff,
        lk_sf_v2_env_has_canon_nonempty, lk_sf_v2_env_has_canon_quot_types]) hNm (by decide))
      (top_lift_pre (post := [lk_sf_v2_env_has_canon_iff, lk_sf_v2_env_has_canon_nonempty,
        lk_sf_v2_env_has_canon_quot_types]) hEq (by decide))
      (top_lift_pre (post := [lk_sf_v2_env_has_canon_nonempty,
        lk_sf_v2_env_has_canon_quot_types]) hIff (by decide))
      (top_lift_pre (post := [lk_sf_v2_env_has_canon_quot_types]) hNe (by decide)) hQt
      (l1 (sfCanonΓL1_has_dec_reach ro hnd)) (l1 hIsSc) (l1 (sfCanonΓL1_has_decl_kind ro hnd))
      (l1 hSc.2.2.2.2.2.2.2) (l1 hGet) (l1 hU8) (l1 hSc.1) (l1 hSc.2.1) (l1 hSc.2.2.1)
      (l1 (sfCanonΓL1_has_decl_is_unsafe_induct ro hnd))
      (l1 (sfCanonΓL1_has_decl_induct_types ro hnd)) (l1 (sfCanonΓL1_has_indtype_name ro hnd))
      (l1 (sfCanonΓL1_has_indtype_ctors ro hnd)) (l1 (sfCanonΓL1_has_ctor_decl_name ro hnd))
      xs m Q _ hs
  refine ⟨?_, ?_, ?_, ?_, ?_, hChk⟩ <;> unfold sfV2Std3GateEnv
  · rw [show sfV2Std3GateFns = p0 ++ ([lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name] ++
      lkSfV2Std3Src_fns) by simp [sfV2Std3GateFns, p0, List.append_assoc]]
    exact top_lift_pre hGuard (by decide)
  · rw [show sfV2Std3GateFns = p3 ++ [lk_sf_v2_env_has_canon_iff, lk_sf_v2_env_has_canon_nonempty,
      lk_sf_v2_env_has_canon_quot_types, lk_sf_v2_check_std3_decl] by
      simp [sfV2Std3GateFns, hSeq, p3, p2, p1, p0, List.append_assoc]]
    exact top_lift_pre hEq (by decide)
  · rw [show sfV2Std3GateFns = p4 ++ [lk_sf_v2_env_has_canon_nonempty,
      lk_sf_v2_env_has_canon_quot_types, lk_sf_v2_check_std3_decl] by
      simp [sfV2Std3GateFns, hSeq, p4, p3, p2, p1, p0, List.append_assoc]]
    exact top_lift_pre hIff (by decide)
  · rw [show sfV2Std3GateFns = p5 ++ [lk_sf_v2_env_has_canon_quot_types,
      lk_sf_v2_check_std3_decl] by
      simp [sfV2Std3GateFns, hSeq, p5, p4, p3, p2, p1, p0, List.append_assoc]]
    exact top_lift_pre hNe (by decide)
  · rw [hFull]; exact top_lift_pre hQt (by decide)

end

/-! ## 5. Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 LkNameNotStd3Reserved
#assert_std3 LkDeclStd3GateOk
#assert_std3 LkEnvDataReflectsLkEnv
#assert_std3 lkEnvHasCanonEq_to_vEnv
#assert_std3 lkEnvHasCanonIff_to_vEnv
#assert_std3 lkEnvHasCanonNonempty_to_vEnv
#assert_std3 lkEnvHasCanonQuotTypes_to_vEnv
#assert_std3 wfStd3CastB_of_gateOk_quot
#assert_std3 wfStd3CastB_of_gateOk_propext
#assert_std3 wfStd3CastB_of_gateOk_choice
#assert_std3 wfStd3CastB_of_gateOk_quotSound
#assert_std3 lkNameNotStdQuot_to_vName
#assert_std3 lkDeclStd3GateOk_rejects_unsafe
#assert_std3 lkDeclGuardOk_no_mdata_all
#assert_std3 lkV2IndMkShortStrEqSpec
#assert_std3 lkV2IndMkShortStrEqSpec_mono
#assert_std3 lk_v2_ind_mk_short_str_eq_wp
#assert_std3 lkV2IndMkShortNameEqSpec
#assert_std3 lkV2IndMkShortNameEqSpec_mono
#assert_std3 lk_v2_ind_mk_short_name_eq_wp
#assert_std3 lkSfV2CheckStd3DeclSpec
#assert_std3 lkSfV2CheckStd3DeclSpec_mono
#assert_std3 lk_sf_v2_check_std3_decl_wp
#assert_std3 sfV2Std3GateFns
#assert_std3 sfV2Std3GateEnv
#assert_std3 sfV2Std3GateFns_subset_adLayer
#assert_std3 sfV2Std3GateEnv_has_all

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpTop
