/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireGates
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Capstone Sound Step — Zero-`hNonHook`, Zero-`h438`, & Zero-`hRef` MR 132 Gate Bridges
(`SingleFile/UnivV2CapstoneSoundStepGates`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`lkNameNotStd3Reserved_to_vName` & `lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook`**:
   unconditionally eliminates `hNonHook` from MR 132's `lkDeclStd3GateOk_to_std3DeclPolicy` by
   reading `LkNameNotStd3Reserved` directly out of `LkDeclStd3GateOk` (`0` hypotheses!).
2. **`wfStd3CastB_quot_const_eq` & `quotSound_eqLvl_must_be_438_of_hasTypeCastB`**:
   unconditionally eliminates `h438` (Lean 4.37 `Eq.{u}` vs Lean 4.38 `Eq.{max 1 u}`) directly
   from `WFStd3CastB (fun k => k ≤ 8)` + `EnvModel boundedHierarchy8` + `HasTypeCastB` at
   `v = fun _ => 0` (since `H.sQuot H.propTrue r ∉ H.car (H.USetoid 0)` makes
   `Eq.{0} (Quot.{0} α r)` semantically untypeable!).
3. **`lkEnvDataReflectsLkEnv_of_sfEnvLiveCore`**:
   unconditionally proves `LkEnvDataReflectsLkEnv H envD lkenv` directly from
   `envD.mem st envRaw` and `SfEnvLiveCore rt H envRaw lkenv` in the same memory `m`
   (`0` `hRef` hypothesis!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepGates

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.DeclCicBridge Env.AddDeclProofs
open Spec Spec.Model Spec.ModelCastBase Spec.ModelCast Spec.Consistency
open Spec.TcEnvMetaCastCore Spec.TcEnvMetaCastInv
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivCanonAxiomsWpBase
open UnivArenaTotalSafetyWpBase
open UnivAddDeclOwned
open UnivTcFullCicBase UnivTcFullCicCastEnv
open UnivV2Std3GateWpSc UnivV2Std3GateWpEnv UnivV2Std3GateWpTop
open UnivV2CapstoneWireGates
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2CapstoneSoundStepGates leaked arch imports: {arch.toList}"

public section

/-! ## 1. Zero-`hNonHook` MR 132 Gate Discharge -/

/-- `LkNameNotStd3Reserved` directly implies VName non-shadowing of all 4 kernel-reserved std3
names (`Eq`, `Iff`, `Nonempty`, `False`), eliminating `hNonHook` completely (`0` hyps!). -/
theorem lkNameNotStd3Reserved_to_vName {nm : LkName} (h : LkNameNotStd3Reserved nm) :
    lkNameToVName nm ≠ vNameEq ∧ lkNameToVName nm ≠ vNameIff ∧
    lkNameToVName nm ≠ vNameNonempty ∧ lkNameToVName nm ≠ stdFalseName :=
  ⟨fun he => h.1 (lkNameToVName_inj he), fun he => h.2.1 (lkNameToVName_inj he),
   fun he => h.2.2.1 (lkNameToVName_inj he), fun he => h.2.2.2 (lkNameToVName_inj he)⟩

/-- **Zero-`hNonHook` MR 132 Gate Bridge (`lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook`):**
eliminates `hNonHook` unconditionally from `lkDeclStd3GateOk_to_std3DeclPolicy` by reading
`LkNameNotStd3Reserved` directly out of `LkDeclStd3GateOk`! -/
theorem lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook {H : LkHeapMap} {envD : LkDecodeEnvData}
    {env : Spec.VEnv} {lkenv : LkEnv} {d : LkDecl}
    (hGate : LkDeclStd3GateOk H envD d)
    (hRef : LkEnvDataReflectsLkEnv H envD lkenv)
    (h438 : ∀ av u, d = .axDecl av →
      av.toConstantVal.name = lkStrName2 "Quot" "sound" →
      av.toConstantVal.levelParams = [u] →
      LkExprIsQuotSoundTypeAny u av.toConstantVal.type →
      LkExprIsQuotSoundType u av.toConstantVal.type) :
    Std3DeclPolicy env lkenv d :=
  lkDeclStd3GateOk_to_std3DeclPolicy hGate hRef h438 fun nm hdt => by
    rcases hdt with ⟨dv, rfl, rfl⟩ | ⟨tv, rfl, rfl⟩
    · exact lkNameNotStd3Reserved_to_vName hGate.2.2
    · exact lkNameNotStd3Reserved_to_vName hGate.2

/-! ## 2. Zero-`h438` Semantic Elimination of Lean 4.37 `Quot.sound` -/

/-- In ANY `WFStd3CastB` environment, if `vNameQuot` is declared, its binding is canonically
`⟨1, vQuotType⟩` (`0` hypotheses!). -/
theorem wfStd3CastB_quot_const_eq {InBound : Nat → Prop} {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3CastB InBound budSub bud env oc) :
    ∀ ci, env.constants vNameQuot = some ci → ci = ⟨1, vQuotType⟩ := by
  induction hwf with
  | empty _ => intro ci h; cases h
  | decl _ hstep ih =>
    intro ci hc
    match hstep with
    | .axPropext .. =>
      have hne : vNameQuot ≠ vNamePropext := VName.mkStr1_ne_of_ne (by decide)
      simp [Spec.VEnv.addConstRaw, hne] at hc; exact ih ci hc
    | .axQuotSound .. =>
      have hne : vNameQuot ≠ vNameQuotSound := by
        intro h; unfold vNameQuot vNameQuotSound VName.mkStr1 VName.mkStr2 at h
        injection h with h1 _; cases h1
      simp [Spec.VEnv.addConstRaw, hne] at hc; exact ih ci hc
    | .axClassicalChoice .. =>
      have hne : vNameQuot ≠ vNameClassicalChoice := by
        intro h; unfold vNameQuot vNameClassicalChoice VName.mkStr1 VName.mkStr2 at h
        injection h with h1 _; cases h1
      simp [Spec.VEnv.addConstRaw, hne] at hc; exact ih ci hc
    | .defn (name := nm) (uvars := uv) (ty := ty) (val := val) _ hres .. =>
      have hne : vNameQuot ≠ nm := fun he => by
        have hmem : vNameQuot ∈ declDeclaredNames (.defn nm uv ty val) := by
          simp [declDeclaredNames, he]
        exact absurd (hres.2.2.2.1 hmem) (by simp)
      simp [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne] at hc; exact ih ci hc
    | .thm (name := nm) (uvars := uv) (ty := ty) (val := val) _ hres .. =>
      have hne : vNameQuot ≠ nm := fun he => by
        have hmem : vNameQuot ∈ declDeclaredNames (.thm nm uv ty val) := by
          simp [declDeclaredNames, he]
        exact absurd (hres.2.2.2.1 hmem) (by simp)
      simp [Spec.VEnv.addConstRaw, hne] at hc; exact ih ci hc
    | .quot .. =>
      have h1 : vNameQuot ≠ vNameQuotInd := by
        intro h; unfold vNameQuot vNameQuotInd VName.mkStr1 VName.mkStr2 at h
        injection h with h1 _; cases h1
      have h2 : vNameQuot ≠ vNameQuotLift := by
        intro h; unfold vNameQuot vNameQuotLift VName.mkStr1 VName.mkStr2 at h
        injection h with h1 _; cases h1
      have h3 : vNameQuot ≠ vNameQuotMk := by
        intro h; unfold vNameQuot vNameQuotMk VName.mkStr1 VName.mkStr2 at h
        injection h with h1 _; cases h1
      simp [Spec.VEnv.addQuot, Spec.VEnv.addDefEqList, Spec.VEnv.addConstRaw, h1, h2, h3] at hc
      exact hc.symm
    | .induct (decl := vd) _ hres =>
      have hNotIn : vNameQuot ∉ vd.allDeclaredNames := fun hm =>
        absurd (hres.2.2.2.1 hm) (by simp)
      rw [addInduct_lookup_old hNotIn] at hc; exact ih ci hc

end

private theorem trS_bvar_g {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {Δ : VLCtx}
    {i : Nat} {e' : VExpr} (h : TrExprS env lkenv lps Δ (.bvar i) e') :
    Δ.lookupBVar i = some e' := by cases h; assumption

private theorem trS_sort_g {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {Δ : VLCtx}
    {u : LkLevel} {e' : VExpr} (h : TrExprS env lkenv lps Δ (.sort u) e') :
    ∃ u', lkLevelToVLevel lps u = some u' ∧ e' = .sort u' := by
  cases h with | sort hl => exact ⟨_, hl, rfl⟩

private theorem trS_const_g {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {Δ : VLCtx}
    {nm : LkName} {us : List LkLevel} {e' : VExpr} (h : TrExprS env lkenv lps Δ (.const nm us) e') :
    ∃ us', lkLevelsToVLevels lps us = some us' ∧ e' = .const (lkNameToVName nm) us' := by
  cases h with | const hl => exact ⟨_, hl, rfl⟩

private theorem trS_app_g {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {Δ : VLCtx}
    {f a : LkExpr} {e' : VExpr} (h : TrExprS env lkenv lps Δ (.app f a) e') :
    ∃ f' a', TrExprS env lkenv lps Δ f f' ∧ TrExprS env lkenv lps Δ a a' ∧ e' = .app f' a' := by
  cases h with | app hf ha => exact ⟨_, _, hf, ha, rfl⟩

private theorem trS_forallE_g {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {Δ : VLCtx}
    {nm : LkName} {ty body : LkExpr} {bi : LkBinderInfo} {e' : VExpr}
    (h : TrExprS env lkenv lps Δ (.forallE nm ty body bi) e') :
    ∃ ty' body', TrExprS env lkenv lps Δ ty ty' ∧
      TrExprS env lkenv lps (Δ.pushLam none ty') body body' ∧ e' = .forallE ty' body' := by
  cases h with | forallE ht hb => exact ⟨_, _, ht, hb, rfl⟩

private theorem lvl_param0_g (u : LkName) : lkLevelToVLevel [u] (.param u) = some (.param 0) := by
  simp [lkLevelToVLevel, lkLookupParamIdx]

private theorem lvls_param0_g (u : LkName) :
    lkLevelsToVLevels [u] [.param u] = some [.param 0] := by
  simp [lkLevelsToVLevels, lvl_param0_g]

private theorem quotSound437_tr_exact {env : Spec.VEnv} {lkenv : LkEnv} {u : LkName}
    {ty : LkExpr} {ty' : VExpr}
    (hAny : ∃ (n0 n1 nr0 nr1 n2 n3 n4 : LkName) (bi0 bi1 bir0 bir1 bi2 bi3 bi4 : LkBinderInfo),
      let relTy := LkExpr.forallE nr0 (.bvar 0) (.forallE nr1 (.bvar 1) (.sort .zero) bir1) bir0
      let qt := LkExpr.app (.app (.const (lkStrName1 "Quot") [.param u]) (.bvar 4)) (.bvar 3)
      let mkA :=
        LkExpr.app (.app (.app (.const (lkStrName2 "Quot" "mk") [.param u]) (.bvar 4)) (.bvar 3))
          (.bvar 2)
      let mkB :=
        LkExpr.app (.app (.app (.const (lkStrName2 "Quot" "mk") [.param u]) (.bvar 4)) (.bvar 3))
          (.bvar 1)
      ty = .forallE n0 (.sort (.param u)) (.forallE n1 relTy (.forallE n2 (.bvar 1)
        (.forallE n3 (.bvar 2) (.forallE n4 (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))
          (.app (.app (.app (.const (lkStrName1 "Eq") [.param u]) qt) mkA) mkB)
          bi4) bi3) bi2) bi1) bi0)
    (htr : TrExprS env lkenv [u] .empty ty ty') :
    let qt' := VExpr.apps (.const vNameQuot [.param 0]) [.bvar 4, .bvar 3]
    let mkA' := VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 4, .bvar 3, .bvar 2]
    let mkB' := VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 4, .bvar 3, .bvar 1]
    ty' = .forallE (.sort (.param 0))
      (.forallE vQuotRelTy
        (.forallE (.bvar 1)
          (.forallE (.bvar 2)
            (.forallE (VExpr.apps (.bvar 2) [.bvar 1, .bvar 0])
              (VExpr.apps (.const vNameEq [.param 0]) [qt', mkA', mkB']))))) := by
  rcases hAny with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  obtain ⟨t0, b1, ht0, hb1, rfl⟩ := trS_forallE_g htr
  obtain ⟨u0, hu0, rfl⟩ := trS_sort_g ht0; rw [lvl_param0_g] at hu0; cases hu0
  obtain ⟨t1, b2, ht1, hb2, rfl⟩ := trS_forallE_g hb1
  obtain ⟨r0, rb1, hr0, hrb1, rfl⟩ := trS_forallE_g ht1
  have hr0e := trS_bvar_g hr0; simp [VLCtx.lookupBVar, VLCtx.pushLam, vLCtxLookupBVar] at hr0e
  subst hr0e
  obtain ⟨r1, rb2, hr1, hrb2, rfl⟩ := trS_forallE_g hrb1
  have hr1e := trS_bvar_g hr1; simp [VLCtx.lookupBVar, VLCtx.pushLam, vLCtxLookupBVar,
    VExpr.liftN] at hr1e; subst hr1e
  obtain ⟨uz, huz, rfl⟩ := trS_sort_g hrb2; cases huz
  obtain ⟨t2, b3, ht2, hb3, rfl⟩ := trS_forallE_g hb2
  have ht2e := trS_bvar_g ht2; simp [VLCtx.lookupBVar, VLCtx.pushLam, vLCtxLookupBVar,
    VExpr.liftN] at ht2e; subst ht2e
  obtain ⟨t3, b4, ht3, hb4, rfl⟩ := trS_forallE_g hb3
  have ht3e := trS_bvar_g ht3; simp [VLCtx.lookupBVar, VLCtx.pushLam, vLCtxLookupBVar,
    VExpr.liftN] at ht3e; subst ht3e
  obtain ⟨t4, b5, ht4, hb5, rfl⟩ := trS_forallE_g hb4
  obtain ⟨ra, rb, hra, hrb, rfl⟩ := trS_app_g ht4
  obtain ⟨rr, ra0, hrr, hra0, rfl⟩ := trS_app_g hra
  have hrre := trS_bvar_g hrr; simp [VLCtx.lookupBVar, VLCtx.pushLam, vLCtxLookupBVar,
    VExpr.liftN] at hrre; subst hrre
  have hra0e := trS_bvar_g hra0; simp [VLCtx.lookupBVar, VLCtx.pushLam, vLCtxLookupBVar,
    VExpr.liftN] at hra0e; subst hra0e
  have hrbe := trS_bvar_g hrb; simp [VLCtx.lookupBVar, VLCtx.pushLam, vLCtxLookupBVar] at hrbe
  subst hrbe
  obtain ⟨e2, mB, he2, hmB, rfl⟩ := trS_app_g hb5
  obtain ⟨e1, mA, he1, hmA, rfl⟩ := trS_app_g he2
  obtain ⟨e0, qT, he0, hqT, rfl⟩ := trS_app_g he1
  obtain ⟨usE, husE, rfl⟩ := trS_const_g he0; rw [lvls_param0_g] at husE; cases husE
  obtain ⟨q1, qR, hq1, hqR, rfl⟩ := trS_app_g hqT
  obtain ⟨q0, qA, hq0, hqA, rfl⟩ := trS_app_g hq1
  obtain ⟨usQ, husQ, rfl⟩ := trS_const_g hq0; rw [lvls_param0_g] at husQ; cases husQ
  have hqAe := trS_bvar_g hqA; simp [VLCtx.lookupBVar, VLCtx.pushLam, vLCtxLookupBVar,
    VExpr.liftN] at hqAe; subst hqAe
  have hqRe := trS_bvar_g hqR; simp [VLCtx.lookupBVar, VLCtx.pushLam, vLCtxLookupBVar,
    VExpr.liftN] at hqRe; subst hqRe
  obtain ⟨a2, aB, ha2, haB, rfl⟩ := trS_app_g hmA
  obtain ⟨a1, aR, ha1, haR, rfl⟩ := trS_app_g ha2
  obtain ⟨a0, aA, ha0, haA, rfl⟩ := trS_app_g ha1
  obtain ⟨usA, husA, rfl⟩ := trS_const_g ha0; rw [lvls_param0_g] at husA; cases husA
  have haAe := trS_bvar_g haA; simp [VLCtx.lookupBVar, VLCtx.pushLam, vLCtxLookupBVar,
    VExpr.liftN] at haAe; subst haAe
  have haRe := trS_bvar_g haR; simp [VLCtx.lookupBVar, VLCtx.pushLam, vLCtxLookupBVar,
    VExpr.liftN] at haRe; subst haRe
  have haBe := trS_bvar_g haB; simp [VLCtx.lookupBVar, VLCtx.pushLam, vLCtxLookupBVar,
    VExpr.liftN] at haBe; subst haBe
  obtain ⟨b2', bB, hb2', hbB, rfl⟩ := trS_app_g hmB
  obtain ⟨b1', bR, hb1', hbR, rfl⟩ := trS_app_g hb2'
  obtain ⟨b0', bA, hb0', hbA, rfl⟩ := trS_app_g hb1'
  obtain ⟨usB, husB, rfl⟩ := trS_const_g hb0'; rw [lvls_param0_g] at husB; cases husB
  have hbAe := trS_bvar_g hbA; simp [VLCtx.lookupBVar, VLCtx.pushLam, vLCtxLookupBVar,
    VExpr.liftN] at hbAe; subst hbAe
  have hbRe := trS_bvar_g hbR; simp [VLCtx.lookupBVar, VLCtx.pushLam, vLCtxLookupBVar,
    VExpr.liftN] at hbRe; subst hbRe
  have hbBe := trS_bvar_g hbB; simp [VLCtx.lookupBVar, VLCtx.pushLam, vLCtxLookupBVar,
    VExpr.liftN] at hbBe; subst hbBe
  simp [vQuotRelTy, VExpr.apps, lkNameToVName_lkStrName1, lkNameToVName_lkStrName2,
    vNameEq, vNameQuot, vNameQuotMk]

private theorem sQuot_propTrue_not_mem_USetoid0 {InBound : Nat → Prop}
    (H : SemHierarchy InBound) (r : H.Val) :
    ¬ H.mem (H.sQuot H.propTrue r) (H.car (H.USetoid 0 H.inBound_zero)) := by
  intro hMem
  have h1 : H.mem (H.quotClass H.propTrue r H.empty) (H.car (H.sQuot H.propTrue r)) :=
    H.quotClass_mem_car_sQuot (by simp [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid,
      H.mem_singleton])
  have hQcNe : H.quotClass H.propTrue r H.empty ≠ H.empty := fun h0 => by
    have hm := H.mem_quotClass_self (r := r)
      (show H.mem H.empty (H.car H.propTrue) by
        simp [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton])
    rw [h0] at hm
    exact H.not_mem_empty _ hm
  rcases H.mem_propSet.mp (H.mem_USetoid_zero.mp hMem) with hF | hT
  · rw [hF] at h1
    simp [SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at h1
    exact H.not_mem_empty _ h1
  · rw [hT] at h1
    simp [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton] at h1
    exact hQcNe h1

private theorem rawApp_eq_empty_of_not_mem_dom {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {g S x : H.Val} {B : H.Val → H.Val} (hR : H.IsRespFam S B)
    (hg : H.mem g (H.car (H.sPi S B))) (hx : ¬ H.mem x (H.car S)) :
    H.rawApp g x = H.empty := by
  have hpi := ((H.mem_car_sPi hR).mp hg).1
  apply H.ext; intro z
  refine ⟨fun hz => ?_, fun hz => False.elim (H.not_mem_empty z hz)⟩
  have hp := H.mem_rawApp.mp hz
  obtain ⟨x', hx', _, _, heq⟩ := (H.mem_rawPi.mp hpi).1 (H.pair x z) hp
  exact False.elim (hx ((H.pair_inj heq).1 ▸ hx'))

public section

/-- **Zero-`h438` Semantic Elimination Theorem (`quotSound_eqLvl_must_be_438_of_hasTypeCastB`):**
in ANY `WFStd3CastB (fun k => k ≤ 8)` environment where `Eq` and `Quot` are declared, if a
`Quot.sound` candidate satisfies `LkExprIsQuotSoundTypeAny u ty` AND typechecks at `v := fun _ => 0`
(`HasTypeCastB (fun k => k ≤ 8) bud env oc 1 (fun _ => 0) [] ty' (.sort w)`), then the Lean 4.37
`eqLvl = .param u` branch is **semantically impossible** (since `H.sQuot H.propTrue r ∉ H.car
(H.USetoid 0)`!), so `eqLvl = .max (.succ .zero) (.param u)` and `LkExprIsQuotSoundType u ty`
holds unconditionally (`0` `h438` hypothesis!)! -/
theorem quotSound_eqLvl_must_be_438_of_hasTypeCastB {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {u : LkName} {ty : LkExpr} {ty' : VExpr} {w : VLevel}
    (hwf : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (hEqC : env.constants vNameEq = some ⟨1, vEqType⟩)
    (hQuotNe : env.constants vNameQuot ≠ none)
    (hAny : LkExprIsQuotSoundTypeAny u ty)
    (htr : TrExprS env lkenv [u] .empty ty ty')
    (hTy : HasTypeCastB (fun k => k ≤ 8) bud env oc 1 (fun _ => 0) [] ty' (.sort w)) :
    LkExprIsQuotSoundType u ty := by
  rcases hAny with ⟨eqLvl, rfl | rfl, hShape⟩
  · exact hShape
  · exfalso
    have htyEq := quotSound437_tr_exact hShape htr
    subst htyEq
    obtain ⟨_, budC, hC, hD, _, hwfC, _, hpi, happ, hconst, _⟩ := wfStd3CastB_to_cum hwf
    have hTyC : HasTypeCastB (fun k => k ≤ 8) budC env oc 1 (fun _ => 0) [] _ (.sort w) :=
      isDefEqCastB_mono_env (Spec.VEnv.le_refl _) (fun c us _ h => hC c us h)
        (fun df us _ h => hD df us h) (fun h => h) hTy
    obtain ⟨_, _, hb1⟩ := isDefEqCastB_pi_inv_cod hwfC.closed hpi hwfC.curIdx_lt hTyC
    obtain ⟨_, _, hb2⟩ := isDefEqCastB_pi_inv_cod hwfC.closed hpi hwfC.curIdx_lt hb1
    obtain ⟨_, _, hb3⟩ := isDefEqCastB_pi_inv_cod hwfC.closed hpi hwfC.curIdx_lt hb2
    obtain ⟨_, _, hb4⟩ := isDefEqCastB_pi_inv_cod hwfC.closed hpi hwfC.curIdx_lt hb3
    obtain ⟨uB5, hBuB5, hb5⟩ := isDefEqCastB_pi_inv_cod hwfC.closed hpi hwfC.curIdx_lt hb4
    obtain ⟨_, _, he2, _⟩ := isDefEqCastB_app_inv hwfC.closed happ hwfC.curIdx_lt hb5
    obtain ⟨_, _, he1, _⟩ := isDefEqCastB_app_inv hwfC.closed happ hwfC.curIdx_lt he2
    obtain ⟨_, _, he0, _⟩ := isDefEqCastB_app_inv hwfC.closed happ hwfC.curIdx_lt he1
    obtain ⟨_, _, _, hOkEq⟩ := isDefEqCastB_const_inv hconst he0
    let H := boundedHierarchy8
    obtain ⟨hcl, huses, _, M, hM, _, hHooks, hDef, hOc⟩ := wfStd3CastB_model_exists_cast H hwfC
    let v0 : Nat → Nat := fun _ => 0
    let S0 : H.Val := H.propTrue
    let r0 : H.Val := H.rawLam (H.car S0) (fun _ => H.rawLam (H.car S0) (fun _ => H.propTrue))
    let a0 : H.Val := H.empty
    let b0 : H.Val := H.empty
    let h0 : H.Val := H.empty
    let ρ : List H.Val := [h0, b0, a0, r0, S0]
    have hS0 : H.mem S0 (H.car (H.USetoid 0 H.inBound_zero)) :=
      H.mem_USetoid_zero.mpr (H.mem_propSet.mpr (Or.inr rfl))
    have ha0 : H.mem a0 (H.car S0) := by
      simp [S0, a0, SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton]
    have hRInner : H.IsRespFam S0 (fun _ => H.USetoid 0 H.inBound_zero) :=
      ⟨H.isSetoid_propTrue, fun _ _ => H.isSetoid_USetoid 0 H.inBound_zero, fun _ _ _ => rfl⟩
    have hROuter : H.IsRespFam S0 (fun _ => H.sPi S0 (fun _ => H.USetoid 0 H.inBound_zero)) :=
      ⟨H.isSetoid_propTrue, fun _ _ => H.isSetoid_sPi_of_resp hRInner, fun _ _ _ => rfl⟩
    have hRelTy0 : evalExpr H M v0 [S0] vQuotRelTy =
        H.sPi S0 (fun _ => H.sPi S0 (fun _ => H.USetoid 0 H.inBound_zero)) := by
      simp [vQuotRelTy, evalExpr, VLevel.eval, evalSort_inBound H H.inBound_zero]
    have hr0 : H.mem r0 (H.car (evalExpr H M v0 [S0] vQuotRelTy)) := by
      rw [hRelTy0]
      exact H.sLam_mem_sPi hROuter fun _ _ _ =>
        H.sLam_sEq_sPi hRInner fun _ _ _ =>
          (H.isSetoid_USetoid 0 H.inBound_zero).sEq_refl hS0
    have hEvApp : evalExpr H M v0 [b0, a0, r0, S0]
        (VExpr.apps (.bvar 2) [.bvar 1, .bvar 0]) = S0 := by
      simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, evalExpr, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, r0]
      rw [H.rawApp_rawLam ha0, H.rawApp_rawLam ha0]
    have hh0 : H.mem h0 (H.car (evalExpr H M v0 [b0, a0, r0, S0]
        (VExpr.apps (.bvar 2) [.bvar 1, .bvar 0]))) := by
      rw [hEvApp]; exact ha0
    have hCtxRel : Spec.Model.CtxRel H M v0
        (VExpr.apps (.bvar 2) [.bvar 1, .bvar 0] :: .bvar 2 :: .bvar 1 :: vQuotRelTy ::
          .sort (.param 0) :: []) ρ ρ := by
      have hS0Set : H.IsSetoid S0 := H.isSetoid_propTrue
      have hRelSet : H.IsSetoid (evalExpr H M v0 [S0] vQuotRelTy) := by
        rw [hRelTy0]; exact H.isSetoid_sPi_of_resp hROuter
      have hAppSet : H.IsSetoid (evalExpr H M v0 [b0, a0, r0, S0]
          (VExpr.apps (.bvar 2) [.bvar 1, .bvar 0])) := by
        rw [hEvApp]; exact H.isSetoid_propTrue
      have hS0Ev : evalExpr H M v0 [] (.sort (.param 0)) = H.USetoid 0 H.inBound_zero := by
        simp [evalExpr, VLevel.eval, v0, evalSort_inBound H H.inBound_zero]
      refine .cons (.cons (.cons (.cons (.cons .nil rfl
        (hS0Ev ▸ H.isSetoid_USetoid 0 H.inBound_zero)
        (hS0Ev ▸ (H.isSetoid_USetoid 0 H.inBound_zero).sEq_refl hS0))
        rfl hRelSet (hRelSet.sEq_refl hr0))
        rfl (by simpa [evalExpr, List.getD] using hS0Set)
        (by simpa [evalExpr, List.getD] using hS0Set.sEq_refl ha0))
        rfl (by simpa [evalExpr, List.getD] using hS0Set)
        (by simpa [evalExpr, List.getD] using hS0Set.sEq_refl ha0))
        rfl hAppSet (hAppSet.sEq_refl hh0)
    have hCtxUses : ∀ e ∈ (VExpr.apps (.bvar 2) [.bvar 1, .bvar 0] :: .bvar 2 :: .bvar 1 ::
        vQuotRelTy :: .sort (.param 0) :: []),
        e.hasConst (fun n => (env.constants n).isNone) = false := by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;>
        simp [VExpr.hasConst, vQuotRelTy, VExpr.apps]
    have hSemB5 := hb5.sound hcl huses hM hDef hOc hCtxUses hCtxRel
    have hEqOk := hM.consts_ok vNameEq ⟨1, vEqType⟩ [0] hEqC rfl
      (by simpa [v0, VLevel.eval] using hOkEq)
    have hEqIn0 : H.mem (M.val vNameEq [0])
        (H.car (H.sPi (H.USetoid 0 H.inBound_zero)
          (fun x => H.sPi x (fun _ => H.sPi x (fun _ => H.USetoid 0 H.inBound_zero))))) := by
      simpa [vEqType, evalExpr, VLevel.eval, evalSort_inBound H H.inBound_zero] using hEqOk.2
    have hREq0 : H.IsRespFam (H.USetoid 0 H.inBound_zero)
        (fun x => H.sPi x (fun _ => H.sPi x (fun _ => H.USetoid 0 H.inBound_zero))) := by
      refine ⟨H.isSetoid_USetoid 0 H.inBound_zero, fun x hx => ?_, fun x y hxy => ?_⟩
      · have hxs := H.isSetoid_of_mem_USetoid hx
        exact H.isSetoid_sPi_of_resp ⟨hxs, fun _ _ => H.isSetoid_sPi_of_resp
          ⟨hxs, fun _ _ => H.isSetoid_USetoid 0 H.inBound_zero, fun _ _ _ => rfl⟩,
          fun _ _ _ => rfl⟩
      · have hEqXY : x = y := (H.sEq_USetoid.mp hxy).2
        rw [hEqXY]
    have hQuotSome : env.constants vNameQuot = some ⟨1, vQuotType⟩ := by
      cases hq : env.constants vNameQuot with
      | none => exact absurd hq hQuotNe
      | some ci => rw [wfStd3CastB_quot_const_eq hwf ci hq]
    have hQtSQuot :
        evalExpr H M v0 ρ (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 4, .bvar 3]) =
        H.sQuot S0 r0 := by
      simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, evalExpr, List.map_cons,
        List.map_nil, VLevel.eval, v0, List.getD, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some, ρ]
      exact (hHooks.2.2.2.1 (by simp [hQuotSome])).1 0 (by decide : (fun k => k ≤ 8) 0)
        S0 r0 hS0 (hRelTy0 ▸ hr0)
    have hBodyEmpty : evalExpr H M v0 ρ
        (VExpr.apps (.const vNameEq [.param 0])
          [VExpr.apps (.const vNameQuot [.param 0]) [.bvar 4, .bvar 3],
           VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 4, .bvar 3, .bvar 2],
           VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 4, .bvar 3, .bvar 1]]) = H.empty := by
      simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, evalExpr, v0]
      change H.rawApp (H.rawApp (H.rawApp (M.val vNameEq [0])
        (evalExpr H M v0 ρ (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 4, .bvar 3]))) _) _ =
        H.empty
      rw [hQtSQuot, rawApp_eq_empty_of_not_mem_dom H hREq0 hEqIn0
          (sQuot_propTrue_not_mem_USetoid0 H r0),
        H.rawApp_empty, H.rawApp_empty]
    have hMemSort : H.mem H.empty (H.car (H.USetoid (uB5.eval v0) hBuB5)) := by
      have hm := hSemB5.2.1.sEq_mem_left hSemB5.2.2.1
      rw [hBodyEmpty] at hm
      simpa [evalExpr, evalSort_inBound H hBuB5] using hm
    exact (H.isSetoid_of_mem_USetoid hMemSort).ne_empty rfl

/-! ## 3. Zero-`hRef` Environment Reflection -/

/-- Proves `LkEnvDataReflectsLkEnv H envD lkenv` directly from `envD.mem st envRaw` and
`SfEnvLiveCore rt H envRaw lkenv` in the same memory `m` (`0` `hRef` hypothesis!). -/
theorem lkEnvDataReflectsLkEnv_of_sfEnvLiveCore {rt envRaw : BitVec 64} {st : DecodeSt}
    {envD : LkDecodeEnvData} {H : LkHeapMap} {lkenv : LkEnv}
    {P1 P2 : Mem 64 → Prop} {m : Mem 64}
    (hDec : (envD.mem st envRaw ⋆ P1) m)
    (hSem : (SfEnvLiveCore rt H envRaw lkenv ⋆ P2) m) :
    LkEnvDataReflectsLkEnv H envD lkenv := by
  obtain ⟨mSem, mP2, huS, hdS,
    ⟨es, cap, len, tomb, ver, upGen, qi, tl, slots,
     regs, live, rm, addrs, hnd, hdom, hwf, henvNe, hqi, htl, hsl, hc0, hcne,
     hcnt, hpwf, hsnd, hcmp, hunu, hmSem⟩, hP2⟩ := sep_iff.mp hSem
  have hZAtR : (lkEnvFullMem envRaw es cap len tomb qi tl ver 0#64 upGen ⋆
      (if cap = 0#64 then emp
       else lkEnvSlots es slots ⋆
            region (es + BitVec.ofNat 64 (cap.toNat * 32))
              (Slab.allocCap (cap.toNat * 32) - cap.toNat * 32)) ⋆
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆
       LkDelStackIdleMem rm live ⋆ Eq mP2)) m := by
    have t : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆
        LkDelStackIdleMem rm live ⋆
        (lkEnvFullMem envRaw es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (Slab.allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆ Eq mP2) m :=
      sep_iff.mpr ⟨mSem, mP2, huS, hdS, hmSem, rfl⟩
    fperm t
  have hSlEq : envD.slots = slots := by
    obtain ⟨mE, _, _, _, hmE, _⟩ := sep_iff.mp hDec
    unfold LkDecodeEnvData.mem at hmE
    by_cases hesD : envD.es = 0#64
    · rw [ite_eq_left hesD] at hmE
      have hFmD : (lkEnvFullMem envRaw 0#64 envD.cap envD.len envD.tombs envD.qi envD.tl envD.ver
          0#64 envD.upGen ⋆ P1) m := by
        obtain ⟨mE', mR', hu', hd', hmE', hR'⟩ := sep_iff.mp hDec
        unfold LkDecodeEnvData.mem at hmE'; rw [ite_eq_left hesD] at hmE'
        exact sep_iff.mpr ⟨mE', mR', hu', hd', hmE'.2.2, hR'⟩
      have hEs0 : es = 0#64 := by
        unfold lkEnvFullMem lkEnvStructMem at hFmD hZAtR
        have h1 := loadVal_cell64 (by fperm hFmD : (cell64 envRaw 0#64 ⋆ _) m)
        have h2 := loadVal_cell64 (by fperm hZAtR : (cell64 envRaw es ⋆ _) m)
        rw [h1] at h2; exact (Option.some.inj h2).symm
      have hCap0 : cap = 0#64 := Classical.byContradiction fun hne => (hcne hne).1 hEs0
      have hSl0 : slots = [] := List.eq_nil_of_length_eq_zero (by rw [hsl, hCap0]; rfl)
      rw [hmE.1, hSl0]
    · rw [ite_eq_right hesD] at hmE
      cases htok : envD.tokEs with
      | none => rw [htok] at hmE; exact False.elim hmE
      | some aSz =>
        rw [htok] at hmE
        have hFmD : (lkEnvFullMem envRaw envD.es envD.cap envD.len envD.tombs envD.qi envD.tl
            envD.ver 0#64 envD.upGen ⋆ lkEnvSlots envD.es envD.slots ⋆
            lkDecodeModel.rawSlack envD.es (envD.cap.toNat * 32) aSz ⋆ P1) m := by
          obtain ⟨mE', mR', hu', hd', hmE', hR'⟩ := sep_iff.mp hDec
          unfold LkDecodeEnvData.mem at hmE'; rw [ite_eq_right hesD, htok] at hmE'
          have t := sep_iff.mpr ⟨mE', mR', hu', hd', hmE'.2.2, hR'⟩
          fperm t
        have hEsEq : envD.es = es := by
          unfold lkEnvFullMem lkEnvStructMem at hFmD hZAtR
          have h1 := loadVal_cell64 (by fperm hFmD : (cell64 envRaw envD.es ⋆ _) m)
          have h2 := loadVal_cell64 (by fperm hZAtR : (cell64 envRaw es ⋆ _) m)
          rw [h1] at h2; exact Option.some.inj h2
        have hCapEq : envD.cap = cap := by
          unfold lkEnvFullMem lkEnvStructMem at hFmD hZAtR
          have h1 := loadVal_cell64 (by fperm hFmD : (cell64 (envRaw + 8#64) envD.cap ⋆ _) m)
          have h2 := loadVal_cell64 (by fperm hZAtR : (cell64 (envRaw + 8#64) cap ⋆ _) m)
          rw [h1] at h2; exact Option.some.inj h2
        have hCapNe : cap ≠ 0#64 := fun hc0' => hesD (hEsEq.trans (hc0 hc0').1)
        rw [ite_eq_right hCapNe] at hZAtR
        have hLenEq : envD.slots.length = slots.length := by
          rw [hmE.1, hCapEq, hsl]
        have hSlDet : ∀ {base : BitVec 64} {s1 s2 : List LkEnvSlot} {R1 R2 : Mem 64 → Prop},
            s1.length = s2.length → (lkEnvSlots base s1 ⋆ R1) m → (lkEnvSlots base s2 ⋆ R2) m →
            s1 = s2 := by
          intro base s1; induction s1 generalizing base with
          | nil => intro s2 _ _ hl _ _; cases s2 with | nil => rfl | cons _ _ => simp at hl
          | cons a as ih =>
            intro s2 R1 R2 hl h1 h2
            cases s2 with
            | nil => simp at hl
            | cons b bs =>
              simp only [lkEnvSlots] at h1 h2
              have hab : a = b := by
                rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
                unfold LkEnvSlot.atPtr at h1 h2
                have e0 : a0 = b0 := Option.some.inj
                  ((loadVal_cell64 (by fperm h1)).symm.trans (loadVal_cell64 (by fperm h2)))
                have e1 : a1 = b1 := Option.some.inj
                  ((loadVal_cell64 (by fperm h1)).symm.trans (loadVal_cell64 (by fperm h2)))
                have e2 : a2 = b2 := Option.some.inj
                  ((loadVal_cell64 (by fperm h1)).symm.trans (loadVal_cell64 (by fperm h2)))
                have e3 : a3 = b3 := Option.some.inj
                  ((loadVal_cell64 (by fperm h1)).symm.trans (loadVal_cell64 (by fperm h2)))
                subst e0 e1 e2 e3; rfl
              subst hab
              exact congrArg (a :: ·) (ih (base := base + 32#64) (Nat.succ.inj hl)
                (by fperm h1) (by fperm h2))
        exact hSlDet hLenEq
          (by rw [hEsEq] at hFmD
              exact (by fperm hFmD : (lkEnvSlots es envD.slots ⋆ _) m))
          (by exact (by fperm hZAtR : (lkEnvSlots es slots ⋆ _) m))
  intro nm ci ⟨s, hsmem, hst, hnm, hci⟩
  rw [hSlEq] at hsmem
  obtain ⟨nm0, ci0, hnm0, _, hci0, _, hfind⟩ := hsnd s hsmem hst
  have hwfH : LkHeapWf H := fun p o ho => ⟨(hwf p o ho).1, (hwf p o ho).2.1⟩
  have hnmEq := liveNameIn_func hwfH hnm0 hnm
  have hciEq := liveCInfoIn_func hwfH hci0 hci.1
  rw [← hnmEq, ← hciEq]; exact hfind

end

#assert_std3 lkNameNotStd3Reserved_to_vName
#assert_std3 lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook
#assert_std3 wfStd3CastB_quot_const_eq
#assert_std3 quotSound_eqLvl_must_be_438_of_hasTypeCastB
#assert_std3 lkEnvDataReflectsLkEnv_of_sfEnvLiveCore

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepGates
