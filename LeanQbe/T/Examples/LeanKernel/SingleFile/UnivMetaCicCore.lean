/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Discharge of `SfUnifiedCicMeta` (14 Fields) & `TcDeltaCastMeta` (3 Fields)
(`SingleFile/UnivMetaCicCore`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) pure CIC meta-theory discharge for:

1. **`SfUnifiedCicMeta`** (14 fields in `UnivTcCicUnifiedWpBase`):
   - `castMeta` & `defEqs_const_inv`: **100% unconditionally discharged** from `WFStd3CastB` +
     `InBoundWf` via `wfStd3CastB_to_cum_full`,
   - `safe_defns`: **100% discharged** on any `Std3DeclPolicy` chain (`declChainCastB_safe_defns`),
   - `nat_const_of_lit`, `nat_const_of_succ`, `nat_lit_ty`, `nat_type`, `nat_succ_ty`,
     `str_lit_ty`, `str_type`, `bool_true_no_us`: **100% discharged** from minimal env-scoped
     canonical prelude `StdLitPreludeOk` (empty when `Nat`/`String`/`Bool.true` are absent),
   - `nat_succ_arg_ty`: **100% unconditionally discharged** when `env.constants vNameNatSucc = none`
     (and from minimal `NatSuccDomEq` when `Nat.succ` is present),
   - `delta_defn_castB`: **100% discharged** for all `.letE`/`.proj`-free definitions directly from
     `TrEnvCastB` + `DefnConstImpliesDefEqB` (`wfStd3CastB_to_cum_full`) + `DefEqsLamInvCastB` +
     `safe_defns`!
2. **`TcDeltaCastMeta`** (3 fields in `UnivTcDefEqDeltaCastBWpBase`):
   - `castMeta` & `const_inv`: **100% unconditionally discharged** from `WFStd3CastB` + `InBoundWf`,
   - `proj_congr`: **100% unconditionally discharged** on every `NoMultiFieldStruct` environment
     (strictly generalizing `noStruct`: covers `{}`, `Eq`, `Quot`, `Nat`, `Bool`, `PUnit`,
     `False`, `True`, `defn`, `thm`, `ax`), and from pointwise `TrProjCohB` in general!
3. **Seven Counterexamples (`obstruct_*`: 6 zero-hypothesis + 1 under `UnboundedUnivModel`)**:
   - `obstruct_trEnvCastB_to_trEnv'_implies_prop_in_prop` (`0` hyps) &
     `obstruct_trEnvCastB_not_trEnv'` (under `UnboundedUnivModel`),
   - `obstruct_trEnvCastB_not_safe_defns`,
   - `obstruct_wfStd3CastB_nat_lit_ty`, `obstruct_wfStd3CastB_nat_const_of_succ`,
   - `obstruct_wfStd3CastB_str_lit_ty`, `obstruct_wfStd3CastB_bool_true_no_us`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaCicCore leaked arch imports: {arch.toList}"

private theorem vLevel_params_inst_eq {n : Nat} {ls : List VLevel} (hl : ls.length = n) :
    (VLevel.params n).map (VLevel.inst ls) = ls := by
  apply List.ext_getElem (by simp [VLevel.params, hl])
  intro i _ hi2
  simp [VLevel.params, VLevel.inst, List.getD, List.getElem?_eq_getElem hi2]

private theorem lkExprNoLetProj_instantiateLParamsRaw (ps : List LkName) (us : List LkLevel)
    {e : LkExpr} (h : lkExprNoLetProj e) :
    lkExprNoLetProj (lkExprInstantiateLParamsRaw e ps us) := by
  induction e with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => trivial
  | app _ _ ih1 ih2 | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 =>
      exact ⟨ih1 h.1, ih2 h.2⟩
  | mdata _ _ ih => exact ih h
  | letE _ _ _ _ _ | proj _ _ _ => exact False.elim h

private theorem trExprS_instantiateLParamsRaw_noLetProj {env : Spec.VEnv} {lkenv : LkEnv}
    {ps lps : List LkName} {us : List LkLevel} {us' : List VLevel}
    (hlen : us.length = ps.length) (hus : lkLevelsToVLevels lps us = some us') :
    ∀ {e : LkExpr} {e' : VExpr}, lkExprNoLetProj e →
      TrExprS env lkenv ps .empty e e' →
      TrExprS env lkenv lps .empty (lkExprInstantiateLParamsRaw e ps us) (e'.instL us') := by
  have haux : ∀ (Δ0 : VLCtx) (e : LkExpr) (e' : VExpr),
      lkExprNoLetProj e → Δ0.NoFVars →
      TrExprS env lkenv ps Δ0 e e' →
      TrExprS env lkenv lps
        ⟨Δ0.entries.map fun p =>
          match p.2 with
          | .vlam ty => (p.1, .vlam (ty.instL us'))
          | .vlet ty val => (p.1, .vlet (ty.instL us') (val.instL us'))⟩
        (lkExprInstantiateLParamsRaw e ps us) (e'.instL us') := by
    intro Δ0 e e' hnp hnf htr
    induction htr with
    | @bvar Δ1 i x' hlu =>
      apply TrExprS.bvar
      have hbv : ∀ (es : List (Option LkName × VLocalDecl)) (j : Nat) (r : VExpr),
          vLCtxLookupBVar es j = some r →
          vLCtxLookupBVar (es.map fun p =>
            match p.2 with
            | .vlam ty => (p.1, .vlam (ty.instL us'))
            | .vlet ty val => (p.1, .vlet (ty.instL us') (val.instL us'))) j =
            some (r.instL us') := fun es => by
        induction es with
        | nil => intro _ _ h; cases h
        | cons entry rest ih =>
          intro j r hv; rcases entry with ⟨_, d⟩; cases d with
          | vlam _ =>
            cases j with
            | zero => simp [vLCtxLookupBVar] at hv; subst hv; rfl
            | succ k =>
              simp only [vLCtxLookupBVar, Option.map_eq_some_iff] at hv
              obtain ⟨r0, hr0, rfl⟩ := hv
              simp [vLCtxLookupBVar, ih k r0 hr0, VExpr.instL_liftN]
          | vlet _ _ =>
            cases j with
            | zero => simp [vLCtxLookupBVar] at hv; subst hv; rfl
            | succ k => exact ih k r hv
      exact hbv Δ1.entries i x' hlu
    | @fvar Δ1 id _ hlu =>
      rw [VLCtx.lookupFVar, vLCtxLookupFVar_none_of_noFVars hnf] at hlu; cases hlu
    | sort hu => exact .sort (lkLevelToVLevel_substParamsRaw hlen hus hu)
    | const hlv => exact .const (lkLevelsToVLevels_map_substParamsRaw hlen hus hlv)
    | app _ _ ihf iha => exact .app (ihf hnp.1 hnf) (iha hnp.2 hnf)
    | lam _ _ iht ihb =>
      exact .lam (iht hnp.1 hnf)
        (ihb hnp.2 fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnf y))
    | forallE _ _ iht ihb =>
      exact .forallE (iht hnp.1 hnf)
        (ihb hnp.2 fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ rfl) (hnf y))
    | lit =>
      rename_i l
      have hnl : ∀ m : Nat, (trNatLit m).instL us' = trNatLit m := fun m => by
        induction m with | zero => rfl | succ _ ih => simp [trNatLit, vNatSucc, VExpr.instL, ih]
      have hll : (trLit l).instL us' = trLit l := by
        cases l with
        | natVal m => exact hnl m
        | strVal bs =>
          unfold trLit trStrLit; simp only [VExpr.instL, List.map_nil]; congr 1
          generalize lkUtf8CodePoints bs = cps
          induction cps with
          | nil => rfl
          | cons _ _ ih => simp [VExpr.instL, VLevel.inst, hnl, ih]
      rw [hll]; exact .lit
    | mdata _ ih => exact .mdata (ih hnp hnf)
    | letE _ _ _ _ _ | proj _ _ _ => exact False.elim hnp
  intro e e' hnp htr
  simpa [VLCtx.empty] using haux .empty e e' hnp (fun _ h => nomatch h) htr

public section

/-! ## 1. Env-Scoped Canonical Literal Prelude (`StdNatPreludeOk`, `StdStringPreludeOk`,
`StdLitPreludeOk`) & Direct Discharges -/

/-- Canonical Lean 4 `Nat` prelude discipline (vacuous when `Nat`, `Nat.zero`, and `Nat.succ` are
absent from `env`). -/
@[expose] def StdNatPreludeOk (bud : VBudget) (env : Spec.VEnv) : Prop :=
  (env.constants vNameNat ≠ none ∨ env.constants vNameNatZero ≠ none ∨
    env.constants vNameNatSucc ≠ none) →
    env.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ ∧
    bud.okConst vNameNat [] ∧
    env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ ∧
    bud.okConst vNameNatZero [] ∧
    env.constants vNameNatSucc = some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ ∧
    bud.okConst vNameNatSucc []

/-- Canonical Lean 4 `String` literal prelude discipline (vacuous when `String` is absent from
`env`). -/
@[expose] def StdStringPreludeOk (bud : VBudget) (env : Spec.VEnv) : Prop :=
  env.constants vNameString ≠ none →
    StdNatPreludeOk bud env ∧
    env.constants vNameNat ≠ none ∧
    env.constants vNameString = some ⟨0, .sort (.succ .zero)⟩ ∧
    bud.okConst vNameString [] ∧
    env.constants vNameChar = some ⟨0, .sort (.succ .zero)⟩ ∧
    bud.okConst vNameChar [] ∧
    env.constants vNameCharOfNat =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameChar [])⟩ ∧
    bud.okConst vNameCharOfNat [] ∧
    env.constants vNameList =
      some ⟨1, .forallE (.sort (.succ (.param 0))) (.sort (.succ (.param 0)))⟩ ∧
    bud.okConst vNameList [0] ∧
    env.constants vNameListNil =
      some ⟨1, .forallE (.sort (.succ (.param 0)))
        (.app (.const vNameList [.param 0]) (.bvar 0))⟩ ∧
    bud.okConst vNameListNil [0] ∧
    env.constants vNameListCons =
      some ⟨1, .forallE (.sort (.succ (.param 0)))
        (.forallE (.bvar 0)
          (.forallE (.app (.const vNameList [.param 0]) (.bvar 1))
            (.app (.const vNameList [.param 0]) (.bvar 2))))⟩ ∧
    bud.okConst vNameListCons [0] ∧
    env.constants vNameStringOfList =
      some ⟨0, .forallE (.app (.const vNameList [.zero]) (.const vNameChar []))
        (.const vNameString [])⟩ ∧
    bud.okConst vNameStringOfList []

/-- Combined env-scoped canonical literal prelude (`Nat`, `String`, and `Bool.true` having `0`
universe parameters; empty whenever `Nat`/`String`/`Bool.true` are absent!). -/
@[expose] def StdLitPreludeOk (bud : VBudget) (env : Spec.VEnv) : Prop :=
  StdNatPreludeOk bud env ∧
  StdStringPreludeOk bud env ∧
  (∀ ci, env.constants vNameBoolTrue = some ci → ci.uvars = 0)

theorem stdNatPreludeOk_mono {bud bud' : VBudget} {env : Spec.VEnv}
    (hC : ∀ c us, bud.okConst c us → bud'.okConst c us)
    (h : StdNatPreludeOk bud env) : StdNatPreludeOk bud' env := fun hne =>
  let ⟨h1, h2, h3, h4, h5, h6⟩ := h hne
  ⟨h1, hC _ _ h2, h3, hC _ _ h4, h5, hC _ _ h6⟩

theorem stdStringPreludeOk_mono {bud bud' : VBudget} {env : Spec.VEnv}
    (hC : ∀ c us, bud.okConst c us → bud'.okConst c us)
    (h : StdStringPreludeOk bud env) : StdStringPreludeOk bud' env := fun hne =>
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h hne
  ⟨stdNatPreludeOk_mono hC h1, h2, h3, hC _ _ h4, h5, hC _ _ h6, h7, hC _ _ h8,
   h9, hC _ _ h10, h11, hC _ _ h12, h13, hC _ _ h14, h15, hC _ _ h16⟩

theorem stdLitPreludeOk_mono {bud bud' : VBudget} {env : Spec.VEnv}
    (hC : ∀ c us, bud.okConst c us → bud'.okConst c us)
    (h : StdLitPreludeOk bud env) : StdLitPreludeOk bud' env :=
  ⟨stdNatPreludeOk_mono hC h.1, stdStringPreludeOk_mono hC h.2.1, h.2.2⟩

theorem stdLitPreludeOk_of_absent {bud : VBudget} {env : Spec.VEnv}
    (hN : env.constants vNameNat = none) (hZ : env.constants vNameNatZero = none)
    (hS : env.constants vNameNatSucc = none) (hStr : env.constants vNameString = none)
    (hB : ∀ ci, env.constants vNameBoolTrue = some ci → ci.uvars = 0) :
    StdLitPreludeOk bud env :=
  ⟨fun h => by rcases h with h | h | h <;> contradiction, fun h => False.elim (h hStr), hB⟩

theorem nat_const_of_succ_of_stdNat {InBound bud env oc}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hconst : DefEqsConstInvB bud env)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hNat : StdNatPreludeOk bud env) {U v Γ a A}
    (h : HasTypeCastB InBound bud env oc U v Γ (.app vNatSucc a) A) :
    env.constants vNameNat ≠ none := by
  obtain ⟨_, _, hf, _⟩ := isDefEqCastB_app_inv hcl happ hcur h
  obtain ⟨_, hsc, _, _⟩ := isDefEqCastB_const_inv hconst hf
  have hne : env.constants vNameNatSucc ≠ none := by simp [hsc]
  have hN := (hNat (Or.inr (Or.inr hne))).1
  simp [hN]

theorem nat_const_of_lit_of_stdNat {InBound bud env oc}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hconst : DefEqsConstInvB bud env)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hNat : StdNatPreludeOk bud env) {U v Γ n A}
    (h : HasTypeCastB InBound bud env oc U v Γ (trNatLit n) A) :
    env.constants vNameNat ≠ none := by
  cases n with
  | zero =>
    obtain ⟨_, hzc, _, _⟩ := isDefEqCastB_const_inv hconst h
    have hne : env.constants vNameNatZero ≠ none := by simp [hzc]
    have hN := (hNat (Or.inr (Or.inl hne))).1
    simp [hN]
  | succ k => exact nat_const_of_succ_of_stdNat hcl happ hconst hcur hNat h

theorem nat_type_of_stdNat {InBound bud env oc} (hIB : InBoundWf InBound)
    (hNat : StdNatPreludeOk bud env) (hne : env.constants vNameNat ≠ none) (v : Nat → Nat) :
    ∃ u, InBound (u.eval v) ∧
      HasTypeCastB InBound bud env oc 0 v [] (.const vNameNat []) (.sort u) := by
  obtain ⟨hN, hokN, _⟩ := hNat (Or.inl hne)
  exact ⟨.succ .zero, hIB.2.1,
    .constDF hN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokN⟩

theorem nat_succ_ty_of_stdNat {InBound bud env oc}
    (hNat : StdNatPreludeOk bud env) (hne : env.constants vNameNat ≠ none) (v : Nat → Nat) :
    HasTypeCastB InBound bud env oc 0 v [] vNatSucc
      (.forallE (.const vNameNat []) (.const vNameNat [])) := by
  obtain ⟨_, _, _, _, hS, hokS⟩ := hNat (Or.inl hne)
  exact .constDF hS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokS

theorem nat_lit_ty_of_stdNat {InBound bud env oc}
    (hNat : StdNatPreludeOk bud env) (hne : env.constants vNameNat ≠ none)
    (n : Nat) (v : Nat → Nat) :
    HasTypeCastB InBound bud env oc 0 v [] (trNatLit n) (.const vNameNat []) := by
  obtain ⟨_, _, hZ, hokZ, hS, hokS⟩ := hNat (Or.inl hne)
  have hZero : HasTypeCastB InBound bud env oc 0 v [] vNatZero (.const vNameNat []) :=
    .constDF hZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokZ
  have hSucc : HasTypeCastB InBound bud env oc 0 v [] vNatSucc
      (.forallE (.const vNameNat []) (.const vNameNat [])) :=
    .constDF hS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokS
  induction n with
  | zero => exact hZero
  | succ k ih => simpa [HasTypeCastB, trNatLit, VExpr.inst] using IsDefEqCastB.appDF hSucc ih

theorem str_type_of_stdString {InBound bud env oc} (hIB : InBoundWf InBound)
    (hStr : StdStringPreludeOk bud env) (hne : env.constants vNameString ≠ none) (v : Nat → Nat) :
    ∃ u, InBound (u.eval v) ∧
      HasTypeCastB InBound bud env oc 0 v [] (.const vNameString []) (.sort u) := by
  obtain ⟨_, _, hS, hokS, _⟩ := hStr hne
  exact ⟨.succ .zero, hIB.2.1,
    .constDF hS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokS⟩

theorem str_lit_ty_of_stdString {InBound bud env oc}
    (hStr : StdStringPreludeOk bud env) (hne : env.constants vNameString ≠ none)
    (bs : List UInt8) (v : Nat → Nat) :
    HasTypeCastB InBound bud env oc 0 v [] (trStrLit bs) (.const vNameString []) := by
  obtain ⟨hNat, hNatNe, _, _, hCh, hokCh, hOfN, hokOfN, _, _, hNil, hokNil, hCons, hokCons,
    hOfL, hokOfL⟩ := hStr hne
  have hCharT :
      HasTypeCastB InBound bud env oc 0 v [] (.const vNameChar []) (.sort (.succ .zero)) :=
    .constDF hCh rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokCh
  have hOfNatT : HasTypeCastB InBound bud env oc 0 v [] (.const vNameCharOfNat [])
      (.forallE (.const vNameNat []) (.const vNameChar [])) :=
    .constDF hOfN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokOfN
  have hwf0 : ∀ l ∈ ([VLevel.zero] : List VLevel), l.WF 0 := fun l hl => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; trivial
  have hNil0 : HasTypeCastB InBound bud env oc 0 v [] (.const vNameListNil [.zero])
      (.forallE (.sort (.succ .zero)) (.app (.const vNameList [.zero]) (.bvar 0))) := by
    simpa [HasTypeCastB, VExpr.instL, VLevel.inst] using
      IsDefEqCastB.constDF (InBound := InBound) (bud := bud) (oneCtor := oc) (U := 0) (v := v)
        (Γ := []) hNil rfl rfl hwf0 hwf0 (VLevel.listEquiv_refl _) hokNil
  have hCons0 : HasTypeCastB InBound bud env oc 0 v [] (.const vNameListCons [.zero])
      (.forallE (.sort (.succ .zero))
        (.forallE (.bvar 0)
          (.forallE (.app (.const vNameList [.zero]) (.bvar 1))
            (.app (.const vNameList [.zero]) (.bvar 2))))) := by
    simpa [HasTypeCastB, VExpr.instL, VLevel.inst] using
      IsDefEqCastB.constDF (InBound := InBound) (bud := bud) (oneCtor := oc) (U := 0) (v := v)
        (Γ := []) hCons rfl rfl hwf0 hwf0 (VLevel.listEquiv_refl _) hokCons
  have hNilC : HasTypeCastB InBound bud env oc 0 v []
      (.app (.const vNameListNil [.zero]) (.const vNameChar []))
      (.app (.const vNameList [.zero]) (.const vNameChar [])) := by
    simpa [HasTypeCastB, VExpr.inst, VExpr.liftN] using IsDefEqCastB.appDF hNil0 hCharT
  have hConsC : HasTypeCastB InBound bud env oc 0 v []
      (.app (.const vNameListCons [.zero]) (.const vNameChar []))
      (.forallE (.const vNameChar [])
        (.forallE (.app (.const vNameList [.zero]) (.const vNameChar []))
          (.app (.const vNameList [.zero]) (.const vNameChar [])))) := by
    simpa [HasTypeCastB, VExpr.inst, VExpr.liftN] using IsDefEqCastB.appDF hCons0 hCharT
  have hOfListT : HasTypeCastB InBound bud env oc 0 v [] (.const vNameStringOfList [])
      (.forallE (.app (.const vNameList [.zero]) (.const vNameChar []))
        (.const vNameString [])) :=
    .constDF hOfL rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokOfL
  have hListT : ∀ cps : List Nat,
      HasTypeCastB InBound bud env oc 0 v []
        (cps.foldr (fun cp acc => .app (.app (.app (.const vNameListCons [.zero])
          (.const vNameChar [])) (.app (.const vNameCharOfNat []) (trNatLit cp))) acc)
          (.app (.const vNameListNil [.zero]) (.const vNameChar [])))
        (.app (.const vNameList [.zero]) (.const vNameChar [])) := fun cps => by
    induction cps with
    | nil => exact hNilC
    | cons cp rest ih =>
      have hcp : HasTypeCastB InBound bud env oc 0 v []
          (.app (.const vNameCharOfNat []) (trNatLit cp)) (.const vNameChar []) := by
        simpa [HasTypeCastB, VExpr.inst] using
          IsDefEqCastB.appDF hOfNatT (nat_lit_ty_of_stdNat hNat hNatNe cp v)
      have h1 := IsDefEqCastB.appDF hConsC hcp
      simp only [VExpr.inst] at h1
      simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF h1 ih
  unfold trStrLit
  simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF hOfListT (hListT (lkUtf8CodePoints bs))

theorem bool_true_no_us_of_constInv {InBound bud env oc}
    (hconst : DefEqsConstInvB bud env)
    (hB : ∀ ci, env.constants vNameBoolTrue = some ci → ci.uvars = 0)
    {U v Γ us' A} (h : HasTypeCastB InBound bud env oc U v Γ (.const vNameBoolTrue us') A) :
    us' = [] := by
  obtain ⟨ci, hc, hlen, _⟩ := isDefEqCastB_const_inv hconst h
  exact List.eq_nil_of_length_eq_zero (hlen.trans (hB ci hc))

/-- Minimal residual for `SfUnifiedCicMeta.nat_succ_arg_ty` (vacuously discharged whenever
`env.constants vNameNatSucc = none` via `nat_succ_arg_ty_of_absent`!). -/
@[expose] def NatSuccDomEq (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) : Prop :=
  ∀ {U v Γ B C},
    HasTypeCastB InBound bud env oc U v Γ vNatSucc (.forallE B C) →
    ∃ u, InBound (u.eval v) ∧
      IsDefEqCastB InBound bud env oc U v Γ B (.const vNameNat []) (.sort u)

theorem nat_succ_arg_ty_of_absent {InBound bud env oc}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hconst : DefEqsConstInvB bud env)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hAbs : env.constants vNameNatSucc = none) {U v Γ a A}
    (h : HasTypeCastB InBound bud env oc U v Γ (.app vNatSucc a) A) :
    HasTypeCastB InBound bud env oc U v Γ a (.const vNameNat []) := by
  obtain ⟨_, _, hf, _⟩ := isDefEqCastB_app_inv hcl happ hcur h
  obtain ⟨_, hsc, _, _⟩ := isDefEqCastB_const_inv hconst hf
  rw [hAbs] at hsc; cases hsc

theorem nat_succ_arg_ty_of_domEq {InBound bud env oc}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hDom : NatSuccDomEq InBound bud env oc) {U v Γ a A}
    (h : HasTypeCastB InBound bud env oc U v Γ (.app vNatSucc a) A) :
    HasTypeCastB InBound bud env oc U v Γ a (.const vNameNat []) := by
  obtain ⟨B, C, hf, ha⟩ := isDefEqCastB_app_inv hcl happ hcur h
  obtain ⟨u, hBu, hEq⟩ := hDom hf
  exact .defeq hBu hEq ha

/-- **Direct 19-Rule `delta_defn_castB` Discharge** from `TcCastMeta` + `TrEnvCastB` +
`DefEqsConstInvB` + `DefEqsLamInvCastB` + `DefnConstImpliesDefEqB` + `safe_defns` for all
`.letE`/`.proj`-free definitions! -/
theorem delta_defn_castB_of_trEnvCastB {InBound budSub bud env oc lkenv}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (htrEnv : TrEnvCastB InBound budSub bud env oc lkenv)
    (hConst : DefEqsConstInvB bud env)
    (hLam : DefEqsLamInvCastB InBound bud env oc)
    (hDefnBud : DefnConstImpliesDefEqB bud env)
    (hSafe : ∀ nm dv, lkenv.findDefn? nm = some dv → dv.safety = .safeDef)
    (hNoLP : ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) → lkExprNoLetProj dv.value)
    {lps v nm dv us us' A}
    (hfind : lkenv.find? nm = some (.defnInfo dv))
    (hlen : us.length = dv.toConstantVal.levelParams.length)
    (hus : lkLevelsToVLevels lps us = some us')
    (hT : HasTypeCastB InBound bud env oc lps.length v [] (.const (lkNameToVName nm) us') A) :
    ∃ r', lkExprLC (dv.value.instantiateLParamsPure dv.toConstantVal.levelParams us) ∧
      (∀ Δ, TrExprCohSub InBound bud env oc lkenv lps v Δ
        (dv.value.instantiateLParamsPure dv.toConstantVal.levelParams us)) ∧
      TrExprS env lkenv lps .empty
        (dv.value.instantiateLParamsPure dv.toConstantVal.levelParams us) r' ∧
      IsDefEqCastB InBound bud env oc lps.length v [] (.const (lkNameToVName nm) us') r' A := by
  have hfd : lkenv.findDefn? nm = some dv := by unfold LkEnv.findDefn?; rw [hfind]
  obtain ⟨vc, val', hvc, htrVal, hdf⟩ := htrEnv.defns_tr nm dv hfd (hSafe nm dv hfd)
  obtain ⟨vc3, hvc3, hlen3, hokC⟩ := isDefEqCastB_const_inv hConst hT
  rw [hvc] at hvc3; injection hvc3 with hvceq; subst hvceq
  have hokDf := hDefnBud _ _ _ _ _ hdf hokC
  have hex := IsDefEqCastB.extra (InBound := InBound) (bud := bud) (env := env) (oneCtor := oc)
    (U := lps.length) (v := v) (Γ := []) hdf hlen3 (lkLevelsToVLevels_wf hus).2 hokDf
  simp only [VExpr.instL, vLevel_params_inst_eq hlen3] at hex
  have hdef1 := hmE.metaCast.defeq_cast (Δ := .empty) hex hT
  have hlc0 : lkExprLC dv.value := Nat.le_zero.mp (trExprS_bvr_le_entries htrVal)
  have hlcInst := lkExprLC_instantiateLParamsPure dv.toConstantVal.levelParams us hlc0
  have hnpVal := hNoLP nm dv hfind
  have hnpInst := lkExprNoProj_instantiateLParamsPure dv.toConstantVal.levelParams us
    (lkExprNoLetProj_to_noProj hnpVal)
  have htrRaw : TrExprS env lkenv lps .empty
      (lkExprInstantiateLParamsRaw dv.value dv.toConstantVal.levelParams us) (val'.instL us') :=
    trExprS_instantiateLParamsRaw_noLetProj hlen hus hnpVal htrVal
  have hleEq := lkExpr_instantiateLParamsPure_levelEquiv_raw hlen hus (trExprS_levelsValid htrVal)
  have hnpRaw := lkExprNoLetProj_instantiateLParamsRaw dv.toConstantVal.levelParams us hnpVal
  obtain ⟨r', hrTr, hrDef⟩ := trExprS_of_levelEquiv_noLetProj hmE hConst hLam hnpRaw
    (VLCtxDefEqCastB.refl .empty) hleEq htrRaw (IsDefEqCastB.refl_r hdef1)
  exact ⟨r', hlcInst, fun _ => trExprCohSub_of_noProj hnpInst, hrTr, .trans hdef1 hrDef⟩

/-! ## 2. Master Constructors for `SfUnifiedCicMeta` (14 Fields) & `TcDeltaCastMeta` (3 Fields) -/

/-- Exact-budget master builder for `SfUnifiedCicMeta` (14/14 fields): preserves exact `bud`
without re-widening! -/
theorem sfUnifiedCicMeta_of_wfStd3CastB_exact {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (hIB : InBoundWf InBound)
    (htrEnv : TrEnvCastB InBound budSub bud env oc lkenv)
    (hPi : DefEqsPiInvCastB InBound bud env oc)
    (hApp : DefEqsAppInvCastB InBound bud env oc)
    (hConst : DefEqsConstInvB bud env)
    (hSort : DefEqsSortInvCastB InBound bud env)
    (hLam : DefEqsLamInvCastB InBound bud env oc)
    (hDefnBud : DefnConstImpliesDefEqB bud env)
    (hTrEnv' : TrEnv' lkenv env)
    (hSafe : ∀ nm dv, lkenv.findDefn? nm = some dv → dv.safety = .safeDef)
    (hLit : StdLitPreludeOk bud env)
    (hSuccArg : ∀ {U v Γ a A},
      HasTypeCastB InBound bud env oc U v Γ (.app vNatSucc a) A →
      HasTypeCastB InBound bud env oc U v Γ a (.const vNameNat []))
    (hNoLP : ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) → lkExprNoLetProj dv.value) :
    SfUnifiedCicMeta InBound bud env oc lkenv :=
  let hwf := htrEnv.wf_cast
  let hmE : TcCastMeta InBound bud env oc lkenv :=
    ⟨hIB, tcEnvMetaCastB_of_wfStd3CastB_exact hwf hPi hApp hConst,
     hwf.curIdx_lt, fun h => isDefEqCastB_sort_inv hSort h⟩
  { castMeta := hmE
  , trEnv := hTrEnv'
  , defEqs_const_inv := hConst
  , safe_defns := hSafe
  , nat_const_of_lit := fun h =>
      nat_const_of_lit_of_stdNat hwf.closed hApp hConst hwf.curIdx_lt hLit.1 h
  , nat_const_of_succ := fun h =>
      nat_const_of_succ_of_stdNat hwf.closed hApp hConst hwf.curIdx_lt hLit.1 h
  , nat_lit_ty := fun hne n v => nat_lit_ty_of_stdNat hLit.1 hne n v
  , str_lit_ty := fun hne bs v => str_lit_ty_of_stdString hLit.2.1 hne bs v
  , nat_type := fun hne v => nat_type_of_stdNat hIB hLit.1 hne v
  , str_type := fun hne v => str_type_of_stdString hIB hLit.2.1 hne v
  , nat_succ_ty := fun hne v => nat_succ_ty_of_stdNat hLit.1 hne v
  , nat_succ_arg_ty := fun h => hSuccArg h
  , bool_true_no_us := fun h => bool_true_no_us_of_constInv hConst hLit.2.2 h
  , delta_defn_castB := fun hfind hlen hus hT =>
      delta_defn_castB_of_trEnvCastB hmE htrEnv hConst hLam hDefnBud hSafe hNoLP hfind hlen hus hT }

/-- Cumulative-budget master builder for `SfUnifiedCicMeta` directly from ANY `WFStd3CastB` +
`TrEnvCastB` via `wfStd3CastB_to_cum_full_lam`: discharges `castMeta`, `defEqs_const_inv`, AND
`DefnConstImpliesDefEqB` unconditionally, discharges `DefEqsLamInvCastB` automatically under
`DefEqsConstHeaded env`, and discharges `nat_succ_arg_ty` automatically whenever
`env.constants vNameNatSucc = none` — with ZERO unbounded `∀ budC` hypotheses! -/
theorem sfUnifiedCicMeta_of_wfStd3CastB {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (hIB : InBoundWf InBound)
    (htrEnv : TrEnvCastB InBound budSub bud env oc lkenv)
    (hTrEnv' : TrEnv' lkenv env)
    (hSafe : ∀ nm dv, lkenv.findDefn? nm = some dv → dv.safety = .safeDef)
    (hLit : StdLitPreludeOk bud env)
    (hNoLP : ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) → lkExprNoLetProj dv.value) :
    ∃ budSubC budC : VBudget,
      (∀ c us, bud.okConst c us → budC.okConst c us) ∧
      (∀ df us, bud.okDefEq df us → budC.okDefEq df us) ∧
      (∀ df us, budSub.okDefEq df us → budSubC.okDefEq df us) ∧
      WFStd3CastB InBound budSubC budC env oc ∧
      (DefEqsConstHeaded env → DefEqsLamInvCastB InBound budC env oc) ∧
      (env.constants vNameNatSucc = none →
        ∀ {U v Γ a A},
          HasTypeCastB InBound budC env oc U v Γ (.app vNatSucc a) A →
          HasTypeCastB InBound budC env oc U v Γ a (.const vNameNat [])) ∧
      (DefEqsLamInvCastB InBound budC env oc →
        (∀ {U v Γ a A},
          HasTypeCastB InBound budC env oc U v Γ (.app vNatSucc a) A →
          HasTypeCastB InBound budC env oc U v Γ a (.const vNameNat [])) →
        SfUnifiedCicMeta InBound budC env oc lkenv) := by
  obtain ⟨budSubC, budC, hC, hD, hDs, hwfC, _, hPi, hApp, hConst, hSort, hDefnBud, hLamCH, _⟩ :=
    wfStd3CastB_to_cum_full_lam htrEnv.wf_cast
  have htrC : TrEnvCastB InBound budSubC budC env oc lkenv :=
    ⟨hwfC, htrEnv.consts_tr, htrEnv.quot_tr, htrEnv.defns_tr⟩
  exact ⟨budSubC, budC, hC, hD, hDs, hwfC, hLamCH,
    fun hNoS {_ _ _ _ _} h =>
      nat_succ_arg_ty_of_absent hwfC.closed hApp hConst hwfC.curIdx_lt hNoS h,
    fun hLam hSuccArg =>
      sfUnifiedCicMeta_of_wfStd3CastB_exact hIB htrC hPi hApp hConst hSort
        hLam hDefnBud hTrEnv' hSafe (stdLitPreludeOk_mono hC hLit) hSuccArg hNoLP⟩

/-- Exact-budget `TcDeltaCastMeta` (3/3 fields) on ANY `NoMultiFieldStruct lkenv`! -/
theorem tcDeltaCastMeta_of_noMultiFieldStruct_exact {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (hIB : InBoundWf InBound) (hwf : WFStd3CastB InBound budSub bud env oc)
    (hPi : DefEqsPiInvCastB InBound bud env oc)
    (hApp : DefEqsAppInvCastB InBound bud env oc)
    (hConst : DefEqsConstInvB bud env)
    (hSort : DefEqsSortInvCastB InBound bud env)
    (hnm : NoMultiFieldStruct lkenv) :
    TcDeltaCastMeta InBound bud env oc lkenv where
  castMeta := ⟨hIB, tcEnvMetaCastB_of_wfStd3CastB_exact hwf hPi hApp hConst,
    hwf.curIdx_lt, fun h => isDefEqCastB_sort_inv hSort h⟩
  const_inv := hConst
  proj_congr := fun htrPT _ _ _ _ => False.elim (trProj_false_of_noMultiFieldStruct hnm htrPT)

/-- **100% Unconditional `TcDeltaCastMeta` (3/3 fields)** from ANY `WFStd3CastB` +
`NoMultiFieldStruct lkenv` (strictly generalizing `noStruct`: covers `{}`, `Eq`, `Quot`, `Nat`,
`Bool`, `PUnit`, `False`, `True`, `defn`, `thm`, `ax`!). -/
theorem tcDeltaCastMeta_of_noMultiFieldStruct {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (hIB : InBoundWf InBound) (hwf : WFStd3CastB InBound budSub bud env oc)
    (hnm : NoMultiFieldStruct lkenv) :
    ∃ budSubC budC : VBudget,
      (∀ c us, bud.okConst c us → budC.okConst c us) ∧
      (∀ df us, bud.okDefEq df us → budC.okDefEq df us) ∧
      (∀ df us, budSub.okDefEq df us → budSubC.okDefEq df us) ∧
      WFStd3CastB InBound budSubC budC env oc ∧
      TcDeltaCastMeta InBound budC env oc lkenv :=
  tcDeltaCastMeta_of_wfStd3CastB hIB hwf
    (fun _ _ _ _ {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} htrPT _ _ _ _ =>
      False.elim (trProj_false_of_noMultiFieldStruct hnm htrPT))

/-- **100% Unconditional `TcDeltaCastMeta` (3/3 fields)** directly from ANY 13-rule `WFStd3B` +
`NoMultiFieldStruct lkenv`! -/
theorem tcDeltaCastMeta_of_wfStd3B_noMultiFieldStruct {InBound : Nat → Prop} {bud : VBudget}
    {env : Spec.VEnv} {lkenv : LkEnv} (hIB : InBoundWf InBound) (hwf : WFStd3B InBound bud env)
    (hnm : NoMultiFieldStruct lkenv) :
    ∃ budSubC budC oc,
      (∀ c us, bud.okConst c us → budC.okConst c us) ∧
      (∀ df us, bud.okDefEq df us → budC.okDefEq df us) ∧
      WFStd3CastB InBound budSubC budC env oc ∧
      TcDeltaCastMeta InBound budC env oc lkenv :=
  tcDeltaCastMeta_of_wfStd3B hIB hwf
    (fun _ _ _ _ _ {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} htrPT _ _ _ _ =>
      False.elim (trProj_false_of_noMultiFieldStruct hnm htrPT))

/-! ## 3. Seven Counterexamples (`obstruct_*`: 6 Zero-Hypothesis + 1 Under `UnboundedUnivModel`) -/

private def obsFooName : LkName := .num .anonymous 701
@[expose] def obsFalseEncV : VExpr := .forallE (.sort .zero) (.bvar 0)
@[expose] def obsFalseEncLk : LkExpr := .forallE .anonymous (.sort .zero) (.bvar 0) .default

private theorem obs_respectsStdHooks_nonHook {nm : VName} {uv : Nat} {ty val : VExpr}
    (h1 : nm ≠ vNameEq) (h2 : nm ≠ vNameIff) (h3 : nm ≠ vNameNonempty)
    (h4 : nm ≠ vNameQuot) (h5 : nm ≠ vNameQuotMk) (h6 : nm ≠ stdFalseName) :
    RespectsStdHooks (.thm nm uv ty val) ∧ RespectsStdHooks (.defn nm uv ty val) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    (intro hm; simp only [declDeclaredNames, List.mem_singleton] at hm)
  · exact absurd hm.symm h1
  · exact absurd hm.symm h2
  · exact absurd hm.symm h3
  · exact absurd hm.symm h4
  · exact absurd hm.symm h5
  · exact absurd hm.symm h6
  · exact absurd hm.symm h1
  · exact absurd hm.symm h2
  · exact absurd hm.symm h3
  · exact absurd hm.symm h4
  · exact absurd hm.symm h5
  · exact absurd hm.symm h6

private theorem obs_falseEnc_hasType_empty (v : Nat → Nat) :
    HasTypeCastB (fun k => k ≤ 8) VBudget.top Spec.VEnv.empty (fun _ _ _ _ _ _ => False) 0 v []
      obsFalseEncV (.sort .zero) := by
  have hS0 : HasTypeCastB (fun k => k ≤ 8) VBudget.top Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      0 v [] (.sort .zero) (.sort (.succ .zero)) :=
    .sortDF trivial trivial (VLevel.equiv_refl _) (by dsimp [VLevel.eval]; decide)
  exact HasTypeCastB.sort_equiv
    (.forallEDF (by dsimp [VLevel.eval]; decide) (by dsimp [VLevel.eval]; decide) hS0 (.bvar .zero))
    ⟨trivial, trivial⟩ trivial (fun _ => rfl) (by dsimp [VLevel.eval]; decide)

private theorem obs_thm_wfStd3CastB (nm : LkName)
    (h1 : lkNameToVName nm ≠ vNameEq) (h2 : lkNameToVName nm ≠ vNameIff)
    (h3 : lkNameToVName nm ≠ vNameNonempty) (h4 : lkNameToVName nm ≠ vNameQuot)
    (h5 : lkNameToVName nm ≠ vNameQuotMk) (h6 : lkNameToVName nm ≠ stdFalseName) :
    let env := Spec.VEnv.empty.addConstRaw (lkNameToVName nm) ⟨0, .sort .zero⟩
    let lkenv : LkEnv :=
      { constants := [(nm, .thmInfo ⟨⟨nm, [], .sort .zero⟩, obsFalseEncLk, [nm]⟩)] }
    WFStd3CastB (fun k => k ≤ 8) VBudget.top VBudget.top env (fun _ _ _ _ _ _ => False) ∧
    TrEnvCastB (fun k => k ≤ 8) VBudget.top VBudget.top env (fun _ _ _ _ _ _ => False) lkenv ∧
    Std3DeclPolicy Spec.VEnv.empty {} (.thmDecl ⟨⟨nm, [], .sort .zero⟩, obsFalseEncLk, [nm]⟩) := by
  intro env lkenv
  have hResp := (obs_respectsStdHooks_nonHook (uv := 0) (ty := .sort .zero) (val := obsFalseEncV)
    h1 h2 h3 h4 h5 h6).1
  have hAdd : AddDeclCastB (fun k => k ≤ 8) VBudget.top VBudget.top Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) (.thm (lkNameToVName nm) 0 (.sort .zero) obsFalseEncV)
      VBudget.top VBudget.top env :=
    .thm rfl hResp ⟨trivial, trivial⟩ ⟨⟨trivial, trivial⟩, ⟨trivial, Nat.zero_lt_one⟩⟩
      rfl rfl rfl (fun _ _ h => h) (fun _ _ _ _ => trivial) (fun _ _ _ => trivial)
      (fun _ _ _ => trivial) (fun us _ _ => obs_falseEnc_hasType_empty (fun i => us.getD i 0))
  have hwf0 := WFStd3CastB.decl (WFStd3CastB.empty rfl (fun _ _ h => h)) hAdd
  have hoc : (fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.thm (lkNameToVName nm) 0 (.sort .zero) obsFalseEncV)
        I np ni nf nrecs curIdx) = (fun _ _ _ _ _ _ => False) := by
    funext _ _ _ _ _ _; simp [DeclOneCtorField]
  have hwf : WFStd3CastB (fun k => k ≤ 8) VBudget.top VBudget.top env
      (fun _ _ _ _ _ _ => False) := hoc ▸ hwf0
  refine ⟨hwf, ⟨hwf, ?_, (fun h => Bool.noConfusion h), fun c dv h => by
      by_cases hEq : nm = c
      · subst hEq; simp [LkEnv.findDefn?, LkEnv.find?, lkenv] at h
      · have hne : (nm == c) = false := beq_false_of_ne hEq
        simp [LkEnv.findDefn?, LkEnv.find?, lkenv, hne] at h⟩,
    fun ty' val' => (obs_respectsStdHooks_nonHook (uv := 0) (ty := ty') (val := val')
      h1 h2 h3 h4 h5 h6).1⟩
  intro c ci hf
  by_cases hEq : nm = c
  · subst hEq; simp only [LkEnv.find?, lkenv, List.find?_cons, beq_self_eq_true, Option.map_some,
      Option.some.injEq] at hf
    subst hf
    exact ⟨⟨0, .sort .zero⟩, by simp [env, Spec.VEnv.addConstRaw], List.nodup_nil, rfl, .sort rfl⟩
  · have hne : (nm == c) = false := beq_false_of_ne hEq
    simp [LkEnv.find?, lkenv, hne] at hf

/-- **Zero-Hypothesis Counterexample 1 (`obstruct_trEnvCastB_to_trEnv'_implies_prop_in_prop`):**
`WFStd3CastB + TrEnvCastB` alone does NOT imply `TrEnv'` (hence does not imply
`SfUnifiedCicMeta.trEnv`!): adding `def foo : Prop := Prop` at `VBudget.empty` satisfies BOTH
`WFStd3CastB (fun k => k ≤ 8)` AND `TrEnvCastB`, yet any `TrEnv'` derivation forces
`Spec.VEnv.empty.HasType 0 [] Prop Prop` (`Prop : Prop` in `VEnv.empty`!). -/
theorem obstruct_trEnvCastB_to_trEnv'_implies_prop_in_prop :
    ∃ (env : Spec.VEnv) (lkenv : LkEnv),
      WFStd3CastB (fun k => k ≤ 8) VBudget.empty VBudget.empty env (fun _ _ _ _ _ _ => False) ∧
      TrEnvCastB (fun k => k ≤ 8) VBudget.empty VBudget.empty env (fun _ _ _ _ _ _ => False) lkenv ∧
      (TrEnv' lkenv env → Spec.VEnv.empty.HasType 0 [] (.sort .zero) (.sort .zero)) := by
  let nm := lkNameToVName obsFooName
  let df : VDefEq := ⟨0, .const nm [], .sort .zero, .sort .zero⟩
  let env := (Spec.VEnv.empty.addConstRaw nm ⟨0, .sort .zero⟩).addDefEq df
  let dv : LkDefinitionVal :=
    { toConstantVal := ⟨obsFooName, [], .sort .zero⟩, value := .sort .zero
      hints := .opaqueHint, safety := .safeDef, all := [obsFooName] }
  let lkenv : LkEnv := { constants := [(obsFooName, .defnInfo dv)] }
  have hResp := (obs_respectsStdHooks_nonHook (nm := nm) (uv := 0) (ty := .sort .zero)
    (val := .sort .zero) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).2
  have hAdd : AddDeclCastB (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) (.defn nm 0 (.sort .zero) (.sort .zero))
      VBudget.empty VBudget.empty env :=
    .defn rfl hResp ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ rfl rfl rfl (fun _ _ h => h)
      (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
      (fun _ _ h => h.elim False.elim False.elim) (fun _ _ h => False.elim h)
  have hwf0 := WFStd3CastB.decl (WFStd3CastB.empty rfl (fun _ _ h => h)) hAdd
  have hoc : (fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.defn nm 0 (.sort .zero) (.sort .zero))
        I np ni nf nrecs curIdx) = (fun _ _ _ _ _ _ => False) := by
    funext _ _ _ _ _ _; simp [DeclOneCtorField]
  have hwf : WFStd3CastB (fun k => k ≤ 8) VBudget.empty VBudget.empty env
      (fun _ _ _ _ _ _ => False) := hoc ▸ hwf0
  have htr : TrEnvCastB (fun k => k ≤ 8) VBudget.empty VBudget.empty env
      (fun _ _ _ _ _ _ => False) lkenv := by
    refine ⟨hwf, ?_, (fun h => Bool.noConfusion h), ?_⟩
    · intro c ci hf
      by_cases hEq : obsFooName = c
      · subst hEq; simp only [LkEnv.find?, lkenv, List.find?_cons, beq_self_eq_true,
          Option.map_some, Option.some.injEq] at hf
        subst hf
        exact ⟨⟨0, .sort .zero⟩, by simp [env, nm, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw],
          List.nodup_nil, rfl, .sort rfl⟩
      · have hne : (obsFooName == c) = false := beq_false_of_ne hEq
        simp [LkEnv.find?, lkenv, hne] at hf
    · intro c dv0 hfd _
      by_cases hEq : obsFooName = c
      · subst hEq; simp only [LkEnv.findDefn?, LkEnv.find?, lkenv, List.find?_cons,
          beq_self_eq_true, Option.map_some, Option.some.injEq] at hfd
        subst hfd
        exact ⟨⟨0, .sort .zero⟩, .sort .zero,
          by simp [env, nm, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw], .sort rfl, Or.inr rfl⟩
      · have hne : (obsFooName == c) = false := beq_false_of_ne hEq
        simp [LkEnv.findDefn?, LkEnv.find?, lkenv, hne] at hfd
  refine ⟨env, lkenv, hwf, htr, fun hTr' => ?_⟩
  have hWF : env.WF := hTr'.env_wf
  have hOnly : ∀ c, c ≠ nm → env.constants c = none := fun c hc => by
    simp [env, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hc, Spec.VEnv.empty]
  have hDfMem : env.defeqs df := Or.inr rfl
  have hGen : ∀ {e : Spec.VEnv}, e.WF → (∀ c, c ≠ nm → e.constants c = none) → e.defeqs df →
      Spec.VEnv.empty.HasType 0 [] (.sort .zero) (.sort .zero) := by
    intro e he; induction he with
    | empty => intro _ hd; exact False.elim hd
    | @decl e0 e1 d he0 hadd ih =>
      intro hO hd
      have hle := hadd.le
      have hO0 : ∀ c, c ≠ nm → e0.constants c = none := fun c hc => by
        cases h0 : e0.constants c with
        | none => rfl
        | some ci => have := hle.1 c ci h0; rw [hO c hc] at this; cases this
      cases hadd with
      | ax _ _ _ | thm _ _ _ _ _ | opaq _ _ _ _ _ => exact ih hO0 hd
      | quot hp =>
        have hneQ : vNameQuotInd ≠ nm := by decide
        have hQ := hO vNameQuotInd hneQ
        simp [Spec.VEnv.addQuot, Spec.VEnv.addDefEqList, Spec.VEnv.addConstRaw] at hQ
      | induct hdwf =>
        rcases hd with hd0 | hmem
        · rw [addInduct_prefix_defeqs] at hd0; exact ih hO0 hd0
        · obtain ⟨⟨_, _, hL⟩, _⟩ :=
            (allDefEqs_lam_headed_and_fresh (wf_usesOnlyDeclared he0) hdwf).1 df hmem
          cases hL
      | @defn name uvars ty val _ hfresh _ hval _ _ =>
        rcases hd with hd0 | hEq
        · exact ih hO0 hd0
        · injection hEq with huv hL hV hT
          injection hL with hnmEq _
          subst huv; subst hnmEq; subst hV; subst hT
          have he0Emp : ∀ c, e0.constants c = none := fun c => by
            by_cases hc : c = nm
            · subst hc; exact hfresh
            · exact hO0 c hc
          have hEmp : e0 = Spec.VEnv.empty := by
            cases he0 with
            | empty => rfl
            | decl _ ha =>
              cases ha with
              | @ax name' _ _ _ _ _ _ =>
                have := he0Emp name'; simp [Spec.VEnv.addConstRaw] at this
              | @thm name' _ _ _ _ _ _ _ _ =>
                have := he0Emp name'; simp [Spec.VEnv.addConstRaw] at this
              | @opaq name' _ _ _ _ _ _ _ _ =>
                have := he0Emp name'; simp [Spec.VEnv.addConstRaw] at this
              | @defn name' _ _ _ _ _ _ _ _ _ =>
                have := he0Emp name'; simp [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw] at this
              | quot _ =>
                have := he0Emp vNameQuotInd
                simp [Spec.VEnv.addQuot, Spec.VEnv.addDefEqList, Spec.VEnv.addConstRaw] at this
              | @induct di hdwf' =>
                have hne := hdwf'.nonempty
                cases ht : di.types with
                | nil => exact False.elim (hne ht)
                | cons it _ =>
                  have h0 := (addInduct_const_lookup hdwf').1 0
                    (by rw [ht]; exact Nat.zero_lt_succ _)
                  rw [he0Emp] at h0; cases h0
          rwa [hEmp] at hval
  exact hGen hWF hOnly hDfMem

/-- **Corollary (`obstruct_trEnvCastB_not_trEnv'`):** under ANY `UnboundedUnivModel` (exact
Gödel 2nd Incompleteness boundary for unbounded `CC_ω` consistency), the concrete witness above
directly refutes `TrEnv' lkenv env` via `DepthModel`! -/
theorem obstruct_trEnvCastB_not_trEnv' (H : UnboundedUnivModel) :
    ∃ (env : Spec.VEnv) (lkenv : LkEnv),
      WFStd3CastB (fun k => k ≤ 8) VBudget.empty VBudget.empty env (fun _ _ _ _ _ _ => False) ∧
      TrEnvCastB (fun k => k ≤ 8) VBudget.empty VBudget.empty env (fun _ _ _ _ _ _ => False) lkenv ∧
      ¬ TrEnv' lkenv env := by
  obtain ⟨env, lkenv, hwf, htr, hImp⟩ := obstruct_trEnvCastB_to_trEnv'_implies_prop_in_prop
  refine ⟨env, lkenv, hwf, htr, fun hTr' => ?_⟩
  have hCast : HasTypeCastB (fun _ => True) VBudget.top Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [] (.sort .zero) (.sort .zero) :=
    isDefEqB_to_castB (isDefEq_to_isDefEqB_unbounded (hImp hTr'))
  have hm := (dEval_sound H Spec.VEnv.closed_empty (dEnvModel_empty H VBudget.top) hCast .nil).2
  rw [dEval_sort_pos H _ _ [] .zero trivial] at hm
  dsimp only [VLevel.eval] at hm
  rw [effCar_dU H 0 trivial] at hm
  obtain ⟨d, hd⟩ := (mem_dPropSet_iff H).mp hm
  dsimp only [dU] at hd
  have hp := (dIsProp_dType H false 0 (dPropSet H) (dProp H 0)).mp
    (hd.symm ▸ (dIsProp_dType H true d (H.singleton H.empty) H.empty).mpr rfl)
  exact Bool.noConfusion hp

/-- **Zero-Hypothesis Counterexample 2 (`obstruct_trEnvCastB_not_safe_defns`):**
`WFStd3CastB + TrEnvCastB` alone does NOT imply `SfUnifiedCicMeta.safe_defns` (explaining why
`Std3DeclPolicy` is strictly required!): an `lkenv` containing an `.unsafeDef` `defnInfo` matched
to a valid `thm` in `env` satisfies `WFStd3CastB (fun k => k ≤ 8)` AND `TrEnvCastB` (and even
`TrEnv'`), yet violates `safe_defns`! -/
theorem obstruct_trEnvCastB_not_safe_defns :
    ∃ (env : Spec.VEnv) (lkenv : LkEnv),
      WFStd3CastB (fun k => k ≤ 8) VBudget.top VBudget.top env (fun _ _ _ _ _ _ => False) ∧
      TrEnvCastB (fun k => k ≤ 8) VBudget.top VBudget.top env (fun _ _ _ _ _ _ => False) lkenv ∧
      ¬ (∀ nm dv, lkenv.findDefn? nm = some dv → dv.safety = .safeDef) := by
  let env := Spec.VEnv.empty.addConstRaw (lkNameToVName obsFooName) ⟨0, .sort .zero⟩
  let dv : LkDefinitionVal :=
    { toConstantVal := ⟨obsFooName, [], .sort .zero⟩, value := obsFalseEncLk
      hints := .opaqueHint, safety := .unsafeDef, all := [obsFooName] }
  let lkenv : LkEnv := { constants := [(obsFooName, .defnInfo dv)] }
  have hwf := (obs_thm_wfStd3CastB obsFooName (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).1
  have htr : TrEnvCastB (fun k => k ≤ 8) VBudget.top VBudget.top env
      (fun _ _ _ _ _ _ => False) lkenv := by
    refine ⟨hwf, ?_, (fun h => Bool.noConfusion h), ?_⟩
    · intro c ci hf
      by_cases hEq : obsFooName = c
      · subst hEq; simp only [LkEnv.find?, lkenv, List.find?_cons, beq_self_eq_true,
          Option.map_some, Option.some.injEq] at hf
        subst hf
        exact ⟨⟨0, .sort .zero⟩, by simp [env, Spec.VEnv.addConstRaw], List.nodup_nil, rfl,
          .sort rfl⟩
      · have hne : (obsFooName == c) = false := beq_false_of_ne hEq
        simp [LkEnv.find?, lkenv, hne] at hf
    · intro c dv0 hfd hsafe
      by_cases hEq : obsFooName = c
      · subst hEq; simp only [LkEnv.findDefn?, LkEnv.find?, lkenv, List.find?_cons,
          beq_self_eq_true, Option.map_some, Option.some.injEq] at hfd
        subst hfd; cases hsafe
      · have hne : (obsFooName == c) = false := beq_false_of_ne hEq
        simp [LkEnv.findDefn?, LkEnv.find?, lkenv, hne] at hfd
  refine ⟨env, lkenv, hwf, htr, fun hSafe => ?_⟩
  have hfd : lkenv.findDefn? obsFooName = some dv := by
    simp [LkEnv.findDefn?, LkEnv.find?, lkenv]
  have h := hSafe obsFooName dv hfd
  cases h

/-- **Zero-Hypothesis Counterexample 3 (`obstruct_wfStd3CastB_nat_lit_ty`):**
`WFStd3CastB + TrEnvCastB + Std3DeclPolicy` alone does NOT imply `SfUnifiedCicMeta.nat_lit_ty`:
declaring `thm Nat : Prop := ∀ P : Prop, P` satisfies `WFStd3CastB`, `TrEnvCastB`, and
`Std3DeclPolicy`, yet `env.constants vNameNat ≠ none` while `Nat.zero` is undeclared, refuting
`HasTypeCastB ... (trNatLit 0) (.const vNameNat [])`! -/
theorem obstruct_wfStd3CastB_nat_lit_ty :
    ∃ (env : Spec.VEnv) (lkenv : LkEnv),
      WFStd3CastB (fun k => k ≤ 8) VBudget.top VBudget.top env (fun _ _ _ _ _ _ => False) ∧
      TrEnvCastB (fun k => k ≤ 8) VBudget.top VBudget.top env (fun _ _ _ _ _ _ => False) lkenv ∧
      Std3DeclPolicy Spec.VEnv.empty {}
        (.thmDecl ⟨⟨lkStrName1 "Nat", [], .sort .zero⟩, obsFalseEncLk, [lkStrName1 "Nat"]⟩) ∧
      env.constants vNameNat ≠ none ∧
      ¬ HasTypeCastB (fun k => k ≤ 8) VBudget.top env (fun _ _ _ _ _ _ => False)
          0 (fun _ => 0) [] (trNatLit 0) (.const vNameNat []) := by
  obtain ⟨hwf, htr, hpol⟩ := obs_thm_wfStd3CastB (lkStrName1 "Nat")
    (by rw [lkNameToVName_lkStrName1]; exact VName.mkStr1_ne_of_ne (by decide))
    (by rw [lkNameToVName_lkStrName1]; exact VName.mkStr1_ne_of_ne (by decide))
    (by rw [lkNameToVName_lkStrName1]; exact VName.mkStr1_ne_of_ne (by decide))
    (by rw [lkNameToVName_lkStrName1]; exact VName.mkStr1_ne_of_ne (by decide))
    (by rw [lkNameToVName_lkStrName1]; exact VName.mkStr1_ne_mkStr2 "Nat" "Quot" "mk")
    (by rw [lkNameToVName_lkStrName1]; exact VName.mkStr1_ne_of_ne (by decide))
  refine ⟨_, _, hwf, htr, hpol, by
      show (Spec.VEnv.empty.addConstRaw (lkNameToVName (lkStrName1 "Nat")) _).constants
        vNameNat ≠ none
      rw [lkNameToVName_lkStrName1]; simp [Spec.VEnv.addConstRaw, vNameNat],
    fun hT => ?_⟩
  obtain ⟨_, hc, _, _⟩ := isDefEqCastB_const_inv (fun _ _ h => False.elim h) hT
  have hne : vNameNatZero ≠ vNameNat := VName.mkStr2_ne_mkStr1 "Nat" "zero" "Nat"
  simp only [Spec.VEnv.addConstRaw, lkNameToVName_lkStrName1, Spec.VEnv.empty] at hc
  change (if vNameNatZero = vNameNat then _ else none) = some _ at hc
  rw [ite_eq_right hne] at hc; cases hc

/-- **Zero-Hypothesis Counterexample 4 (`obstruct_wfStd3CastB_nat_const_of_succ`):**
`WFStd3CastB + TrEnvCastB + Std3DeclPolicy` alone does NOT imply `nat_const_of_succ`: declaring
`thm Nat.succ : Prop → Prop := fun p => p` satisfies `WFStd3CastB + TrEnvCastB + Std3DeclPolicy`,
yet `HasTypeCastB ... (.app vNatSucc obsFalseEncV) Prop` holds while `env.constants vNameNat = none`
-/
theorem obstruct_wfStd3CastB_nat_const_of_succ :
    ∃ (env : Spec.VEnv) (lkenv : LkEnv),
      WFStd3CastB (fun k => k ≤ 8) VBudget.top VBudget.top env (fun _ _ _ _ _ _ => False) ∧
      TrEnvCastB (fun k => k ≤ 8) VBudget.top VBudget.top env (fun _ _ _ _ _ _ => False) lkenv ∧
      Std3DeclPolicy Spec.VEnv.empty {}
        (.thmDecl ⟨⟨lkStrName2 "Nat" "succ", [],
          .forallE .anonymous (.sort .zero) (.sort .zero) .default⟩,
          .lam .anonymous (.sort .zero) (.bvar 0) .default, [lkStrName2 "Nat" "succ"]⟩) ∧
      HasTypeCastB (fun k => k ≤ 8) VBudget.top env (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
        (.app vNatSucc obsFalseEncV) (.sort .zero) ∧
      env.constants vNameNat = none := by
  let nm := lkStrName2 "Nat" "succ"
  let tyV : VExpr := .forallE (.sort .zero) (.sort .zero)
  let valV : VExpr := .lam (.sort .zero) (.bvar 0)
  let tyLk : LkExpr := .forallE .anonymous (.sort .zero) (.sort .zero) .default
  let valLk : LkExpr := .lam .anonymous (.sort .zero) (.bvar 0) .default
  let env := Spec.VEnv.empty.addConstRaw vNameNatSucc ⟨0, tyV⟩
  let lkenv : LkEnv := { constants := [(nm, .thmInfo ⟨⟨nm, [], tyLk⟩, valLk, [nm]⟩)] }
  have hResp := (obs_respectsStdHooks_nonHook (nm := vNameNatSucc) (uv := 0) (ty := tyV)
    (val := valV) (VName.mkStr2_ne_mkStr1 "Nat" "succ" "Eq")
    (VName.mkStr2_ne_mkStr1 "Nat" "succ" "Iff") (VName.mkStr2_ne_mkStr1 "Nat" "succ" "Nonempty")
    (VName.mkStr2_ne_mkStr1 "Nat" "succ" "Quot") (VName.mkStr2_ne_of_fst_ne (by decide))
    (VName.mkStr2_ne_mkStr1 "Nat" "succ" "False")).1
  have hS0 : ∀ v, HasTypeCastB (fun k => k ≤ 8) VBudget.top Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) 0 v [] (.sort .zero) (.sort (.succ .zero)) := fun _ =>
    .sortDF trivial trivial (VLevel.equiv_refl _) (by dsimp [VLevel.eval]; decide)
  have hAdd : AddDeclCastB (fun k => k ≤ 8) VBudget.top VBudget.top Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) (.thm vNameNatSucc 0 tyV valV) VBudget.top VBudget.top env :=
    .thm rfl hResp ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
      ⟨⟨trivial, trivial⟩, ⟨trivial, Nat.zero_lt_one⟩⟩ rfl rfl rfl (fun _ _ h => h)
      (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
      (fun us _ _ => .lamDF (by dsimp [VLevel.eval]; decide) (hS0 _) (.bvar .zero))
  have hwf0 := WFStd3CastB.decl (WFStd3CastB.empty rfl (fun _ _ h => h)) hAdd
  have hoc : (fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.thm vNameNatSucc 0 tyV valV) I np ni nf nrecs curIdx) =
      (fun _ _ _ _ _ _ => False) := by funext _ _ _ _ _ _; simp [DeclOneCtorField]
  have hwf : WFStd3CastB (fun k => k ≤ 8) VBudget.top VBudget.top env
      (fun _ _ _ _ _ _ => False) := hoc ▸ hwf0
  have htr : TrEnvCastB (fun k => k ≤ 8) VBudget.top VBudget.top env
      (fun _ _ _ _ _ _ => False) lkenv := by
    refine ⟨hwf, ?_, (fun h => Bool.noConfusion h), fun c dv h => by
      by_cases hEq : nm = c
      · subst hEq; simp [LkEnv.findDefn?, LkEnv.find?, lkenv] at h
      · have hne : (nm == c) = false := beq_false_of_ne hEq
        simp [LkEnv.findDefn?, LkEnv.find?, lkenv, hne] at h⟩
    intro c ci hf
    by_cases hEq : nm = c
    · subst hEq; simp only [LkEnv.find?, lkenv, List.find?_cons, beq_self_eq_true, Option.map_some,
        Option.some.injEq] at hf
      subst hf
      exact ⟨⟨0, tyV⟩, by simp [env, Spec.VEnv.addConstRaw, nm, lkNameToVName_lkStrName2,
        vNameNatSucc], List.nodup_nil, rfl, .forallE (.sort rfl) (.sort rfl)⟩
    · have hne : (nm == c) = false := beq_false_of_ne hEq
      simp [LkEnv.find?, lkenv, hne] at hf
  have hSuccT : HasTypeCastB (fun k => k ≤ 8) VBudget.top env (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) [] vNatSucc tyV := by
    simpa [HasTypeCastB, vNatSucc, VExpr.instL, VLevel.inst, tyV] using
      IsDefEqCastB.constDF (InBound := fun k => k ≤ 8) (bud := VBudget.top) (env := env)
        (oneCtor := fun _ _ _ _ _ _ => False) (U := 0) (v := fun _ => 0) (Γ := [])
        (ls1 := []) (ls2 := [])
        (by simp [env, Spec.VEnv.addConstRaw] : env.constants vNameNatSucc = some ⟨0, tyV⟩)
        rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil trivial
  have hArgT : HasTypeCastB (fun k => k ≤ 8) VBudget.top env (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) [] obsFalseEncV (.sort .zero) :=
    isDefEqCastB_mono_env (Spec.VEnv.le_addConstRaw rfl) (fun _ _ _ h => h) (fun _ _ _ h => h)
      (fun h => h) (obs_falseEnc_hasType_empty (fun _ => 0))
  have hAppT : HasTypeCastB (fun k => k ≤ 8) VBudget.top env (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) [] (.app vNatSucc obsFalseEncV) (.sort .zero) := by
    simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF hSuccT hArgT
  have hne : vNameNat ≠ vNameNatSucc := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "succ"
  refine ⟨env, lkenv, hwf, htr, fun ty' val' =>
      (obs_respectsStdHooks_nonHook (nm := vNameNatSucc) (uv := 0) (ty := ty') (val := val')
        (VName.mkStr2_ne_mkStr1 "Nat" "succ" "Eq")
        (VName.mkStr2_ne_mkStr1 "Nat" "succ" "Iff")
        (VName.mkStr2_ne_mkStr1 "Nat" "succ" "Nonempty")
        (VName.mkStr2_ne_mkStr1 "Nat" "succ" "Quot")
        (VName.mkStr2_ne_of_fst_ne (by decide))
        (VName.mkStr2_ne_mkStr1 "Nat" "succ" "False")).1,
    hAppT, by simp [env, Spec.VEnv.addConstRaw, hne, Spec.VEnv.empty]⟩

/-- **Zero-Hypothesis Counterexample 5 (`obstruct_wfStd3CastB_str_lit_ty`):**
`WFStd3CastB + TrEnvCastB + Std3DeclPolicy` alone does NOT imply `SfUnifiedCicMeta.str_lit_ty`:
declaring `thm String : Prop := ∀ P : Prop, P` satisfies `WFStd3CastB + TrEnvCastB +
Std3DeclPolicy`, yet `env.constants vNameString ≠ none` while `String.ofList` is undeclared! -/
theorem obstruct_wfStd3CastB_str_lit_ty :
    ∃ (env : Spec.VEnv) (lkenv : LkEnv),
      WFStd3CastB (fun k => k ≤ 8) VBudget.top VBudget.top env (fun _ _ _ _ _ _ => False) ∧
      TrEnvCastB (fun k => k ≤ 8) VBudget.top VBudget.top env (fun _ _ _ _ _ _ => False) lkenv ∧
      Std3DeclPolicy Spec.VEnv.empty {}
        (.thmDecl ⟨⟨lkStrName1 "String", [], .sort .zero⟩, obsFalseEncLk,
          [lkStrName1 "String"]⟩) ∧
      env.constants vNameString ≠ none ∧
      ¬ HasTypeCastB (fun k => k ≤ 8) VBudget.top env (fun _ _ _ _ _ _ => False)
          0 (fun _ => 0) [] (trStrLit []) (.const vNameString []) := by
  obtain ⟨hwf, htr, hpol⟩ := obs_thm_wfStd3CastB (lkStrName1 "String")
    (by rw [lkNameToVName_lkStrName1]; exact VName.mkStr1_ne_of_ne (by decide))
    (by rw [lkNameToVName_lkStrName1]; exact VName.mkStr1_ne_of_ne (by decide))
    (by rw [lkNameToVName_lkStrName1]; exact VName.mkStr1_ne_of_ne (by decide))
    (by rw [lkNameToVName_lkStrName1]; exact VName.mkStr1_ne_of_ne (by decide))
    (by rw [lkNameToVName_lkStrName1]; exact VName.mkStr1_ne_mkStr2 "String" "Quot" "mk")
    (by rw [lkNameToVName_lkStrName1]; exact VName.mkStr1_ne_of_ne (by decide))
  refine ⟨_, _, hwf, htr, hpol, by
      show (Spec.VEnv.empty.addConstRaw (lkNameToVName (lkStrName1 "String")) _).constants
        vNameString ≠ none
      rw [lkNameToVName_lkStrName1]; simp [Spec.VEnv.addConstRaw, vNameString], fun hT => ?_⟩
  obtain ⟨_, _, hf, _⟩ := isDefEqCastB_app_inv hwf.closed (fun _ _ h => False.elim h)
    (fun h => False.elim h) hT
  obtain ⟨_, hc, _, _⟩ := isDefEqCastB_const_inv (fun _ _ h => False.elim h) hf
  have hne : vNameStringOfList ≠ vNameString := VName.mkStr2_ne_mkStr1 "String" "ofList" "String"
  simp only [Spec.VEnv.addConstRaw, lkNameToVName_lkStrName1, Spec.VEnv.empty] at hc
  change (if vNameStringOfList = vNameString then _ else none) = some _ at hc
  rw [ite_eq_right hne] at hc; cases hc

/-- **Zero-Hypothesis Counterexample 6 (`obstruct_wfStd3CastB_bool_true_no_us`):**
`WFStd3CastB + TrEnvCastB + Std3DeclPolicy` alone does NOT imply `bool_true_no_us`: declaring
universe-polymorphic `thm Bool.true.{u} : Prop := ∀ P : Prop, P` (`uvars = 1`) satisfies
`WFStd3CastB + TrEnvCastB + Std3DeclPolicy`, yet `Bool.true.{0}` is well-typed with `[.zero] ≠ []`!
-/
theorem obstruct_wfStd3CastB_bool_true_no_us :
    ∃ (env : Spec.VEnv) (lkenv : LkEnv),
      WFStd3CastB (fun k => k ≤ 8) VBudget.top VBudget.top env (fun _ _ _ _ _ _ => False) ∧
      TrEnvCastB (fun k => k ≤ 8) VBudget.top VBudget.top env (fun _ _ _ _ _ _ => False) lkenv ∧
      Std3DeclPolicy Spec.VEnv.empty {}
        (.thmDecl ⟨⟨lkStrName2 "Bool" "true", [lkStrName1 "u"], .sort .zero⟩, obsFalseEncLk,
          [lkStrName2 "Bool" "true"]⟩) ∧
      HasTypeCastB (fun k => k ≤ 8) VBudget.top env (fun _ _ _ _ _ _ => False)
        0 (fun _ => 0) [] (.const vNameBoolTrue [.zero]) (.sort .zero) ∧
      ([VLevel.zero] : List VLevel) ≠ [] := by
  let nm := lkStrName2 "Bool" "true"
  let env := Spec.VEnv.empty.addConstRaw vNameBoolTrue ⟨1, .sort .zero⟩
  let lkenv : LkEnv :=
    { constants := [(nm, .thmInfo ⟨⟨nm, [lkStrName1 "u"], .sort .zero⟩, obsFalseEncLk, [nm]⟩)] }
  have hResp := (obs_respectsStdHooks_nonHook (nm := vNameBoolTrue) (uv := 1) (ty := .sort .zero)
    (val := obsFalseEncV) (VName.mkStr2_ne_mkStr1 "Bool" "true" "Eq")
    (VName.mkStr2_ne_mkStr1 "Bool" "true" "Iff") (VName.mkStr2_ne_mkStr1 "Bool" "true" "Nonempty")
    (VName.mkStr2_ne_mkStr1 "Bool" "true" "Quot") (VName.mkStr2_ne_of_fst_ne (by decide))
    (VName.mkStr2_ne_mkStr1 "Bool" "true" "False")).1
  have hAdd : AddDeclCastB (fun k => k ≤ 8) VBudget.top VBudget.top Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) (.thm vNameBoolTrue 1 (.sort .zero) obsFalseEncV)
      VBudget.top VBudget.top env :=
    .thm rfl hResp ⟨trivial, trivial⟩ ⟨⟨trivial, trivial⟩, ⟨trivial, Nat.zero_lt_one⟩⟩
      rfl rfl rfl (fun _ _ h => h) (fun _ _ _ _ => trivial) (fun _ _ _ => trivial)
      (fun _ _ _ => trivial) (fun us _ _ =>
        isDefEqCastB_mono_u (Nat.zero_le 1) (obs_falseEnc_hasType_empty (fun i => us.getD i 0)))
  have hwf0 := WFStd3CastB.decl (WFStd3CastB.empty rfl (fun _ _ h => h)) hAdd
  have hoc : (fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.thm vNameBoolTrue 1 (.sort .zero) obsFalseEncV)
        I np ni nf nrecs curIdx) = (fun _ _ _ _ _ _ => False) := by
    funext _ _ _ _ _ _; simp [DeclOneCtorField]
  have hwf : WFStd3CastB (fun k => k ≤ 8) VBudget.top VBudget.top env
      (fun _ _ _ _ _ _ => False) := hoc ▸ hwf0
  have htr : TrEnvCastB (fun k => k ≤ 8) VBudget.top VBudget.top env
      (fun _ _ _ _ _ _ => False) lkenv := by
    refine ⟨hwf, ?_, (fun h => Bool.noConfusion h), fun c dv h => by
      by_cases hEq : nm = c
      · subst hEq; simp [LkEnv.findDefn?, LkEnv.find?, lkenv] at h
      · have hne : (nm == c) = false := beq_false_of_ne hEq
        simp [LkEnv.findDefn?, LkEnv.find?, lkenv, hne] at h⟩
    intro c ci hf
    by_cases hEq : nm = c
    · subst hEq; simp only [LkEnv.find?, lkenv, List.find?_cons, beq_self_eq_true, Option.map_some,
        Option.some.injEq] at hf
      subst hf
      exact ⟨⟨1, .sort .zero⟩, by simp [env, Spec.VEnv.addConstRaw, nm, lkNameToVName_lkStrName2,
        vNameBoolTrue], List.Pairwise.cons (fun _ h => nomatch h) .nil, rfl, .sort rfl⟩
    · have hne : (nm == c) = false := beq_false_of_ne hEq
      simp [LkEnv.find?, lkenv, hne] at hf
  have hwf0 : ∀ l ∈ ([VLevel.zero] : List VLevel), l.WF 0 := fun l hl => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; trivial
  have hConstT : HasTypeCastB (fun k => k ≤ 8) VBudget.top env (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) [] (.const vNameBoolTrue [.zero]) (.sort .zero) := by
    simpa [HasTypeCastB, VExpr.instL, VLevel.inst] using
      IsDefEqCastB.constDF (InBound := fun k => k ≤ 8) (bud := VBudget.top) (env := env)
        (oneCtor := fun _ _ _ _ _ _ => False) (U := 0) (v := fun _ => 0) (Γ := [])
        (by simp [env, Spec.VEnv.addConstRaw] : env.constants vNameBoolTrue = some ⟨1, .sort .zero⟩)
        rfl rfl hwf0 hwf0 (VLevel.listEquiv_refl _) trivial
  refine ⟨env, lkenv, hwf, htr, fun ty' val' =>
      (obs_respectsStdHooks_nonHook (nm := vNameBoolTrue) (uv := 1) (ty := ty') (val := val')
        (VName.mkStr2_ne_mkStr1 "Bool" "true" "Eq")
        (VName.mkStr2_ne_mkStr1 "Bool" "true" "Iff")
        (VName.mkStr2_ne_mkStr1 "Bool" "true" "Nonempty")
        (VName.mkStr2_ne_mkStr1 "Bool" "true" "Quot")
        (VName.mkStr2_ne_of_fst_ne (by decide))
        (VName.mkStr2_ne_mkStr1 "Bool" "true" "False")).1,
    hConstT, by decide⟩

end

/-! ## 4. Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 StdNatPreludeOk
#assert_std3 StdStringPreludeOk
#assert_std3 StdLitPreludeOk
#assert_std3 stdNatPreludeOk_mono
#assert_std3 stdStringPreludeOk_mono
#assert_std3 stdLitPreludeOk_mono
#assert_std3 stdLitPreludeOk_of_absent
#assert_std3 nat_const_of_succ_of_stdNat
#assert_std3 nat_const_of_lit_of_stdNat
#assert_std3 nat_type_of_stdNat
#assert_std3 nat_succ_ty_of_stdNat
#assert_std3 nat_lit_ty_of_stdNat
#assert_std3 str_type_of_stdString
#assert_std3 str_lit_ty_of_stdString
#assert_std3 bool_true_no_us_of_constInv
#assert_std3 NatSuccDomEq
#assert_std3 nat_succ_arg_ty_of_absent
#assert_std3 nat_succ_arg_ty_of_domEq
#assert_std3 delta_defn_castB_of_trEnvCastB
#assert_std3 sfUnifiedCicMeta_of_wfStd3CastB_exact
#assert_std3 sfUnifiedCicMeta_of_wfStd3CastB
#assert_std3 tcDeltaCastMeta_of_noMultiFieldStruct_exact
#assert_std3 tcDeltaCastMeta_of_noMultiFieldStruct
#assert_std3 tcDeltaCastMeta_of_wfStd3B_noMultiFieldStruct
#assert_std3 obsFalseEncV
#assert_std3 obsFalseEncLk
#assert_std3 obstruct_trEnvCastB_to_trEnv'_implies_prop_in_prop
#assert_std3 obstruct_trEnvCastB_not_trEnv'
#assert_std3 obstruct_trEnvCastB_not_safe_defns
#assert_std3 obstruct_wfStd3CastB_nat_lit_ty
#assert_std3 obstruct_wfStd3CastB_nat_const_of_succ
#assert_std3 obstruct_wfStd3CastB_str_lit_ty
#assert_std3 obstruct_wfStd3CastB_bool_true_no_us

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
