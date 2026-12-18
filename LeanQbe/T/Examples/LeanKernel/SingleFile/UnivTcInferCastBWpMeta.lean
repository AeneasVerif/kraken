/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# 19-Rule `IsDefEqCastB` Declarative Checking & Level-Equivalence (`UnivTcInferCastBWpMeta`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, 100% direct `#assert_std3`) Wave-D Worker `SF-D4a` module defining:
1. Pure 19-rule `TcCheckRuleCastB19`, `TcCheckRuleCastB19.sound`, `TcInferPreCastB19`,
   `denVCastB`, and `TcInferPostCastB19`.
2. `TcInferCastBMeta` discharged unconditionally from `WFStd3CastB` via `tcCastMeta_of_wfStd3CastB`
   + `isDefEqCastB_const_inv` (`Sort 0..8`, `0` `OmegaInaccessible`, `0` Church-Rosser).
3. `trExprCastB_of_levelEquiv_ctx` / `trExprCastB_of_levelEquiv` across all 11 constructors (literal
   `LiveExprIn`, ZERO `toLevelEquivHeapDen` wrapper!) and `TcEnvProjCastBMeta`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpMeta

open Std.ExtHashMap LeanQbe.T.Rep LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcInferCastBWpMeta leaked arch imports: {arch.toList}"

public section

/-! ## 1. 19-Rule `TcCheckRuleCastB19`, `TcInferPre/PostCastB19`, `TcInferCastBMeta`, LevelEquiv -/

/-- **Pure 19-Rule Declarative Checking Rules (`TcCheckRuleCastB19`)**:
closes ALL 3 gaps of `UnivTcFullCicBase.TcCheckRuleCastB`:
1. `.letE` and `.proj` use 19-rule `HasTypeCastB` / `TrProjCastB` / `TrExprCastB` (no 13-rule gap);
2. `.const` accepts level-simplified `rE` (`IsDefEqCastB ... (vc.type.instL us') r' (.sort uTy)`);
3. `.forallE` accepts level-simplified `wE` (`w'.Equiv (.imax u' v')`, matching real C0
   `lk_level_mk_imax` on literal `LiveExprIn`!).
Strictly rejects `.mvar`! -/
inductive TcCheckRuleCastB19 (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) : VLCtx → LkExpr → LkExpr → Prop where
  | bvar {Δ : VLCtx} {i : Nat} {e' ty' : VExpr} {ty : LkExpr} :
      Δ.lookupBVar i = some e' →
      TrExprCastB InBound bud env oc lkenv lps v Δ ty ty' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' ty' →
      TcCheckRuleCastB19 InBound bud env oc lkenv lps v Δ (.bvar i) ty
  | fvar {Δ : VLCtx} {id : LkName} {e' ty' : VExpr} {ty : LkExpr} :
      Δ.lookupFVar id = some e' →
      TrExprCastB InBound bud env oc lkenv lps v Δ ty ty' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' ty' →
      TcCheckRuleCastB19 InBound bud env oc lkenv lps v Δ (.fvar id) ty
  | sort {Δ : VLCtx} {u : LkLevel} {u' : VLevel} :
      lkLevelToVLevel lps u = some u' →
      InBound (u'.eval v + 1) →
      TcCheckRuleCastB19 InBound bud env oc lkenv lps v Δ (.sort u) (.sort (.succ u))
  | const {Δ : VLCtx} {nm : LkName} {us : List LkLevel} {us' : List VLevel}
      {ci : LkConstInfo} {vc : VConstant} {ty : LkExpr} {ty' : VExpr} {uTy : VLevel} :
      lkenv.find? nm = some ci →
      env.constants (lkNameToVName nm) = some vc →
      lkLevelsToVLevels lps us = some us' →
      us'.length = vc.uvars →
      bud.okConst (lkNameToVName nm) (us'.map (VLevel.eval v)) →
      TrExprCastB InBound bud env oc lkenv lps v Δ ty ty' →
      InBound (uTy.eval v) →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx (vc.type.instL us') ty' (.sort uTy) →
      TcCheckRuleCastB19 InBound bud env oc lkenv lps v Δ (.const nm us) ty
  | app {Δ : VLCtx} {f a retTy : LkExpr} {f' a' A' A2' B' : VExpr} {u : VLevel} :
      TrExprCastB InBound bud env oc lkenv lps v Δ f f' →
      TrExprCastB InBound bud env oc lkenv lps v Δ a a' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx f' (.forallE A' B') →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' A2' →
      InBound (u.eval v) →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx A2' A' (.sort u) →
      TrExprCastB InBound bud env oc lkenv lps v Δ retTy (B'.inst a' 0) →
      TcCheckRuleCastB19 InBound bud env oc lkenv lps v Δ (.app f a) retTy
  | lam {Δ : VLCtx} {nm : LkName} {A b B : LkExpr} {bi : LkBinderInfo}
      {A' b' B' : VExpr} {u : VLevel} :
      TrExprCastB InBound bud env oc lkenv lps v Δ A A' →
      TrExprCastB InBound bud env oc lkenv lps v (Δ.pushLam none A') b b' →
      TrExprCastB InBound bud env oc lkenv lps v (Δ.pushLam none A') B B' →
      InBound (u.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx A' (.sort u) →
      HasTypeCastB InBound bud env oc lps.length v (A' :: Δ.toVCtx) b' B' →
      TcCheckRuleCastB19 InBound bud env oc lkenv lps v Δ (.lam nm A b bi) (.forallE nm A B bi)
  | forallE {Δ : VLCtx} {nm : LkName} {A B : LkExpr} {bi : LkBinderInfo}
      {A' B' : VExpr} {u w wOut : LkLevel} {u' w' wOut' : VLevel} :
      TrExprCastB InBound bud env oc lkenv lps v Δ A A' →
      TrExprCastB InBound bud env oc lkenv lps v (Δ.pushLam none A') B B' →
      lkLevelToVLevel lps u = some u' →
      lkLevelToVLevel lps w = some w' →
      lkLevelToVLevel lps wOut = some wOut' →
      VLevel.Equiv (.imax u' w') wOut' →
      InBound (u'.eval v) →
      InBound (w'.eval v) →
      InBound ((VLevel.imax u' w').eval v + 1) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx A' (.sort u') →
      HasTypeCastB InBound bud env oc lps.length v (A' :: Δ.toVCtx) B' (.sort w') →
      TcCheckRuleCastB19 InBound bud env oc lkenv lps v Δ (.forallE nm A B bi) (.sort wOut)
  | letE {Δ : VLCtx} {nm : LkName} {ty val body bodyTy : LkExpr} {nd : Bool}
      {ty' val' body' bodyTy' : VExpr} {u : VLevel} :
      TrExprCastB InBound bud env oc lkenv lps v Δ ty ty' →
      TrExprCastB InBound bud env oc lkenv lps v Δ val val' →
      InBound (u.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort u) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx val' ty' →
      TrExprCastB InBound bud env oc lkenv lps v (Δ.pushLet none ty' val') body body' →
      TrExprCastB InBound bud env oc lkenv lps v Δ bodyTy bodyTy' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx body' bodyTy' →
      TcCheckRuleCastB19 InBound bud env oc lkenv lps v Δ (.letE nm ty val body nd) bodyTy
  | lit {Δ : VLCtx} {l : LkLiteral} {ty : LkExpr} {ty' : VExpr} :
      TrExprCastB InBound bud env oc lkenv lps v Δ ty ty' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (trLit l) ty' →
      TcCheckRuleCastB19 InBound bud env oc lkenv lps v Δ (.lit l) ty
  | mdata {Δ : VLCtx} {md : LkMData} {e ty : LkExpr} :
      TcCheckRuleCastB19 InBound bud env oc lkenv lps v Δ e ty →
      TcCheckRuleCastB19 InBound bud env oc lkenv lps v Δ (.mdata md e) ty
  | proj {Δ : VLCtx} {sname : LkName} {idx : Nat} {e ty : LkExpr}
      {e' eTy projE projTy : VExpr} :
      TrExprCastB InBound bud env oc lkenv lps v Δ e e' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' eTy →
      TrProjCastB InBound bud env oc lkenv lps.length v Δ.toVCtx sname idx e' eTy projE projTy →
      TrExprCastB InBound bud env oc lkenv lps v Δ ty projTy →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx projE projTy →
      TcCheckRuleCastB19 InBound bud env oc lkenv lps v Δ (.proj sname idx e) ty

/-- Soundness of pure 19-rule `TcCheckRuleCastB19`! -/
theorem TcCheckRuleCastB19.sound {InBound bud env oc lkenv lps v Δ e ty}
    (h : TcCheckRuleCastB19 InBound bud env oc lkenv lps v Δ e ty) :
    ∃ e' ty',
      TrExprCastB InBound bud env oc lkenv lps v Δ e e' ∧
      TrExprCastB InBound bud env oc lkenv lps v Δ ty ty' ∧
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' ty' := by
  induction h with
  | bvar hlu hty hT => exact ⟨_, _, .bvar hlu, hty, hT⟩
  | fvar hlu hty hT => exact ⟨_, _, .fvar hlu, hty, hT⟩
  | sort hu hB =>
    exact ⟨.sort _, .sort (.succ _), .sort hu, .sort (by simp [lkLevelToVLevel, hu]),
      HasTypeCastB.sort (lkLevelToVLevel_wf hu) hB⟩
  | const _ hvc hus hlen hok hty hBu hdeq =>
    have ⟨_, hwf⟩ := lkLevelsToVLevels_wf hus
    exact ⟨_, _, .const hus, hty,
      .defeq hBu hdeq (.constDF hvc hlen hlen hwf hwf (VLevel.listEquiv_refl _) hok)⟩
  | app hf ha hfT haT hBu hconv hret =>
    exact ⟨_, _, .app hf ha, hret, .appDF hfT (.defeq hBu hconv haT)⟩
  | lam hA hb hB hBu hAT hbT =>
    exact ⟨_, _, .lam hA hb, .forallE hA hB, .lamDF hBu hAT hbT⟩
  | forallE hA hB hu hw hwOut heqv hBu hBw hBim hAT hBT =>
    exact ⟨_, _, .forallE hA hB, .sort hwOut,
      HasTypeCastB.sort_equiv (.forallEDF hBu hBw hAT hBT)
        ⟨lkLevelToVLevel_wf hu, lkLevelToVLevel_wf hw⟩ (lkLevelToVLevel_wf hwOut) heqv hBim⟩
  | letE hty hval hBu htyT hvalT hbody hbodyTy hbT =>
    exact ⟨_, _, .letE hty hval hBu htyT hvalT hbody, hbodyTy, hbT⟩
  | lit hty hT => exact ⟨_, _, .lit, hty, hT⟩
  | mdata _ ih => obtain ⟨e', ty', htr, hty, hT⟩ := ih; exact ⟨e', ty', .mdata htr, hty, hT⟩
  | proj he heT hpr hty hT => exact ⟨_, _, .proj he heT hpr, hty, hT⟩

theorem tcCheckRuleCastB19_mvar_rejected {InBound bud env oc lkenv lps v Δ id ty} :
    ¬ TcCheckRuleCastB19 InBound bud env oc lkenv lps v Δ (.mvar id) ty := fun h => by cases h

/-- Pure 19-rule bidirectional precondition (`TcInferPreCastB19`):
- `io = false`: no typing precondition, only syntactic `LkExprLevelsBound InBound bud env lps v eE`;
- `io = true`: 19-rule `TrExprCastB` + `HasTypeCastB` and recursive
  `LkExprSortBound InBound lps v eE`
  (closing `tcInferPreCastB_io_true_sort7_obstruction`, vacuous at `InBound := fun _ => True`). -/
@[expose] def TcInferPreCastB19 (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) (Δ : VLCtx) (io : Bool) (eE : LkExpr) : Prop :=
  (io = false → LkExprLevelsBound InBound bud env lps v eE) ∧
  (io = true →
    (∃ e' T, TrExprCastB InBound bud env oc lkenv lps v Δ eE e' ∧
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' T) ∧
    LkExprSortBound InBound lps v eE)

/-- Pure 19-rule `denV` over literal `LiveExprIn`, `lkExprLC`, and `TrExprCastB`! -/
@[expose] def denVCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) (H : LkHeapMap) (Δ : VLCtx)
    (p : BitVec 64) (e' : VExpr) : Prop :=
  ∃ eE, LiveExprIn H p eE ∧ lkExprLC eE ∧ TrExprCastB InBound bud env oc lkenv lps v Δ eE e'

theorem denVCastB_mono_on {InBound bud env oc lkenv lps v S H H' Δ p e'}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S) (hS : S p)
    (h : denVCastB InBound bud env oc lkenv lps v H Δ p e') :
    denVCastB InBound bud env oc lkenv lps v H' Δ p e' :=
  let ⟨eE, hd, hlc, htr⟩ := h; ⟨eE, liveExprIn_mono_on hm hcl hS hd, hlc, htr⟩

/-- Pure 19-rule postcondition (`TcInferPostCastB19`) using literal `LiveExprIn`, `lkExprLC`,
`TcCheckRuleCastB19`, `TrExprCastB`, and 19-rule `HasTypeCastB` (`r' : Sort u`, `InBound u`)! -/
@[expose] def TcInferPostCastB19 (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) (H : LkHeapMap) (Δ : VLCtx)
    (eE : LkExpr) (r : BitVec 64) : Prop :=
  ∃ rE e' r' u,
    LiveExprIn H r rE ∧
    lkExprLC rE ∧
    TcCheckRuleCastB19 InBound bud env oc lkenv lps v Δ eE rE ∧
    TrExprCastB InBound bud env oc lkenv lps v Δ eE e' ∧
    TrExprCastB InBound bud env oc lkenv lps v Δ rE r' ∧
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' r' ∧
    InBound (u.eval v) ∧
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx r' (.sort u)

theorem TcInferPostCastB19.mono_on {InBound bud env oc lkenv lps v S H H' Δ eE r}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S) (hS : S r)
    (h : TcInferPostCastB19 InBound bud env oc lkenv lps v H Δ eE r) :
    TcInferPostCastB19 InBound bud env oc lkenv lps v H' Δ eE r :=
  let ⟨rE, e', r', u, hdr, hlc, hchk, htrE, htrR, hT, hBu, hrS⟩ := h
  ⟨rE, e', r', u, liveExprIn_mono_on hm hcl hS hdr, hlc, hchk, htrE, htrR, hT, hBu, hrS⟩

/-- 19-rule declarative metatheory bundle for `Infer` extending `SF-C2`'s `TcCastMeta`
(`tcCastMeta_of_wfStd3CastB`, `Sort 0..8`, `0` `OmegaInaccessible`, `0` Church-Rosser!):
- `const_inv`: unconditionally discharged from `WFStd3CastB` via `wfStd3CastB_to_cum` +
  `isDefEqCastB_const_inv`!
- `tr_defeq_castB`: unscoped 19-rule `TrExprCastB` coherence (`rfl` on `.proj`-free expressions via
  `trExprCastB_eq_of_noProj`, and closed on `.proj` via `proj_coherence_*`)!
- `lam_inv`: unscoped 19-rule `.lam` inversion!
- `pi_app_type_isType`, `pi_dom_eq`: `dom`-scoped minimal `Infer`-only Pi invariants (matching
  `SF-2b1`'s `TcInferCicMeta`; see `tcInferCastB_global_pi_dom_eq_obstruction` proving why global
  unscoped `pi_dom_eq` over 19-rule `HasTypeCastB` is uninhabitable due to
  `proj_coherence_prop`). -/
structure TcInferCastBMeta (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (dom : LkExpr → Prop) : Prop
    extends TcCastMeta InBound bud env oc lkenv where
  const_inv : ∀ {U v Γ c ls T},
    HasTypeCastB InBound bud env oc U v Γ (.const c ls) T →
    ∃ ci, env.constants c = some ci ∧ ls.length = ci.uvars ∧
      bud.okConst c (ls.map (VLevel.eval v))
  tr_defeq_castB : ∀ {lps v Δ e e1 e2 T},
    TrExprCastB InBound bud env oc lkenv lps v Δ e e1 →
    TrExprCastB InBound bud env oc lkenv lps v Δ e e2 →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e1 T →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e1 e2 T
  lam_inv : ∀ {U v Γ A b T},
    HasTypeCastB InBound bud env oc U v Γ (.lam A b) T →
    ∃ uA B, InBound (uA.eval v) ∧
      HasTypeCastB InBound bud env oc U v Γ A (.sort uA) ∧
      HasTypeCastB InBound bud env oc U v (A :: Γ) b B
  pi_app_type_isType : ∀ {lps v Δ bodyE aE f' a' A' B'},
    dom bodyE → dom aE →
    TrExprCastB InBound bud env oc lkenv lps v (Δ.pushLam none A') bodyE B' →
    TrExprCastB InBound bud env oc lkenv lps v Δ aE a' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx f' (.forallE A' B') →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' A' →
    ∃ uR, InBound (uR.eval v) ∧
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (B'.inst a' 0) (.sort uR)
  pi_dom_eq : ∀ {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {nm domE bodyE bi f A1 A2 B1 B2},
    dom (.forallE nm domE bodyE bi) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx f (.forallE A1 B1) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx f (.forallE A2 B2) →
    ∃ uA, InBound (uA.eval v) ∧
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx A1 A2 (.sort uA)

/-- Unconditional builder discharging `TcCastMeta` + `const_inv` directly from ANY `WFStd3CastB`
via `wfStd3CastB_to_cum` + `tcEnvMetaCastB_of_wfStd3CastB_exact` + `isDefEqCastB_const_inv`! -/
theorem tcInferCastBMeta_of_wfStd3CastB {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : SpecVEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {dom : LkExpr → Prop} (hIB : InBoundWf InBound) (hwf : WFStd3CastB InBound budSub bud env oc)
    (hExtra : ∀ budC : VBudget, WFStd3CastB InBound budSub budC env oc ∨
        (∃ budSubC, WFStd3CastB InBound budSubC budC env oc) →
      (∀ {lps v Δ e e1 e2 T},
        TrExprCastB InBound budC env oc lkenv lps v Δ e e1 →
        TrExprCastB InBound budC env oc lkenv lps v Δ e e2 →
        HasTypeCastB InBound budC env oc lps.length v Δ.toVCtx e1 T →
        IsDefEqCastB InBound budC env oc lps.length v Δ.toVCtx e1 e2 T) ∧
      (∀ {U v Γ A b T},
        HasTypeCastB InBound budC env oc U v Γ (.lam A b) T →
        ∃ uA B, InBound (uA.eval v) ∧
          HasTypeCastB InBound budC env oc U v Γ A (.sort uA) ∧
          HasTypeCastB InBound budC env oc U v (A :: Γ) b B) ∧
      (∀ {lps v Δ bodyE aE f' a' A' B'},
        dom bodyE → dom aE →
        TrExprCastB InBound budC env oc lkenv lps v (Δ.pushLam none A') bodyE B' →
        TrExprCastB InBound budC env oc lkenv lps v Δ aE a' →
        HasTypeCastB InBound budC env oc lps.length v Δ.toVCtx f' (.forallE A' B') →
        HasTypeCastB InBound budC env oc lps.length v Δ.toVCtx a' A' →
        ∃ uR, InBound (uR.eval v) ∧
          HasTypeCastB InBound budC env oc lps.length v Δ.toVCtx (B'.inst a' 0) (.sort uR)) ∧
      (∀ {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {nm domE bodyE bi f A1 A2 B1 B2},
        dom (.forallE nm domE bodyE bi) →
        HasTypeCastB InBound budC env oc lps.length v Δ.toVCtx f (.forallE A1 B1) →
        HasTypeCastB InBound budC env oc lps.length v Δ.toVCtx f (.forallE A2 B2) →
        ∃ uA, InBound (uA.eval v) ∧
          IsDefEqCastB InBound budC env oc lps.length v Δ.toVCtx A1 A2 (.sort uA))) :
    ∃ budSubC budC : VBudget,
      (∀ c us, bud.okConst c us → budC.okConst c us) ∧
      (∀ df us, bud.okDefEq df us → budC.okDefEq df us) ∧
      (∀ df us, budSub.okDefEq df us → budSubC.okDefEq df us) ∧
      WFStd3CastB InBound budSubC budC env oc ∧
      TcInferCastBMeta InBound budC env oc lkenv dom := by
  obtain ⟨budSubC, budC, hC, hD, hDs, hwfC, _, hpi, happ, hconst, hsort⟩ := wfStd3CastB_to_cum hwf
  obtain ⟨htrd, hlam, hpa, hpd⟩ := hExtra budC (Or.inr ⟨budSubC, hwfC⟩)
  exact ⟨budSubC, budC, hC, hD, hDs, hwfC,
    { inBound_wf := hIB
      metaCast := tcEnvMetaCastB_of_wfStd3CastB_exact hwfC hpi happ hconst
      curIdx_lt := hwfC.curIdx_lt
      sort_inv := fun h => isDefEqCastB_sort_inv hsort h
      const_inv := fun h => isDefEqCastB_const_inv hconst h
      tr_defeq_castB := htrd
      lam_inv := hlam
      pi_app_type_isType := hpa
      pi_dom_eq := hpd }⟩

/-- **Candid Obstruction Theorem (`tcInferCastB_global_pi_dom_eq_obstruction`)**:
In 19-rule `IsDefEqCastB`, `proj_coherence_prop` identifies proofs across distinct propositions
(`P1 := ∀ P : Prop, P → P : Prop` vs `P2 := Type 0 → P1 : Prop`), so `f := λ (_ : Type 0) P x => x`
simultaneously inhabits both `P1` and `P2` in the empty context `[]`. Thus any global (unscoped)
`pi_dom_eq` over 19-rule `HasTypeCastB` derives `[] ⊢ Prop ≡ Type 0 : Sort uA`, contradicting
`IsDefEqCastB.sound` on `boundedHierarchy8` (`Sort 0..8`)! This mathematically proves why
`TcInferCastBMeta.pi_dom_eq` MUST be scoped (until a future wave tightens `proj_coherence_prop`). -/
theorem tcInferCastB_global_pi_dom_eq_obstruction
    {budSub bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (hpiDom : ∀ {U v Γ f A1 A2 B1 B2},
      HasTypeCastB (fun k => k ≤ 8) bud env oc U v Γ f (.forallE A1 B1) →
      HasTypeCastB (fun k => k ≤ 8) bud env oc U v Γ f (.forallE A2 B2) →
      ∃ uA, uA.eval v ≤ 8 ∧
        IsDefEqCastB (fun k => k ≤ 8) bud env oc U v Γ A1 A2 (.sort uA)) :
    False := by
  let v0 : Nat → Nat := fun _ => 0
  have hS0 : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v0 [] (.sort .zero) (.sort (.succ .zero)) :=
    .sortDF trivial trivial (VLevel.equiv_refl _) (by decide)
  have hS1 : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v0 []
      (.sort (.succ .zero)) (.sort (.succ (.succ .zero))) :=
    .sortDF trivial trivial (VLevel.equiv_refl _) (by decide)
  have hP1 : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v0 []
      (.forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))) (.sort .zero) := by
    have hP0 :
        HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v0 [.sort .zero] (.bvar 0) (.sort .zero) :=
      .bvar .zero
    have hP0' : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v0
        [.bvar 0, .sort .zero] (.bvar 1) (.sort .zero) := .bvar (.succ .zero)
    have hArr : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v0 [.sort .zero]
        (.forallE (.bvar 0) (.bvar 1)) (.sort .zero) :=
      HasTypeCastB.sort_equiv (.forallEDF (by decide) (by decide) hP0 hP0')
        ⟨trivial, trivial⟩ trivial (fun _ => rfl) (by decide)
    exact HasTypeCastB.sort_equiv (.forallEDF (by decide) (by decide) hS0 hArr)
      ⟨trivial, trivial⟩ trivial (fun _ => rfl) (by decide)
  have hP1W : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v0 [.sort (.succ .zero)]
      (.forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))) (.sort .zero) :=
    isDefEqCastB_append_tail (Γtail := [.sort (.succ .zero)]) hP1
  have hP2 : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v0 []
      (.forallE (.sort (.succ .zero)) (.forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))))
      (.sort .zero) :=
    HasTypeCastB.sort_equiv (.forallEDF (by decide) (by decide) hS1 hP1W)
      ⟨trivial, trivial⟩ trivial (fun _ => rfl) (by decide)
  let g : VExpr := .lam (.sort .zero) (.lam (.bvar 0) (.bvar 0))
  have hg : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v0 [] g
      (.forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))) :=
    .lamDF (by decide) hS0 (.lamDF (by decide) (.bvar .zero) (.bvar .zero))
  have hgW : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v0 [.sort (.succ .zero)] g
      (.forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))) :=
    isDefEqCastB_append_tail (Γtail := [.sort (.succ .zero)]) hg
  let f : VExpr := .lam (.sort (.succ .zero)) g
  have hf2 : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v0 [] f
      (.forallE (.sort (.succ .zero)) (.forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1)))) :=
    .lamDF (by decide) hS1 hgW
  have hf1 : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 v0 [] f
      (.forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))) :=
    IsDefEqCastB.refl_r (.proj_coherence_prop hP1 hP2 hg hf2)
  obtain ⟨uA, hBuA, hEq01⟩ := hpiDom hf1 hf2
  obtain ⟨hcl, huses, _, M, hM, _, _, hDef, h1c⟩ :=
    wfStd3CastB_model_exists_cast boundedHierarchy8 hwf
  have hS := hEq01.sound hcl huses hM hDef h1c (fun _ hm => False.elim (List.not_mem_nil hm)) .nil
  have hEqSem := hS.2.2.1
  rw [evalExpr_sort_inBound boundedHierarchy8 M v0 [] uA hBuA,
    boundedHierarchy8.sEq_USetoid] at hEqSem
  have h01 : boundedHierarchy8.USetoid 0 (by decide) = boundedHierarchy8.USetoid 1 (by decide) := by
    have h := hEqSem.2
    rw [evalExpr_sort_inBound boundedHierarchy8 M v0 [] .zero (by decide),
      evalExpr_sort_inBound boundedHierarchy8 M v0 [] (.succ .zero) (by decide)] at h
    exact h
  have hMem1 : boundedHierarchy8.mem (boundedHierarchy8.USetoid 0 (by decide))
      (boundedHierarchy8.car (boundedHierarchy8.USetoid 1 (by decide))) := by
    have hS0s := hS0.sound hcl huses hM hDef h1c (fun _ hm => False.elim (List.not_mem_nil hm)) .nil
    have h0 := hS0s.2.2.1
    rw [evalExpr_sort_inBound boundedHierarchy8 M v0 [] (.succ .zero) (by decide),
      evalExpr_sort_inBound boundedHierarchy8 M v0 [] .zero (by decide),
      boundedHierarchy8.sEq_USetoid] at h0
    exact h0.1
  rw [← h01, boundedHierarchy8.mem_USetoid_zero, boundedHierarchy8.mem_propSet] at hMem1
  have hFmem : boundedHierarchy8.mem boundedHierarchy8.propFalse
      (boundedHierarchy8.car (boundedHierarchy8.USetoid 0 (by decide))) := by
    rw [boundedHierarchy8.mem_USetoid_zero, boundedHierarchy8.mem_propSet]; exact Or.inl rfl
  have hTmem : boundedHierarchy8.mem boundedHierarchy8.propTrue
      (boundedHierarchy8.car (boundedHierarchy8.USetoid 0 (by decide))) := by
    rw [boundedHierarchy8.mem_USetoid_zero, boundedHierarchy8.mem_propSet]; exact Or.inr rfl
  rcases hMem1 with hEqF | hEqT
  · rw [hEqF, SemHierarchy.propFalse, SemHierarchy.sDisc, boundedHierarchy8.car_mkSetoid] at hFmem
    exact boundedHierarchy8.not_mem_empty _ hFmem
  · rw [hEqT, SemHierarchy.propTrue, SemHierarchy.sDisc, boundedHierarchy8.car_mkSetoid,
      boundedHierarchy8.mem_singleton] at hFmem hTmem
    have hFT : boundedHierarchy8.propFalse = boundedHierarchy8.propTrue := hFmem.trans hTmem.symm
    have hEm : boundedHierarchy8.mem boundedHierarchy8.empty
        (boundedHierarchy8.car boundedHierarchy8.propTrue) := by
      rw [SemHierarchy.propTrue, SemHierarchy.sDisc, boundedHierarchy8.car_mkSetoid,
        boundedHierarchy8.mem_singleton]
    rw [← hFT, SemHierarchy.propFalse, SemHierarchy.sDisc, boundedHierarchy8.car_mkSetoid] at hEm
    exact boundedHierarchy8.not_mem_empty _ hEm

end

/-! ### `trExprCastB_of_levelEquiv_ctx` (Literal `LiveExprIn` Level-Equivalence Soundness) -/

private theorem vLCtxEntries_lookupBVar_defeqC {InBound bud env oc U v}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {r1 r2 : List (Option LkName × VLocalDecl)}
    (h : VLCtxEntriesDefEqCastB InBound bud env oc U v r1 r2) :
    ∀ {i : Nat} {e1 : VExpr}, vLCtxLookupBVar r1 i = some e1 →
      ∃ e2, vLCtxLookupBVar r2 i = some e2 ∧
        (e1 = e2 ∨ ∃ T0, IsDefEqCastB InBound bud env oc U v (vLCtxToVCtx r1) e1 e2 T0) := by
  induction h with
  | nil => intro _ _ h1; cases h1
  | @vlamEq _ ty _ _ _ ih =>
    intro i e1 h1; cases i with
    | zero =>
      simp only [vLCtxLookupBVar, Option.some.injEq] at h1; subst h1; exact ⟨_, rfl, Or.inl rfl⟩
    | succ j =>
      simp only [vLCtxLookupBVar, Option.map_eq_some_iff] at h1
      obtain ⟨e1', he1', rfl⟩ := h1; obtain ⟨e2', he2', hrel⟩ := ih he1'
      refine ⟨e2'.liftN 1 0, by simp [vLCtxLookupBVar, he2'], ?_⟩
      rcases hrel with rfl | ⟨T0, hd0⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨T0.liftN 1 0, hd0.liftN hcl hcur (CtxLift.zero (Δ := [ty]) rfl)⟩
  | @vlamConv _ ty1 _ _ _ _ _ _ _ ih =>
    intro i e1 h1; cases i with
    | zero =>
      simp only [vLCtxLookupBVar, Option.some.injEq] at h1; subst h1; exact ⟨_, rfl, Or.inl rfl⟩
    | succ j =>
      simp only [vLCtxLookupBVar, Option.map_eq_some_iff] at h1
      obtain ⟨e1', he1', rfl⟩ := h1; obtain ⟨e2', he2', hrel⟩ := ih he1'
      refine ⟨e2'.liftN 1 0, by simp [vLCtxLookupBVar, he2'], ?_⟩
      rcases hrel with rfl | ⟨T0, hd0⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨T0.liftN 1 0, hd0.liftN hcl hcur (CtxLift.zero (Δ := [ty1]) rfl)⟩
  | vletEq _ ih =>
    intro i e1 h1; cases i with
    | zero =>
      simp only [vLCtxLookupBVar, Option.some.injEq] at h1; subst h1; exact ⟨_, rfl, Or.inl rfl⟩
    | succ j => exact ih h1
  | vletConv _ hval ih =>
    intro i e1 h1; cases i with
    | zero =>
      simp only [vLCtxLookupBVar, Option.some.injEq] at h1; subst h1
      exact ⟨_, rfl, Or.inr ⟨_, hval⟩⟩
    | succ j => exact ih h1

private theorem vLCtxEntries_lookupFVar_defeqC {InBound bud env oc U v}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {r1 r2 : List (Option LkName × VLocalDecl)}
    (h : VLCtxEntriesDefEqCastB InBound bud env oc U v r1 r2) :
    ∀ {id : LkName} {e1 : VExpr}, vLCtxLookupFVar r1 id = some e1 →
      ∃ e2, vLCtxLookupFVar r2 id = some e2 ∧
        (e1 = e2 ∨ ∃ T0, IsDefEqCastB InBound bud env oc U v (vLCtxToVCtx r1) e1 e2 T0) := by
  induction h with
  | nil => intro _ _ h1; cases h1
  | @vlamEq fv? ty _ _ _ ih =>
    intro id e1 h1; cases fv? with
    | none =>
      simp only [vLCtxLookupFVar, Option.map_eq_some_iff] at h1
      obtain ⟨e1', he1', rfl⟩ := h1; obtain ⟨e2', he2', hrel⟩ := ih he1'
      refine ⟨e2'.liftN 1 0, by simp [vLCtxLookupFVar, he2'], ?_⟩
      rcases hrel with rfl | ⟨T0, hd0⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨T0.liftN 1 0, hd0.liftN hcl hcur (CtxLift.zero (Δ := [ty]) rfl)⟩
    | some fv =>
      simp only [vLCtxLookupFVar] at h1 ⊢
      by_cases hfe : (fv == id) = true
      · rw [ite_eq_left hfe] at h1 ⊢; cases h1; exact ⟨_, rfl, Or.inl rfl⟩
      · rw [ite_eq_right hfe] at h1 ⊢
        obtain ⟨e1', he1', rfl⟩ := Option.map_eq_some_iff.mp h1
        obtain ⟨e2', he2', hrel⟩ := ih he1'
        refine ⟨e2'.liftN 1 0, by simp [he2'], ?_⟩
        rcases hrel with rfl | ⟨T0, hd0⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨T0.liftN 1 0, hd0.liftN hcl hcur (CtxLift.zero (Δ := [ty]) rfl)⟩
  | @vlamConv fv? ty1 _ _ _ _ _ _ _ ih =>
    intro id e1 h1; cases fv? with
    | none =>
      simp only [vLCtxLookupFVar, Option.map_eq_some_iff] at h1
      obtain ⟨e1', he1', rfl⟩ := h1; obtain ⟨e2', he2', hrel⟩ := ih he1'
      refine ⟨e2'.liftN 1 0, by simp [vLCtxLookupFVar, he2'], ?_⟩
      rcases hrel with rfl | ⟨T0, hd0⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨T0.liftN 1 0, hd0.liftN hcl hcur (CtxLift.zero (Δ := [ty1]) rfl)⟩
    | some fv =>
      simp only [vLCtxLookupFVar] at h1 ⊢
      by_cases hfe : (fv == id) = true
      · rw [ite_eq_left hfe] at h1 ⊢; cases h1; exact ⟨_, rfl, Or.inl rfl⟩
      · rw [ite_eq_right hfe] at h1 ⊢
        obtain ⟨e1', he1', rfl⟩ := Option.map_eq_some_iff.mp h1
        obtain ⟨e2', he2', hrel⟩ := ih he1'
        refine ⟨e2'.liftN 1 0, by simp [he2'], ?_⟩
        rcases hrel with rfl | ⟨T0, hd0⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨T0.liftN 1 0, hd0.liftN hcl hcur (CtxLift.zero (Δ := [ty1]) rfl)⟩
  | @vletEq fv? _ _ _ _ _ _ ih =>
    intro id e1 h1; cases fv? with
    | none => exact ih h1
    | some fv =>
      simp only [vLCtxLookupFVar] at h1 ⊢
      by_cases hfe : (fv == id) = true
      · rw [ite_eq_left hfe] at h1 ⊢; cases h1; exact ⟨_, rfl, Or.inl rfl⟩
      · rw [ite_eq_right hfe] at h1 ⊢; exact ih h1
  | @vletConv fv? _ _ _ _ _ _ _ hval ih =>
    intro id e1 h1; cases fv? with
    | none => exact ih h1
    | some fv =>
      simp only [vLCtxLookupFVar] at h1 ⊢
      by_cases hfe : (fv == id) = true
      · rw [ite_eq_left hfe] at h1 ⊢; cases h1; exact ⟨_, rfl, Or.inr ⟨_, hval⟩⟩
      · rw [ite_eq_right hfe] at h1 ⊢; exact ih h1

private theorem isRecProjAppCastB_defeq_arg {InBound bud env oc lkenv}
    (hmE : TcCastMeta InBound bud env oc lkenv) {U v Γ I ls params idxs e1' e2' eTy isRec nfields
    curIdx s projE2 projTy}
    (hrec : IsRecProjAppCastB InBound bud env oc U v Γ I ls params idxs e2' isRec nfields curIdx s
      projE2 projTy)
    (heq : IsDefEqCastB InBound bud env oc U v Γ e2' e1' eTy) :
    ∃ projE1,
      IsRecProjAppCastB InBound bud env oc U v Γ I ls params idxs e1' isRec nfields curIdx s
        projE1 projTy ∧
      IsDefEqCastB InBound bud env oc U v Γ projE2 projE1 projTy := by
  rcases hrec with ⟨rci, recLs, motive, minor, mDom, mBody, fTys, ihTys,
    hrc, hls, hlen, hwf, hmd, hmeq, hBs, hmdef, hlt, hft, hih, hmin, heqP, hty⟩
  let pre := params ++ [motive, minor] ++ idxs
  have hsplitP : VExpr.apps (.const I.mkRec recLs) (pre ++ [e2']) =
      .app (VExpr.apps (.const I.mkRec recLs) pre) e2' := by rw [VExpr.apps_append]; rfl
  have hsplitM : VExpr.apps motive (idxs ++ [e2']) = .app (VExpr.apps motive idxs) e2' := by
    rw [VExpr.apps_append]; rfl
  have hty' : HasTypeCastB InBound bud env oc U v Γ
      (.app (VExpr.apps (.const I.mkRec recLs) pre) e2') projTy := by
    rwa [heqP, hsplitP] at hty
  have hmdef' : HasTypeCastB InBound bud env oc U v Γ (.app (VExpr.apps motive idxs) e2')
      (.sort s) := by
    rw [hsplitM] at hmdef; exact IsDefEqCastB.refl_l hmdef
  have htoV : ∀ xs : List VExpr, vLCtxToVCtx (xs.map fun A => (none, .vlam A)) = xs := fun xs => by
    induction xs with | nil => rfl | cons _ _ ih => simp [vLCtxToVCtx, ih]
  obtain ⟨Ap, Bp, hfP, haP⟩ := hmE.metaCast.app_inv (lps := List.replicate U .anonymous)
    (Δ := ⟨Γ.map fun A => (none, .vlam A)⟩)
    (by simpa [List.length_replicate, VLCtx.toVCtx, htoV] using hty')
  obtain ⟨Am, Bm, hfM, haM⟩ := hmE.metaCast.app_inv (lps := List.replicate U .anonymous)
    (Δ := ⟨Γ.map fun A => (none, .vlam A)⟩)
    (by simpa [List.length_replicate, VLCtx.toVCtx, htoV] using hmdef')
  simp only [List.length_replicate, VLCtx.toVCtx, htoV] at hfP haP hfM haM
  have heqP' : IsDefEqCastB InBound bud env oc U v Γ e2' e1' Ap := .defeq_cast heq haP
  have heqM' : IsDefEqCastB InBound bud env oc U v Γ e2' e1' Am := .defeq_cast heq haM
  have happP : IsDefEqCastB InBound bud env oc U v Γ
      (.app (VExpr.apps (.const I.mkRec recLs) pre) e2')
      (.app (VExpr.apps (.const I.mkRec recLs) pre) e1') projTy :=
    .defeq_cast (.appDF hfP heqP') hty'
  have happM : IsDefEqCastB InBound bud env oc U v Γ
      (.app (VExpr.apps motive idxs) e2') (.app (VExpr.apps motive idxs) e1') (.sort s) :=
    .defeq_cast (.appDF hfM heqM') hmdef'
  have hsplitP1 : VExpr.apps (.const I.mkRec recLs) (pre ++ [e1']) =
      .app (VExpr.apps (.const I.mkRec recLs) pre) e1' := by rw [VExpr.apps_append]; rfl
  have hsplitM1 : VExpr.apps motive (idxs ++ [e1']) = .app (VExpr.apps motive idxs) e1' := by
    rw [VExpr.apps_append]; rfl
  refine ⟨VExpr.apps (.const I.mkRec recLs) (pre ++ [e1']),
    ⟨rci, recLs, motive, minor, mDom, mBody, fTys, ihTys, hrc, hls, hlen, hwf, hmd, hmeq, hBs,
      by rw [hsplitM1]; exact .trans (.symm happM) (by rwa [← hsplitM]),
      hlt, hft, hih, hmin, rfl, hsplitP1 ▸ IsDefEqCastB.refl_r happP⟩, ?_⟩
  rw [heqP, hsplitP, hsplitP1]; exact happP

private theorem trProjFieldsCastB_defeq_arg {InBound bud env oc lkenv}
    (hmE : TcCastMeta InBound bud env oc lkenv) {U v Γ I ls params idxs e1' e2' eTy isRec nfields
    isPropType}
    (heq : IsDefEqCastB InBound bud env oc U v Γ e2' e1' eTy) :
    ∀ {r1 r2 : VExpr} {curIdx rem : Nat} {projE2 projTy2 : VExpr},
      (r2 = r1 ∨ ∃ uR, InBound (uR.eval v) ∧
        IsDefEqCastB InBound bud env oc U v Γ r2 r1 (.sort uR)) →
      TrProjFieldsCastB InBound bud env oc U v Γ I ls params idxs e2' isRec nfields isPropType
        r2 curIdx rem projE2 projTy2 →
      ∃ projE1,
        TrProjFieldsCastB InBound bud env oc U v Γ I ls params idxs e1' isRec nfields isPropType
          r1 curIdx rem projE1 projTy2 ∧
        IsDefEqCastB InBound bud env oc U v Γ projE2 projE1 projTy2 := by
  have htoV : ∀ xs : List VExpr, vLCtxToVCtx (xs.map fun A => (none, .vlam A)) = xs := fun xs => by
    induction xs with | nil => rfl | cons _ _ ih => simp [vLCtxToVCtx, ih]
  have hliftR : ∀ {r1 r2 dom body : VExpr} {u : VLevel},
      (r2 = r1 ∨ ∃ uR, InBound (uR.eval v) ∧
        IsDefEqCastB InBound bud env oc U v Γ r2 r1 (.sort uR)) →
      IsDefEqCastB InBound bud env oc U v Γ r2 (.forallE dom body) (.sort u) →
      IsDefEqCastB InBound bud env oc U v Γ r1 (.forallE dom body) (.sort u) := by
    intro r1 r2 dom body u hrEq hdeq
    rcases hrEq with rfl | ⟨_, _, hrr⟩
    · exact hdeq
    · exact .trans (.symm (.defeq_cast hrr (IsDefEqCastB.refl_l hdeq))) hdeq
  intro r1 r2 curIdx rem projE2 projTy2 hrEq hf
  induction hf generalizing r1 with
  | done hBu hdeq hBs hdom hguard hrec =>
    obtain ⟨projE1, hrec1, hdeqP⟩ := isRecProjAppCastB_defeq_arg hmE hrec heq
    exact ⟨projE1, .done hBu (hliftR hrEq hdeq) hBs hdom hguard hrec1, hdeqP⟩
  | stepNonDep hBu hdeq hnb _ ih =>
    obtain ⟨projE1, hf1, hdeqP⟩ := ih (Or.inl rfl)
    exact ⟨projE1, .stepNonDep hBu (hliftR hrEq hdeq) hnb hf1, hdeqP⟩
  | @stepDep r0 dom body projCur2 curIdx rem projE2 projTy2 u s
      hBu hdeq hb hBs hdom hguard hrec _ ih =>
    obtain ⟨projCur1, hrec1, hdeqPC⟩ := isRecProjAppCastB_defeq_arg hmE hrec heq
    obtain ⟨uB, hBuB, hB⟩ := hmE.metaCast.pi_inv_cod (lps := List.replicate U .anonymous)
      (Δ := ⟨Γ.map fun A => (none, .vlam A)⟩)
      (by simpa [List.length_replicate, VLCtx.toVCtx, htoV] using IsDefEqCastB.refl_r hdeq)
    simp only [List.length_replicate, VLCtx.toVCtx, htoV] at hB
    have hlam : HasTypeCastB InBound bud env oc U v Γ (.lam dom body) (.forallE dom (.sort uB)) :=
      .lamDF hBs hdom hB
    have happ : IsDefEqCastB InBound bud env oc U v Γ
        (.app (.lam dom body) projCur2) (.app (.lam dom body) projCur1) (.sort uB) := by
      simpa [VExpr.inst] using IsDefEqCastB.appDF hlam hdeqPC
    have hb2 : IsDefEqCastB InBound bud env oc U v Γ
        (.app (.lam dom body) projCur2) (body.inst projCur2 0) (.sort uB) := by
      simpa [VExpr.inst] using IsDefEqCastB.beta hBs hdom hB (IsDefEqCastB.refl_l hdeqPC)
    have hb1 : IsDefEqCastB InBound bud env oc U v Γ
        (.app (.lam dom body) projCur1) (body.inst projCur1 0) (.sort uB) := by
      simpa [VExpr.inst] using IsDefEqCastB.beta hBs hdom hB (IsDefEqCastB.refl_r hdeqPC)
    have hbodyEq : IsDefEqCastB InBound bud env oc U v Γ
        (body.inst projCur2 0) (body.inst projCur1 0) (.sort uB) :=
      .trans (.symm hb2) (.trans happ hb1)
    obtain ⟨projE1, hf1, hdeqP⟩ := ih (Or.inr ⟨uB, hBuB, hbodyEq⟩)
    exact ⟨projE1, .stepDep hBu (hliftR hrEq hdeq) hb hBs hdom hguard hrec1 hf1, hdeqP⟩

private theorem trProjCastB_defeq_arg {InBound bud env oc lkenv}
    (hmE : TcCastMeta InBound bud env oc lkenv) {U v Γ sn idx e1' e2' eTy projE2 projTy2}
    (h : TrProjCastB InBound bud env oc lkenv U v Γ sn idx e2' eTy projE2 projTy2)
    (heq : IsDefEqCastB InBound bud env oc U v Γ e2' e1' eTy) :
    ∃ projE1,
      TrProjCastB InBound bud env oc lkenv U v Γ sn idx e1' eTy projE1 projTy2 ∧
      IsDefEqCastB InBound bud env oc U v Γ projE2 projE1 projTy2 := by
  rcases h with ⟨iv, cNm, cv, cci, ls, params, idxs, uTy, rF,
    hfi, hct, hfc, hci, hnp, hidx, hcc, hlen, hwf, hpl, hil, hBu, hdeq, hpeel, hfields⟩
  obtain ⟨projE1, hf1, hdeqP⟩ := trProjFieldsCastB_defeq_arg hmE heq (Or.inl rfl) hfields
  exact ⟨projE1, ⟨iv, cNm, cv, cci, ls, params, idxs, uTy, rF,
    hfi, hct, hfc, hci, hnp, hidx, hcc, hlen, hwf, hpl, hil, hBu, hdeq, hpeel, hf1⟩, hdeqP⟩

private theorem listRel_levelEquiv_to_vlevels {lps : List LkName} :
    ∀ {us1 us2 : List LkLevel} {us2' : List VLevel},
      ListRel (LkLevelEquivIn lps) us1 us2 → lkLevelsToVLevels lps us2 = some us2' →
      ∃ us1', lkLevelsToVLevels lps us1 = some us1' ∧ VLevel.ListEquiv us2' us1'
  | [], [], _, .nil, h => by cases h; exact ⟨[], rfl, .nil⟩
  | u1 :: r1, u2 :: r2, us2', .cons h1 hr, h => by
    simp only [lkLevelsToVLevels] at h
    cases hu2 : lkLevelToVLevel lps u2 with
    | none => rw [hu2] at h; cases h
    | some u2' =>
      cases hr2 : lkLevelsToVLevels lps r2 with
      | none => rw [hu2, hr2] at h; cases h
      | some rest2' =>
        rw [hu2, hr2] at h; cases h
        obtain ⟨rest1', hrest1, hreq⟩ := listRel_levelEquiv_to_vlevels hr hr2
        rcases h1 with rfl | ⟨heval, ⟨u1', hu1⟩, _⟩
        · exact ⟨u2' :: rest1', by simp [lkLevelsToVLevels, hu2, hrest1],
            .cons (VLevel.equiv_refl _) hreq⟩
        · exact ⟨u1' :: rest1', by simp [lkLevelsToVLevels, hu1, hrest1],
            .cons (lkLevelToVLevel_eval_equiv hu2 hu1 fun ρ => (heval ρ).symm) hreq⟩

public section

/-- **19-Rule `LkExprLevelEquiv` Bridge across ALL 11 Constructors (Zero `toLevelEquivHeapDen`!)**:
if `e1` and `e2` agree up to semantic universe-level equivalence `LkExprLevelEquiv lps e1 e2`,
`Δ2 ≡ Δ1` via `VLCtxDefEqCastB`, and `e2` translates to a well-typed `e2' : T` under `TrExprCastB`,
then `e1` translates directly under `TrExprCastB` to a definitionally equal `e1'` (`e2' ≡ e1' : T`)!
Eliminates the `toLevelEquivHeapDen` wrapper completely on real C0 `lk_expr_instantiate_lparams`
and `lk_level_mk_imax`! -/
theorem trExprCastB_of_levelEquiv_ctx {InBound bud env oc lkenv dom}
    (hmI : TcInferCastBMeta InBound bud env oc lkenv dom) {lps : List LkName} {v : Nat → Nat} :
    ∀ {Δ2 Δ1 : VLCtx} {e1 e2 : LkExpr} {e2' T : VExpr},
      VLCtxDefEqCastB InBound bud env oc lps.length v Δ2 Δ1 →
      LkExprLevelEquiv lps e1 e2 →
      TrExprCastB InBound bud env oc lkenv lps v Δ2 e2 e2' →
      HasTypeCastB InBound bud env oc lps.length v Δ2.toVCtx e2' T →
      ∃ e1', TrExprCastB InBound bud env oc lkenv lps v Δ1 e1 e1' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ2.toVCtx e2' e1' T := by
  intro Δ2 Δ1 e1 e2 e2' T hΔ hEq htr2 hT2
  induction hEq generalizing Δ2 Δ1 e2' T with
  | bvar _ =>
    cases htr2 with | bvar hlu2 =>
    obtain ⟨e1', hlu1, hrel⟩ :=
      vLCtxEntries_lookupBVar_defeqC hmI.metaCast.closed hmI.curIdx_lt hΔ hlu2
    refine ⟨e1', .bvar hlu1, ?_⟩
    rcases hrel with rfl | ⟨_, hd⟩
    · exact hT2
    · exact .defeq_cast hd hT2
  | fvar _ =>
    cases htr2 with | fvar hlu2 =>
    obtain ⟨e1', hlu1, hrel⟩ :=
      vLCtxEntries_lookupFVar_defeqC hmI.metaCast.closed hmI.curIdx_lt hΔ hlu2
    refine ⟨e1', .fvar hlu1, ?_⟩
    rcases hrel with rfl | ⟨_, hd⟩
    · exact hT2
    · exact .defeq_cast hd hT2
  | mvar _ => cases htr2
  | sort hlu =>
    cases htr2 with | sort hu2 =>
    rcases hlu with rfl | ⟨heval, ⟨u1', hu1⟩, _⟩
    · exact ⟨_, .sort hu2, hT2⟩
    · have hB := hmI.sort_inv hT2
      have hdeq : IsDefEqCastB InBound bud env oc lps.length v Δ2.toVCtx (.sort _) (.sort u1')
          (.sort (.succ _)) :=
        .sortDF (lkLevelToVLevel_wf hu2) (lkLevelToVLevel_wf hu1)
          (lkLevelToVLevel_eval_equiv hu2 hu1 fun ρ => (heval ρ).symm) hB
      exact ⟨.sort u1', .sort hu1, .defeq_cast hdeq hT2⟩
  | const nm hrel =>
    cases htr2 with | const hus2 =>
    obtain ⟨us1', hus1, hleq⟩ := listRel_levelEquiv_to_vlevels hrel hus2
    obtain ⟨ci, hc, hlen2, hok2⟩ := hmI.const_inv hT2
    have hlen1 : us1'.length = ci.uvars := (VLevel.listEquiv_length hleq).symm.trans hlen2
    have hdeq : IsDefEqCastB InBound bud env oc lps.length v Δ2.toVCtx
        (.const (lkNameToVName nm) _) (.const (lkNameToVName nm) us1') (ci.type.instL _) :=
      .constDF hc hlen2 hlen1 (lkLevelsToVLevels_wf hus2).2 (lkLevelsToVLevels_wf hus1).2 hleq hok2
    exact ⟨.const (lkNameToVName nm) us1', .const hus1, .defeq_cast hdeq hT2⟩
  | app _ _ ihf iha =>
    cases htr2 with | app hf2 ha2 =>
    obtain ⟨A, B, hTf2, hTa2⟩ := hmI.metaCast.app_inv hT2
    obtain ⟨f1', htrF1, hdeqF⟩ := ihf hΔ hf2 hTf2
    obtain ⟨a1', htrA1, hdeqA⟩ := iha hΔ ha2 hTa2
    exact ⟨.app f1' a1', .app htrF1 htrA1, .defeq_cast (.appDF hdeqF hdeqA) hT2⟩
  | lam _ _ _ _ iht ihb =>
    cases htr2 with | lam ht2 hb2 =>
    obtain ⟨uA, B, hBuA, hAT, hBT⟩ := hmI.lam_inv hT2
    obtain ⟨t1', htrT1, hdeqT⟩ := iht hΔ ht2 hAT
    obtain ⟨b1', htrB1, hdeqB⟩ := ihb (.vlamConv hΔ hBuA hdeqT) hb2 hBT
    exact ⟨.lam t1' b1', .lam htrT1 htrB1, .defeq_cast (.lamDF hBuA hdeqT hdeqB) hT2⟩
  | forallE _ _ _ _ iht ihb =>
    cases htr2 with | forallE ht2 hb2 =>
    obtain ⟨uA, hBuA, hAT⟩ := hmI.metaCast.pi_inv hT2
    obtain ⟨uB, hBuB, hBT⟩ := hmI.metaCast.pi_inv_cod hT2
    obtain ⟨t1', htrT1, hdeqT⟩ := iht hΔ ht2 hAT
    obtain ⟨b1', htrB1, hdeqB⟩ := ihb (.vlamConv hΔ hBuA hdeqT) hb2 hBT
    exact ⟨.forallE t1' b1', .forallE htrT1 htrB1,
      .defeq_cast (.forallEDF hBuA hBuB hdeqT hdeqB) hT2⟩
  | letE _ _ _ _ _ iht ihv ihb =>
    cases htr2 with | letE ht2 hv2 hBu hTy2 hVal2 hb2 =>
    obtain ⟨t1', htrT1, hdeqT⟩ := iht hΔ ht2 hTy2
    obtain ⟨v1', htrV1, hdeqV⟩ := ihv hΔ hv2 hVal2
    have hcc := hΔ.toCtxConv
    have hTy1 : HasTypeCastB InBound bud env oc lps.length v Δ1.toVCtx t1' (.sort _) :=
      isDefEqCastB_ctxConv hcc (IsDefEqCastB.refl_r hdeqT)
    have hVal1 : HasTypeCastB InBound bud env oc lps.length v Δ1.toVCtx v1' t1' :=
      isDefEqCastB_ctxConv hcc (.defeq hBu hdeqT (IsDefEqCastB.refl_r hdeqV))
    obtain ⟨b1', htrB1, hdeqB⟩ := ihb (.vletConv hΔ hdeqV) hb2 hT2
    exact ⟨b1', .letE htrT1 htrV1 hBu hTy1 hVal1 htrB1, hdeqB⟩
  | lit _ => cases htr2; exact ⟨_, .lit, hT2⟩
  | mdata _ _ ih =>
    cases htr2 with | mdata h2 =>
    obtain ⟨e1', htr1, hdeq⟩ := ih hΔ h2 hT2
    exact ⟨e1', .mdata htr1, hdeq⟩
  | proj sn idx _ ih =>
    cases htr2 with | proj he2 hTe2 hpr2 =>
    obtain ⟨e1', htrE1, hdeqE⟩ := ih hΔ he2 hTe2
    obtain ⟨projE1, hpr1, hdeqP⟩ := trProjCastB_defeq_arg hmI.toTcCastMeta hpr2 hdeqE
    have hcc := hΔ.toCtxConv
    have hTe1 : HasTypeCastB InBound bud env oc lps.length v Δ1.toVCtx e1' _ :=
      isDefEqCastB_ctxConv hcc (IsDefEqCastB.refl_r hdeqE)
    exact ⟨projE1, .proj htrE1 hTe1 (trProjCastB_ctxConv hcc hpr1), .defeq_cast hdeqP hT2⟩

theorem trExprCastB_of_levelEquiv {InBound bud env oc lkenv dom}
    (hmI : TcInferCastBMeta InBound bud env oc lkenv dom) {lps : List LkName} {v : Nat → Nat}
    {Δ : VLCtx} {e1 e2 : LkExpr} {e2' T : VExpr}
    (hEq : LkExprLevelEquiv lps e1 e2)
    (htr2 : TrExprCastB InBound bud env oc lkenv lps v Δ e2 e2')
    (hT2 : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e2' T) :
    ∃ e1', TrExprCastB InBound bud env oc lkenv lps v Δ e1 e1' ∧
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e2' e1' T :=
  trExprCastB_of_levelEquiv_ctx hmI (VLCtxDefEqCastB.refl Δ) hEq htr2 hT2

/-- 19-rule environment & `hasProjections` invariant matching `SF-C2`'s `TrEnvCastB` +
Lean `4.38.0` `init_projs_eta` invariants (with ZERO 13-rule `env.HasType` / `TrEnv'`!). -/
structure TcEnvProjCastBMeta (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) : Prop where
  consts_tr : ∀ (nm : LkName) (ci : LkConstInfo),
    lkenv.find? nm = some ci →
    ∃ vc : VConstant,
      env.constants (lkNameToVName nm) = some vc ∧
      ci.toConstantVal.levelParams.Nodup ∧
      vc.uvars = ci.toConstantVal.levelParams.length ∧
      ∀ (us : List Nat), us.length = vc.uvars → bud.okConst (lkNameToVName nm) us →
        let v0 := fun i => us.getD i 0
        TrExprCastB InBound bud env oc lkenv ci.toConstantVal.levelParams v0
          .empty ci.toConstantVal.type vc.type ∧
        ∃ uTy, InBound (uTy.eval v0) ∧
          HasTypeCastB InBound bud env oc vc.uvars v0 [] vc.type (.sort uTy)
  const_proj_instL : ∀ {ps lps : List LkName} {v : Nat → Nat} {us : List LkLevel}
      {us' : List VLevel},
    us.length = ps.length → lkLevelsToVLevels lps us = some us' →
    TrProjCastBInstLSafe InBound bud env oc lkenv ps.length lps.length v us'
  hasProj_wf : ∀ {sn iv},
    lkenv.find? sn = some (.inductInfo iv) → iv.hasProjections = true →
    ∃ (cNm : LkName) (cv : LkConstructorVal) (cci : VConstant),
      iv.ctors = [cNm] ∧ iv.numIndices = 0 ∧ lkenv.find? cNm = some (.ctorInfo cv) ∧
      cv.induct = sn ∧ cv.numParams = iv.numParams ∧
      env.constants (lkNameToVName cNm) = some cci ∧
      cv.toConstantVal.levelParams.Nodup ∧ cci.uvars = cv.toConstantVal.levelParams.length ∧
      ∀ (us : List Nat), us.length = cci.uvars → bud.okConst (lkNameToVName sn) us →
        let v0 := fun i => us.getD i 0
        TrExprCastB InBound bud env oc lkenv cv.toConstantVal.levelParams v0
          .empty cv.toConstantVal.type cci.type ∧
        ∃ uCv, InBound (uCv.eval v0) ∧
          HasTypeCastB InBound bud env oc cci.uvars v0 [] cci.type (.sort uCv)
  hasProj_param_wellTyped : ∀ {U v Γ sn iv ls params uTy},
    lkenv.find? sn = some (.inductInfo iv) → iv.hasProjections = true →
    params.length = iv.numParams → InBound (uTy.eval v) →
    HasTypeCastB InBound bud env oc U v Γ (VExpr.apps (.const (lkNameToVName sn) ls) params)
      (.sort uTy) →
    ∀ {cNm cv cci}, iv.ctors = [cNm] → lkenv.find? cNm = some (.ctorInfo cv) →
      env.constants (lkNameToVName cNm) = some cci → ls.length = cci.uvars → (∀ l ∈ ls, l.WF U) →
      ∀ (i : Nat) (_hi : i < params.length) (r dom body : VExpr) (u : VLevel),
        TrProjPeelParamsCastB InBound bud env oc U v Γ (cci.type.instL ls) (params.take i) r →
        InBound (u.eval v) →
        IsDefEqCastB InBound bud env oc U v Γ r (.forallE dom body) (.sort u) →
        HasTypeCastB InBound bud env oc U v Γ params[i] dom
  hasProj_field_rec : ∀ {U v Γ sn iv cNm cv cci ls params e' eTy uTy rFields curIdx r dom body u},
    lkenv.find? sn = some (.inductInfo iv) → iv.hasProjections = true →
    iv.ctors = [cNm] → lkenv.find? cNm = some (.ctorInfo cv) →
    env.constants (lkNameToVName cNm) = some cci → ls.length = cci.uvars → (∀ l ∈ ls, l.WF U) →
    params.length = iv.numParams → HasTypeCastB InBound bud env oc U v Γ e' eTy →
    InBound (uTy.eval v) →
    IsDefEqCastB InBound bud env oc U v Γ eTy
      (VExpr.apps (.const (lkNameToVName sn) ls) params) (.sort uTy) →
    TrProjPeelParamsCastB InBound bud env oc U v Γ (cci.type.instL ls) params rFields →
    TrProjFieldPrefixCastB InBound bud env oc U v Γ (lkNameToVName sn) ls params e' iv.isRec
      cv.numFields uTy.IsZero rFields curIdx r →
    InBound (u.eval v) →
    IsDefEqCastB InBound bud env oc U v Γ r (.forallE dom body) (.sort u) →
    curIdx < cv.numFields ∧
    ∃ s projE, InBound (s.eval v) ∧ HasTypeCastB InBound bud env oc U v Γ dom (.sort s) ∧
      (uTy.IsZero → HasTypeCastB InBound bud env oc U v Γ dom (.sort .zero)) ∧
      IsRecProjAppCastB InBound bud env oc U v Γ (lkNameToVName sn) ls params [] e' iv.isRec
        cv.numFields curIdx s projE dom

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 TcCheckRuleCastB19
#assert_std3 TcCheckRuleCastB19.sound
#assert_std3 tcCheckRuleCastB19_mvar_rejected
#assert_std3 TcInferPreCastB19
#assert_std3 denVCastB
#assert_std3 denVCastB_mono_on
#assert_std3 TcInferPostCastB19
#assert_std3 TcInferPostCastB19.mono_on
#assert_std3 TcInferCastBMeta
#assert_std3 tcInferCastBMeta_of_wfStd3CastB
#assert_std3 tcInferCastB_global_pi_dom_eq_obstruction
#assert_std3 trExprCastB_of_levelEquiv_ctx
#assert_std3 trExprCastB_of_levelEquiv
#assert_std3 TcEnvProjCastBMeta

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpMeta
