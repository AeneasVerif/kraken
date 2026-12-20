/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWhnf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpAll
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpAll
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDefEq
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpMeta
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDefEq
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `CtxWfCastB`-Guarded `DefEqStruct` / `DefEqDelta` / `Infer` Adapters & WP Lifts
(`SingleFile/UnivWaveDCtxWfDefEq`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `@[extern]`,
`0` `maxHeartbeats`, `<= std3`, `#assert_std3` on 100% of public declarations) `CtxWfCastB`-guarded
Wave-D (`SF-D5a` / `SF-D5b` / `SF-D4a`) meta adapters, pure-CIC constructors, and compiled WP lifts:

1. **`CtxWfCastB`-Guarded Meta Contracts (`ZERO` unguarded-`Γ` `→ False`!):**
   - `TcDefEqStructCastBMetaCoreWf`: extends `TcDefEqStructCastBMetaCore` with `CtxWfCastB`-guarded
     `tr_ctxConv_head` (all 10 non-`.proj` constructors including `.letE`), `CtxWfCastB`-guarded
     `strengthen_lc` (on `lkExprNoLetProj`, unconditionally inhabitable at `Sort 0..8` via
     `GEnvModel`), and `pi_spine_bound` (unconditional via `DEnvModel`).
   - `TcDefEqStructCastBMetaFullWf`: extends `TcDefEqStructCastBMetaCoreWf` with unrestricted
     `CtxWfCastB`-guarded `strengthen_lc_all` (all 10 non-`.proj` constructors including `.letE`,
     discharged from `CrMetaBaseWf` and in Regime B from `SemHierarchy (fun _ => True)`).
   - `TcInferCastBMetaWf`: fixes valuation `v` and replaces upstream `∀ v, pi_dom_eq` with
     `CtxWfCastB`-guarded `pi_dom_transfer : PiDomTransferCastBWf`.
2. **Direct Pure-CIC Constructors:**
   - From `SF-E5-MetaInd` (`SfMetaIndCore`, `SfMetaIndState`, `SfMetaIndState7`,
     `SfMetaIndWfMetaBundle` + `CrMetaBaseWf`) → `TcDefEqStructCastBMetaFullWf` +
     `TcDeltaCastMeta` + `TcInferCastBMetaWf`.
   - From `SF-E5-CicCrNorm` (`GEnvModel` + `DefEqsSynInvB` + `DEnvModel`) →
     `TcDefEqStructCastBMetaCoreWf` + `TcDeltaCastMeta` + `TcInferCastBMetaWf` (`Sort 0..8`,
     `<= std3`, `0` `OmegaInaccessible`!).
3. **Wave-D Compiled WP Lifts:**
   - **ALL `8/8` `SF-D5b` (`DefEqDelta`)** compiled WPs lifted directly from `SfMetaIndCore` /
     `SfMetaIndState7` (`tcLowerDefEqDeltaPartCastH_of_sfMetaIndCore` &
     `sfAssembly_tcLowerDefEqDeltaPart_of_sfMetaIndCore`).
   - **`9/10` `SF-D5a` (`DefEqStruct`)** compiled WPs lifted directly onto
     `TcDefEqStructCastBMetaCoreWf` + `hnoEta` (`isUnitLikeLoop_castB_wf_verbatim_noEta` + all 8
     `TcDefEqStructCastBMetaCore` WPs — ZERO unguarded `TcDefEqStructCastBMeta`!).
-/

set_option autoImplicit false
set_option framecalc.check true

open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfDefEq

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase hiding lkExprLC
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpInst
  hiding LkLiveObjAtH lkLiveObjAtH_one lkLiveObjAtH_of_expr lkLiveObjAtH_of_name
    lkLiveObjAtH_mono_on lkLiveObjAtH_mono SameAppHeadH
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase (SfUnifiedTcCfg)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
  (lkExprNoLetProj TrExprCastB trExprCastB_eq_of_noProj)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpMeta (TcInferCastBMeta)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpLower
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpEta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpStruct
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpUnit
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWhnfBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWhnf

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivWaveDCtxWfDefEq leaked arch imports: {arch.toList}"

local macro "ecallD1" hext:ident h:term : tactic =>
  `(tactic| (refine cExt $hext ($h) (by decide)))

private theorem vLCtxToVCtx_append_wd (r1 r2 : List (Option LkName × VLocalDecl)) :
    vLCtxToVCtx (r1 ++ r2) = vLCtxToVCtx r1 ++ vLCtxToVCtx r2 := by
  induction r1 with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨fv?, d⟩
    cases d with
    | vlam A => simp [vLCtxToVCtx, ih]
    | vlet _ _ => exact ih

private theorem vLCtxLookupBVar_lam_ty_indep_wd :
    ∀ (pre : List (Option LkName × VLocalDecl)) (fv? : Option LkName) (A1 A2 : VExpr)
      (tail : List (Option LkName × VLocalDecl)) (i : Nat),
      vLCtxLookupBVar (pre ++ (fv?, .vlam A1) :: tail) i =
        vLCtxLookupBVar (pre ++ (fv?, .vlam A2) :: tail) i
  | [], _, _, _, _, 0 => rfl
  | [], _, _, _, _, _ + 1 => rfl
  | (_, .vlam _) :: _, _, _, _, _, 0 => rfl
  | (_, .vlam _) :: pre, fv?, A1, A2, tail, j + 1 => by
    simp only [List.cons_append, vLCtxLookupBVar]
    rw [vLCtxLookupBVar_lam_ty_indep_wd pre fv? A1 A2 tail j]
  | (_, .vlet _ _) :: _, _, _, _, _, 0 => rfl
  | (_, .vlet _ _) :: pre, fv?, A1, A2, tail, j + 1 =>
    vLCtxLookupBVar_lam_ty_indep_wd pre fv? A1 A2 tail j

private theorem vLCtxLookupFVar_lam_ty_indep_wd :
    ∀ (pre : List (Option LkName × VLocalDecl)) (fv? : Option LkName) (A1 A2 : VExpr)
      (tail : List (Option LkName × VLocalDecl)) (id : LkName),
      vLCtxLookupFVar (pre ++ (fv?, .vlam A1) :: tail) id =
        vLCtxLookupFVar (pre ++ (fv?, .vlam A2) :: tail) id
  | [], none, _, _, _, _ => rfl
  | [], some _, _, _, _, _ => rfl
  | (none, .vlam _) :: pre, fv?, A1, A2, tail, id => by
    simp only [List.cons_append, vLCtxLookupFVar]
    rw [vLCtxLookupFVar_lam_ty_indep_wd pre fv? A1 A2 tail id]
  | (some _, .vlam _) :: pre, fv?, A1, A2, tail, id => by
    simp only [List.cons_append, vLCtxLookupFVar]
    rw [vLCtxLookupFVar_lam_ty_indep_wd pre fv? A1 A2 tail id]
  | (none, .vlet _ _) :: pre, fv?, A1, A2, tail, id =>
    vLCtxLookupFVar_lam_ty_indep_wd pre fv? A1 A2 tail id
  | (some _, .vlet _ _) :: pre, fv?, A1, A2, tail, id => by
    simp only [List.cons_append, vLCtxLookupFVar]
    rw [vLCtxLookupFVar_lam_ty_indep_wd pre fv? A1 A2 tail id]

public section

/-! ## 1. `CtxWfCastB`-Guarded `DefEqStruct` & `Infer` Meta Contracts -/

/-- **`CtxWfCastB`-Guarded Wave-D Structural Metatheory (`TcDefEqStructCastBMetaCoreWf`):**
extends `TcDefEqStructCastBMetaCore` with:
- `tr_ctxConv_head` guarded by `CtxWfCastB ... Δ.toVCtx` (all 10 non-`.proj` constructors
  including `.letE`, discharged directly from `CastBTypeTo13Wf`!),
- `strengthen_lc` guarded by `CtxWfCastB ... (A :: Δ.toVCtx)` on `lkExprNoLetProj` (works even for
  uninhabited `A`, unconditionally inhabitable at `Sort 0..8` via `GEnvModel` with `0` CR hyps!),
- `pi_spine_bound` (unconditional via `DEnvModel`). -/
structure TcDefEqStructCastBMetaCoreWf (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) : Prop extends TcDefEqStructCastBMetaCore InBound bud env oc lkenv v where
  tr_ctxConv_head : ∀ {lps : List LkName} {Δ : VLCtx} {fid A1 A2 u e e' T},
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx →
    InBound (u.eval v) →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx A1 A2 (.sort u) →
    TrExprS env lkenv lps (Δ.pushLam (some fid) A1) e e' →
    HasTypeCastB InBound bud env oc lps.length v (A1 :: Δ.toVCtx) e' T →
    ∃ e2', TrExprS env lkenv lps (Δ.pushLam (some fid) A2) e e2' ∧
      IsDefEqCastB InBound bud env oc lps.length v (A2 :: Δ.toVCtx) e' e2' T
  strengthen_lc : ∀ {lps : List LkName} {Δ : VLCtx} {A e e' T},
    CtxWfCastB InBound bud env oc lps.length v (A :: Δ.toVCtx) →
    lkExprNoLetProj e →
    lkExprLC e →
    TrExprS env lkenv lps (Δ.pushLam none A) e e' →
    HasTypeCastB InBound bud env oc lps.length v (A :: Δ.toVCtx) e' T →
    ∃ e0' T0, TrExprS env lkenv lps Δ e e0' ∧
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e0' T0 ∧
      IsDefEqCastB InBound bud env oc lps.length v (A :: Δ.toVCtx) e' (e0'.liftN 1 0) T
  pi_spine_bound : ∀ {U Γ T w},
    InBound (w.eval v) → HasTypeCastB InBound bud env oc U v Γ T (.sort w) →
    ∃ d : Nat, PiSpineBoundCastB InBound bud env oc U v d Γ T

/-- **Full `CtxWfCastB`-Guarded Structural Metatheory (`TcDefEqStructCastBMetaFullWf`):**
extends `TcDefEqStructCastBMetaCoreWf` with unrestricted `CtxWfCastB`-guarded `strengthen_lc_all`
(covering `.letE` even under uninhabited binders, discharged from `CrMetaBaseWf` and in Regime B
from `SemHierarchy (fun _ => True)`), powering **100% verbatim `15/15 TcLowerDefEqInvH`**! -/
structure TcDefEqStructCastBMetaFullWf (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) : Prop extends TcDefEqStructCastBMetaCoreWf InBound bud env oc lkenv v where
  strengthen_lc_all : ∀ {lps : List LkName} {Δ : VLCtx} {A e e' T},
    CtxWfCastB InBound bud env oc lps.length v (A :: Δ.toVCtx) →
    lkExprLC e →
    TrExprS env lkenv lps (Δ.pushLam none A) e e' →
    HasTypeCastB InBound bud env oc lps.length v (A :: Δ.toVCtx) e' T →
    ∃ e0' T0, TrExprS env lkenv lps Δ e e0' ∧
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e0' T0 ∧
      IsDefEqCastB InBound bud env oc lps.length v (A :: Δ.toVCtx) e' (e0'.liftN 1 0) T

/-- **`CtxWfCastB`-Guarded `SF-D4a` Infer Metatheory (`TcInferCastBMetaWf`):**
fixes valuation `v` and replaces upstream `TcInferCastBMeta`'s unguarded `∀ v, pi_dom_eq` with
non-vacuous `CtxWfCastB`-guarded `PiDomTransferCastBWf`! -/
structure TcInferCastBMetaWf (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) : Prop extends TcCastMeta InBound bud env oc lkenv where
  const_inv : ∀ {U Γ c ls T},
    HasTypeCastB InBound bud env oc U v Γ (.const c ls) T →
    ∃ ci, env.constants c = some ci ∧ ls.length = ci.uvars ∧
      bud.okConst c (ls.map (VLevel.eval v))
  tr_defeq_castB : ∀ {lps Δ e e1 e2 T},
    TrExprCastB InBound bud env oc lkenv lps v Δ e e1 →
    TrExprCastB InBound bud env oc lkenv lps v Δ e e2 →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e1 T →
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e1 e2 T
  lam_inv : ∀ {U Γ A b T},
    HasTypeCastB InBound bud env oc U v Γ (.lam A b) T →
    ∃ uA B, InBound (uA.eval v) ∧
      HasTypeCastB InBound bud env oc U v Γ A (.sort uA) ∧
      HasTypeCastB InBound bud env oc U v (A :: Γ) b B
  pi_dom_transfer : PiDomTransferCastBWf InBound bud env oc v

/-! ## 2. `CtxWfCastB`-Guarded Context-Conversion & Strengthening Lemmas -/

/-- `CtxWfCastB`-guarded `tr_ctxConv_head` across ALL 10 non-`.proj` constructors (including
`.letE`!), consuming `CastBTypeTo13Wf` (**ZERO** unguarded `CastBTypeTo13`!). -/
theorem trExprS_ctxConv_head_of_noProj_wf {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {v : Nat → Nat}
    (hcl : env.Closed) (h13Wf : CastBTypeTo13Wf InBound bud env oc v)
    {lps : List LkName} {Δ : VLCtx} {fid : LkName} {A1 A2 : VExpr} {u : VLevel}
    {e : LkExpr} {e' T : VExpr}
    (hWf : CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx)
    (hnp : lkExprNoProj e) (hBu : InBound (u.eval v))
    (hdom : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx A1 A2 (.sort u))
    (htr : TrExprS env lkenv lps (Δ.pushLam (some fid) A1) e e')
    (hT : HasTypeCastB InBound bud env oc lps.length v (A1 :: Δ.toVCtx) e' T) :
    ∃ e2', TrExprS env lkenv lps (Δ.pushLam (some fid) A2) e e2' ∧
      IsDefEqCastB InBound bud env oc lps.length v (A2 :: Δ.toVCtx) e' e2' T := by
  have hdom13 : env.IsDefEq lps.length Δ.toVCtx A1 A2 (.sort u) := h13Wf hWf hBu hdom
  have haux : ∀ {Δ1 : VLCtx} {x : LkExpr} {x' : VExpr},
      TrExprS env lkenv lps Δ1 x x' → lkExprNoProj x →
      ∀ pre : List (Option LkName × VLocalDecl),
        Δ1 = ⟨pre ++ (some fid, .vlam A1) :: Δ.entries⟩ →
        TrExprS env lkenv lps ⟨pre ++ (some fid, .vlam A2) :: Δ.entries⟩ x x' := by
    intro Δ1 x x' hx; induction hx with
    | bvar hl =>
      intro _ pre hEq; subst hEq
      exact .bvar (by
        rw [VLCtx.lookupBVar, ← vLCtxLookupBVar_lam_ty_indep_wd pre (some fid) A1 A2 Δ.entries]
        exact hl)
    | fvar hl =>
      intro _ pre hEq; subst hEq
      exact .fvar (by
        rw [VLCtx.lookupFVar, ← vLCtxLookupFVar_lam_ty_indep_wd pre (some fid) A1 A2 Δ.entries]
        exact hl)
    | sort hu => intro _ _ _; exact .sort hu
    | const hus => intro _ _ _; exact .const hus
    | app _ _ ihf iha =>
      intro hn pre hEq; exact .app (ihf hn.1 pre hEq) (iha hn.2 pre hEq)
    | @lam _ _ _ _ _ ty' _ _ _ iht ihb =>
      intro hn pre hEq
      exact .lam (iht hn.1 pre hEq) (ihb hn.2 ((none, .vlam ty') :: pre) (by rw [hEq]; rfl))
    | @forallE _ _ _ _ _ ty' _ _ _ iht ihb =>
      intro hn pre hEq
      exact .forallE (iht hn.1 pre hEq) (ihb hn.2 ((none, .vlam ty') :: pre) (by rw [hEq]; rfl))
    | letE _ _ hTy hVal _ iht ihv ihb =>
      rename_i ty' val' _ u' _ _ _
      intro hn pre hEq; subst hEq
      have hTy' : env.HasType lps.length (vLCtxToVCtx (pre ++ (some fid, .vlam A2) :: Δ.entries))
          ty' (.sort u') := by
        rw [vLCtxToVCtx_append_wd]; dsimp only [vLCtxToVCtx]
        rw [VLCtx.toVCtx, vLCtxToVCtx_append_wd] at hTy; dsimp only [vLCtxToVCtx] at hTy
        exact isDefEq_ctxConv_prefix_noWf hcl hdom13 hTy
      have hVal' : env.HasType lps.length (vLCtxToVCtx (pre ++ (some fid, .vlam A2) :: Δ.entries))
          val' ty' := by
        rw [vLCtxToVCtx_append_wd]; dsimp only [vLCtxToVCtx]
        rw [VLCtx.toVCtx, vLCtxToVCtx_append_wd] at hVal; dsimp only [vLCtxToVCtx] at hVal
        exact isDefEq_ctxConv_prefix_noWf hcl hdom13 hVal
      exact .letE (iht hn.1 pre rfl) (ihv hn.2.1 pre rfl) hTy' hVal'
        (ihb hn.2.2 ((none, .vlet ty' val') :: pre) rfl)
    | lit => intro _ _ _; exact .lit
    | mdata _ ih => intro hn pre hEq; exact .mdata (ih hn pre hEq)
    | proj _ _ => intro hn _ _; exact False.elim hn
  exact ⟨e', haux htr hnp [] rfl, isDefEqCastB_ctxConv (.consConv (.refl _) hBu hdom) hT⟩

theorem trExprS_ctxConv_head_of_noMultiFieldStruct_wf {InBound : Nat → Prop} {bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} (hcl : env.Closed) (hnm : NoMultiFieldStruct lkenv)
    (h13Wf : CastBTypeTo13Wf InBound bud env oc v)
    {lps : List LkName} {Δ : VLCtx} {fid : LkName} {A1 A2 : VExpr} {u : VLevel}
    {e : LkExpr} {e' T : VExpr}
    (hWf : CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx)
    (hBu : InBound (u.eval v))
    (hdom : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx A1 A2 (.sort u))
    (htr : TrExprS env lkenv lps (Δ.pushLam (some fid) A1) e e')
    (hT : HasTypeCastB InBound bud env oc lps.length v (A1 :: Δ.toVCtx) e' T) :
    ∃ e2', TrExprS env lkenv lps (Δ.pushLam (some fid) A2) e e2' ∧
      IsDefEqCastB InBound bud env oc lps.length v (A2 :: Δ.toVCtx) e' e2' T :=
  trExprS_ctxConv_head_of_noProj_wf hcl h13Wf hWf (trExprS_noProj_of_noMultiFieldStruct hnm htr)
    hBu hdom htr hT

/-- Combine inhabited strengthening (`trExprS_strengthen_lc_of_inh`) with `CtxWfCastB`-guarded
`StrengthenLcUninhWf` across all `lkExprLC` expressions. -/
theorem strengthen_lc_of_uninhWf {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {v : Nat → Nat}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hUninhWf : StrengthenLcUninhWf InBound bud env oc lkenv v)
    {lps : List LkName} {Δ : VLCtx} {A : VExpr} {e : LkExpr} {e' T : VExpr}
    (hWf : CtxWfCastB InBound bud env oc lps.length v (A :: Δ.toVCtx))
    (hlc : lkExprLC e)
    (htr : TrExprS env lkenv lps (Δ.pushLam none A) e e')
    (hT : HasTypeCastB InBound bud env oc lps.length v (A :: Δ.toVCtx) e' T) :
    ∃ e0' T0, TrExprS env lkenv lps Δ e e0' ∧
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e0' T0 ∧
      IsDefEqCastB InBound bud env oc lps.length v (A :: Δ.toVCtx) e' (e0'.liftN 1 0) T := by
  by_cases hInh : lkExprNoLetProj e ∧ ∃ a, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a A
  · obtain ⟨hnlp, a, ha⟩ := hInh
    exact trExprS_strengthen_lc_of_inh hcl hcur hnlp hlc ha htr hT
  · exact hUninhWf hWf hlc hInh htr hT

/-! ## 3. Master Pure-CIC Constructors (`SfMetaIndCore`/`State7` + `CrMetaBaseWf` & `GEnvModel`) -/

/-- Uniform `TcDefEqStructCastBMetaCore` constructor directly from ANY `SfMetaIndCore` (works for
BOTH `SfMetaIndState` and `SfMetaIndState7`!). -/
theorem tcDefEqStructCastBMetaCore_of_sfMetaIndCore {InBound Hsem budSub bud env oc lkenv Msem v}
    (S : SfMetaIndCore InBound Hsem budSub bud env oc lkenv Msem)
    (hnm : NoMultiFieldStruct lkenv)
    (hnoEta : ∀ sn iv, lkenv.find? sn = some (.inductInfo iv) → iv.hasEta = false) :
    TcDefEqStructCastBMetaCore InBound bud env oc lkenv v where
  toTcCastMeta := tcCastMeta_of_sfMetaIndCore S
  const_inv := fun h => isDefEqCastB_const_inv S.hConst h
  lam_inv := fun h => isDefEqCastB_lam_inv S.hCl S.hLam S.hCur h
  tr_expr_coh := fun h1 h2 =>
    trExprSCohB_of_noProj (trExprS_noProj_of_noMultiFieldStruct hnm h1) h1 h2
  struct_eta_defeq := fun _ _ ⟨iv, hf, he⟩ => by rw [hnoEta _ _ hf] at he; cases he
  struct_eta_proj_typed := fun _ _ ⟨iv, hf, he⟩ => by rw [hnoEta _ _ hf] at he; cases he
  hasEta_ctor_arity_bound := fun _ ⟨iv, hf, he⟩ => by rw [hnoEta _ _ hf] at he; cases he
  unit_like_struct_sound := fun hf he => by rw [hnoEta _ _ hf] at he; cases he
  ctor_field_tele := fun hf he => by rw [hnoEta _ _ hf] at he; cases he

/-- Uniform `TcDeltaCastMeta` constructor directly from ANY `SfMetaIndCore` (works for BOTH
`SfMetaIndState` and `SfMetaIndState7`!). -/
theorem tcDeltaCastMeta_of_sfMetaIndCore {InBound Hsem budSub bud env oc lkenv Msem}
    (S : SfMetaIndCore InBound Hsem budSub bud env oc lkenv Msem)
    (hnm : NoMultiFieldStruct lkenv) :
    TcDeltaCastMeta InBound bud env oc lkenv where
  castMeta := tcCastMeta_of_sfMetaIndCore S
  const_inv := S.hConst
  proj_congr := fun h1 _ _ _ _ => by
    obtain ⟨iv, cNm, cv, _, _, _, _, _, _, hf, hct, hfc, _, _, hlt, _⟩ := h1
    have h0 := hnm _ iv cNm cv hf hct hfc
    omega

/-- Direct `TcDeltaCastMeta` from `SfMetaIndState7` (`Sort 0..8`, `<= std3`). -/
theorem tcDeltaCastMeta_of_sfMetaIndState7 {budSub bud env oc lkenv Msem}
    (S : SfMetaIndState7 budSub bud env oc lkenv Msem) (hnm : NoMultiFieldStruct lkenv) :
    TcDeltaCastMeta InBound8 bud env oc lkenv :=
  tcDeltaCastMeta_of_sfMetaIndCore S.toSfMetaIndCore hnm

/-- Direct `TcDeltaCastMeta` from `SfMetaIndWfMetaBundle`. -/
theorem tcDeltaCastMeta_of_wfMetaBundle {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundle InBound budSub bud env lkenv v Hsem Msem) :
    TcDeltaCastMeta InBound bud env (fun _ _ _ _ _ _ => False) lkenv :=
  tcDeltaCastMeta_of_noMultiFieldStruct_exact B.hIB B.htrEnv.wf_cast B.hPi B.hApp B.hConst B.hSort
    B.hnm

/-- **Direct `SF-E5-CicCrNorm` (`GEnvModel` + `DefEqsSynInvB` + `DEnvModel`) →
`TcDefEqStructCastBMetaCoreWf`** (works unconditionally at `Sort 0..8`, `<= std3`, ZERO
`OmegaInaccessible`, ZERO CR hypotheses!)! -/
theorem tcDefEqStructCastBMetaCoreWf_of_gEnvModel {InBound : Nat → Prop}
    (H : SemHierarchy InBound) {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {v : Nat → Nat}
    {Md : VName → List Nat → H.Val}
    (hCore : TcDefEqStructCastBMetaCore InBound bud env (fun _ _ _ _ _ _ => False) lkenv v)
    (hMd : DEnvModel H bud env Md)
    (hnm : NoMultiFieldStruct lkenv)
    (hvPos : ∀ i, 1 ≤ v i)
    (hM : ∀ U, ∃ M, GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env) :
    TcDefEqStructCastBMetaCoreWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v where
  toTcDefEqStructCastBMetaCore := hCore
  tr_ctxConv_head := fun hWf hBu hdom htr hT =>
    trExprS_ctxConv_head_of_noMultiFieldStruct_wf hCore.metaCast.closed hnm
      (castBTypeTo13Wf_of_gEnvModel H hCore.metaCast.closed hvPos hM hSyn) hWf hBu hdom htr hT
  strengthen_lc := fun hWf hnlp hlc htr hT =>
    strengthenLcUninhWf_noLetProj_of_gEnvModel H bud env v hCore.metaCast.closed hvPos hM hSyn
      hWf hnlp hlc htr hT
  pi_spine_bound := fun _ _ => pi_spine_bound_of_dEnvModel H hCore.metaCast.closed hMd

/-- **Direct `DEnvModel` + `CastBTypeTo13Wf` + `StrengthenLcUninhWf` →
`TcDefEqStructCastBMetaFullWf`**! -/
theorem tcDefEqStructCastBMetaFullWf_of_dEnvModel {InBound : Nat → Prop}
    (H : SemHierarchy InBound) {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {v : Nat → Nat}
    {Md : VName → List Nat → H.Val}
    (hCore : TcDefEqStructCastBMetaCore InBound bud env (fun _ _ _ _ _ _ => False) lkenv v)
    (hMd : DEnvModel H bud env Md)
    (hnm : NoMultiFieldStruct lkenv)
    (h13Wf : CastBTypeTo13Wf InBound bud env (fun _ _ _ _ _ _ => False) v)
    (hUninhWf : StrengthenLcUninhWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v) :
    TcDefEqStructCastBMetaFullWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v where
  toTcDefEqStructCastBMetaCore := hCore
  tr_ctxConv_head := fun hWf hBu hdom htr hT =>
    trExprS_ctxConv_head_of_noMultiFieldStruct_wf hCore.metaCast.closed hnm h13Wf hWf hBu hdom htr
      hT
  strengthen_lc := fun hWf _ hlc htr hT =>
    strengthen_lc_of_uninhWf hCore.metaCast.closed (fun hc => False.elim hc) hUninhWf hWf hlc htr
      hT
  pi_spine_bound := fun _ _ => pi_spine_bound_of_dEnvModel H hCore.metaCast.closed hMd
  strengthen_lc_all := fun hWf hlc htr hT =>
    strengthen_lc_of_uninhWf hCore.metaCast.closed (fun hc => False.elim hc) hUninhWf hWf hlc htr
      hT

/-- **Direct `SF-E5-CicCrNorm` (`GEnvModel` + `DefEqsSynInvB` + `DefEqsLamInvCastB`) →
`TcInferCastBMetaWf`**! -/
theorem tcInferCastBMetaWf_of_gEnvModel {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {v : Nat → Nat}
    (hmE : TcCastMeta InBound bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hConst : DefEqsConstInvB bud env)
    (hLam : DefEqsLamInvCastB InBound bud env (fun _ _ _ _ _ _ => False))
    (hnm : NoMultiFieldStruct lkenv)
    (hvPos : ∀ i, 1 ≤ v i)
    (hM : ∀ U, ∃ M, GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env) :
    TcInferCastBMetaWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v where
  toTcCastMeta := hmE
  const_inv := fun h => isDefEqCastB_const_inv hConst h
  tr_defeq_castB := fun h1 h2 hT => by
    have hnp := trExprCastB_noProj_of_noMultiFieldStruct hnm h1
    rw [trExprCastB_eq_of_noProj hnp h1 h2] at hT ⊢; exact hT
  lam_inv := fun h => isDefEqCastB_lam_inv hmE.metaCast.closed hLam (fun hc => False.elim hc) h
  pi_dom_transfer := piDomTransferCastBWf_of_gEnvModel H hmE.metaCast.closed hvPos hM hSyn

/-- **Uniform `SF-E5-MetaInd` (`SfMetaIndCore` + `CrMetaBaseWf`) → ALL THREE `DefEq`/`Infer`
Meta Bundles** (`TcDefEqStructCastBMetaFullWf` ∧ `TcDeltaCastMeta` ∧ `TcInferCastBMetaWf`),
working uniformly across BOTH `SfMetaIndState` AND `SfMetaIndState7`! -/
theorem tcDefEqStructCastBMetaFullWf_of_sfMetaIndCore {InBound Hsem budSub bud env lkenv Msem v}
    (S : SfMetaIndCore InBound Hsem budSub bud env (fun _ _ _ _ _ _ => False) lkenv Msem)
    (hnm : NoMultiFieldStruct lkenv)
    (hnoEta : ∀ sn iv, lkenv.find? sn = some (.inductInfo iv) → iv.hasEta = false)
    (C : CrMetaBaseWf InBound bud env v) :
    TcDefEqStructCastBMetaFullWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v ∧
    TcDeltaCastMeta InBound bud env (fun _ _ _ _ _ _ => False) lkenv ∧
    TcInferCastBMetaWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v := by
  have hCore := tcDefEqStructCastBMetaCore_of_sfMetaIndCore S hnm hnoEta (v := v)
  have hFull := tcDefEqStructCastBMetaFullWf_of_dEnvModel Hsem hCore S.hDModel hnm
    C.to_castBTypeTo13Wf (C.to_strengthenLcUninhWf hnm)
  have hDelta := tcDeltaCastMeta_of_sfMetaIndCore S hnm
  have hInfer : TcInferCastBMetaWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v :=
    { toTcCastMeta := tcCastMeta_of_sfMetaIndCore S
      const_inv := fun h => isDefEqCastB_const_inv S.hConst h
      tr_defeq_castB := fun h1 h2 hT => by
        have hnp := trExprCastB_noProj_of_noMultiFieldStruct hnm h1
        rw [trExprCastB_eq_of_noProj hnp h1 h2] at hT ⊢; exact hT
      lam_inv := fun h => isDefEqCastB_lam_inv S.hCl S.hLam (fun hc => False.elim hc) h
      pi_dom_transfer := C.to_piDomTransferWf }
  exact ⟨hFull, hDelta, hInfer⟩

/-- **Direct `SfMetaIndState7` + `CrMetaBaseWf` → `TcDefEqStructCastBMetaFullWf` +
`TcDeltaCastMeta` + `TcInferCastBMetaWf`** at `Sort 0..8` (`<= std3`, ZERO `OmegaInaccessible`)! -/
theorem tcDefEqStructCastBMetaFullWf_of_sfMetaIndState7 {budSub bud env lkenv Msem v}
    (S : SfMetaIndState7 budSub bud env (fun _ _ _ _ _ _ => False) lkenv Msem)
    (hnm : NoMultiFieldStruct lkenv)
    (hnoEta : ∀ sn iv, lkenv.find? sn = some (.inductInfo iv) → iv.hasEta = false)
    (C : CrMetaBaseWf InBound8 bud env v) :
    TcDefEqStructCastBMetaFullWf InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv v ∧
    TcDeltaCastMeta InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv ∧
    TcInferCastBMetaWf InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv v :=
  tcDefEqStructCastBMetaFullWf_of_sfMetaIndCore S.toSfMetaIndCore hnm hnoEta C

/-- **Direct `SfMetaIndWfMetaBundle` → `TcDefEqStructCastBMetaFullWf` + `TcDeltaCastMeta` +
`TcInferCastBMetaWf`**! -/
theorem tcDefEqStructCastBMetaFullWf_of_wfMetaBundle {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundle InBound budSub bud env lkenv v Hsem Msem) :
    TcDefEqStructCastBMetaFullWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v ∧
    TcDeltaCastMeta InBound bud env (fun _ _ _ _ _ _ => False) lkenv ∧
    TcInferCastBMetaWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v := by
  have hCore := B.to_structMetaCore
  have hFull := tcDefEqStructCastBMetaFullWf_of_dEnvModel Hsem hCore B.hDModel B.hnm B.h13Wf
    B.hUninhWf
  have hDelta := tcDeltaCastMeta_of_wfMetaBundle B
  have hInfer : TcInferCastBMetaWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v :=
    { toTcCastMeta := hCore.toTcCastMeta
      const_inv := fun h => isDefEqCastB_const_inv B.hConst h
      tr_defeq_castB := fun h1 h2 hT => by
        have hnp := trExprCastB_noProj_of_noMultiFieldStruct B.hnm h1
        rw [trExprCastB_eq_of_noProj hnp h1 h2] at hT ⊢; exact hT
      lam_inv := fun h =>
        isDefEqCastB_lam_inv B.htrEnv.wf_cast.closed B.hLam (fun hc => False.elim hc) h
      pi_dom_transfer := B.hSpineWf.pi_dom_transfer }
  exact ⟨hFull, hDelta, hInfer⟩

/-! ## 4. Wave-D Compiled `SF-D5b` (`DefEqDelta`) & `SF-D5a` (`9/10` `DefEqStruct`) WP Lifts -/

/-- **ALL `8/8` Compiled `SF-D5b` (`DefEqDelta`) WPs** directly from `SfMetaIndCore` (uniform
across `SfMetaIndState` & `SfMetaIndState7`, ZERO unguarded-`Γ` `→ False`!)! -/
theorem tcLowerDefEqDeltaPartCastH_of_sfMetaIndCore {Frame : Type}
    {InBound Hsem budSub bud env oc lkenv Msem v okV rt pool st tc invH Γext}
    (S : SfMetaIndCore InBound Hsem budSub bud env oc lkenv Msem)
    (hnm : NoMultiFieldStruct lkenv)
    (hs : TcLowerCicDeltaCastOpsH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (ho : TcDeltaLowerOpsCastH Frame rt pool st tc invH Γext) :
    TcLowerDefEqDeltaPartCastH Frame InBound bud env oc lkenv v okV rt tc invH Γext :=
  tcLowerDefEqDeltaPartCastH_of_lower (tcDeltaCastMeta_of_sfMetaIndCore S hnm) hs ho

/-- **Compiled `SfAssemblyInvH` `SF-D5b` (`DefEqDelta`) Lift** directly from `SfMetaIndCore` /
`SfMetaIndState7`! -/
theorem sfAssembly_tcLowerDefEqDeltaPart_of_sfMetaIndCore
    {InBound Hsem budSub bud env oc lkenv Msem v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γalg : Env)
    (S : SfMetaIndCore InBound Hsem budSub bud env oc lkenv Msem)
    (hnm : NoMultiFieldStruct lkenv)
    (hcic : TcLowerCicInvH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ) cfg.base.M
      (sfAssemblyExtEnv Ψ Γalg))
    (ha : SfAssemblyDeltaAlgExt cfg Ψ Γalg) :
    TcLowerDefEqDeltaPartCastH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.tc (SfAssemblyInvH cfg Ψ) (sfAssemblyExtEnv Ψ Γalg) :=
  sfAssembly_tcLowerDefEqDeltaPart_of_compiled cfg Ψ Γalg
    (tcDeltaCastMeta_of_sfMetaIndCore S hnm) hcic ha

private theorem unitAfterPi_noEta_wf {Frame InBound bud env oc lkenv v tc rt st pool envP invH
    fops Γext Γc}
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (hext : ExtSub Γext Γc) (henv0 : envP ≠ 0#64)
    (hnoEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = false)
    {H0 Hc : LkHeapMap} {S : BitVec 64 → Prop} {Fr : Frame} {k : Nat} {Δ ΔC : VLCtx}
    {lps : List LkName} {t sh sn cur ind : BitVec 64} {indE : LkExpr} {ty' : VExpr}
    {m1 : Mem 64} {Q : Post tExpB}
    (hfp0 : LiveFootprint H0 S) (hSsh : S sh)
    (hrest2 : ∀ H' S' Δ1 k' m', LiveFootprint H0 S' → S' sh → LkHeapLeOn S' H0 H' →
      invH H' Fr Δ1 lps k' m' →
      ∃ cur0 oldN R', (cell64 (tc + 8#64) cur0 ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
        ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
          invH H' Fr Δ lps k' m'')
    (hQ : ∀ ok res err H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps k m' →
      (ok = true → res = true → IsUnitLikeCastB InBound bud env oc lps.length v Δ.toVCtx ty') →
      Q (ok, res, err, ()) m')
    (htrCur : LctxHeadTrack invH tc Hc ΔC lps cur)
    (hbagC : FreshOwnedBagH H0 Hc S [ind, cur])
    (hm1 : invH Hc Fr ΔC lps k m1) (hdI : LiveExprIn Hc ind indE) :
    leanTcUnitAfterPi Γc rt tc st pool t sh sn ind Q m1 := by
  have hfpC := liveFootprint_mono_on hfp0 hbagC.1
  let Sc := HeapReach Hc (fun p => S p ∨ p = ind ∨ p = cur)
  have hfpSc : LiveFootprint Hc Sc :=
    liveFootprint_reach (hl.inv_noDangling hm1) fun p hp =>
      hp.elim (hfpC.2 p) fun h =>
        h.elim (· ▸ liveExprIn_liveObjAtH hdI) (· ▸ lctxHeadTrack_live htrCur)
  have hSSc : ∀ p, S p → Sc p := fun _ hp => TwoZoneReach.root (Or.inl hp)
  have hScCur : Sc cur := TwoZoneReach.root (Or.inr (Or.inr rfl))
  have hOwnSc : ∀ y ∈ [ind, cur], Sc y := fun y hy => by
    rcases List.mem_cons.mp hy with h | h1
    · rw [h]; exact TwoZoneReach.root (Or.inr (Or.inl rfl))
    · rw [List.mem_singleton.mp h1]; exact hScCur
  dsimp only [leanTcUnitAfterPi]
  refine fCollectAppArgsCastB hext hl hm1 hdI
    (fun m2 hm2 => by
      rw [ite_eq_left rfl]
      refine fFailCastB hext hl hm2 hfpSc (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun ec H1 m3 hbr1 hm3 => ?_
      dsimp only [leanTcUnitClean]
      ecallD1 hext hl.u64VecFree_ok H1 Fr Fr ΔC lps k 0#64 [] m3 _ (u64VecFrameF_nil fops Fr) hm3
        fun m4 hm4 => ?_
      have hbag1 := freshOwnedBagH_comp_borrow hSSc hOwnSc hbagC hbr1
      have htr1 := lctxHeadTrack_mono_on htrCur hfpSc.1 hScCur hbr1.1
      refine fDecBagHeadCastB hext hl hfp0 hbag1
        (fun y hy => by rw [List.mem_singleton.mp hy]; exact lctxHeadTrack_live htr1) hm4
        fun H2 m5 hle12 hbag2 hm5 =>
          fScopedLctxExitBagCastB hext hl hfp0 hfp0 hSsh hbag2.1
            (lctxHeadTrack_mono_on htr1 (heapClosed_reach H1 _)
              (TwoZoneReach.root (Or.inr ⟨cur, List.mem_cons_self, rfl⟩)) hle12)
            hbag2 (fun _ h => by cases h) hm5 hrest2 fun H3 m6 _ hbag3 hm6 =>
              hQ false false ec H3 m6 (freshOwnedBagH_to_borrow hbag3) hm6 fun hc => by cases hc)
    fun aData _ hd hdE _ aPtrs Fr1 m2 hhd0 _ _ hdHd _ _ _ _ hclInd hufA hm2 => ?_
  rw [ite_eq_right hhd0]
  have hClean : ∀ Hx curX Δf (res : Tup Val tExpB) m',
      LctxHeadTrack invH tc Hx Δf lps curX →
      FreshOwnedBagH H0 Hx S [ind, curX] → invH Hx Fr1 Δf lps k m' →
      (res.1 = true → res.2.1 = true →
        IsUnitLikeCastB InBound bud env oc lps.length v Δ.toVCtx ty') →
      leanTcUnitClean Γc rt tc sh sn ind aData Q res m' := by
    intro Hx curX Δf ⟨ok, res, err, ⟨⟩⟩ m' htrX hbagX hm' hres
    dsimp only [leanTcUnitClean]
    ecallD1 hext hl.u64VecFree_ok Hx Fr Fr1 Δf lps k aData aPtrs m' _ hufA hm' fun m1' hm1' => ?_
    exact fDecBagHeadCastB hext hl hfp0 hbagX
      (fun y hy => by rw [List.mem_singleton.mp hy]; exact lctxHeadTrack_live htrX) hm1'
      fun Hy m2' hleXY hbagY hm2' =>
        fScopedLctxExitBagCastB hext hl hfp0 hfp0 hSsh hbagY.1
          (lctxHeadTrack_mono_on htrX (heapClosed_reach Hx _)
            (TwoZoneReach.root (Or.inr ⟨curX, List.mem_cons_self, rfl⟩)) hleXY)
          hbagY (fun _ h => by cases h) hm2' hrest2 fun Hz m3' _ hbagZ hm3' =>
            hQ ok res err Hz m3' (freshOwnedBagH_to_borrow hbagZ) hm3' hres
  ecallD1 hext hl.tag_expr_ok Hc Fr1 ΔC lps k hd hdE m2 _ hm2 hdHd fun m3 hm3 => ?_; dsimp only
  by_cases hht : lkExprCtorTag hdE ≠ 4#32
  · rw [ite_eq_left hht]; exact hClean Hc cur ΔC _ m3 htrCur hbagC hm3 fun _ hc => by cases hc
  rw [ite_eq_right hht]
  have hConst : ∃ indNmN ls, hdE = .const indNmN ls := by
    cases hdE <;> simp [lkExprCtorTag] at hht; exact ⟨_, _, rfl⟩
  obtain ⟨indNmN, ls, rfl⟩ := hConst
  ecallD1 hext hl.ctorGet_ok Hc Fr1 ΔC lps k hd (.const indNmN ls) 0#32 m3 _ hm3 hdHd (Or.inl rfl)
    fun iNm m4 hm4 hclInm _ _ _ _ _ _ _ _ hiNm _ => ?_
  have hScHd : Sc hd := (hclInd Sc hfpSc.1 (TwoZoneReach.root (Or.inr (Or.inl rfl)))).1
  have hScInm : Sc iNm := hclInm Sc hfpSc.1 hScHd
  refine fTcHasEtaCastB hext hl hm4 hfpSc hScInm (hiNm rfl _ _ rfl) henv0
    (fun ec H1 mE hbr1 hmE =>
      hClean H1 cur ΔC _ mE (lctxHeadTrack_mono_on htrCur hfpSc.1 hScCur hbr1.1)
        (freshOwnedBagH_comp_borrow hSSc hOwnSc hbagC hbr1) hmE
        fun hc => by cases hc)
    fun hasE H1 m5 hbrC1 hm5 hhasE => ?_
  have hbag1 := freshOwnedBagH_comp_borrow hSSc hOwnSc hbagC hbrC1
  have htr1 := lctxHeadTrack_mono_on htrCur hfpSc.1 hScCur hbrC1.1
  cases hasE
  · simp only [↓reduceIte]; exact hClean H1 cur ΔC _ m5 htr1 hbag1 hm5 fun _ hc => by cases hc
  · obtain ⟨ivV, hivV, hEta⟩ := hhasE rfl
    rw [hnoEta _ _ hivV] at hEta; cases hEta

/-- **Compiled `SF-D5a` Field 1 (`isUnitLikeLoop_castB_wf_verbatim_noEta`)**:
100% verbatim discharge of `UnivTcFullCicCic3.TcLowerDefEqInvH.is_unit_like_loop_realizes`
directly from `TcDefEqStructCastBMetaCoreWf` + `hnoEta` (**ZERO** unguarded
`TcDefEqStructCastBMeta`, **ZERO** unguarded `tr_ctxConv_head`/`strengthen_lc`!)! -/
theorem isUnitLikeLoop_castB_wf_verbatim_noEta {Frame InBound bud env oc lkenv v tc rt st pool
    envP invH fops Γext Γc}
    (hm : TcDefEqStructCastBMetaCoreWf InBound bud env oc lkenv v)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (hext : ExtSub Γext Γc) (henv0 : envP ≠ 0#64)
    (hnoEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = false)
    {H0 H1 H2 S Fr k Δ lps t sh sn ind0 ty' ind' w m} {Q : Post tExpB}
    (hfp0 : LiveFootprint H0 S) (hSsh : S sh)
    (hfrSh : FreshOwnedH H0 H1 S sh) (hfrInd : FreshOwnedH H1 H2 S ind0)
    (hinv : invH H2 Fr Δ lps k m) (hdInd0 : denVOfHC InBound bud env oc lkenv lps v H2 Δ ind0 ind')
    (hBw : InBound (w.eval v))
    (htyEq : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx ty' ind' (.sort w))
    (hrestL :
      (∀ H' S' k' m', LiveFootprint H0 S' → S' sh → LkHeapLeOn S' H0 H' →
        invH H' Fr Δ lps k' m' →
        ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          LkLctxScopeExtH H' S' sh cur ∧
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
            invH H' Fr Δ lps k' m'') ∧
      (∀ H' S' Δ' k' m', LiveFootprint H0 S' → S' sh → LkHeapLeOn S' H0 H' →
        invH H' Fr Δ' lps k' m' →
        ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
            invH H' Fr Δ lps k' m''))
    (hWhnf : ∀ {H' S' Fr' Δ' k1 x x' A m' Q'}, k1 ≤ k → invH H' Fr' Δ' lps k1 m' →
      LiveFootprint H' S' → S' x → denVOfHC InBound bud env oc lkenv lps v H' Δ' x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ'.toVCtx x' A →
      (∀ r H'' m'', BorrowStepH S' H' H'' → invH H'' Fr' Δ' lps k1 m'' →
        (r ≠ 0#64 → FreshOwnedH H' H'' S' r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H'' Δ' r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ'.toVCtx x' r' A) →
        Q' (r, ()) m'') →
      Γc "lk_tc_whnf" t2 t1 (tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ∀ ok res err H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps k m' →
      (ok = true → res = true → IsUnitLikeCastB InBound bud env oc lps.length v Δ.toVCtx ty') →
      Q (ok, res, err, ()) m') :
    ∃ n1 : Nat, leanTcUnitPiLoop Γc rt tc st pool t sh sn Q n1 ind0 m := by
  rcases hdInd0 with ⟨ind0E, hdI0, hlcI0, _, htrI0⟩
  obtain ⟨d0, hd0⟩ := hm.pi_spine_bound hBw (IsDefEqCastB.refl_r htyEq)
  have hbagInit : FreshOwnedBagH H0 H2 S [ind0, sh] :=
    freshOwnedBagH_push_fresh (fun _ h => h)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hSsh)
      (freshOwnedBagH_of_fresh hfrSh) hfrInd
  have htrInit : LctxHeadTrack invH tc H2 Δ lps sh := by
    have hle02 := LkHeapLeOn.trans hfrSh.1.1 hfrInd.1.1
    obtain ⟨_, _, _, hcells0, _, hrest0⟩ := hrestL.1 H2 S k m hfp0 hSsh hle02 hinv
    exact lctxHeadTrack_of_restore ((liveFootprint_mono_on hfp0 hle02).2 sh hSsh) hcells0 hrest0
  have hpiLoop : ∀ (d : Nat) (Hc : LkHeapMap) (cur : BitVec 64) (ΔC : VLCtx) (ind : BitVec 64)
      (indE : LkExpr) (indC' : VExpr) (wC : VLevel) (mC : Mem 64),
      PiSpineBoundCastB InBound bud env oc lps.length v d ΔC.toVCtx indC' →
      LctxHeadTrack invH tc Hc ΔC lps cur →
      FreshOwnedBagH H0 Hc S [ind, cur] →
      invH Hc Fr ΔC lps k mC → LiveExprIn Hc ind indE → lkExprLC indE →
      TrExprS env lkenv lps ΔC indE indC' → InBound (wC.eval v) →
      HasTypeCastB InBound bud env oc lps.length v ΔC.toVCtx indC' (.sort wC) →
      (IsUnitLikeCastB InBound bud env oc lps.length v ΔC.toVCtx indC' →
        IsUnitLikeCastB InBound bud env oc lps.length v Δ.toVCtx ty') →
      leanTcUnitPiLoop Γc rt tc st pool t sh sn Q (d + 1) ind mC := by
    intro d; induction d with
    | zero =>
      intro Hc cur ΔC ind indE indC' wC mC hbd htrCur hbagC hmC hdI _ htrI _ hIT _
      dsimp only [leanTcUnitPiLoop]
      ecallD1 hext hl.tag_expr_ok Hc Fr ΔC lps k ind indE mC _ hmC hdI fun m1 hm1 => ?_; dsimp only
      by_cases hpi7 : lkExprCtorTag indE = 7#32
      · have hPi : ∃ bnE bdE bbE biE, indE = .forallE bnE bdE bbE biE := by
          cases indE <;> simp [lkExprCtorTag] at hpi7; exact ⟨_, _, _, _, rfl⟩
        obtain ⟨bnE, bdE, bbE, biE, rfl⟩ := hPi
        cases htrI with | @forallE _ _ _ _ _ domV codV _ _ =>
        exact False.elim (hbd domV codV wC hIT)
      · rw [ite_eq_right hpi7]
        exact unitAfterPi_noEta_wf hl hext henv0 hnoEta hfp0 hSsh hrestL.2 hQ htrCur hbagC hm1 hdI
    | succ d' ih =>
      intro Hc cur ΔC ind indE indC' wC mC hsp htrCur hbagC hmC hdI hlcI htrI hBwC hIT kBack
      dsimp only [leanTcUnitPiLoop]
      ecallD1 hext hl.tag_expr_ok Hc Fr ΔC lps k ind indE mC _ hmC hdI fun m1 hm1 => ?_; dsimp only
      by_cases hpi7 : lkExprCtorTag indE = 7#32
      · rw [ite_eq_left hpi7]
        have hPi : ∃ bnE bdE bbE biE, indE = .forallE bnE bdE bbE biE := by
          cases indE <;> simp [lkExprCtorTag] at hpi7; exact ⟨_, _, _, _, rfl⟩
        obtain ⟨bnE, bdE, bbE, biE, rfl⟩ := hPi
        cases htrI with | @forallE _ _ _ _ _ domV codV htrBd htrBb =>
        obtain ⟨uD, hBuD, hDomT⟩ := hm.metaCast.pi_inv hIT
        obtain ⟨wCod, hBwCod, hCodT⟩ := hm.metaCast.pi_inv_cod hIT
        obtain ⟨hlcBd, hbvBb0⟩ := nat_max_eq_zero (by
          dsimp [lkExprLC, LkExpr.structLooseBVarRange] at hlcI; exact hlcI)
        have hbvBb : bbE.structLooseBVarRange ≤ 1 := by omega
        have hfpC := liveFootprint_mono_on hfp0 hbagC.1
        let Sc := HeapReach Hc (fun p => S p ∨ p = ind ∨ p = cur)
        have hfpSc : LiveFootprint Hc Sc :=
          liveFootprint_reach (hl.inv_noDangling hm1) fun p hp =>
            hp.elim (hfpC.2 p) fun h =>
              h.elim (· ▸ liveExprIn_liveObjAtH hdI) (· ▸ lctxHeadTrack_live htrCur)
        have hSSc : ∀ p, S p → Sc p := fun _ hp => TwoZoneReach.root (Or.inl hp)
        have hScCur : Sc cur := TwoZoneReach.root (Or.inr (Or.inr rfl))
        have hOwnSc : ∀ y ∈ [ind, cur], Sc y := fun y hy => by
          rcases List.mem_cons.mp hy with h | h1
          · rw [h]; exact TwoZoneReach.root (Or.inr (Or.inl rfl))
          · rw [List.mem_singleton.mp h1]; exact hScCur
        have hCl0 : ∀ Hx curX Δ' ec m',
            LctxHeadTrack invH tc Hx Δ' lps curX →
            FreshOwnedBagH H0 Hx S [ind, curX] → invH Hx Fr Δ' lps k m' →
            cDec Γc rt ind (mScopedLctxExit Γc rt tc sh sn
              (fun m'' => Q (false, false, ec, ()) m'')) m' := by
          intro Hx curX Δ' ec m' htrX hbagX hm'
          exact fDecBagHeadCastB hext hl hfp0 hbagX
            (fun y hy => by rw [List.mem_singleton.mp hy]; exact lctxHeadTrack_live htrX) hm'
            fun Hy m1' hleXY hbagY hm1' =>
              fScopedLctxExitBagCastB hext hl hfp0 hfp0 hSsh hbagY.1
                (lctxHeadTrack_mono_on htrX (heapClosed_reach Hx _)
                  (TwoZoneReach.root (Or.inr ⟨curX, List.mem_cons_self, rfl⟩)) hleXY)
                hbagY (fun _ h => by cases h) hm1' hrestL.2 fun Hz m2' _ hbagZ hm2' =>
                  hQ false false ec Hz m2' (freshOwnedBagH_to_borrow hbagZ) hm2'
                    fun hc => by cases hc
        ecallD1 hext hl.ctorGet_ok Hc Fr ΔC lps k ind _ 0#32 m1 _ hm1 hdI (Or.inl rfl)
          fun bn m2 hm2 _ _ _ _ _ _ hbn _ _ _ _ => ?_
        ecallD1 hext hl.ctorGet_ok Hc Fr ΔC lps k ind _ 1#32 m2 _ hm2 hdI (Or.inr (Or.inl rfl))
          fun bd m3 hm3 _ _ _ _ _ _ _ hbd _ _ _ => ?_
        ecallD1 hext hl.binderInfo_ok Hc Fr ΔC lps k ind _ m3 _ hm3 hdI trivial
          fun bi m4 hm4 _ _ => ?_
        ecallD1 hext hl.mkCdeclFresh_ok Hc Sc Fr ΔC lps k cur bn bnE bd bi bdE domV uD m4 _ hm4
          (lctxHeadTrack_cell hl hm4 htrCur) hfpSc hScCur
          (hbn rfl _ _ _ _ rfl) (hbd rfl _ _ _ _ rfl) hlcBd htrBd hBuD hDomT
          fun xRaw H3 m5 hbrC3 hfv => ?_
        have hfpSc3 := liveFootprint_mono_on hfpSc hbrC3.1
        rcases hfv with ⟨rfl, hm5⟩ | ⟨hx0, hfrX, cur', Rcur', fid, hcellCur', hliveCur', _,
            hfreshCur', hExtCur', hfresh, hdenX, hm5⟩
        · refine fAdoptExprCastB hext hl hm5 hfpSc3
            (fun ec H4 mE hbr34 hmE =>
              have hbrC4 := borrowStepH_trans hbrC3 hbr34
              hCl0 H4 cur ΔC ec mE (lctxHeadTrack_mono_on htrCur hfpSc.1 hScCur hbrC4.1)
                (freshOwnedBagH_comp_borrow hSSc hOwnSc hbagC hbrC4) hmE)
            fun hc => absurd rfl hc
        · let ΔNext := ΔC.pushLam (some fid) domV
          have hbag3 : FreshOwnedBagH H0 H3 S [xRaw, ind, cur'] :=
            freshOwnedBagH_push_lctx_mid (l1 := [ind]) (l2 := []) hSSc hOwnSc hbagC hfrX
              hfreshCur' hExtCur'
          have htr3 := lctxHeadTrack_init hm5 hcellCur' hliveCur'
          dsimp only [mAdoptExpr]; rw [ite_eq_right hx0]
          have hdI3 := liveExprIn_mono_on hbrC3.1 hfpSc.1
            (TwoZoneReach.root (Or.inr (Or.inl rfl))) hdI
          ecallD1 hext hl.ctorGet_ok H3 Fr ΔNext lps k ind _ 2#32 m5 _ hm5 hdI3
            (Or.inr (Or.inr rfl))
            fun bb m6 hm6 _ _ _ _ _ _ _ _ hbb _ _ => ?_
          let S3 := HeapReach H3 (fun p => Sc p ∨ p = xRaw ∨ p = cur')
          have hfpS3 : LiveFootprint H3 S3 :=
            liveFootprint_reach (hl.inv_noDangling hm6) fun p hp =>
              hp.elim (hfpSc3.2 p) fun h =>
                h.elim (· ▸ liveExprIn_liveObjAtH hdenX) (· ▸ hliveCur')
          have hScS3 : ∀ p, Sc p → S3 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
          have hSS3 : ∀ p, S p → S3 p := fun p hp => hScS3 p (hSSc p hp)
          have hS3Cur' : S3 cur' := TwoZoneReach.root (Or.inr (Or.inr rfl))
          have hOwnS3 : ∀ y ∈ [xRaw, ind, cur'], S3 y := fun y hy => by
            rcases List.mem_cons.mp hy with h | h1
            · rw [h]; exact TwoZoneReach.root (Or.inr (Or.inl rfl))
            · rcases List.mem_cons.mp h1 with h | h2
              · rw [h]; exact hScS3 ind (TwoZoneReach.root (Or.inr (Or.inl rfl)))
              · rw [List.mem_singleton.mp h2]; exact hS3Cur'
          ecallD1 hext hl.inst1_ok H3 S3 Fr ΔNext lps k bb xRaw bbE (.fvar fid) m6 _ hm6 hfpS3
            (hbb rfl _ _ _ _ rfl) hdenX fun nxt0Raw H4 m7 hbr34 hm7 hnxt0 => ?_
          have hfpS4 := liveFootprint_mono_on hfpS3 hbr34.1
          refine fAdoptExprCastB hext hl hm7 hfpS4
            (fun ec H5 mE hbr45 hmE => by
              have hbr35 := borrowStepH_trans hbr34 hbr45
              have hbag5 := freshOwnedBagH_comp_borrow hSS3 hOwnS3 hbag3 hbr35
              have hfpS5 := liveFootprint_mono_on hfpS3 hbr35.1
              have htr5 := lctxHeadTrack_mono_on htr3 hfpS3.1 hS3Cur' hbr35.1
              exact fDecBagHeadCastB hext hl hfp0 hbag5
                (fun y hy => hfpS5.2 y (hOwnS3 y (List.mem_cons_of_mem _ hy))) hmE
                fun H6 mE1 hle56 hbag6 hmE1 =>
                hCl0 H6 cur' ΔNext ec mE1
                  (lctxHeadTrack_mono_on htr5 (heapClosed_reach H5 _)
                    (TwoZoneReach.root (Or.inr ⟨cur',
                      List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)) hle56)
                  hbag6 hmE1)
            fun hnxt0Ne => ?_
          obtain ⟨hfrNxt0, hdenNxt0⟩ := hnxt0 hnxt0Ne
          have hbag4 := freshOwnedBagH_push_fresh hSS3 hOwnS3 hbag3 hfrNxt0
          have htr4 := lctxHeadTrack_mono_on htr3 hfpS3.1 hS3Cur' hbr34.1
          let S4 := HeapReach H4 (fun p => S3 p ∨ p = nxt0Raw)
          have hfpS4' : LiveFootprint H4 S4 :=
            liveFootprint_reach (hl.inv_noDangling hm7) fun p hp =>
              hp.elim (hfpS4.2 p) (· ▸ liveExprIn_liveObjAtH hdenNxt0)
          have hS3S4 : ∀ p, S3 p → S4 p := fun _ hp => TwoZoneReach.root (Or.inl hp)
          have hSS4 : ∀ p, S p → S4 p := fun p hp => hS3S4 p (hSS3 p hp)
          have hOwnS4 : ∀ y ∈ [nxt0Raw, xRaw, ind, cur'], S4 y := fun y hy => by
            rcases List.mem_cons.mp hy with h | h1
            · rw [h]; exact TwoZoneReach.root (Or.inr rfl)
            · exact hS3S4 y (hOwnS3 y h1)
          have hlc0 : lkExprLC (bbE.instantiatePure 0 [.fvar fid] false) :=
            Nat.eq_zero_of_le_zero (lc_of_open_fvar (off := 0) hbvBb)
          refine cCall_intro (hWhnf (Nat.le_refl k) hm7 hfpS4' (TwoZoneReach.root (Or.inr rfl))
            ⟨_, hdenNxt0, hlc0, hm.cohSub _, trExprS_open_fvar hfresh hbvBb htrBb⟩ hCodT
            fun nxtRaw H5 m8 hbr45 hm8 hwhN => ?_)
          refine fAdoptTcResCastB hext hl hfpS4' hbr45 hm8 (fun h0 => (hwhN h0).1)
            (fun ec H6 mE hbr46 hmE => by
              have hbag6 := freshOwnedBagH_comp_borrow hSS4 hOwnS4 hbag4 hbr46
              have hfpS6 := liveFootprint_mono_on hfpS4' hbr46.1
              have htr6 := lctxHeadTrack_mono_on htr4 hfpS4'.1 (hS3S4 cur' hS3Cur') hbr46.1
              have hlive6 : ∀ y ∈ [xRaw, ind, cur'], LkLiveObjAtH H6 y :=
                fun y hy => hfpS6.2 y (hS3S4 y (hOwnS3 y hy))
              refine fDecBagHeadCastB hext hl hfp0 hbag6 hlive6 hmE fun H7 mE1 hle67 hbag7 hmE1 =>
                have htr7 := lctxHeadTrack_mono_on htr6 (heapClosed_reach H6 _)
                  (TwoZoneReach.root (Or.inr ⟨cur',
                    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩)) hle67
                fDecBagHeadCastB hext hl hfp0 hbag7
                  (fun y hy => liveObj_of_reach_mem (liveFootprint_mono_on hfp0 hbag6.1)
                    (hl.inv_noDangling hmE) hlive6 hle67 (List.mem_cons_of_mem _ hy))
                  hmE1 fun H8 mE2 hle78 hbag8 hmE2 =>
                  hCl0 H8 cur' ΔNext ec mE2
                    (lctxHeadTrack_mono_on htr7 (heapClosed_reach H7 _)
                      (TwoZoneReach.root (Or.inr ⟨cur',
                        List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)) hle78)
                    hbag8 hmE2)
            fun hnxtNe => ?_
          obtain ⟨hfrNxt, nxt', ⟨nxtE, hdNxt, hlcNxt, _, htrNxt⟩, hwhEq⟩ := hwhN hnxtNe
          have hbag5 := freshOwnedBagH_push_fresh hSS4 hOwnS4 hbag4 hfrNxt
          have hfpS5 := liveFootprint_mono_on hfpS4' hbr45.1
          have htr5 := lctxHeadTrack_mono_on htr4 hfpS4'.1 (hS3S4 cur' hS3Cur') hbr45.1
          have hbag5' : FreshOwnedBagH H0 H5 S [ind, nxt0Raw, xRaw, nxtRaw, cur'] :=
            freshOwnedBagH_perm (by
              have hA := List.Perm.swap nxt0Raw nxtRaw [xRaw, ind, cur']
              have hB := List.Perm.cons nxt0Raw (List.Perm.swap xRaw nxtRaw [ind, cur'])
              have hC :=
                List.Perm.cons nxt0Raw (List.Perm.cons xRaw (List.Perm.swap ind nxtRaw [cur']))
              have hD := List.Perm.cons nxt0Raw (List.Perm.swap ind xRaw [nxtRaw, cur'])
              have hE := List.Perm.swap ind nxt0Raw [xRaw, nxtRaw, cur']
              exact hA.trans (hB.trans (hC.trans (hD.trans hE)))) hbag5
          have hlive5 : ∀ y ∈ [nxt0Raw, xRaw, nxtRaw, cur'], LkLiveObjAtH H5 y := fun y hy => by
            rcases List.mem_cons.mp hy with h | h1
            · rw [h]; exact hfpS5.2 nxt0Raw (TwoZoneReach.root (Or.inr rfl))
            · rcases List.mem_cons.mp h1 with h | h2
              · rw [h]; exact hfpS5.2 xRaw (hS3S4 xRaw (TwoZoneReach.root (Or.inr (Or.inl rfl))))
              · rcases List.mem_cons.mp h2 with h | h3
                · rw [h]; exact liveExprIn_liveObjAtH hdNxt
                · rw [List.mem_singleton.mp h3]; exact hfpS5.2 cur' (hS3S4 cur' hS3Cur')
          refine fDecBagHeadCastB hext hl hfp0 hbag5' hlive5 hm8 fun H6 m9 hle56 hbag6 hm9 => ?_
          have hlive6 : ∀ y ∈ [xRaw, nxtRaw, cur'], LkLiveObjAtH H6 y := fun y hy =>
            liveObj_of_reach_mem (liveFootprint_mono_on hfp0 hbag5'.1) (hl.inv_noDangling hm8)
              hlive5 hle56 (List.mem_cons_of_mem _ hy)
          have htr6 := lctxHeadTrack_mono_on htr5 (heapClosed_reach H5 _)
            (TwoZoneReach.root (Or.inr ⟨cur', List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩)) hle56
          refine fDecBagHeadCastB hext hl hfp0 hbag6 hlive6 hm9 fun H7 m10 hle67 hbag7 hm10 => ?_
          have hlive7 : ∀ y ∈ [nxtRaw, cur'], LkLiveObjAtH H7 y := fun y hy =>
            liveObj_of_reach_mem (liveFootprint_mono_on hfp0 hbag6.1) (hl.inv_noDangling hm9)
              hlive6 hle67 (List.mem_cons_of_mem _ hy)
          have htr7 := lctxHeadTrack_mono_on htr6 (heapClosed_reach H6 _)
            (TwoZoneReach.root (Or.inr ⟨cur',
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩)) hle67
          refine fDecBagHeadCastB hext hl hfp0 hbag7 hlive7 hm10 fun H8 m11 hle78 hbag8 hm11 => ?_
          have htr8 := lctxHeadTrack_mono_on htr7 (heapClosed_reach H7 _)
            (TwoZoneReach.root (Or.inr ⟨cur', List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩))
            hle78
          have hdNxt6 := liveExprIn_of_reach_mem hle56
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdNxt
          have hdNxt7 :=
            liveExprIn_of_reach_mem hle67 (List.mem_cons_of_mem _ List.mem_cons_self) hdNxt6
          have hdNxt8 := liveExprIn_of_reach_mem hle78 List.mem_cons_self hdNxt7
          exact ih H8 cur' ΔNext nxtRaw nxtE nxt' wCod m11 (hsp domV codV wC hIT nxt' wCod hwhEq)
            htr8 hbag8 hm11 hdNxt8 hlcNxt htrNxt hBwCod (IsDefEqCastB.refl_r hwhEq)
            fun huN => kBack (.forallE hBuD hDomT (.conv hBwCod (.symm hwhEq) huN))
      · rw [ite_eq_right hpi7]
        exact unitAfterPi_noEta_wf hl hext henv0 hnoEta hfp0 hSsh hrestL.2 hQ htrCur hbagC hm1 hdI
  exact ⟨d0 + 1, hpiLoop d0 H2 sh Δ ind0 ind0E ind' w m hd0 htrInit hbagInit hinv
    hdI0 hlcI0 htrI0 hBw (IsDefEqCastB.refl_r htyEq) fun hu => .conv hBw (.symm htyEq) hu⟩

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 TcDefEqStructCastBMetaCoreWf
#assert_std3 TcDefEqStructCastBMetaFullWf
#assert_std3 TcInferCastBMetaWf
#assert_std3 trExprS_ctxConv_head_of_noProj_wf
#assert_std3 trExprS_ctxConv_head_of_noMultiFieldStruct_wf
#assert_std3 strengthen_lc_of_uninhWf
#assert_std3 tcDefEqStructCastBMetaCore_of_sfMetaIndCore
#assert_std3 tcDeltaCastMeta_of_sfMetaIndCore
#assert_std3 tcDeltaCastMeta_of_sfMetaIndState7
#assert_std3 tcDeltaCastMeta_of_wfMetaBundle
#assert_std3 tcDefEqStructCastBMetaCoreWf_of_gEnvModel
#assert_std3 tcDefEqStructCastBMetaFullWf_of_dEnvModel
#assert_std3 tcInferCastBMetaWf_of_gEnvModel
#assert_std3 tcDefEqStructCastBMetaFullWf_of_sfMetaIndCore
#assert_std3 tcDefEqStructCastBMetaFullWf_of_sfMetaIndState7
#assert_std3 tcDefEqStructCastBMetaFullWf_of_wfMetaBundle
#assert_std3 tcLowerDefEqDeltaPartCastH_of_sfMetaIndCore
#assert_std3 sfAssembly_tcLowerDefEqDeltaPart_of_sfMetaIndCore
#assert_std3 isUnitLikeLoop_castB_wf_verbatim_noEta

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfDefEq
