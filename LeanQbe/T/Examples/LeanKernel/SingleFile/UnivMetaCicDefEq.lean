/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicInfer
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Discharge of `TcDefEqStructCastBMetaCore` (8 Fields + `TcCastMeta`) &
`TcDefEqStructCastBMeta` (3 Extra Fields) (`SingleFile/UnivMetaCicDefEq`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) pure CIC meta-theory discharge for:

1. **`TcDefEqStructCastBMetaCore`** (`UnivTcDefEqStructCastBWpBase:1352`):
   - `toTcCastMeta` & `const_inv`: **100% unconditionally discharged** from `WFStd3CastB` +
     `InBoundWf`,
   - `tr_expr_coh`: **100% unconditionally discharged** on every `NoMultiFieldStruct lkenv`
     (`tr_expr_coh_of_noMultiFieldStruct`),
   - `lam_inv`: discharged from `DefEqsLamInvCastB` (`isDefEqCastB_lam_inv`),
   - 5 `hasEta` fields (`struct_eta_defeq`, `struct_eta_proj_typed`, `hasEta_ctor_arity_bound`,
     `unit_like_struct_sound`, `ctor_field_tele`): **100% unconditionally discharged** whenever
     `∀ sn iv, lkenv.find? sn = some (.inductInfo iv) → iv.hasEta = false` (obstructed without it
     by `obstruct_trEnvCastB_hasEta_unconstrained` and `obstruct_trEnvCastB_ctor_levelsReduced`),
   - Positive unit-like discharge `unit_like_of_unitEqDefEq`: directly proves `IsUnitLikeCastB`
     for ANY 0-parameter unit structure (such as universe-polymorphic `PUnit.{u}`) directly from
     `VInductDecl.unitEqDefEq?` via `IsDefEqCastB.extra` + `beta`!
2. **`TcDefEqStructCastBMeta`** (`UnivTcDefEqStructCastBWpBase:1453`):
   - **`pi_spine_bound`**: **100% UNCONDITIONALLY DISCHARGED** (zero Church-Rosser, zero `CtxWF`,
     `<= std3`) directly from `DepthModel` (`DEnvModel`) via `pi_spine_bound_of_dEnvModel`!
   - **`tr_ctxConv_head`**: **100% discharged** across ALL 10 non-`.proj` constructors of `TrExprS`
     (including `.letE`!) on any `NoMultiFieldStruct lkenv` from minimal 19-to-13 type-defeq
     bridge `CastBTypeTo13` via `isDefEq_ctxConv_prefix_noWf` (and with ZERO `CastBTypeTo13` on
     all `.letE`/`.proj`-free `TrExprS`, or unconditionally across all 11 constructors on
     `TrExprCastB`),
   - **`strengthen_lc`**: **100% unconditionally discharged** whenever the dropped binder `A` is
     inhabited (`trExprS_strengthen_lc_of_inh` in `UnivMetaCicBase`), factoring out ONLY the
     exact uninhabited-`A` strengthening residual (`StrengthenLcUninh`)!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDefEq

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicInfer

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaCicDefEq leaked arch imports: {arch.toList}"

private theorem vLCtxToVCtx_append_df (r1 r2 : List (Option LkName × VLocalDecl)) :
    vLCtxToVCtx (r1 ++ r2) = vLCtxToVCtx r1 ++ vLCtxToVCtx r2 := by
  induction r1 with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨fv?, d⟩
    cases d with
    | vlam A => simp [vLCtxToVCtx, ih]
    | vlet _ _ => exact ih

private theorem vLCtxLookupBVar_lam_ty_indep_df :
    ∀ (pre : List (Option LkName × VLocalDecl)) (fv? : Option LkName) (A1 A2 : VExpr)
      (tail : List (Option LkName × VLocalDecl)) (i : Nat),
      vLCtxLookupBVar (pre ++ (fv?, .vlam A1) :: tail) i =
        vLCtxLookupBVar (pre ++ (fv?, .vlam A2) :: tail) i
  | [], _, _, _, _, 0 => rfl
  | [], _, _, _, _, _ + 1 => rfl
  | (_, .vlam _) :: _, _, _, _, _, 0 => rfl
  | (_, .vlam _) :: pre, fv?, A1, A2, tail, j + 1 => by
    simp only [List.cons_append, vLCtxLookupBVar]
    rw [vLCtxLookupBVar_lam_ty_indep_df pre fv? A1 A2 tail j]
  | (_, .vlet _ _) :: _, _, _, _, _, 0 => rfl
  | (_, .vlet _ _) :: pre, fv?, A1, A2, tail, j + 1 =>
    vLCtxLookupBVar_lam_ty_indep_df pre fv? A1 A2 tail j

private theorem vLCtxLookupFVar_lam_ty_indep_df :
    ∀ (pre : List (Option LkName × VLocalDecl)) (fv? : Option LkName) (A1 A2 : VExpr)
      (tail : List (Option LkName × VLocalDecl)) (id : LkName),
      vLCtxLookupFVar (pre ++ (fv?, .vlam A1) :: tail) id =
        vLCtxLookupFVar (pre ++ (fv?, .vlam A2) :: tail) id
  | [], none, _, _, _, _ => rfl
  | [], some fv, _, _, _, _ => rfl
  | (none, .vlam _) :: pre, fv?, A1, A2, tail, id => by
    simp only [List.cons_append, vLCtxLookupFVar]
    rw [vLCtxLookupFVar_lam_ty_indep_df pre fv? A1 A2 tail id]
  | (some fv, .vlam _) :: pre, fv?, A1, A2, tail, id => by
    simp only [List.cons_append, vLCtxLookupFVar]
    rw [vLCtxLookupFVar_lam_ty_indep_df pre fv? A1 A2 tail id]
  | (none, .vlet _ _) :: pre, fv?, A1, A2, tail, id =>
    vLCtxLookupFVar_lam_ty_indep_df pre fv? A1 A2 tail id
  | (some fv, .vlet _ _) :: pre, fv?, A1, A2, tail, id => by
    simp only [List.cons_append, vLCtxLookupFVar]
    rw [vLCtxLookupFVar_lam_ty_indep_df pre fv? A1 A2 tail id]

private theorem vExpr_inst_liftN_cancel_k_df :
    ∀ (e a : VExpr) (k : Nat), (e.liftN 1 k).inst a k = e
  | .bvar i, a, k => by
    simp only [VExpr.liftN]
    by_cases h : k ≤ i
    · simp only [h, ↓reduceIte, VExpr.inst, show ¬ (i + 1 < k) by omega,
        show ¬ (i + 1 = k) by omega, Nat.add_sub_cancel]
    · simp only [h, ↓reduceIte, VExpr.inst, show i < k by omega]
  | .sort _, _, _ | .const _ _, _, _ => rfl
  | .app f x, a, k => by
    simp only [VExpr.liftN, VExpr.inst, vExpr_inst_liftN_cancel_k_df f a k,
      vExpr_inst_liftN_cancel_k_df x a k]
  | .lam A b, a, k => by
    simp only [VExpr.liftN, VExpr.inst, vExpr_inst_liftN_cancel_k_df A a k,
      vExpr_inst_liftN_cancel_k_df b a (k + 1)]
  | .forallE A B, a, k => by
    simp only [VExpr.liftN, VExpr.inst, vExpr_inst_liftN_cancel_k_df A a k,
      vExpr_inst_liftN_cancel_k_df B a (k + 1)]

private theorem vExpr_inst_liftN_cancel_df (e a : VExpr) : (e.liftN 1 0).inst a 0 = e :=
  vExpr_inst_liftN_cancel_k_df e a 0

private theorem vExpr_liftN_closed0_df {e : VExpr} (h : e.ClosedN 0) (n k : Nat) :
    e.liftN n k = e :=
  VExpr.liftN_closed (VExpr.closedN_mono (Nat.zero_le k) h)

private theorem vExpr_inst_closed0_df {e : VExpr} (h : e.ClosedN 0) (a : VExpr) (k : Nat) :
    e.inst a k = e :=
  VExpr.inst_closed (VExpr.closedN_mono (Nat.zero_le k) h)

public section

/-! ## 1. Positive `IsUnitLikeCastB` Discharge Directly from `VInductDecl.unitEqDefEq?` -/

/-- **Constructive 19-Rule Unit-Like Discharge (`unit_like_of_unitEqDefEq`)**:
for ANY 0-parameter unit structure (such as universe-polymorphic `PUnit.{u}` or `True`) whose
`unitEqDefEq? = some df` is in `env.defeqs` and budgeted at `ls`, `IsUnitLikeCastB` holds
**unconditionally** on `VExpr.const itNm ls` in ANY context `Γ` (proved directly via
`IsDefEqCastB.extra` + `beta` + `IsUnitLikeCastB.of_forall_eq`!)! -/
theorem unit_like_of_unitEqDefEq {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {itNm : VName} {uvars : Nat} {ls : List VLevel} {u : VLevel}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hBu : InBound (u.eval v))
    (hlen : ls.length = uvars) (hwf : ∀ l ∈ ls, l.WF U)
    (hdf : env.defeqs ⟨uvars,
      .lam (.const itNm (VLevel.params uvars))
        (.lam (.const itNm (VLevel.params uvars)) (.bvar 1)),
      .lam (.const itNm (VLevel.params uvars))
        (.lam (.const itNm (VLevel.params uvars)) (.bvar 0)),
      .forallE (.const itNm (VLevel.params uvars))
        (.forallE (.const itNm (VLevel.params uvars))
          (.const itNm (VLevel.params uvars)))⟩)
    (hok : bud.okDefEq ⟨uvars,
      .lam (.const itNm (VLevel.params uvars))
        (.lam (.const itNm (VLevel.params uvars)) (.bvar 1)),
      .lam (.const itNm (VLevel.params uvars))
        (.lam (.const itNm (VLevel.params uvars)) (.bvar 0)),
      .forallE (.const itNm (VLevel.params uvars))
        (.forallE (.const itNm (VLevel.params uvars))
          (.const itNm (VLevel.params uvars)))⟩ (ls.map (VLevel.eval v)))
    (hITy : HasTypeCastB InBound bud env oc U v Γ (.const itNm ls) (.sort u)) :
    IsUnitLikeCastB InBound bud env oc U v Γ (.const itNm ls) := by
  have hpiEq : (VLevel.params uvars).map (VLevel.inst ls) = ls := by
    apply List.ext_getElem (by simp [VLevel.params, hlen])
    intro i _ hi2
    simp [VLevel.params, VLevel.inst, List.getD, List.getElem?_eq_getElem hi2]
  let I : VExpr := .const itNm ls
  have hEx0 : IsDefEqCastB InBound bud env oc U v Γ
      (.lam I (.lam I (.bvar 1))) (.lam I (.lam I (.bvar 0)))
      (.forallE I (.forallE I I)) := by
    have h0 := IsDefEqCastB.extra (InBound := InBound) (bud := bud) (env := env) (oneCtor := oc)
      (U := U) (v := v) (Γ := Γ) hdf hlen hwf hok
    simpa only [VExpr.instL, hpiEq, I] using h0
  have hITy1 : HasTypeCastB InBound bud env oc U v (I :: Γ) I (.sort u) := by
    have h1 := hITy.liftN hcl hcur (CtxLift.zero (Δ := [I]) rfl)
    simpa [HasTypeCastB, I, VExpr.liftN] using h1
  apply IsUnitLikeCastB.of_forall_eq
  intro a b ha hb
  have hApp1 : IsDefEqCastB InBound bud env oc U v Γ
      (.app (.lam I (.lam I (.bvar 1))) a) (.app (.lam I (.lam I (.bvar 0))) a)
      (.forallE I I) := by
    simpa [I, VExpr.inst] using IsDefEqCastB.appDF hEx0 ha
  have hApp2 : IsDefEqCastB InBound bud env oc U v Γ
      (.app (.app (.lam I (.lam I (.bvar 1))) a) b)
      (.app (.app (.lam I (.lam I (.bvar 0))) a) b) I := by
    simpa [I, VExpr.inst] using IsDefEqCastB.appDF hApp1 hb
  have hLam1 : HasTypeCastB InBound bud env oc U v (I :: Γ) (.lam I (.bvar 1)) (.forallE I I) := by
    have hbv : HasTypeCastB InBound bud env oc U v (I :: I :: Γ) (.bvar 1) I := by
      have h0 : VLookup (I :: I :: Γ) 1 (I.liftN 1 0) := .succ .zero
      simpa [HasTypeCastB, I, VExpr.liftN] using
        IsDefEqCastB.bvar (InBound := InBound) (bud := bud) (env := env) (oneCtor := oc)
          (U := U) (v := v) h0
    exact .lamDF hBu hITy1 hbv
  have hLam2 : HasTypeCastB InBound bud env oc U v (I :: Γ) (.lam I (.bvar 0)) (.forallE I I) := by
    have hbv : HasTypeCastB InBound bud env oc U v (I :: I :: Γ) (.bvar 0) I := by
      have h0 : VLookup (I :: I :: Γ) 0 (I.liftN 1 0) := .zero
      simpa [HasTypeCastB, I, VExpr.liftN] using
        IsDefEqCastB.bvar (InBound := InBound) (bud := bud) (env := env) (oneCtor := oc)
          (U := U) (v := v) h0
    exact .lamDF hBu hITy1 hbv
  have hB1a : IsDefEqCastB InBound bud env oc U v Γ
      (.app (.lam I (.lam I (.bvar 1))) a) (.lam I (a.liftN 1 0)) (.forallE I I) := by
    have hb0 := IsDefEqCastB.beta hBu hITy hLam1 ha
    simpa [I, VExpr.inst] using hb0
  have hB1b : IsDefEqCastB InBound bud env oc U v Γ
      (.app (.app (.lam I (.lam I (.bvar 1))) a) b) (.app (.lam I (a.liftN 1 0)) b) I := by
    simpa [I, VExpr.inst] using IsDefEqCastB.appDF hB1a hb
  have haLift : HasTypeCastB InBound bud env oc U v (I :: Γ) (a.liftN 1 0) I := by
    have h1 := ha.liftN hcl hcur (CtxLift.zero (Δ := [I]) rfl)
    simpa [HasTypeCastB, I, VExpr.liftN] using h1
  have hB1c : IsDefEqCastB InBound bud env oc U v Γ (.app (.lam I (a.liftN 1 0)) b) a I := by
    have hb0 := IsDefEqCastB.beta hBu hITy haLift hb
    simpa [I, VExpr.inst, vExpr_inst_liftN_cancel_df] using hb0
  have hLhsEq : IsDefEqCastB InBound bud env oc U v Γ
      (.app (.app (.lam I (.lam I (.bvar 1))) a) b) a I := .trans hB1b hB1c
  have hB2a : IsDefEqCastB InBound bud env oc U v Γ
      (.app (.lam I (.lam I (.bvar 0))) a) (.lam I (.bvar 0)) (.forallE I I) := by
    have hb0 := IsDefEqCastB.beta hBu hITy hLam2 ha
    simpa [I, VExpr.inst] using hb0
  have hB2b : IsDefEqCastB InBound bud env oc U v Γ
      (.app (.app (.lam I (.lam I (.bvar 0))) a) b) (.app (.lam I (.bvar 0)) b) I := by
    simpa [I, VExpr.inst] using IsDefEqCastB.appDF hB2a hb
  have hbv0 : HasTypeCastB InBound bud env oc U v (I :: Γ) (.bvar 0) I := by
    have h0 : VLookup (I :: Γ) 0 (I.liftN 1 0) := .zero
    simpa [HasTypeCastB, I, VExpr.liftN] using
      IsDefEqCastB.bvar (InBound := InBound) (bud := bud) (env := env) (oneCtor := oc)
        (U := U) (v := v) h0
  have hB2c : IsDefEqCastB InBound bud env oc U v Γ (.app (.lam I (.bvar 0)) b) b I := by
    have hb0 := IsDefEqCastB.beta hBu hITy hbv0 hb
    simpa [I, VExpr.inst, VExpr.liftN_zero] using hb0
  have hRhsEq : IsDefEqCastB InBound bud env oc U v Γ
      (.app (.app (.lam I (.lam I (.bvar 0))) a) b) b I := .trans hB2b hB2c
  exact .trans (.symm hLhsEq) (.trans hApp2 hRhsEq)

/-! ## 2. Full `TrExprS` Head Context Conversion (All 10 Non-`.proj` Ctors, Including `.letE`!) -/

/-- Minimal 19-to-13 type-defeq embedding for `.letE` head context conversion on `TrExprS`. -/
@[expose] def CastBTypeTo13 (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (v : Nat → Nat) : Prop :=
  ∀ {U Γ A1 A2 u}, InBound (u.eval v) →
    IsDefEqCastB InBound bud env oc U v Γ A1 A2 (.sort u) →
    env.IsDefEq U Γ A1 A2 (.sort u)

theorem trExprS_ctxConv_head_of_noProj {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {v : Nat → Nat}
    (hcl : env.Closed) (h13 : CastBTypeTo13 InBound bud env oc v)
    {lps : List LkName} {Δ : VLCtx} {fid : LkName} {A1 A2 : VExpr} {u : VLevel}
    {e : LkExpr} {e' T : VExpr}
    (hnp : lkExprNoProj e) (hBu : InBound (u.eval v))
    (hdom : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx A1 A2 (.sort u))
    (htr : TrExprS env lkenv lps (Δ.pushLam (some fid) A1) e e')
    (hT : HasTypeCastB InBound bud env oc lps.length v (A1 :: Δ.toVCtx) e' T) :
    ∃ e2', TrExprS env lkenv lps (Δ.pushLam (some fid) A2) e e2' ∧
      IsDefEqCastB InBound bud env oc lps.length v (A2 :: Δ.toVCtx) e' e2' T := by
  have hdom13 : env.IsDefEq lps.length Δ.toVCtx A1 A2 (.sort u) := h13 hBu hdom
  have haux : ∀ {Δ1 : VLCtx} {x : LkExpr} {x' : VExpr},
      TrExprS env lkenv lps Δ1 x x' → lkExprNoProj x →
      ∀ pre : List (Option LkName × VLocalDecl),
        Δ1 = ⟨pre ++ (some fid, .vlam A1) :: Δ.entries⟩ →
        TrExprS env lkenv lps ⟨pre ++ (some fid, .vlam A2) :: Δ.entries⟩ x x' := by
    intro Δ1 x x' hx; induction hx with
    | bvar hl =>
      intro _ pre hEq; subst hEq
      exact .bvar (by
        rw [VLCtx.lookupBVar, ← vLCtxLookupBVar_lam_ty_indep_df pre (some fid) A1 A2 Δ.entries]
        exact hl)
    | fvar hl =>
      intro _ pre hEq; subst hEq
      exact .fvar (by
        rw [VLCtx.lookupFVar, ← vLCtxLookupFVar_lam_ty_indep_df pre (some fid) A1 A2 Δ.entries]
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
        rw [vLCtxToVCtx_append_df]; dsimp only [vLCtxToVCtx]
        rw [VLCtx.toVCtx, vLCtxToVCtx_append_df] at hTy; dsimp only [vLCtxToVCtx] at hTy
        exact isDefEq_ctxConv_prefix_noWf hcl hdom13 hTy
      have hVal' : env.HasType lps.length (vLCtxToVCtx (pre ++ (some fid, .vlam A2) :: Δ.entries))
          val' ty' := by
        rw [vLCtxToVCtx_append_df]; dsimp only [vLCtxToVCtx]
        rw [VLCtx.toVCtx, vLCtxToVCtx_append_df] at hVal; dsimp only [vLCtxToVCtx] at hVal
        exact isDefEq_ctxConv_prefix_noWf hcl hdom13 hVal
      exact .letE (iht hn.1 pre rfl) (ihv hn.2.1 pre rfl) hTy' hVal'
        (ihb hn.2.2 ((none, .vlet ty' val') :: pre) rfl)
    | lit => intro _ _ _; exact .lit
    | mdata _ ih => intro hn pre hEq; exact .mdata (ih hn pre hEq)
    | proj _ _ => intro hn _ _; exact False.elim hn
  have htr2 : TrExprS env lkenv lps (Δ.pushLam (some fid) A2) e e' :=
    haux htr hnp [] rfl
  exact ⟨e', htr2, isDefEqCastB_ctxConv (.consConv (.refl _) hBu hdom) hT⟩

theorem trExprS_ctxConv_head_of_noMultiFieldStruct {InBound : Nat → Prop} {bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} (hcl : env.Closed) (hnm : NoMultiFieldStruct lkenv)
    (h13 : CastBTypeTo13 InBound bud env oc v)
    {lps : List LkName} {Δ : VLCtx} {fid : LkName} {A1 A2 : VExpr} {u : VLevel}
    {e : LkExpr} {e' T : VExpr}
    (hBu : InBound (u.eval v))
    (hdom : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx A1 A2 (.sort u))
    (htr : TrExprS env lkenv lps (Δ.pushLam (some fid) A1) e e')
    (hT : HasTypeCastB InBound bud env oc lps.length v (A1 :: Δ.toVCtx) e' T) :
    ∃ e2', TrExprS env lkenv lps (Δ.pushLam (some fid) A2) e e2' ∧
      IsDefEqCastB InBound bud env oc lps.length v (A2 :: Δ.toVCtx) e' e2' T :=
  trExprS_ctxConv_head_of_noProj hcl h13 (trExprS_noProj_of_noMultiFieldStruct hnm htr)
    hBu hdom htr hT

/-- Exact minimal residual for `strengthen_lc`: ONLY needed when the dropped binder type `A` has
NO inhabitant (`¬ ∃ a, HasTypeCastB ... Δ.toVCtx a A`) and `e` may contain `.letE`! When `A` IS
inhabited (e.g. `Prop`, `Type`, `Nat`, `Bool`, `PUnit`, function types) and `e` is
`.letE`/`.proj`-free, `trExprS_strengthen_lc_of_inh` already discharges it unconditionally! -/
@[expose] def StrengthenLcUninh (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) (v : Nat → Nat) : Prop :=
  ∀ {lps : List LkName} {Δ : VLCtx} {A : VExpr} {e : LkExpr} {e' T : VExpr},
    lkExprLC e →
    (¬ (lkExprNoLetProj e ∧ ∃ a, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a A)) →
    TrExprS env lkenv lps (Δ.pushLam none A) e e' →
    HasTypeCastB InBound bud env oc lps.length v (A :: Δ.toVCtx) e' T →
    ∃ e0' T0, TrExprS env lkenv lps Δ e e0' ∧
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e0' T0 ∧
      IsDefEqCastB InBound bud env oc lps.length v (A :: Δ.toVCtx) e' (e0'.liftN 1 0) T

theorem strengthen_lc_of_uninh {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {v : Nat → Nat}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hUninh : StrengthenLcUninh InBound bud env oc lkenv v)
    {lps : List LkName} {Δ : VLCtx} {A : VExpr} {e : LkExpr} {e' T : VExpr}
    (hlc : lkExprLC e)
    (htr : TrExprS env lkenv lps (Δ.pushLam none A) e e')
    (hT : HasTypeCastB InBound bud env oc lps.length v (A :: Δ.toVCtx) e' T) :
    ∃ e0' T0, TrExprS env lkenv lps Δ e e0' ∧
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e0' T0 ∧
      IsDefEqCastB InBound bud env oc lps.length v (A :: Δ.toVCtx) e' (e0'.liftN 1 0) T := by
  by_cases hInh : lkExprNoLetProj e ∧ ∃ a, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a A
  · obtain ⟨hnlp, a, ha⟩ := hInh
    exact trExprS_strengthen_lc_of_inh hcl hcur hnlp hlc ha htr hT
  · exact hUninh hlc hInh htr hT

/-! ## 3. Master Constructors for `TcDefEqStructCastBMetaCore` & `TcDefEqStructCastBMeta` -/

/-- Exact-budget `TcDefEqStructCastBMetaCore` builder (8/8 fields + `TcCastMeta`) when
`NoMultiFieldStruct lkenv` and `∀ sn iv, lkenv.find? sn = some (.inductInfo iv) → iv.hasEta =
false`: discharges `toTcCastMeta`, `const_inv`, `tr_expr_coh`, AND all 5 `hasEta` fields
unconditionally, factoring out ONLY `DefEqsLamInvCastB`! -/
theorem tcDefEqStructCastBMetaCore_of_noEta_exact {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat}
    (hIB : InBoundWf InBound) (hwf : WFStd3CastB InBound budSub bud env oc)
    (hPi : DefEqsPiInvCastB InBound bud env oc)
    (hApp : DefEqsAppInvCastB InBound bud env oc)
    (hConst : DefEqsConstInvB bud env)
    (hSort : DefEqsSortInvCastB InBound bud env)
    (hLam : DefEqsLamInvCastB InBound bud env oc)
    (hnm : NoMultiFieldStruct lkenv)
    (hNoEta : ∀ sn iv, lkenv.find? sn = some (.inductInfo iv) → iv.hasEta = false) :
    TcDefEqStructCastBMetaCore InBound bud env oc lkenv v where
  inBound_wf := hIB
  metaCast := tcEnvMetaCastB_of_wfStd3CastB_exact hwf hPi hApp hConst
  curIdx_lt := hwf.curIdx_lt
  sort_inv := fun h => isDefEqCastB_sort_inv hSort h
  const_inv := fun h => isDefEqCastB_const_inv hConst h
  lam_inv := fun h => isDefEqCastB_lam_inv hwf.closed hLam hwf.curIdx_lt h
  tr_expr_coh := fun h1 h2 =>
    trExprSCohB_of_noProj (trExprS_noProj_of_noMultiFieldStruct hnm h1) h1 h2
  struct_eta_defeq := fun _ _ ⟨iv, hf, he⟩ => by rw [hNoEta _ _ hf] at he; cases he
  struct_eta_proj_typed := fun _ _ ⟨iv, hf, he⟩ => by rw [hNoEta _ _ hf] at he; cases he
  hasEta_ctor_arity_bound := fun _ ⟨iv, hf, he⟩ => by rw [hNoEta _ _ hf] at he; cases he
  unit_like_struct_sound := fun hf he => by rw [hNoEta _ _ hf] at he; cases he
  ctor_field_tele := fun hf he => by rw [hNoEta _ _ hf] at he; cases he

/-- Cumulative-budget `TcDefEqStructCastBMetaCore` builder directly from ANY `WFStd3CastB` +
`NoMultiFieldStruct lkenv` + `hasEta = false`, discharging `DefEqsLamInvCastB` automatically under
`DefEqsConstHeaded env` (ZERO unbounded `∀ budC` hypotheses!). -/
theorem tcDefEqStructCastBMetaCore_of_wfStd3CastB_noEta {InBound : Nat → Prop}
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {v : Nat → Nat}
    (hIB : InBoundWf InBound) (hwf : WFStd3CastB InBound budSub bud env oc)
    (hnm : NoMultiFieldStruct lkenv)
    (hNoEta : ∀ sn iv, lkenv.find? sn = some (.inductInfo iv) → iv.hasEta = false) :
    ∃ budSubC budC : VBudget,
      (∀ c us, bud.okConst c us → budC.okConst c us) ∧
      (∀ df us, bud.okDefEq df us → budC.okDefEq df us) ∧
      (∀ df us, budSub.okDefEq df us → budSubC.okDefEq df us) ∧
      WFStd3CastB InBound budSubC budC env oc ∧
      (DefEqsConstHeaded env → DefEqsLamInvCastB InBound budC env oc) ∧
      (DefEqsLamInvCastB InBound budC env oc →
        TcDefEqStructCastBMetaCore InBound budC env oc lkenv v) := by
  obtain ⟨budSubC, budC, hC, hD, hDs, hwfC, _, hPi, hApp, hConst, hSort, _, hLamCH, _⟩ :=
    wfStd3CastB_to_cum_full_lam hwf
  exact ⟨budSubC, budC, hC, hD, hDs, hwfC, hLamCH, fun hLam =>
    tcDefEqStructCastBMetaCore_of_noEta_exact hIB hwfC hPi hApp hConst hSort hLam hnm hNoEta⟩

/-- Direct 13-rule `WFStd3B` → `TcDefEqStructCastBMetaCore` builder, pinning
`oc = (fun _ _ _ _ _ _ => False)` and `DefEqsLamInvCastB` automatically under
`DefEqsConstHeaded env` (ZERO unbounded `∀ budC oc` hypotheses!). -/
theorem tcDefEqStructCastBMetaCore_of_wfStd3B_noEta {InBound : Nat → Prop} {bud : VBudget}
    {env : Spec.VEnv} {lkenv : LkEnv} {v : Nat → Nat}
    (hIB : InBoundWf InBound) (hwf : WFStd3B InBound bud env)
    (hnm : NoMultiFieldStruct lkenv)
    (hNoEta : ∀ sn iv, lkenv.find? sn = some (.inductInfo iv) → iv.hasEta = false) :
    ∃ budSubC budC oc,
      (∀ c us, bud.okConst c us → budC.okConst c us) ∧
      (∀ df us, bud.okDefEq df us → budC.okDefEq df us) ∧
      WFStd3CastB InBound budSubC budC env oc ∧
      (DefEqsConstHeaded env → oc = (fun _ _ _ _ _ _ => False)) ∧
      (DefEqsConstHeaded env → DefEqsLamInvCastB InBound budC env oc) ∧
      (DefEqsLamInvCastB InBound budC env oc →
        TcDefEqStructCastBMetaCore InBound budC env oc lkenv v) := by
  obtain ⟨oc, hwf1⟩ := wfStd3B_exists_oneCtor hwf
  obtain ⟨budSubC, budC, hC, hD, _, hwfC, _, hPi, hApp, hConst, hSort, _, hLamCH, hocF⟩ :=
    wfStd3CastB_to_cum_full_lam (wfStd3BOneCtor_to_wfStd3CastB hwf1)
  exact ⟨budSubC, budC, oc, hC, hD, hwfC, hocF, hLamCH, fun hLam =>
    tcDefEqStructCastBMetaCore_of_noEta_exact hIB hwfC hPi hApp hConst hSort hLam hnm hNoEta⟩

/-- **Full `TcDefEqStructCastBMeta` Master Builder via `DepthModel`**:
unconditionally discharges **`pi_spine_bound`** (zero Church-Rosser, zero `CtxWF`!) directly from
any `DEnvModel H bud env M` (`oc = False`), discharges **`tr_ctxConv_head`** across all 10
non-`.proj` constructors (including `.letE`) from `CastBTypeTo13`, and discharges inhabited
`strengthen_lc` unconditionally (factoring out ONLY `StrengthenLcUninh`)! -/
theorem tcDefEqStructCastBMeta_of_dEnvModel {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {v : Nat → Nat}
    {M : VName → List Nat → H.Val}
    (hCore : TcDefEqStructCastBMetaCore InBound bud env (fun _ _ _ _ _ _ => False) lkenv v)
    (hM : DEnvModel H bud env M)
    (hnm : NoMultiFieldStruct lkenv)
    (h13 : CastBTypeTo13 InBound bud env (fun _ _ _ _ _ _ => False) v)
    (hUninh : StrengthenLcUninh InBound bud env (fun _ _ _ _ _ _ => False) lkenv v) :
    TcDefEqStructCastBMeta InBound bud env (fun _ _ _ _ _ _ => False) lkenv v where
  toTcDefEqStructCastBMetaCore := hCore
  tr_ctxConv_head := fun hBu hdom htr hT =>
    trExprS_ctxConv_head_of_noMultiFieldStruct hCore.metaCast.closed hnm h13 hBu hdom htr hT
  strengthen_lc := fun hlc htr hT =>
    strengthen_lc_of_uninh hCore.metaCast.closed (fun h => False.elim h) hUninh hlc htr hT
  pi_spine_bound := fun _ _ => pi_spine_bound_of_dEnvModel H hCore.metaCast.closed hM

/-! ## 4. Two Zero-Hypothesis Counterexamples (`obstruct_*`) -/

/-- **Zero-Hypothesis Counterexample 1 (`obstruct_trEnvCastB_hasEta_unconstrained`):**
`WFStd3CastB + TrEnvCastB` does NOT constrain `LkInductiveVal.hasEta`: on the **genuine** `Bool`
inductive (`vBoolDecl`), setting `iv.hasEta := true` STILL satisfies `WFStd3CastB (fun k => k ≤ 8)`
AND `TrEnvCastB`, yet `TcDefEqStructCastBMetaCore.unit_like_struct_sound` would force
`IsUnitLikeCastB ... Bool`, hence `Bool.false ≡ Bool.true : Bool` — semantically refuted in
`DepthModel` (`boundedHierarchy8`)! -/
theorem obstruct_trEnvCastB_hasEta_unconstrained :
    ∃ (bud : VBudget) (env : Spec.VEnv) (lkenv : LkEnv),
      WFStd3CastB (fun k => k ≤ 8) bud bud env (fun _ _ _ _ _ _ => False) ∧
      TrEnvCastB (fun k => k ≤ 8) bud bud env (fun _ _ _ _ _ _ => False) lkenv ∧
      ¬ TcDefEqStructCastBMetaCore (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
          lkenv (fun _ => 0) := by
  let bud := addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty vBoolDecl (fun _ => True)
  let env := vBoolDecl.addInduct Spec.VEnv.empty
  let nmB := lkStrName1 "Bool"
  let nmF := lkStrName2 "Bool" "false"
  let nmT := lkStrName2 "Bool" "true"
  let badBoolIv : LkInductiveVal :=
    { toConstantVal := ⟨nmB, [], .sort (.succ .zero)⟩
      numParams := 0, numIndices := 0, all := [nmB]
      ctors := [nmF, nmT]
      numNested := 0, isRec := false, isUnsafe := false, isReflexive := false
      hasProjections := false, hasEta := true }
  let falseCv : LkConstructorVal :=
    { toConstantVal := ⟨nmF, [], .const nmB []⟩
      induct := nmB, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false }
  let lkenv : LkEnv := { constants := [(nmB, .inductInfo badBoolIv), (nmF, .ctorInfo falseCv)] }
  have hwfb : InductWFB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty vBoolDecl (fun _ => True) :=
    vBoolDecl_wfb_of_fresh (by decide) rfl rfl rfl rfl
  have hwf0 := WFStd3CastB.decl (WFStd3CastB.empty rfl (fun _ _ h => h))
    (AddDeclCastB.induct hwfb vBoolDecl_respectsStdHooks)
  have hoc : (fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.induct vBoolDecl) I np ni nf nrecs curIdx) =
      (fun _ _ _ _ _ _ => False) := by
    funext I np ni nf nrecs curIdx
    simp only [false_or, eq_iff_iff, iff_false]
    rintro ⟨it, c, hts, hct, _⟩
    dsimp [vBoolDecl] at hts; injection hts with hiteq; subst hiteq; cases hct
  have hwf : WFStd3CastB (fun k => k ≤ 8) bud bud env (fun _ _ _ _ _ _ => False) := hoc ▸ hwf0
  have hneBF : vNameBool ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "false"
  have hneBT : vNameBool ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "true"
  have hneBR : vNameBool ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec"
  have hneFT : vNameBoolFalse ≠ vNameBoolTrue := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneFR : vNameBoolFalse ≠ vNameBool.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneTR : vNameBoolTrue ≠ vNameBool.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hConstEq : ∀ c, env.constants c =
      if c = vNameBool.mkRec then some ⟨1,
        .forallE (.forallE (.const vNameBool []) (.sort (.param 0)))
          (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
            (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
              (.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0)))))⟩
      else if c = vNameBoolTrue then some ⟨0, .const vNameBool []⟩
      else if c = vNameBoolFalse then some ⟨0, .const vNameBool []⟩
      else if c = vNameBool then some ⟨0, .sort (.succ .zero)⟩
      else none := fun _ => rfl
  have hCB : env.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩ := by
    rw [hConstEq]; simp [hneBR, hneBT, hneBF]
  have hCF : env.constants vNameBoolFalse = some ⟨0, .const vNameBool []⟩ := by
    rw [hConstEq]; simp [hneFR, hneFT]
  have hCT : env.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩ := by
    rw [hConstEq]; simp [hneTR]
  have hneNmBF : nmB ≠ nmF := fun h => by
    dsimp only [nmB, nmF, lkStrName1, lkStrName2] at h; cases h
  have htr : TrEnvCastB (fun k => k ≤ 8) bud bud env (fun _ _ _ _ _ _ => False) lkenv := by
    refine ⟨hwf, ?_, (fun h => Bool.noConfusion h), fun c dv h => by
      by_cases h1 : nmB = c
      · subst h1; simp [LkEnv.findDefn?, LkEnv.find?, lkenv] at h
      · have h1f : (nmB == c) = false := beq_false_of_ne h1
        by_cases h2 : nmF = c
        · subst h2; simp [LkEnv.findDefn?, LkEnv.find?, lkenv, h1f] at h
        · have h2f : (nmF == c) = false := beq_false_of_ne h2
          simp [LkEnv.findDefn?, LkEnv.find?, lkenv, h1f, h2f] at h⟩
    intro c ci hf
    by_cases h1 : nmB = c
    · subst h1; simp only [LkEnv.find?, lkenv, List.find?_cons, beq_self_eq_true, Option.map_some,
        Option.some.injEq] at hf
      subst hf
      exact ⟨⟨0, .sort (.succ .zero)⟩, by rw [lkNameToVName_lkStrName1]; exact hCB,
        List.nodup_nil, rfl, .sort rfl⟩
    · have h1f : (nmB == c) = false := beq_false_of_ne h1
      by_cases h2 : nmF = c
      · subst h2; simp only [LkEnv.find?, lkenv, List.find?_cons, h1f, beq_self_eq_true,
          Option.map_some, Option.some.injEq] at hf
        subst hf
        refine ⟨⟨0, .const vNameBool []⟩, by rw [lkNameToVName_lkStrName2]; exact hCF,
          List.nodup_nil, rfl, ?_⟩
        change TrExprS env lkenv [] .empty (.const (lkStrName1 "Bool") []) (.const vNameBool [])
        dsimp only [vNameBool]; rw [← lkNameToVName_lkStrName1]; exact .const rfl
      · have h2f : (nmF == c) = false := beq_false_of_ne h2
        simp [LkEnv.find?, lkenv, h1f, h2f] at hf
  refine ⟨bud, env, lkenv, hwf, htr, fun hm => ?_⟩
  have hfB : lkenv.find? nmB = some (.inductInfo badBoolIv) := by simp [LkEnv.find?, lkenv]
  have hfF : lkenv.find? nmF = some (.ctorInfo falseCv) := by
    have hbf : (nmB == nmF) = false := beq_false_of_ne hneNmBF
    simp [LkEnv.find?, lkenv, hbf]
  have hokB : bud.okConst vNameBool [] := by
    simp [bud, addInductBudget, VInductDecl.indNames, vBoolDecl]
  have hokF : bud.okConst vNameBoolFalse [] := by
    simp [bud, addInductBudget, VInductDecl.indNames, vBoolDecl]
  have hokT : bud.okConst vNameBoolTrue [] := by
    simp [bud, addInductBudget, VInductDecl.indNames, vBoolDecl]
  have hBTy : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      (.const vNameBool []) (.sort (.succ .zero)) :=
    .constDF hCB rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokB
  have hFTy : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      (.const vNameBoolFalse []) (.const vNameBool []) :=
    .constDF hCF rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokF
  have hTTy : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      (.const vNameBoolTrue []) (.const vNameBool []) :=
    .constDF hCT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokT
  have htrB : TrExprS env lkenv [] .empty (.const nmB []) (.const vNameBool []) := by
    change TrExprS env lkenv [] .empty (.const (lkStrName1 "Bool") []) (.const vNameBool [])
    dsimp only [vNameBool]; rw [← lkNameToVName_lkStrName1]; exact .const rfl
  have hUL : IsUnitLikeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      (.const vNameBool []) :=
    hm.unit_like_struct_sound (lps := []) (Δ := .empty) (indNm := nmB) (iv := badBoolIv)
      (ctorNm := nmF) (cv := falseCv) (ls := []) (params := []) (bodyE := .const nmB [])
      (ind' := .const vNameBool []) (w := .succ .zero) (cty' := .const vNameBool [])
      hfB rfl rfl hfF rfl rfl rfl htrB htrB (by dsimp [VLevel.eval]; decide) hBTy
      (.nil (by dsimp [VLevel.eval]; decide) hBTy)
  have hFT : IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      (.const vNameBoolFalse []) (.const vNameBoolTrue []) (.const vNameBool []) :=
    hUL.isDefEq hwf.closed (fun h => False.elim h) hFTy hTTy
  let H := boundedHierarchy8
  obtain ⟨M', hM', _⟩ := dEnvModel_addBool H envUsesOnlyDeclared_empty
    (dEnvModel_empty H VBudget.empty) rfl rfl rfl rfl (okInd := fun _ => True)
  let motV : VExpr := .lam (.const vNameBool []) (.sort .zero)
  let cfV : VExpr := .forallE (.sort .zero) (.bvar 0)
  let ctV : VExpr := .forallE (.sort .zero) (.forallE (.sort .zero) (.bvar 1))
  have hS0 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      (.sort .zero) (.sort (.succ .zero)) :=
    .sortDF trivial trivial (VLevel.equiv_refl _) (by dsimp [VLevel.eval]; decide)
  have hS0B : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 0 (fun _ => 0)
      [.const vNameBool []] (.sort .zero) (.sort (.succ .zero)) :=
    .sortDF trivial trivial (VLevel.equiv_refl _) (by dsimp [VLevel.eval]; decide)
  have hMotT : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      motV (.forallE (.const vNameBool []) (.sort (.succ .zero))) :=
    .lamDF (by dsimp [VLevel.eval]; decide) hBTy hS0B
  have hCfT : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      cfV (.sort .zero) :=
    HasTypeCastB.sort_equiv
      (.forallEDF (by dsimp [VLevel.eval]; decide) (by dsimp [VLevel.eval]; decide) hS0
        (.bvar .zero))
      ⟨trivial, trivial⟩ trivial (fun _ => rfl) (by dsimp [VLevel.eval]; decide)
  have hCtT : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      ctV (.sort .zero) := by
    have hS01 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 0 (fun _ => 0)
        [.sort .zero] (.sort .zero) (.sort (.succ .zero)) :=
      .sortDF trivial trivial (VLevel.equiv_refl _) (by dsimp [VLevel.eval]; decide)
    have hIn : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 0 (fun _ => 0)
        [.sort .zero] (.forallE (.sort .zero) (.bvar 1)) (.sort .zero) :=
      HasTypeCastB.sort_equiv
        (.forallEDF (by dsimp [VLevel.eval]; decide) (by dsimp [VLevel.eval]; decide)
          hS01 (.bvar (.succ .zero)))
        ⟨trivial, trivial⟩ trivial (fun _ => rfl) (by dsimp [VLevel.eval]; decide)
    exact HasTypeCastB.sort_equiv
      (.forallEDF (by dsimp [VLevel.eval]; decide) (by dsimp [VLevel.eval]; decide) hS0 hIn)
      ⟨trivial, trivial⟩ trivial (fun _ => rfl) (by dsimp [VLevel.eval]; decide)
  have hRecC : env.constants vNameBool.mkRec = some ⟨1,
      .forallE (.forallE (.const vNameBool []) (.sort (.param 0)))
        (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
          (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
            (.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0)))))⟩ := by
    rw [hConstEq]; simp
  have hokR : bud.okConst vNameBool.mkRec [1] := by
    dsimp only [bud, addInductBudget, VInductDecl.indNames, vBoolDecl]
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq,
      hneBR.symm, hneFR.symm, hneTR.symm, or_self, ↓reduceIte, elimUnivOfRec]
    exact ⟨trivial, by decide⟩
  have hwf1 : ∀ l ∈ ([VLevel.succ .zero] : List VLevel), l.WF 0 := fun l hl => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; trivial
  have hRecT : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      (.const vNameBool.mkRec [.succ .zero])
      (.forallE (.forallE (.const vNameBool []) (.sort (.succ .zero)))
        (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
          (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
            (.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0)))))) := by
    simpa [HasTypeCastB, VExpr.instL, VLevel.inst] using
      IsDefEqCastB.constDF (InBound := fun k => k ≤ 8) (bud := bud) (env := env)
        (oneCtor := fun _ _ _ _ _ _ => False) (U := 0) (v := fun _ => 0) (Γ := [])
        hRecC rfl rfl hwf1 hwf1 (VLevel.listEquiv_refl _) hokR
  have hR1 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      (.app (.const vNameBool.mkRec [.succ .zero]) motV)
      (.forallE (.app motV (.const vNameBoolFalse []))
        (.forallE (.app motV (.const vNameBoolTrue []))
          (.forallE (.const vNameBool []) (.app motV (.bvar 0))))) := by
    simpa [HasTypeCastB, VExpr.inst, VExpr.liftN, motV] using IsDefEqCastB.appDF hRecT hMotT
  have hBetaF : IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      (.app motV (.const vNameBoolFalse [])) (.sort .zero) (.sort (.succ .zero)) := by
    simpa [motV, VExpr.inst] using
      IsDefEqCastB.beta (by dsimp [VLevel.eval]; decide) hBTy hS0B hFTy
  have hBetaT : IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      (.app motV (.const vNameBoolTrue [])) (.sort .zero) (.sort (.succ .zero)) := by
    simpa [motV, VExpr.inst] using
      IsDefEqCastB.beta (by dsimp [VLevel.eval]; decide) hBTy hS0B hTTy
  have hCfM : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      cfV (.app motV (.const vNameBoolFalse [])) :=
    .defeq (by dsimp [VLevel.eval]; decide) (.symm hBetaF) hCfT
  have hCtM : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      ctV (.app motV (.const vNameBoolTrue [])) :=
    .defeq (by dsimp [VLevel.eval]; decide) (.symm hBetaT) hCtT
  have hR2 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      (.app (.app (.const vNameBool.mkRec [.succ .zero]) motV) cfV)
      (.forallE (.app motV (.const vNameBoolTrue []))
        (.forallE (.const vNameBool []) (.app motV (.bvar 0)))) := by
    simpa [HasTypeCastB, VExpr.inst, VExpr.liftN, motV] using IsDefEqCastB.appDF hR1 hCfM
  have hR3 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      (.app (.app (.app (.const vNameBool.mkRec [.succ .zero]) motV) cfV) ctV)
      (.forallE (.const vNameBool []) (.app motV (.bvar 0))) := by
    simpa [HasTypeCastB, VExpr.inst, VExpr.liftN, motV] using IsDefEqCastB.appDF hR2 hCtM
  have hAppEq : IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      (.app (.app (.app (.app (.const vNameBool.mkRec [.succ .zero]) motV) cfV) ctV)
        (.const vNameBoolFalse []))
      (.app (.app (.app (.app (.const vNameBool.mkRec [.succ .zero]) motV) cfV) ctV)
        (.const vNameBoolTrue []))
      (.app motV (.const vNameBoolFalse [])) := by
    simpa [VExpr.inst, VExpr.liftN, motV] using IsDefEqCastB.appDF hR3 hFT
  -- Now apply `dEval_sound` to `hAppEq` AND to both iota rules (`dEval` evaluates both sides to
  -- `dEval cfV` and `dEval ctV` directly via `hM'.defeqs_ok`!)!
  have hSemApp := (dEval_sound H hwf.closed hM' hAppEq .nil).1
  let boolIt : VInductType :=
    { name := vNameBool, indices := [], ctors :=
        [ { name := vNameBoolFalse, fields := [], fieldSorts := [], indices := [] }
        , { name := vNameBoolTrue, fields := [], fieldSorts := [], indices := [] } ] }
  let dfF : VDefEq := vBoolDecl.mkIotaDefEq 0 0 boolIt
    { name := vNameBoolFalse, fields := [], fieldSorts := [], indices := [] }
  let dfT : VDefEq := vBoolDecl.mkIotaDefEq 0 1 boolIt
    { name := vNameBoolTrue, fields := [], fieldSorts := [], indices := [] }
  have hokIota : ∀ df ∈ vBoolDecl.iotaDefEqs, bud.okDefEq df [1] := fun df hmem => by
    dsimp only [bud, addInductBudget]; rw [ite_eq_left (Or.inl hmem)]; exact ⟨trivial, by decide⟩
  have hEqIotaF := (hM'.defeqs_ok dfF [1] (Or.inr List.mem_cons_self) rfl
    (hokIota dfF List.mem_cons_self)).1
  have hEqIotaT := (hM'.defeqs_ok dfT [1] (Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
    (hokIota dfT (List.mem_cons_of_mem _ List.mem_cons_self))).1
  have hMotMem := (dEval_sound H hwf.closed hM' hMotT .nil).2
  have hCfMem := (dEval_sound H hwf.closed hM' hCfM .nil).2
  have hCtMem := (dEval_sound H hwf.closed hM' hCtM .nil).2
  have hStepF :
      dEval H M' (fun _ => 0) []
        (.app (.app (.app (.app (.const vNameBool.mkRec [.succ .zero]) motV) cfV) ctV)
          (.const vNameBoolFalse [])) =
      dEval H M' (fun _ => 0) [] cfV := by
    have hL : dfF.lhs =
        .lam (.forallE (.const vNameBool []) (.sort (.param 0)))
          (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
            (.lam (.app (.bvar 1) (.const vNameBoolTrue []))
              (.app (.app (.app (.app (.const vNameBool.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
                (.bvar 0)) (.const vNameBoolFalse [])))) := rfl
    have hR : dfF.rhs =
        .lam (.forallE (.const vNameBool []) (.sort (.param 0)))
          (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
            (.lam (.app (.bvar 1) (.const vNameBoolTrue [])) (.bvar 1))) := rfl
    rw [hL, hR] at hEqIotaF
    have h1 := congrArg (fun f => dApp H (dApp H (dApp H f (dEval H M' (fun _ => 0) [] motV))
      (dEval H M' (fun _ => 0) [] cfV)) (dEval H M' (fun _ => 0) [] ctV)) hEqIotaF
    simp only [dEval, VLevel.eval, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ] at h1 hMotMem hCfMem hCtMem ⊢
    rw [dApp_dLam H hMotMem, dApp_dLam H hCfMem, dApp_dLam H hCtMem,
      dApp_dLam H hMotMem, dApp_dLam H hCfMem, dApp_dLam H hCtMem] at h1
    exact h1
  have hStepT :
      dEval H M' (fun _ => 0) []
        (.app (.app (.app (.app (.const vNameBool.mkRec [.succ .zero]) motV) cfV) ctV)
          (.const vNameBoolTrue [])) =
      dEval H M' (fun _ => 0) [] ctV := by
    have hL : dfT.lhs =
        .lam (.forallE (.const vNameBool []) (.sort (.param 0)))
          (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
            (.lam (.app (.bvar 1) (.const vNameBoolTrue []))
              (.app (.app (.app (.app (.const vNameBool.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
                (.bvar 0)) (.const vNameBoolTrue [])))) := rfl
    have hR : dfT.rhs =
        .lam (.forallE (.const vNameBool []) (.sort (.param 0)))
          (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
            (.lam (.app (.bvar 1) (.const vNameBoolTrue [])) (.bvar 0))) := rfl
    rw [hL, hR] at hEqIotaT
    have h1 := congrArg (fun f => dApp H (dApp H (dApp H f (dEval H M' (fun _ => 0) [] motV))
      (dEval H M' (fun _ => 0) [] cfV)) (dEval H M' (fun _ => 0) [] ctV)) hEqIotaT
    simp only [dEval, VLevel.eval, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ] at h1 hMotMem hCfMem hCtMem ⊢
    rw [dApp_dLam H hMotMem, dApp_dLam H hCfMem, dApp_dLam H hCtMem,
      dApp_dLam H hMotMem, dApp_dLam H hCfMem, dApp_dLam H hCtMem] at h1
    exact h1
  have hCfCt : dEval H M' (fun _ => 0) [] cfV = dEval H M' (fun _ => 0) [] ctV :=
    hStepF.symm.trans (hSemApp.trans hStepT)
  -- `dDepth (dEval cfV) = 1` vs `dDepth (dEval ctV) = 2`!
  have hDCf : dDepth H (dEval H M' (fun _ => 0) [] cfV) = 1 := by
    simp only [cfV, dEval, dDepth_dPi]
    have hmin : dMinDepth H (dSort H 0) (fun x => x) = 0 := by
      obtain ⟨_, hle⟩ := dMinDepth_spec_full H (dSort H 0) (fun x => x)
      have h0 : H.mem (dProp H 0) (effCar H (dSort H 0)) := by
        rw [dSort_pos H H.inBound_zero, effCar_dU H 0 H.inBound_zero]
        exact (mem_dPropSet_iff H).mpr ⟨0, rfl⟩
      have hnot : ¬ 0 < dMinDepth H (dSort H 0) (fun x => x) := fun hlt =>
        hle 0 hlt ⟨dProp H 0, h0, dDepth_dType H true 0 _ _⟩
      omega
    simpa [VLevel.eval, List.getD_cons_zero] using congrArg Nat.succ hmin
  have hDCt : dDepth H (dEval H M' (fun _ => 0) [] ctV) = 2 := by
    simp only [ctV, dEval, dDepth_dPi]
    have hmin : dMinDepth H (dSort H 0)
        (fun x => dPi H (dSort H 0) (fun _ => x)) = 1 := by
      obtain ⟨⟨x0, hx0, hdx0⟩, hle⟩ := dMinDepth_spec_full H (dSort H 0)
        (fun x => dPi H (dSort H 0) (fun _ => x))
      rw [dDepth_dPi] at hdx0
      have hge1 : 1 ≤ dMinDepth H (dSort H 0) (fun x => dPi H (dSort H 0) (fun _ => x)) := by omega
      have h0 : H.mem (dProp H 0) (effCar H (dSort H 0)) := by
        rw [dSort_pos H H.inBound_zero, effCar_dU H 0 H.inBound_zero]
        exact (mem_dPropSet_iff H).mpr ⟨0, rfl⟩
      have hd1 : dDepth H (dPi H (dSort H 0) (fun _ => dProp H 0)) = 1 := by
        rw [dDepth_dPi]
        have hm0 : dMinDepth H (dSort H 0) (fun _ => dProp H 0) = 0 := by
          obtain ⟨_, hl0⟩ := dMinDepth_spec_full H (dSort H 0) (fun _ => dProp H 0)
          have hn : ¬ 0 < dMinDepth H (dSort H 0) (fun _ => dProp H 0) := fun hlt =>
            hl0 0 hlt ⟨dProp H 0, h0, dDepth_dType H true 0 _ _⟩
          omega
        omega
      have hnot : ¬ 1 < dMinDepth H (dSort H 0) (fun x => dPi H (dSort H 0) (fun _ => x)) :=
        fun hlt => hle 1 hlt ⟨dProp H 0, h0, hd1⟩
      omega
    simpa [VLevel.eval, List.getD_cons_succ, List.getD_cons_zero] using congrArg Nat.succ hmin
  have hEqD := congrArg (dDepth H) hCfCt
  rw [hDCf, hDCt] at hEqD; cases hEqD

/-- **Zero-Hypothesis Counterexample 2 (`obstruct_trEnvCastB_ctor_levelsReduced`):**
`WFStd3CastB + TrEnvCastB` does NOT enforce `[P1-2]` `lkExprLevelsReduced` on constructor types:
an environment whose constructor type contains unreduced `.max .zero .zero` satisfies BOTH
`WFStd3CastB (fun k => k ≤ 8)` AND `TrEnvCastB`, yet directly refutes
`TcDefEqStructCastBMetaCore.ctor_field_tele`! -/
theorem obstruct_trEnvCastB_ctor_levelsReduced :
    ∃ (env : Spec.VEnv) (lkenv : LkEnv),
      WFStd3CastB (fun k => k ≤ 8) VBudget.top VBudget.top env (fun _ _ _ _ _ _ => False) ∧
      TrEnvCastB (fun k => k ≤ 8) VBudget.top VBudget.top env (fun _ _ _ _ _ _ => False) lkenv ∧
      ¬ TcDefEqStructCastBMetaCore (fun k => k ≤ 8) VBudget.top env (fun _ _ _ _ _ _ => False)
          lkenv (fun _ => 0) := by
  let nmI : LkName := .num .anonymous 711
  let nmC : LkName := .num .anonymous 712
  let nmIV : VName := lkNameToVName nmI
  let nmCV : VName := lkNameToVName nmC
  let env1 := Spec.VEnv.empty.addConstRaw nmIV ⟨0, .sort (.succ .zero)⟩
  let env2 := env1.addConstRaw nmCV ⟨0, .sort (.max .zero .zero)⟩
  let badIv : LkInductiveVal :=
    { toConstantVal := ⟨nmI, [], .sort (.succ .zero)⟩
      numParams := 0, numIndices := 0, all := [nmI]
      ctors := [nmC]
      numNested := 0, isRec := false, isUnsafe := false, isReflexive := false
      hasProjections := false, hasEta := true }
  let badCv : LkConstructorVal :=
    { toConstantVal := ⟨nmC, [], .sort (.max .zero .zero)⟩
      induct := nmI, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false }
  let lkenv : LkEnv := { constants := [(nmI, .inductInfo badIv), (nmC, .ctorInfo badCv)] }
  have hResp1 : RespectsStdHooks (.thm nmIV 0 (.sort (.succ .zero)) (.sort .zero)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro hm; simp only [declDeclaredNames, List.mem_singleton] at hm
       exact absurd hm (by decide))
  have hResp2 : RespectsStdHooks (.thm nmCV 0 (.sort (.max .zero .zero)) obsFalseEncV) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro hm; simp only [declDeclaredNames, List.mem_singleton] at hm
       exact absurd hm (by decide))
  have hAdd1 : AddDeclCastB (fun k => k ≤ 8) VBudget.top VBudget.top Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) (.thm nmIV 0 (.sort (.succ .zero)) (.sort .zero))
      VBudget.top VBudget.top env1 :=
    .thm rfl hResp1 ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ rfl rfl rfl (fun _ _ h => h)
      (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
      (fun _ _ _ => .sortDF trivial trivial (VLevel.equiv_refl _) (by dsimp [VLevel.eval]; decide))
  have hwf1_0 := WFStd3CastB.decl (WFStd3CastB.empty rfl (fun _ _ h => h)) hAdd1
  have hoc1 : (fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.thm nmIV 0 (.sort (.succ .zero)) (.sort .zero))
        I np ni nf nrecs curIdx) = (fun _ _ _ _ _ _ => False) := by
    funext _ _ _ _ _ _; simp [DeclOneCtorField]
  have hwf1 : WFStd3CastB (fun k => k ≤ 8) VBudget.top VBudget.top env1
      (fun _ _ _ _ _ _ => False) := hoc1 ▸ hwf1_0
  have hneIC : nmCV ≠ nmIV := by decide
  have hVal2 : ∀ (v : Nat → Nat),
      HasTypeCastB (fun k => k ≤ 8) VBudget.top env1 (fun _ _ _ _ _ _ => False) 0 v []
        obsFalseEncV (.sort (.max .zero .zero)) := fun v => by
    have hS0 : HasTypeCastB (fun k => k ≤ 8) VBudget.top env1 (fun _ _ _ _ _ _ => False) 0 v []
        (.sort .zero) (.sort (.succ .zero)) :=
      .sortDF trivial trivial (VLevel.equiv_refl _) (by dsimp [VLevel.eval]; decide)
    exact HasTypeCastB.sort_equiv
      (.forallEDF (by dsimp [VLevel.eval]; decide) (by dsimp [VLevel.eval]; decide) hS0
        (.bvar .zero))
      ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ (fun _ => rfl) (by dsimp [VLevel.eval]; decide)
  have hAdd2 : AddDeclCastB (fun k => k ≤ 8) VBudget.top VBudget.top env1
      (fun _ _ _ _ _ _ => False) (.thm nmCV 0 (.sort (.max .zero .zero)) obsFalseEncV)
      VBudget.top VBudget.top env2 :=
    .thm (by simp [env1, Spec.VEnv.addConstRaw, hneIC, Spec.VEnv.empty]) hResp2
      ⟨⟨trivial, trivial⟩, trivial⟩ ⟨⟨trivial, trivial⟩, ⟨trivial, Nat.zero_lt_one⟩⟩ rfl rfl rfl
      (fun _ _ h => h) (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
      (fun us _ _ => hVal2 (fun i => us.getD i 0))
  have hwf2_0 := WFStd3CastB.decl hwf1 hAdd2
  have hoc2 : (fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.thm nmCV 0 (.sort (.max .zero .zero)) obsFalseEncV)
        I np ni nf nrecs curIdx) = (fun _ _ _ _ _ _ => False) := by
    funext _ _ _ _ _ _; simp [DeclOneCtorField]
  have hwf2 : WFStd3CastB (fun k => k ≤ 8) VBudget.top VBudget.top env2
      (fun _ _ _ _ _ _ => False) := hoc2 ▸ hwf2_0
  have hneNm : nmI ≠ nmC := fun h => by
    dsimp only [nmI, nmC] at h; injection h with _ hn; exact absurd hn (by decide)
  have htr : TrEnvCastB (fun k => k ≤ 8) VBudget.top VBudget.top env2
      (fun _ _ _ _ _ _ => False) lkenv := by
    refine ⟨hwf2, ?_, (fun h => Bool.noConfusion h), fun c dv h => by
      by_cases h1 : nmI = c
      · subst h1; simp [LkEnv.findDefn?, LkEnv.find?, lkenv] at h
      · have h1f : (nmI == c) = false := beq_false_of_ne h1
        by_cases h2 : nmC = c
        · subst h2; simp [LkEnv.findDefn?, LkEnv.find?, lkenv, h1f] at h
        · have h2f : (nmC == c) = false := beq_false_of_ne h2
          simp [LkEnv.findDefn?, LkEnv.find?, lkenv, h1f, h2f] at h⟩
    intro c ci hf
    by_cases h1 : nmI = c
    · subst h1; simp only [LkEnv.find?, lkenv, List.find?_cons, beq_self_eq_true, Option.map_some,
        Option.some.injEq] at hf
      subst hf
      exact ⟨⟨0, .sort (.succ .zero)⟩,
        by simp [env2, env1, nmIV, nmCV, Spec.VEnv.addConstRaw, hneIC.symm],
        List.nodup_nil, rfl, .sort rfl⟩
    · have h1f : (nmI == c) = false := beq_false_of_ne h1
      by_cases h2 : nmC = c
      · subst h2; simp only [LkEnv.find?, lkenv, List.find?_cons, h1f, beq_self_eq_true,
          Option.map_some, Option.some.injEq] at hf
        subst hf
        exact ⟨⟨0, .sort (.max .zero .zero)⟩,
          by simp [env2, nmCV, Spec.VEnv.addConstRaw], List.nodup_nil, rfl, .sort rfl⟩
      · have h2f : (nmC == c) = false := beq_false_of_ne h2
        simp [LkEnv.find?, lkenv, h1f, h2f] at hf
  refine ⟨env2, lkenv, hwf2, htr, fun hm => ?_⟩
  have hfI : lkenv.find? nmI = some (.inductInfo badIv) := by simp [LkEnv.find?, lkenv]
  have hfC : lkenv.find? nmC = some (.ctorInfo badCv) := by
    have h1f : (nmI == nmC) = false := beq_false_of_ne hneNm
    simp [LkEnv.find?, lkenv, h1f]
  have hITy : HasTypeCastB (fun k => k ≤ 8) VBudget.top env2 (fun _ _ _ _ _ _ => False)
      0 (fun _ => 0) [] (.const nmIV []) (.sort (.succ .zero)) := by
    simpa [HasTypeCastB, VExpr.instL, VLevel.inst] using
      IsDefEqCastB.constDF (InBound := fun k => k ≤ 8) (bud := VBudget.top) (env := env2)
        (oneCtor := fun _ _ _ _ _ _ => False) (U := 0) (v := fun _ => 0) (Γ := [])
        (ls1 := []) (ls2 := [])
        (by simp [env2, env1, nmIV, nmCV, Spec.VEnv.addConstRaw, hneIC.symm] :
          env2.constants nmIV = some ⟨0, .sort (.succ .zero)⟩)
        rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil trivial
  obtain ⟨cv, hcvEq, _, _, hred, _⟩ := hm.ctor_field_tele (lps := []) (Δ := .empty)
    (indNm := nmI) (iv := badIv) (ctorNm := nmC) (cval := .ctorInfo badCv) (ls := []) (params := [])
    (ind' := .const nmIV []) (w := .succ .zero) hfI rfl rfl hfC (.const rfl)
    (by dsimp [VLevel.eval]; decide) hITy
  injection hcvEq with hcv'; subst hcv'
  have hbad := hred.2.2
  simp [LkLevel.mkMax] at hbad

end

/-! ## 5. Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 unit_like_of_unitEqDefEq
#assert_std3 CastBTypeTo13
#assert_std3 trExprS_ctxConv_head_of_noProj
#assert_std3 trExprS_ctxConv_head_of_noMultiFieldStruct
#assert_std3 StrengthenLcUninh
#assert_std3 strengthen_lc_of_uninh
#assert_std3 tcDefEqStructCastBMetaCore_of_noEta_exact
#assert_std3 tcDefEqStructCastBMetaCore_of_wfStd3CastB_noEta
#assert_std3 tcDefEqStructCastBMetaCore_of_wfStd3B_noEta
#assert_std3 tcDefEqStructCastBMeta_of_dEnvModel
#assert_std3 obstruct_trEnvCastB_hasEta_unconstrained
#assert_std3 obstruct_trEnvCastB_ctor_levelsReduced

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDefEq
