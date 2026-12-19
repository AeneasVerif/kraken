/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpMeta
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Discharge of `TcInferCastBMeta` (4 Fields + `TcCastMeta`) & `TcEnvProjCastBMeta`
(5 Fields) (`SingleFile/UnivMetaCicInfer`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) pure CIC meta-theory discharge for:

1. **`TcInferCastBMeta`** (`UnivTcInferCastBWpMeta:253`):
   - `toTcCastMeta` & `const_inv`: **100% unconditionally discharged** from `WFStd3CastB` +
     `InBoundWf`,
   - `tr_defeq_castB`: **100% unconditionally discharged** on every `NoMultiFieldStruct lkenv`
     (`tr_defeq_castB_of_noMultiFieldStruct`, ZERO `DefEqsLamInvCastB` needed!), and reduced to
     `.proj`-only `TrProjCastBCoh` across all 11 constructors (including `.letE`) in general
     (`trExprCastB_castB_coherent`),
   - `lam_inv`: discharged from `DefEqsLamInvCastB` (`isDefEqCastB_lam_inv`); strictly obstructed
     on `addInductBudget (fun k => k ≤ 8)` (`obstruct_lam_inv_induct_sort8`),
   - `pi_dom_eq`: global `PiDomEqCastB` is provably **`False`** on EVERY `env.Closed` (and every
     env with an undeclared constant), and unscoped (`dom := fun _ _ => True`) `pi_dom_eq` is
     provably **`False`** even on `VEnv.empty` (`obstruct_global_piDomEqCastB_false`,
     `obstruct_global_piDomEqCastB_false_closed`, `obstruct_pi_dom_eq_unscoped_undeclared`,
     `obstruct_pi_dom_eq_unscoped_sort8`)!
2. **`TcEnvProjCastBMeta`** (`UnivTcInferCastBWpMeta:719`):
   - `const_proj_instL`: **100% unconditionally discharged** under `NoMultiFieldStruct lkenv`, and
     under non-collapsing `uTy.IsZero ↔ (uTy.inst us').IsZero` for general structures
     (`trProjCastB_instL_of_noCollapse`),
   - `hasProj_wf`, `hasProj_param_wellTyped`, `hasProj_field_rec`: **100% unconditionally
     discharged** whenever `∀ sn iv, lkenv.find? sn = some (.inductInfo iv) →
     iv.hasProjections = false` (obstructed without it by `obstruct_trEnvCastB_hasProj_wf`),
   - `consts_tr`: **100% unconditionally discharged** at `InBound := fun _ => True, VBudget.top`
     from `TrEnv'` + `.letE`/`.proj`-free constant types (`consts_tr_of_trEnv'_top`), and strictly
     obstructed at `Sort 0..8` by `obstruct_wfStd3CastB_const_type_sort8`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicInfer

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpMeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaCicInfer leaked arch imports: {arch.toList}"

private theorem vLCtxEntries_lookupBVar_defeq_inf {InBound bud env oc U v}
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

private theorem vLCtxEntries_lookupFVar_defeq_inf {InBound bud env oc U v}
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
      · rw [hfe] at h1 ⊢; injection h1 with h; subst h; exact ⟨_, rfl, Or.inl rfl⟩
      · have hff : (fv == id) = false := by cases h : (fv == id) <;> simp_all
        rw [hff] at h1 ⊢; simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h1
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨e1', he1', rfl⟩ := h1; obtain ⟨e2', he2', hrel⟩ := ih he1'
        refine ⟨e2'.liftN 1 0, by rw [he2']; rfl, ?_⟩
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
      · rw [hfe] at h1 ⊢; injection h1 with h; subst h; exact ⟨_, rfl, Or.inl rfl⟩
      · have hff : (fv == id) = false := by cases h : (fv == id) <;> simp_all
        rw [hff] at h1 ⊢; simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h1
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨e1', he1', rfl⟩ := h1; obtain ⟨e2', he2', hrel⟩ := ih he1'
        refine ⟨e2'.liftN 1 0, by rw [he2']; rfl, ?_⟩
        rcases hrel with rfl | ⟨T0, hd0⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨T0.liftN 1 0, hd0.liftN hcl hcur (CtxLift.zero (Δ := [ty1]) rfl)⟩
  | @vletEq fv? _ _ _ _ _ _ ih =>
    intro id e1 h1; cases fv? with
    | none => exact ih h1
    | some fv =>
      simp only [vLCtxLookupFVar] at h1 ⊢
      by_cases hfe : (fv == id) = true
      · rw [hfe] at h1 ⊢; injection h1 with h; subst h; exact ⟨_, rfl, Or.inl rfl⟩
      · have hff : (fv == id) = false := by cases h : (fv == id) <;> simp_all
        rw [hff] at h1 ⊢; exact ih h1
  | @vletConv fv? _ _ _ _ _ _ _ hval ih =>
    intro id e1 h1; cases fv? with
    | none => exact ih h1
    | some fv =>
      simp only [vLCtxLookupFVar] at h1 ⊢
      by_cases hfe : (fv == id) = true
      · rw [hfe] at h1 ⊢; injection h1 with h; subst h; exact ⟨_, rfl, Or.inr ⟨_, hval⟩⟩
      · have hff : (fv == id) = false := by cases h : (fv == id) <;> simp_all
        rw [hff] at h1 ⊢; exact ih h1

private theorem vExpr_instL_apps_inf (ls : List VLevel) (f : VExpr) :
    ∀ (args : List VExpr), (VExpr.apps f args).instL ls = VExpr.apps (f.instL ls)
      (args.map (VExpr.instL ls))
  | [] => rfl
  | a :: rest => by
    simp only [VExpr.apps, List.foldl_cons, List.map_cons]
    exact vExpr_instL_apps_inf ls (.app f a) rest

private theorem vExpr_instL_lams_inf (ls : List VLevel) :
    ∀ (doms : List VExpr) (body : VExpr),
      (VExpr.lams doms body).instL ls = VExpr.lams (doms.map (VExpr.instL ls)) (body.instL ls)
  | [], _ => rfl
  | d :: ds, body => by
    change VExpr.lam (d.instL ls) ((VExpr.lams ds body).instL ls) =
      VExpr.lam (d.instL ls) (VExpr.lams (ds.map (VExpr.instL ls)) (body.instL ls))
    exact congrArg (VExpr.lam _) (vExpr_instL_lams_inf ls ds body)

private theorem vExpr_instL_inst_inf (ls : List VLevel) :
    ∀ (e a : VExpr) (k : Nat), (e.inst a k).instL ls = (e.instL ls).inst (a.instL ls) k
  | .bvar i, a, k => by
    simp only [VExpr.inst, VExpr.instL]
    by_cases h1 : i < k
    · simp [h1, VExpr.instL]
    · by_cases h2 : i = k
      · simp [h2, VExpr.instL_liftN]
      · simp [h1, h2, VExpr.instL]
  | .sort _, _, _ | .const _ _, _, _ => rfl
  | .app f x, a, k => by
    simp only [VExpr.inst, VExpr.instL, vExpr_instL_inst_inf ls f a k,
      vExpr_instL_inst_inf ls x a k]
  | .lam A b, a, k => by
    simp only [VExpr.inst, VExpr.instL, vExpr_instL_inst_inf ls A a k,
      vExpr_instL_inst_inf ls b a (k + 1)]
  | .forallE A B, a, k => by
    simp only [VExpr.inst, VExpr.instL, vExpr_instL_inst_inf ls A a k,
      vExpr_instL_inst_inf ls B a (k + 1)]

private theorem vExpr_hasBVar_instL_inf (ls : List VLevel) :
    ∀ (e : VExpr) (k : Nat), (e.instL ls).hasBVar k = e.hasBVar k
  | .bvar _, _ | .sort _, _ | .const _ _, _ => rfl
  | .app f a, k => by
    simp only [VExpr.instL, VExpr.hasBVar, vExpr_hasBVar_instL_inf ls f k,
      vExpr_hasBVar_instL_inf ls a k]
  | .lam A b, k => by
    simp only [VExpr.instL, VExpr.hasBVar, vExpr_hasBVar_instL_inf ls A k,
      vExpr_hasBVar_instL_inf ls b (k + 1)]
  | .forallE A B, k => by
    simp only [VExpr.instL, VExpr.hasBVar, vExpr_hasBVar_instL_inf ls A k,
      vExpr_hasBVar_instL_inf ls B (k + 1)]

private theorem vLevel_eval_inst_inf (v : Nat → Nat) (ls : List VLevel) :
    ∀ l : VLevel, (l.inst ls).eval v = l.eval (fun i => (ls.map (VLevel.eval v)).getD i 0)
  | .zero => rfl
  | .succ l => by simp [VLevel.inst, VLevel.eval, vLevel_eval_inst_inf v ls l]
  | .max a b | .imax a b => by
    simp [VLevel.inst, VLevel.eval, vLevel_eval_inst_inf v ls a, vLevel_eval_inst_inf v ls b]
  | .param i => by
    simp only [VLevel.inst, VLevel.eval, List.getD, List.getElem?_map]; cases ls[i]? <;> rfl

private theorem vLevel_wf_inst_inf {U U' : Nat} {ls : List VLevel}
    (hwf : ∀ l ∈ ls, l.WF U') (l : VLevel) (hl : l.WF U) : (l.inst ls).WF U' := by
  induction l with
  | zero => trivial
  | succ _ ih => exact ih hl
  | max _ _ ih1 ih2 | imax _ _ ih1 ih2 => exact ⟨ih1 hl.1, ih2 hl.2⟩
  | param i =>
    simp only [VLevel.inst, List.getD]
    cases h : ls[i]? with
    | none => trivial
    | some x => exact hwf x (List.mem_of_getElem? h)

private theorem vLevel_inst_inst_inf (ls us' : List VLevel) :
    ∀ l : VLevel, (l.inst ls).inst us' = l.inst (ls.map (VLevel.inst us'))
  | .zero => rfl
  | .succ l => congrArg VLevel.succ (vLevel_inst_inst_inf ls us' l)
  | .max a b => by
    simp only [VLevel.inst, vLevel_inst_inst_inf ls us' a, vLevel_inst_inst_inf ls us' b]
  | .imax a b => by
    simp only [VLevel.inst, vLevel_inst_inst_inf ls us' a, vLevel_inst_inst_inf ls us' b]
  | .param i => by
    simp only [VLevel.inst, List.getD, List.getElem?_map]
    cases ls[i]? <;> rfl

private theorem vExpr_instL_instL_inf (ls us' : List VLevel) :
    ∀ e : VExpr, (e.instL ls).instL us' = e.instL (ls.map (VLevel.inst us'))
  | .bvar _ => rfl
  | .sort l => congrArg VExpr.sort (vLevel_inst_inst_inf ls us' l)
  | .const c l0 => by
    simp only [VExpr.instL, List.map_map]; congr 1
    exact List.map_congr_left fun l _ => vLevel_inst_inst_inf ls us' l
  | .app f a => by
    simp only [VExpr.instL, vExpr_instL_instL_inf ls us' f, vExpr_instL_instL_inf ls us' a]
  | .lam A b => by
    simp only [VExpr.instL, vExpr_instL_instL_inf ls us' A, vExpr_instL_instL_inf ls us' b]
  | .forallE A B => by
    simp only [VExpr.instL, vExpr_instL_instL_inf ls us' A, vExpr_instL_instL_inf ls us' B]

public section

/-! ## 1. `.proj`-Only Coherence & `InstL` Discharge for `TrExprCastB` / `TrProjCastB` -/

/-- Minimal `.proj`-only coherence contract for 19-rule `TrProjCastB`: automatically empty
(`False.elim`) on every `NoMultiFieldStruct lkenv`! -/
@[expose] def TrProjCastBCoh (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) : Prop :=
  ∀ {U v Γ sn idx e1' e2' eTy1 eTy2 projE1 projE2 projTy1 projTy2},
    IsDefEqCastB InBound bud env oc U v Γ e1' e2' eTy1 →
    HasTypeCastB InBound bud env oc U v Γ e2' eTy2 →
    TrProjCastB InBound bud env oc lkenv U v Γ sn idx e1' eTy1 projE1 projTy1 →
    TrProjCastB InBound bud env oc lkenv U v Γ sn idx e2' eTy2 projE2 projTy2 →
    IsDefEqCastB InBound bud env oc U v Γ projE1 projE2 projTy1

theorem trProjCastBCoh_of_noMultiFieldStruct {InBound bud env oc lkenv}
    (hnm : NoMultiFieldStruct lkenv) : TrProjCastBCoh InBound bud env oc lkenv :=
  fun _ _ hpr1 _ => False.elim (trProjCastB_false_of_noMultiFieldStruct hnm hpr1)

/-- **Full 11-Constructor `TrExprCastB` Coherence** (including `.letE` and `.proj`!) reduced
exclusively to `.proj`-level `TrProjCastBCoh`! -/
theorem trExprCastB_castB_coherent_ctx {InBound bud env oc lkenv}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hLam : DefEqsLamInvCastB InBound bud env oc)
    (hProj : TrProjCastBCoh InBound bud env oc lkenv)
    {lps : List LkName} {v : Nat → Nat} {Δ1 Δ2 : VLCtx} {e : LkExpr} {e1 e2 T : VExpr}
    (hΔ : VLCtxDefEqCastB InBound bud env oc lps.length v Δ1 Δ2)
    (h1 : TrExprCastB InBound bud env oc lkenv lps v Δ1 e e1)
    (h2 : TrExprCastB InBound bud env oc lkenv lps v Δ2 e e2)
    (hT : HasTypeCastB InBound bud env oc lps.length v Δ1.toVCtx e1 T) :
    IsDefEqCastB InBound bud env oc lps.length v Δ1.toVCtx e1 e2 T := by
  induction h1 generalizing Δ2 e2 T with
  | bvar hl1 =>
    cases h2 with | bvar hl2 =>
    obtain ⟨e2', hl2', hrel⟩ :=
      vLCtxEntries_lookupBVar_defeq_inf hmE.metaCast.closed hmE.curIdx_lt hΔ hl1
    rw [VLCtx.lookupBVar] at hl2; rw [hl2] at hl2'; injection hl2' with hEq; subst hEq
    rcases hrel with rfl | ⟨_, hd⟩
    · exact hT
    · exact .defeq_cast hd hT
  | fvar hl1 =>
    cases h2 with | fvar hl2 =>
    obtain ⟨e2', hl2', hrel⟩ :=
      vLCtxEntries_lookupFVar_defeq_inf hmE.metaCast.closed hmE.curIdx_lt hΔ hl1
    rw [VLCtx.lookupFVar] at hl2; rw [hl2] at hl2'; injection hl2' with hEq; subst hEq
    rcases hrel with rfl | ⟨_, hd⟩
    · exact hT
    · exact .defeq_cast hd hT
  | sort hl1 =>
    cases h2 with | sort hl2 => rw [hl1] at hl2; injection hl2 with h; subst h; exact hT
  | const hl1 =>
    cases h2 with | const hl2 => rw [hl1] at hl2; injection hl2 with h; subst h; exact hT
  | app _ _ ihf iha =>
    cases h2 with | app hf2 ha2 =>
    obtain ⟨A, B, hfT, haT⟩ := hmE.metaCast.app_inv hT
    exact .defeq_cast (.appDF (ihf hΔ hf2 hfT) (iha hΔ ha2 haT)) hT
  | lam _ _ iht ihb =>
    cases h2 with | lam ht2 hb2 =>
    obtain ⟨uA, B, hBuA, hAT, hbT⟩ :=
      isDefEqCastB_lam_inv hmE.metaCast.closed hLam hmE.curIdx_lt hT
    have hdeqA := iht hΔ ht2 hAT
    have hdeqB := ihb (.vlamConv hΔ hBuA hdeqA) hb2 hbT
    exact .defeq_cast (.lamDF hBuA hdeqA hdeqB) hT
  | forallE _ _ iht ihb =>
    cases h2 with | forallE ht2 hb2 =>
    obtain ⟨uA, hBuA, hAT⟩ := hmE.metaCast.pi_inv hT
    obtain ⟨uB, hBuB, hBT⟩ := hmE.metaCast.pi_inv_cod hT
    have hdeqA := iht hΔ ht2 hAT
    have hdeqB := ihb (.vlamConv hΔ hBuA hdeqA) hb2 hBT
    exact .defeq_cast (.forallEDF hBuA hBuB hdeqA hdeqB) hT
  | letE _ _ _ _ hVal1 _ _ ihv ihb =>
    cases h2 with | letE _ hv2 _ _ _ hb2 =>
    have hdeqV := ihv hΔ hv2 hVal1
    exact ihb (.vletConv hΔ hdeqV) hb2 hT
  | lit => cases h2; exact hT
  | mdata _ ih => cases h2 with | mdata h2' => exact ih hΔ h2' hT
  | proj _ hTe1 hpr1 ih =>
    cases h2 with | proj he2 hTe2 hpr2 =>
    have hdeqE := ih hΔ he2 hTe1
    have hcc := hΔ.toCtxConv.symm
    have hTe2' := isDefEqCastB_ctxConv hcc hTe2
    have hpr2' := trProjCastB_ctxConv hcc hpr2
    exact .defeq_cast (hProj hdeqE hTe2' hpr1 hpr2') hT

theorem trExprCastB_castB_coherent {InBound bud env oc lkenv}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hLam : DefEqsLamInvCastB InBound bud env oc)
    (hProj : TrProjCastBCoh InBound bud env oc lkenv)
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {e : LkExpr} {e1 e2 T : VExpr}
    (h1 : TrExprCastB InBound bud env oc lkenv lps v Δ e e1)
    (h2 : TrExprCastB InBound bud env oc lkenv lps v Δ e e2)
    (hT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e1 T) :
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e1 e2 T :=
  trExprCastB_castB_coherent_ctx hmE hLam hProj (VLCtxDefEqCastB.refl Δ) h1 h2 hT

/-- **100% Unconditional `tr_defeq_castB`** on ANY `NoMultiFieldStruct lkenv` (ZERO `TcCastMeta`,
ZERO `DefEqsLamInvCastB` needed — literal syntactic equality `e1 = e2`!). -/
theorem tr_defeq_castB_of_noMultiFieldStruct {InBound bud env oc lkenv}
    (hnm : NoMultiFieldStruct lkenv)
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {e : LkExpr} {e1 e2 T : VExpr}
    (h1 : TrExprCastB InBound bud env oc lkenv lps v Δ e e1)
    (h2 : TrExprCastB InBound bud env oc lkenv lps v Δ e e2)
    (hT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e1 T) :
    IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e1 e2 T := by
  have hnp := trExprCastB_noProj_of_noMultiFieldStruct hnm h1
  rw [trExprCastB_eq_of_noProj hnp h1 h2] at hT ⊢; exact hT

/-- **100% Unconditional `TrProjCastBInstLSafe`** on ANY `NoMultiFieldStruct lkenv`! -/
theorem trProjCastB_instL_of_noMultiFieldStruct {InBound bud env oc lkenv U U' v us'}
    (hnm : NoMultiFieldStruct lkenv) :
    TrProjCastBInstLSafe InBound bud env oc lkenv U U' v us' :=
  fun hpr => False.elim (trProjCastB_false_of_noMultiFieldStruct hnm hpr)

private theorem trProjPeelParamsCastB_instL {InBound bud env oc U U' v us'}
    (hwf : ∀ l ∈ us', l.WF U') {Γ r ps rOut}
    (h : TrProjPeelParamsCastB InBound bud env oc U
      (fun i => (us'.map (VLevel.eval v)).getD i 0) Γ r ps rOut) :
    TrProjPeelParamsCastB InBound bud env oc U' v (Γ.map (VExpr.instL us'))
      (r.instL us') (ps.map (VExpr.instL us')) (rOut.instL us') := by
  induction h with
  | nil => exact .nil
  | @cons r0 dom body p ps0 rOut0 u hBu hEq hp _ ih =>
    have hBu' : InBound ((u.inst us').eval v) := by rwa [vLevel_eval_inst_inf]
    have hEq' : IsDefEqCastB InBound bud env oc U' v (Γ.map (VExpr.instL us'))
        (r0.instL us') (.forallE (dom.instL us') (body.instL us')) (.sort (u.inst us')) :=
      isDefEqCastB_instL hwf hEq
    have hp' := isDefEqCastB_instL hwf hp
    rw [vExpr_instL_inst_inf] at ih
    exact .cons hBu' hEq' hp' ih

private theorem isRecProjAppCastB_instL {InBound bud env oc U U' v us'}
    (hwf : ∀ l ∈ us', l.WF U') {Γ I ls params idxs e' isRec nfields curIdx s projE projTy}
    (h : IsRecProjAppCastB InBound bud env oc U
      (fun i => (us'.map (VLevel.eval v)).getD i 0) Γ I ls params idxs e' isRec nfields curIdx s
      projE projTy) :
    IsRecProjAppCastB InBound bud env oc U' v (Γ.map (VExpr.instL us')) I
      (ls.map (VLevel.inst us')) (params.map (VExpr.instL us')) (idxs.map (VExpr.instL us'))
      (e'.instL us') isRec nfields curIdx (s.inst us') (projE.instL us') (projTy.instL us') := by
  obtain ⟨rci, recLs, motive, minor, motiveDom, motiveBody, fieldTys, ihTys,
    hrc, hrecLs, hlen, hwfR, hmLen, hmEq, hBs, hmDef, hlt, hfLen, hisR, hminEq, hpEq, hpT⟩ := h
  refine ⟨rci, recLs.map (VLevel.inst us'), motive.instL us', minor.instL us',
    motiveDom.map (VExpr.instL us'), motiveBody.instL us',
    fieldTys.map (VExpr.instL us'), ihTys.map (VExpr.instL us'),
    hrc, hrecLs.elim (fun h => Or.inl (by simp [h])) (fun h => Or.inr (by simp [h])),
    by simp [hlen], fun l hl => ?_, by simp [hmLen], ?_, by rwa [vLevel_eval_inst_inf], ?_,
    hlt, by simp [hfLen], fun hr => by simp [hisR hr], ?_, ?_, isDefEqCastB_instL hwf hpT⟩
  · obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl; exact vLevel_wf_inst_inf hwf l0 (hwfR l0 hl0)
  · rw [hmEq, vExpr_instL_lams_inf]
  · have hm' := isDefEqCastB_instL hwf hmDef
    simpa [vExpr_instL_apps_inf, VExpr.instL, List.map_append] using hm'
  · rw [hminEq, vExpr_instL_lams_inf, List.map_append, List.length_map]; rfl
  · rw [hpEq, vExpr_instL_apps_inf]; simp [VExpr.instL, List.map_append]

private theorem trProjFieldsCastB_instL {InBound bud env oc U U' v us'}
    (hwf : ∀ l ∈ us', l.WF U') {Γ I ls params idxs e' isRec nfields} {P1 P2 : Prop}
    (hP : P2 → P1) {r curIdx rem projE projTy}
    (h : TrProjFieldsCastB InBound bud env oc U
      (fun i => (us'.map (VLevel.eval v)).getD i 0) Γ I ls params idxs e' isRec nfields P1
      r curIdx rem projE projTy) :
    TrProjFieldsCastB InBound bud env oc U' v (Γ.map (VExpr.instL us')) I
      (ls.map (VLevel.inst us')) (params.map (VExpr.instL us')) (idxs.map (VExpr.instL us'))
      (e'.instL us') isRec nfields P2 (r.instL us') curIdx rem (projE.instL us')
      (projTy.instL us') := by
  induction h with
  | done hBu hEq hBs hDom hProp hRec =>
    exact .done (by rwa [vLevel_eval_inst_inf]) (isDefEqCastB_instL hwf hEq)
      (by rwa [vLevel_eval_inst_inf]) (isDefEqCastB_instL hwf hDom)
      (fun hp2 => isDefEqCastB_instL hwf (hProp (hP hp2))) (isRecProjAppCastB_instL hwf hRec)
  | stepNonDep hBu hEq hnb _ ih =>
    rw [vExpr_instL_inst_inf] at ih
    exact .stepNonDep (by rwa [vLevel_eval_inst_inf]) (isDefEqCastB_instL hwf hEq)
      (by rwa [vExpr_hasBVar_instL_inf]) ih
  | stepDep hBu hEq hhb hBs hDom hProp hRec _ ih =>
    rw [vExpr_instL_inst_inf] at ih
    exact .stepDep (by rwa [vLevel_eval_inst_inf]) (isDefEqCastB_instL hwf hEq)
      (by rwa [vExpr_hasBVar_instL_inf]) (by rwa [vLevel_eval_inst_inf])
      (isDefEqCastB_instL hwf hDom) (fun hp2 => isDefEqCastB_instL hwf (hProp (hP hp2)))
      (isRecProjAppCastB_instL hwf hRec) ih

/-- **General `TrProjCastBInstLSafe` Discharge** for arbitrary (even multi-field!) structures
whenever level instantiation does not collapse a `Type` structure into `Prop`
(`(uTy.inst us').IsZero → uTy.IsZero`)! -/
theorem trProjCastB_instL_of_noCollapse {InBound bud env oc lkenv U U' v us'}
    (hwf : ∀ l ∈ us', l.WF U')
    (hNoCollapse : ∀ {Γ sn idx e' eTy projE projTy iv ctorNm cv cci ls params idxs uTy rFields},
      lkenv.find? sn = some (.inductInfo iv) → iv.ctors = [ctorNm] →
      lkenv.find? ctorNm = some (.ctorInfo cv) → env.constants (lkNameToVName ctorNm) = some cci →
      ls.length = cci.uvars → (∀ l ∈ ls, l.WF U) →
      IsDefEqCastB InBound bud env oc U (fun i => (us'.map (VLevel.eval v)).getD i 0) Γ eTy
        (VExpr.apps (.const (lkNameToVName sn) ls) (params ++ idxs)) (.sort uTy) →
      TrProjPeelParamsCastB InBound bud env oc U (fun i => (us'.map (VLevel.eval v)).getD i 0) Γ
        (cci.type.instL ls) params rFields →
      TrProjFieldsCastB InBound bud env oc U (fun i => (us'.map (VLevel.eval v)).getD i 0) Γ
        (lkNameToVName sn) ls params idxs e' iv.isRec cv.numFields uTy.IsZero rFields 0 idx
        projE projTy →
      (uTy.inst us').IsZero → uTy.IsZero) :
    TrProjCastBInstLSafe InBound bud env oc lkenv U U' v us' := by
  intro Γ sn idx e' eTy projE projTy hpr
  obtain ⟨iv, ctorNm, cv, cci, ls, params, idxs, uTy, rFields,
    hsn, hct, hcv, hind, hnp, hidx, hcci, hlen, hwfLs, hpLen, hiLen, hBu, hTyEq, hPeel, hFlds⟩ :=
    hpr
  have hPeel' := trProjPeelParamsCastB_instL hwf hPeel
  have hcomp : (cci.type.instL ls).instL us' = cci.type.instL (ls.map (VLevel.inst us')) :=
    vExpr_instL_instL_inf ls us' cci.type
  rw [hcomp] at hPeel'
  have hTyEq' : IsDefEqCastB InBound bud env oc U' v (Γ.map (VExpr.instL us')) (eTy.instL us')
      (VExpr.apps (.const (lkNameToVName sn) (ls.map (VLevel.inst us')))
        (params.map (VExpr.instL us') ++ idxs.map (VExpr.instL us')))
      (.sort (uTy.inst us')) := by
    have h0 := isDefEqCastB_instL hwf hTyEq
    simpa [vExpr_instL_apps_inf, VExpr.instL, List.map_append] using h0
  refine ⟨iv, ctorNm, cv, cci, ls.map (VLevel.inst us'), params.map (VExpr.instL us'),
    idxs.map (VExpr.instL us'), uTy.inst us', rFields.instL us',
    hsn, hct, hcv, hind, hnp, hidx, hcci, by simp [hlen], fun l hl => ?_,
    by simp [hpLen], by simp [hiLen], by rwa [vLevel_eval_inst_inf], hTyEq', hPeel',
    trProjFieldsCastB_instL hwf
      (hNoCollapse hsn hct hcv hcci hlen hwfLs hTyEq hPeel hFlds) hFlds⟩
  obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
  exact vLevel_wf_inst_inf hwf l0 (hwfLs l0 hl0)

/-! ## 2. Master Constructors for `TcInferCastBMeta` & `TcEnvProjCastBMeta` -/

/-- Exact-budget `TcInferCastBMeta` builder (preserves exact `bud` without re-widening!). -/
theorem tcInferCastBMeta_of_wfStd3CastB_exact {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {dom : VLCtx → LkExpr → Prop}
    (hIB : InBoundWf InBound) (hwf : WFStd3CastB InBound budSub bud env oc)
    (hPi : DefEqsPiInvCastB InBound bud env oc)
    (hApp : DefEqsAppInvCastB InBound bud env oc)
    (hConst : DefEqsConstInvB bud env)
    (hSort : DefEqsSortInvCastB InBound bud env)
    (hLam : DefEqsLamInvCastB InBound bud env oc)
    (hTrDef : ∀ {lps v Δ e e1 e2 T},
      TrExprCastB InBound bud env oc lkenv lps v Δ e e1 →
      TrExprCastB InBound bud env oc lkenv lps v Δ e e2 →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e1 T →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e1 e2 T)
    (hPiDom : ∀ {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx}
        {fE piE : LkExpr} {subst : List LkExpr} {nm domE bodyE bi} {f A1 A2 B1 B2},
      dom Δ fE → dom Δ piE → (∀ a ∈ subst, dom Δ a) →
      piE.instantiatePure 0 subst true = .forallE nm domE bodyE bi →
      TrExprCastB InBound bud env oc lkenv lps v Δ fE f →
      TrExprCastB InBound bud env oc lkenv lps v Δ (.forallE nm domE bodyE bi) (.forallE A1 B1) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx f (.forallE A1 B1) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx f (.forallE A2 B2) →
      ∃ uA, InBound (uA.eval v) ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx A1 A2 (.sort uA)) :
    TcInferCastBMeta InBound bud env oc lkenv dom where
  inBound_wf := hIB
  metaCast := tcEnvMetaCastB_of_wfStd3CastB_exact hwf hPi hApp hConst
  curIdx_lt := hwf.curIdx_lt
  sort_inv := fun h => isDefEqCastB_sort_inv hSort h
  const_inv := fun h => isDefEqCastB_const_inv hConst h
  tr_defeq_castB := hTrDef
  lam_inv := fun h => isDefEqCastB_lam_inv hwf.closed hLam hwf.curIdx_lt h
  pi_dom_eq := hPiDom

/-- Cumulative-budget `TcInferCastBMeta` builder on ANY `NoMultiFieldStruct lkenv`: unconditionally
discharges `TcCastMeta`, `const_inv`, AND `tr_defeq_castB`, discharges `DefEqsLamInvCastB`
automatically under `DefEqsConstHeaded env`, and scopes `hLam`/`hPiDom` strictly to the returned
cumulative budget `budC` (ZERO unbounded `∀ budC` hypotheses!). -/
theorem tcInferCastBMeta_of_wfStd3CastB_noMultiField {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {dom : VLCtx → LkExpr → Prop}
    (hIB : InBoundWf InBound) (hwf : WFStd3CastB InBound budSub bud env oc)
    (hnm : NoMultiFieldStruct lkenv) :
    ∃ budSubC budC : VBudget,
      (∀ c us, bud.okConst c us → budC.okConst c us) ∧
      (∀ df us, bud.okDefEq df us → budC.okDefEq df us) ∧
      (∀ df us, budSub.okDefEq df us → budSubC.okDefEq df us) ∧
      WFStd3CastB InBound budSubC budC env oc ∧
      (DefEqsConstHeaded env → DefEqsLamInvCastB InBound budC env oc) ∧
      (DefEqsLamInvCastB InBound budC env oc →
        (∀ {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx}
            {fE piE : LkExpr} {subst : List LkExpr} {nm domE bodyE bi} {f A1 A2 B1 B2},
          dom Δ fE → dom Δ piE → (∀ a ∈ subst, dom Δ a) →
          piE.instantiatePure 0 subst true = .forallE nm domE bodyE bi →
          TrExprCastB InBound budC env oc lkenv lps v Δ fE f →
          TrExprCastB InBound budC env oc lkenv lps v Δ
            (.forallE nm domE bodyE bi) (.forallE A1 B1) →
          HasTypeCastB InBound budC env oc lps.length v Δ.toVCtx f (.forallE A1 B1) →
          HasTypeCastB InBound budC env oc lps.length v Δ.toVCtx f (.forallE A2 B2) →
          ∃ uA, InBound (uA.eval v) ∧
            IsDefEqCastB InBound budC env oc lps.length v Δ.toVCtx A1 A2 (.sort uA)) →
        TcInferCastBMeta InBound budC env oc lkenv dom) := by
  obtain ⟨budSubC, budC, hC, hD, hDs, hwfC, _, hPi, hApp, hConst, hSort, _, hLamCH, _⟩ :=
    wfStd3CastB_to_cum_full_lam hwf
  exact ⟨budSubC, budC, hC, hD, hDs, hwfC, hLamCH, fun hLam hPiDom =>
    tcInferCastBMeta_of_wfStd3CastB_exact hIB hwfC hPi hApp hConst hSort
      hLam (tr_defeq_castB_of_noMultiFieldStruct hnm) hPiDom⟩

/-- Direct 13-rule `WFStd3B` → `TcInferCastBMeta` builder on ANY `NoMultiFieldStruct lkenv`,
pinning `oc = (fun _ _ _ _ _ _ => False)` and `DefEqsLamInvCastB` automatically under
`DefEqsConstHeaded env` (ZERO unbounded `∀ budC oc` hypotheses!). -/
theorem tcInferCastBMeta_of_wfStd3B_noMultiField {InBound : Nat → Prop} {bud : VBudget}
    {env : Spec.VEnv} {lkenv : LkEnv} {dom : VLCtx → LkExpr → Prop}
    (hIB : InBoundWf InBound) (hwf : WFStd3B InBound bud env)
    (hnm : NoMultiFieldStruct lkenv) :
    ∃ budSubC budC oc,
      (∀ c us, bud.okConst c us → budC.okConst c us) ∧
      (∀ df us, bud.okDefEq df us → budC.okDefEq df us) ∧
      WFStd3CastB InBound budSubC budC env oc ∧
      (DefEqsConstHeaded env → oc = (fun _ _ _ _ _ _ => False)) ∧
      (DefEqsConstHeaded env → DefEqsLamInvCastB InBound budC env oc) ∧
      (DefEqsLamInvCastB InBound budC env oc →
        (∀ {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx}
            {fE piE : LkExpr} {subst : List LkExpr} {nm domE bodyE bi} {f A1 A2 B1 B2},
          dom Δ fE → dom Δ piE → (∀ a ∈ subst, dom Δ a) →
          piE.instantiatePure 0 subst true = .forallE nm domE bodyE bi →
          TrExprCastB InBound budC env oc lkenv lps v Δ fE f →
          TrExprCastB InBound budC env oc lkenv lps v Δ
            (.forallE nm domE bodyE bi) (.forallE A1 B1) →
          HasTypeCastB InBound budC env oc lps.length v Δ.toVCtx f (.forallE A1 B1) →
          HasTypeCastB InBound budC env oc lps.length v Δ.toVCtx f (.forallE A2 B2) →
          ∃ uA, InBound (uA.eval v) ∧
            IsDefEqCastB InBound budC env oc lps.length v Δ.toVCtx A1 A2 (.sort uA)) →
        TcInferCastBMeta InBound budC env oc lkenv dom) := by
  obtain ⟨oc, hwf1⟩ := wfStd3B_exists_oneCtor hwf
  obtain ⟨budSubC, budC, hC, hD, _, hwfC, _, hPi, hApp, hConst, hSort, _, hLamCH, hocF⟩ :=
    wfStd3CastB_to_cum_full_lam (wfStd3BOneCtor_to_wfStd3CastB hwf1)
  exact ⟨budSubC, budC, oc, hC, hD, hwfC, hocF, hLamCH, fun hLam hPiDom =>
    tcInferCastBMeta_of_wfStd3CastB_exact hIB hwfC hPi hApp hConst hSort
      hLam (tr_defeq_castB_of_noMultiFieldStruct hnm) hPiDom⟩

/-- **Unconditional `consts_tr` Discharge at `InBound := fun _ => True, VBudget.top`** from
`TrEnv'` + `.letE`/`.proj`-free constant types! -/
theorem consts_tr_of_trEnv'_top {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (hTr' : TrEnv' lkenv env)
    (hNoLP : ∀ nm ci, lkenv.find? nm = some ci → lkExprNoLetProj ci.toConstantVal.type) :
    ∀ (nm : LkName) (ci : LkConstInfo),
      lkenv.find? nm = some ci →
      ∃ vc : VConstant,
        env.constants (lkNameToVName nm) = some vc ∧
        ci.toConstantVal.levelParams.Nodup ∧
        vc.uvars = ci.toConstantVal.levelParams.length ∧
        ∀ (us : List Nat), us.length = vc.uvars → VBudget.top.okConst (lkNameToVName nm) us →
          let v0 := fun i => us.getD i 0
          TrExprCastB (fun _ => True) VBudget.top env oc lkenv ci.toConstantVal.levelParams v0
            .empty ci.toConstantVal.type vc.type ∧
          ∃ uTy, True ∧
            HasTypeCastB (fun _ => True) VBudget.top env oc vc.uvars v0 [] vc.type (.sort uTy) := by
  intro nm ci hf
  obtain ⟨vc, hvc, hnd, huv, htrS, uTy, hIsTy⟩ := hTr'.consts_tr nm ci hf
  refine ⟨vc, hvc, hnd, huv, fun us _ _ => ⟨?_, uTy, trivial, ?_⟩⟩
  · exact (trExprCastB_iff_trExprS_of_noLetProj (hNoLP nm ci hf)).mpr htrS
  · exact isDefEqB_to_castB (isDefEq_to_isDefEqB_unbounded hIsTy)

/-- **4/5-Field Unconditional `TcEnvProjCastBMeta` Builder** whenever `NoMultiFieldStruct lkenv`
and `hasProjections = false`: discharges `const_proj_instL`, `hasProj_wf`,
`hasProj_param_wellTyped`, and `hasProj_field_rec` unconditionally, factoring out ONLY `consts_tr`!
-/
theorem tcEnvProjCastBMeta_of_noProj {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (hnm : NoMultiFieldStruct lkenv)
    (hNoHasProj : ∀ sn iv, lkenv.find? sn = some (.inductInfo iv) → iv.hasProjections = false)
    (hConsts : ∀ (nm : LkName) (ci : LkConstInfo),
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
            HasTypeCastB InBound bud env oc vc.uvars v0 [] vc.type (.sort uTy)) :
    TcEnvProjCastBMeta InBound bud env oc lkenv where
  consts_tr := hConsts
  const_proj_instL := fun _ _ => trProjCastB_instL_of_noMultiFieldStruct hnm
  hasProj_wf := fun hf hp => by rw [hNoHasProj _ _ hf] at hp; cases hp
  hasProj_param_wellTyped := fun hf hp => by rw [hNoHasProj _ _ hf] at hp; cases hp
  hasProj_field_rec := fun hf hp => by rw [hNoHasProj _ _ hf] at hp; cases hp

/-- **100% (5/5-Field) Unconditional `TcEnvProjCastBMeta` Builder** at `InBound := fun _ => True,
VBudget.top` directly from `TrEnv'` + `.letE`/`.proj`-free constant types + `NoMultiFieldStruct` +
`hasProjections = false`! -/
theorem tcEnvProjCastBMeta_of_trEnv'_top_noProj {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (hTr' : TrEnv' lkenv env)
    (hNoLP : ∀ nm ci, lkenv.find? nm = some ci → lkExprNoLetProj ci.toConstantVal.type)
    (hnm : NoMultiFieldStruct lkenv)
    (hNoHasProj : ∀ sn iv, lkenv.find? sn = some (.inductInfo iv) → iv.hasProjections = false) :
    TcEnvProjCastBMeta (fun _ => True) VBudget.top env oc lkenv :=
  tcEnvProjCastBMeta_of_noProj hnm hNoHasProj (consts_tr_of_trEnv'_top hTr' hNoLP)

/-! ## 3. Reusable `vBoolDecl` Freshness/WFB Combinators -/

theorem vBoolDecl_respectsStdHooks : RespectsStdHooks (.induct vBoolDecl) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro hm; simp only [declDeclaredNames, VInductDecl.allDeclaredNames, vBoolDecl,
      List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm;
     rcases hm with h | h | h | h)
  · exact absurd h.symm (VName.mkStr1_ne_of_ne (by decide))
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Bool" "false" "Eq")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Bool" "true" "Eq")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Bool" "rec" "Eq")
  · exact absurd h.symm (VName.mkStr1_ne_of_ne (by decide))
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Bool" "false" "Iff")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Bool" "true" "Iff")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Bool" "rec" "Iff")
  · exact absurd h.symm (VName.mkStr1_ne_of_ne (by decide))
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Bool" "false" "Nonempty")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Bool" "true" "Nonempty")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Bool" "rec" "Nonempty")
  · exact absurd h.symm (VName.mkStr1_ne_of_ne (by decide))
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Bool" "false" "Quot")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Bool" "true" "Quot")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Bool" "rec" "Quot")
  · exact absurd h.symm (VName.mkStr1_ne_mkStr2 "Bool" "Quot" "mk")
  · exact absurd h.symm (VName.mkStr2_ne_of_fst_ne (by decide))
  · exact absurd h.symm (VName.mkStr2_ne_of_fst_ne (by decide))
  · exact absurd h.symm (VName.mkStr2_ne_of_fst_ne (by decide))
  · exact absurd h.symm (VName.mkStr1_ne_of_ne (by decide))
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Bool" "false" "False")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Bool" "true" "False")
  · exact absurd h.symm (VName.mkStr2_ne_mkStr1 "Bool" "rec" "False")

theorem vBoolDecl_wf_of_fresh {env : Spec.VEnv}
    (hfB : env.constants vNameBool = none) (hfF : env.constants vNameBoolFalse = none)
    (hfT : env.constants vNameBoolTrue = none) (hfR : env.constants vNameBool.mkRec = none) :
    vBoolDecl.WF env := by
  refine
    { nonempty := by decide
    , level_wf := trivial
    , names_nodup := ?_
    , names_fresh := ?_
    , params_wf := .nil
    , indices_wf := ?_
    , ctors_wf := ?_
    , largeElim_iff := ⟨fun _ => Or.inl (VLevel.isNotZero_succ _), fun _ => rfl⟩
    , isK_iff := ⟨(fun h => by cases h), (fun h => by have := h.1 (fun _ => 0); cases this)⟩
    , synth_closed := VInductDecl.synthClosed_of_bool (by decide) }
  · simp only [VInductDecl.allDeclaredNames, vBoolDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    refine ⟨⟨VName.mkStr1_ne_mkStr2 "Bool" "Bool" "false",
      VName.mkStr1_ne_mkStr2 "Bool" "Bool" "true",
      VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec"⟩,
      ⟨VName.mkStr2_ne_of_snd_ne (by decide), VName.mkStr2_ne_of_snd_ne (by decide)⟩,
      VName.mkStr2_ne_of_snd_ne (by decide)⟩
  · intro nm hnm
    simp only [VInductDecl.allDeclaredNames, vBoolDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl
    · exact hfB
    · exact hfF
    · exact hfT
    · exact hfR
  · intro it hit; simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit; exact .nil
  · intro it hit c hc; simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact ⟨.nil, (fun _ h => nomatch h), .nil⟩

theorem vBoolDecl_wfb_of_fresh {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {okInd : List Nat → Prop} (hIB1 : InBound 1)
    (hfB : env.constants vNameBool = none) (hfF : env.constants vNameBoolFalse = none)
    (hfT : env.constants vNameBoolTrue = none) (hfR : env.constants vNameBool.mkRec = none) :
    InductWFB InBound bud env vBoolDecl okInd where
  wf := vBoolDecl_wf_of_fresh hfB hfF hfT hfR
  ok_valid := fun us _ _ => by
    refine ⟨hIB1, .nil, ?_, ?_⟩
    · intro it hit; simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
      subst hit; exact .nil
    · intro it hit c hc; simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
      subst hit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact ⟨.nil, .nil⟩

/-! ## 4. Seven Counterexamples (`obstruct_*`: 5 Zero-Hypothesis + 2 Universal) -/

private def obsL8 : VLevel :=
  .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

private def obsL7 : VLevel :=
  .succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))

private def obsL8Lk : LkLevel :=
  .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

private def obsL7Lk : LkLevel :=
  .succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))

/-- **Zero-Hypothesis Counterexample 1 (`obstruct_lam_inv_induct_sort8`):**
Even WITHOUT `Quot`, `addInductBudget (fun k => k ≤ 8)` on `vBoolDecl` admits `Bool.rec.{8}`'s
iota rule whose `lhs` is `.lam (Bool → Sort 8) ...`, directly refuting `TcInferCastBMeta.lam_inv`
(and `DefEqsLamInvCastB`) at `Sort 0..8` because `Bool → Sort 8 : Sort 9` violates `9 ≤ 8`! -/
theorem obstruct_lam_inv_induct_sort8 :
    let bud := addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty vBoolDecl (fun _ => True)
    let env := vBoolDecl.addInduct Spec.VEnv.empty
    WFStd3CastB (fun k => k ≤ 8) bud bud env (fun _ _ _ _ _ _ => False) ∧
    ¬ (∀ {U v Γ A b T},
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ (.lam A b) T →
        ∃ uA B, uA.eval v ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ A (.sort uA) ∧
          HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v (A :: Γ) b B) := by
  intro bud env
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
  refine ⟨hwf, fun hLam => ?_⟩
  -- Pick the first iota rule of `vBoolDecl` instantiated at `obsL8` (`us = [8]`, `8 ≤ 8`!).
  let boolIt : VInductType :=
    { name := vNameBool, indices := [], ctors :=
        [ { name := vNameBoolFalse, fields := [], fieldSorts := [], indices := [] }
        , { name := vNameBoolTrue, fields := [], fieldSorts := [], indices := [] } ] }
  let df0 : VDefEq := vBoolDecl.mkIotaDefEq 0 0 boolIt
    { name := vNameBoolFalse, fields := [], fieldSorts := [], indices := [] }
  have hmemI : df0 ∈ vBoolDecl.iotaDefEqs := List.mem_cons_self
  have hdf : env.defeqs df0 := Or.inr List.mem_cons_self
  have hok : bud.okDefEq df0 [8] := by
    dsimp only [bud, addInductBudget]
    rw [ite_eq_left (Or.inl hmemI)]
    exact ⟨trivial, by decide⟩
  have hwfL8 : ∀ l ∈ ([obsL8] : List VLevel), l.WF 0 := fun l hl => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl
    exact trivial
  have hEx : IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      (df0.lhs.instL [obsL8]) (df0.rhs.instL [obsL8]) (df0.type.instL [obsL8]) :=
    .extra hdf rfl hwfL8 hok
  have hT : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      (df0.lhs.instL [obsL8]) (df0.type.instL [obsL8]) := IsDefEqCastB.refl_l hEx
  have hlhs : df0.lhs.instL [obsL8] =
      .lam (.forallE (.const vNameBool []) (.sort obsL8))
        (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
          (.lam (.app (.bvar 1) (.const vNameBoolTrue []))
            (.app (.app (.app (.app (.const vNameBool.mkRec [obsL8]) (.bvar 2)) (.bvar 1))
              (.bvar 0)) (.const vNameBoolFalse [])))) := rfl
  rw [hlhs] at hT
  obtain ⟨uA, _, _, hAT, _⟩ := hLam hT
  obtain ⟨_, budC2, hC2, hD2, _, hwfC2, _, hPi2, _, _, hSort2⟩ := wfStd3CastB_to_cum hwf
  have hAT2 : HasTypeCastB (fun k => k ≤ 8) budC2 env (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      (.forallE (.const vNameBool []) (.sort obsL8)) (.sort uA) :=
    isDefEqCastB_mono_env (Spec.VEnv.le_refl env) (fun _ _ _ h => hC2 _ _ h)
      (fun _ _ _ h => hD2 _ _ h) (fun h => h) hAT
  obtain ⟨u2, _, hS8⟩ := isDefEqCastB_pi_inv_cod hwfC2.closed hPi2 (fun h => False.elim h) hAT2
  have h9 := isDefEqCastB_sort_inv hSort2 hS8
  dsimp [obsL8, VLevel.eval] at h9; omega

/-- **Zero-Hypothesis Counterexample 2 (`obstruct_global_piDomEqCastB_false`):**
Global `PiDomEqCastB` is **LITERALLY `False`** on EVERY environment with at least one undeclared
name (including `VEnv.empty` at `InBound := fun _ => True, VBudget.top`!) because
`IsDefEqCastB.bvar` does not check `CtxWF`! -/
theorem obstruct_global_piDomEqCastB_false {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    (hConst : DefEqsConstInvB bud env) {bad : VName} (hAbs : env.constants bad = none) :
    ¬ PiDomEqCastB InBound bud env oc v := by
  intro hPD
  let Γ : List VExpr := [.forallE (.const bad []) (.sort .zero)]
  have hb : HasTypeCastB InBound bud env oc 0 v Γ (.bvar 0)
      (.forallE (.const bad []) (.sort .zero)) := .bvar .zero
  obtain ⟨uA, _, hBad⟩ := hPD hb hb
  obtain ⟨_, hc, _, _⟩ := isDefEqCastB_const_inv hConst hBad
  rw [hAbs] at hc; cases hc

/-- **Zero-Hypothesis Counterexample 2b (`obstruct_global_piDomEqCastB_false_closed`):**
Even stronger — for **EVERY** `env.Closed` (even if `env.constants` were total!), global
`PiDomEqCastB` is **LITERALLY `False`** via `Γ := [.forallE (.bvar 0) (.sort .zero)]`:
`IsDefEqCastB.bvar .zero` gives `.bvar 0 : ∀ (.bvar 1), Prop`, forcing `ClosedN 1 (.bvar 1)`
(`1 < 1 → False`) by `isDefEqCastB_closedN`! -/
theorem obstruct_global_piDomEqCastB_false_closed {InBound : Nat → Prop} {bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    (hcl : env.Closed) :
    ¬ PiDomEqCastB InBound bud env oc v := by
  intro hPD
  let Γ : List VExpr := [.forallE (.bvar 0) (.sort .zero)]
  have hb : HasTypeCastB InBound bud env oc 0 v Γ (.bvar 0)
      (.forallE (.bvar 1) (.sort .zero)) := by
    have h0 : VLookup Γ 0 ((VExpr.forallE (.bvar 0) (.sort .zero)).liftN 1 0) := .zero
    simpa [HasTypeCastB, VExpr.liftN] using
      IsDefEqCastB.bvar (InBound := InBound) (bud := bud) (env := env) (oneCtor := oc)
        (U := 0) (v := v) h0
  obtain ⟨uA, _, hBad⟩ := hPD hb hb
  have hcl1 : (VExpr.bvar 1).ClosedN 1 := (hBad.closedN hcl).1
  exact Nat.lt_irrefl 1 hcl1

/-- **Zero-Hypothesis Counterexample 3 (`obstruct_pi_dom_eq_unscoped_undeclared`):**
Unscoped (`dom := fun _ _ => True`) `TcInferCastBMeta` is **LITERALLY `False`** even on
`(VEnv.empty, {})` at `InBound := fun _ => True, VBudget.top`! -/
theorem obstruct_pi_dom_eq_unscoped_undeclared :
    ¬ TcInferCastBMeta (fun _ => True) VBudget.top Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) {} (fun _ _ => True) := by
  intro hm
  let badLk : LkName := .num .anonymous 777
  let badV : VName := lkNameToVName badLk
  let Δ : VLCtx := VLCtx.empty.pushLam none (.forallE (.const badV []) (.sort .zero))
  have hb : HasTypeCastB (fun _ => True) VBudget.top Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) Δ.toVCtx (.bvar 0)
      (.forallE (.const badV []) (.sort .zero)) := .bvar .zero
  have htrF : TrExprCastB (fun _ => True) VBudget.top Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} [] (fun _ => 0) Δ (.bvar 0) (.bvar 0) := .bvar rfl
  have htrPi : TrExprCastB (fun _ => True) VBudget.top Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} [] (fun _ => 0) Δ
      (.forallE .anonymous (.const badLk []) (.sort .zero) .default)
      (.forallE (.const badV []) (.sort .zero)) := .forallE (.const rfl) (.sort rfl)
  obtain ⟨uA, _, hBad⟩ := hm.pi_dom_eq (lps := []) (v := fun _ => 0) (Δ := Δ)
    (fE := .bvar 0) (piE := .forallE .anonymous (.const badLk []) (.sort .zero) .default)
    (subst := []) trivial trivial (fun _ h => nomatch h) rfl htrF htrPi hb hb
  obtain ⟨_, hc, _, _⟩ := hm.const_inv hBad
  cases hc

/-- **Zero-Hypothesis Counterexample 4 (`obstruct_pi_dom_eq_unscoped_sort8`):**
Even with ZERO undeclared constants (purely closed `.sort`), unscoped (`dom := fun _ _ => True`)
`TcInferCastBMeta` at `Sort 0..8` is **LITERALLY `False`** on `(VEnv.empty, {})` via `Δ :=
[Sort 8 → Prop]`! -/
theorem obstruct_pi_dom_eq_unscoped_sort8 :
    ¬ TcInferCastBMeta (fun k => k ≤ 8) VBudget.top Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) {} (fun _ _ => True) := by
  intro hm
  let Δ : VLCtx := VLCtx.empty.pushLam none (.forallE (.sort obsL8) (.sort .zero))
  have hb : HasTypeCastB (fun k => k ≤ 8) VBudget.top Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) Δ.toVCtx (.bvar 0)
      (.forallE (.sort obsL8) (.sort .zero)) := .bvar .zero
  have htrF : TrExprCastB (fun k => k ≤ 8) VBudget.top Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} [] (fun _ => 0) Δ (.bvar 0) (.bvar 0) := .bvar rfl
  have htrPi : TrExprCastB (fun k => k ≤ 8) VBudget.top Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} [] (fun _ => 0) Δ
      (.forallE .anonymous (.sort obsL8Lk) (.sort .zero) .default)
      (.forallE (.sort obsL8) (.sort .zero)) := .forallE (.sort rfl) (.sort rfl)
  obtain ⟨uA, _, hS8⟩ := hm.pi_dom_eq (lps := []) (v := fun _ => 0) (Δ := Δ)
    (fE := .bvar 0) (piE := .forallE .anonymous (.sort obsL8Lk) (.sort .zero) .default)
    (subst := []) trivial trivial (fun _ h => nomatch h) rfl htrF htrPi hb hb
  have h9 := hm.sort_inv hS8
  dsimp [obsL8, VLevel.eval] at h9; omega

/-- **Zero-Hypothesis Counterexample 5 (`obstruct_wfStd3CastB_const_type_sort8`):**
`WFStd3CastB (fun k => k ≤ 8) + TrEnvCastB` does NOT imply `TcEnvProjCastBMeta.consts_tr`:
declaring `thm foo : Sort 8 := Sort 7` satisfies BOTH `WFStd3CastB (fun k => k ≤ 8)` AND
`TrEnvCastB`, yet `Sort 8` has no sort in `Sort 0..8` (`9 ≤ 8` refuted by `isDefEqCastB_sort_inv`)!
-/
theorem obstruct_wfStd3CastB_const_type_sort8 :
    ∃ (env : Spec.VEnv) (lkenv : LkEnv),
      WFStd3CastB (fun k => k ≤ 8) VBudget.top VBudget.top env (fun _ _ _ _ _ _ => False) ∧
      TrEnvCastB (fun k => k ≤ 8) VBudget.top VBudget.top env (fun _ _ _ _ _ _ => False) lkenv ∧
      ¬ TcEnvProjCastBMeta (fun k => k ≤ 8) VBudget.top env (fun _ _ _ _ _ _ => False) lkenv := by
  let nmLk : LkName := .num .anonymous 702
  let nmV : VName := lkNameToVName nmLk
  let env := Spec.VEnv.empty.addConstRaw nmV ⟨0, .sort obsL8⟩
  let lkenv : LkEnv :=
    { constants := [(nmLk, .thmInfo ⟨⟨nmLk, [], .sort obsL8Lk⟩, .sort obsL7Lk, [nmLk]⟩)] }
  have hResp : RespectsStdHooks (.thm nmV 0 (.sort obsL8) (.sort obsL7)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro hm; simp only [declDeclaredNames, List.mem_singleton] at hm
       exact absurd hm (by decide))
  have hAdd : AddDeclCastB (fun k => k ≤ 8) VBudget.top VBudget.top Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) (.thm nmV 0 (.sort obsL8) (.sort obsL7))
      VBudget.top VBudget.top env :=
    .thm rfl hResp ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ rfl rfl rfl (fun _ _ h => h)
      (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
      (fun _ _ _ => .sortDF trivial trivial (VLevel.equiv_refl _)
        (by dsimp [obsL7, VLevel.eval]; decide))
  have hwf0 := WFStd3CastB.decl (WFStd3CastB.empty rfl (fun _ _ h => h)) hAdd
  have hoc : (fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.thm nmV 0 (.sort obsL8) (.sort obsL7))
        I np ni nf nrecs curIdx) = (fun _ _ _ _ _ _ => False) := by
    funext _ _ _ _ _ _; simp [DeclOneCtorField]
  have hwf : WFStd3CastB (fun k => k ≤ 8) VBudget.top VBudget.top env
      (fun _ _ _ _ _ _ => False) := hoc ▸ hwf0
  have htr : TrEnvCastB (fun k => k ≤ 8) VBudget.top VBudget.top env
      (fun _ _ _ _ _ _ => False) lkenv := by
    refine ⟨hwf, ?_, (fun h => Bool.noConfusion h), fun c dv h => by
      by_cases hEq : nmLk = c
      · subst hEq; simp [LkEnv.findDefn?, LkEnv.find?, lkenv] at h
      · have hne : (nmLk == c) = false := beq_false_of_ne hEq
        simp [LkEnv.findDefn?, LkEnv.find?, lkenv, hne] at h⟩
    intro c ci hf
    by_cases hEq : nmLk = c
    · subst hEq; simp only [LkEnv.find?, lkenv, List.find?_cons, beq_self_eq_true, Option.map_some,
        Option.some.injEq] at hf
      subst hf
      exact ⟨⟨0, .sort obsL8⟩, by simp [env, nmV, Spec.VEnv.addConstRaw], List.nodup_nil, rfl,
        .sort rfl⟩
    · have hne : (nmLk == c) = false := beq_false_of_ne hEq
      simp [LkEnv.find?, lkenv, hne] at hf
  refine ⟨env, lkenv, hwf, htr, fun hProj => ?_⟩
  have hf : lkenv.find? nmLk =
      some (.thmInfo ⟨⟨nmLk, [], .sort obsL8Lk⟩, .sort obsL7Lk, [nmLk]⟩) := by
    simp [LkEnv.find?, lkenv]
  obtain ⟨vc, hvc, _, _, hall⟩ := hProj.consts_tr nmLk _ hf
  simp only [env, nmV, Spec.VEnv.addConstRaw, ↓reduceIte, Option.some.injEq] at hvc
  subst hvc
  obtain ⟨_, uTy, _, hS8⟩ := hall [] rfl trivial
  have h9 := isDefEqCastB_sort_inv (fun _ _ h => False.elim h) hS8
  dsimp [obsL8, VLevel.eval] at h9; omega

/-- **Zero-Hypothesis Counterexample 6 (`obstruct_trEnvCastB_hasProj_wf`):**
`WFStd3CastB + TrEnvCastB` does NOT constrain `LkInductiveVal.hasProjections`: setting
`hasProjections := true` on a 2-constructor inductive (`Bool`) STILL satisfies `WFStd3CastB` AND
`TrEnvCastB`, yet directly refutes `TcEnvProjCastBMeta.hasProj_wf` (which requires a single
constructor `[cNm]`)! -/
theorem obstruct_trEnvCastB_hasProj_wf :
    ∃ (bud : VBudget) (env : Spec.VEnv) (lkenv : LkEnv),
      WFStd3CastB (fun k => k ≤ 8) bud bud env (fun _ _ _ _ _ _ => False) ∧
      TrEnvCastB (fun k => k ≤ 8) bud bud env (fun _ _ _ _ _ _ => False) lkenv ∧
      ¬ TcEnvProjCastBMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv := by
  let bud := addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty vBoolDecl (fun _ => True)
  let env := vBoolDecl.addInduct Spec.VEnv.empty
  let badBoolIv : LkInductiveVal :=
    { toConstantVal := ⟨lkStrName1 "Bool", [], .sort (.succ .zero)⟩
      numParams := 0, numIndices := 0, all := [lkStrName1 "Bool"]
      ctors := [lkStrName2 "Bool" "false", lkStrName2 "Bool" "true"]
      numNested := 0, isRec := false, isUnsafe := false, isReflexive := false
      hasProjections := true, hasEta := false }
  let lkenv : LkEnv := { constants := [(lkStrName1 "Bool", .inductInfo badBoolIv)] }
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
  have htr : TrEnvCastB (fun k => k ≤ 8) bud bud env (fun _ _ _ _ _ _ => False) lkenv := by
    refine ⟨hwf, ?_, (fun h => Bool.noConfusion h), fun c dv h => by
      by_cases hEq : lkStrName1 "Bool" = c
      · subst hEq; simp [LkEnv.findDefn?, LkEnv.find?, lkenv] at h
      · have hne : (lkStrName1 "Bool" == c) = false := beq_false_of_ne hEq
        simp [LkEnv.findDefn?, LkEnv.find?, lkenv, hne] at h⟩
    intro c ci hf
    by_cases hEq : lkStrName1 "Bool" = c
    · subst hEq; simp only [LkEnv.find?, lkenv, List.find?_cons, beq_self_eq_true, Option.map_some,
        Option.some.injEq] at hf
      subst hf
      refine ⟨⟨0, .sort (.succ .zero)⟩, ?_, List.nodup_nil, rfl, .sort rfl⟩
      rw [lkNameToVName_lkStrName1]
      have h1 : vNameBool ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec"
      have h2 : vNameBool ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "true"
      have h3 : vNameBool ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "false"
      change (vBoolDecl.addInduct Spec.VEnv.empty).constants vNameBool =
        some ⟨0, .sort (.succ .zero)⟩
      simp [VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs, VInductDecl.addRecs.go,
        VInductDecl.addCtors, VInductDecl.addIndTypes, vBoolDecl, VEnv.addConstRaw, h1, h2, h3,
        VInductDecl.indTypeExpr, VExpr.foralls]
    · have hne : (lkStrName1 "Bool" == c) = false := beq_false_of_ne hEq
      simp [LkEnv.find?, lkenv, hne] at hf
  refine ⟨bud, env, lkenv, hwf, htr, fun hProj => ?_⟩
  have hf : lkenv.find? (lkStrName1 "Bool") = some (.inductInfo badBoolIv) := by
    simp [LkEnv.find?, lkenv]
  obtain ⟨cNm, _, _, hct, _⟩ := hProj.hasProj_wf hf rfl
  simp [badBoolIv] at hct

end

/-! ## 5. Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 TrProjCastBCoh
#assert_std3 trProjCastBCoh_of_noMultiFieldStruct
#assert_std3 trExprCastB_castB_coherent_ctx
#assert_std3 trExprCastB_castB_coherent
#assert_std3 tr_defeq_castB_of_noMultiFieldStruct
#assert_std3 trProjCastB_instL_of_noMultiFieldStruct
#assert_std3 trProjCastB_instL_of_noCollapse
#assert_std3 tcInferCastBMeta_of_wfStd3CastB_exact
#assert_std3 tcInferCastBMeta_of_wfStd3CastB_noMultiField
#assert_std3 tcInferCastBMeta_of_wfStd3B_noMultiField
#assert_std3 consts_tr_of_trEnv'_top
#assert_std3 tcEnvProjCastBMeta_of_noProj
#assert_std3 tcEnvProjCastBMeta_of_trEnv'_top_noProj
#assert_std3 vBoolDecl_respectsStdHooks
#assert_std3 vBoolDecl_wf_of_fresh
#assert_std3 vBoolDecl_wfb_of_fresh
#assert_std3 obstruct_lam_inv_induct_sort8
#assert_std3 obstruct_global_piDomEqCastB_false
#assert_std3 obstruct_global_piDomEqCastB_false_closed
#assert_std3 obstruct_pi_dom_eq_unscoped_undeclared
#assert_std3 obstruct_pi_dom_eq_unscoped_sort8
#assert_std3 obstruct_wfStd3CastB_const_type_sort8
#assert_std3 obstruct_trEnvCastB_hasProj_wf

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicInfer
