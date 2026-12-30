/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferMeta
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lctx2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 18e-a: 19-Rule `TrExprCastB` & `v2CtxCompatCastB` Algebra
(`SingleFile/UnivV2Tc4Part2BindCastB`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Shared `v2VLCtxAnon`, `v2VLCtxKeepSupp`, `v2CtxCompatCastB` push/keepSupp lifting,
`v2TrCastB_pushLam_of_lc` / `v2TrCastB_pushLet_of_lc`, and downward valuation transport
`v2TrCastB_down_val` reused across `InferLamMeta`, `InferPiMeta`, `InferLetMeta`, `DefEq*`, and
`Top`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2BindCastB

open Core.Spec Core.Name Core.Expr Core.ProofsTwoZone
open Env.Spec
open _root_.LeanQbe.T.Examples.LeanKernel.Spec
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.Model
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open UnivTcFullCicBase (lkExprLC)
open UnivTcCicUnifiedWpBase (SfCtxCompatCastB)
open UnivTcInferCastBWpBase (TrExprCastB)
open UnivTcDefEqStructWpBase (vLCtxFreshFVar trExprS_pushLam_of_lc)
open UnivV2TcTriadCloseInv (lkExprNoFVar v2TcLkEnvNonIndBound8)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData SfBudDownClosed isDefEqCastB_down_val)
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lctx2
open UnivV2Tc4Part2Core

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2BindCastB leaked arch imports: {arch.toList}"

private theorem bc_vLevel_eval_mono {v1 v2 : Nat → Nat} (hle : ∀ i, v1 i ≤ v2 i) :
    ∀ l : VLevel, l.eval v1 ≤ l.eval v2
  | .zero => Nat.le_refl 0
  | .succ a => Nat.succ_le_succ (bc_vLevel_eval_mono hle a)
  | .param i => hle i
  | .max a b => by
    have h1 := bc_vLevel_eval_mono hle a; have h2 := bc_vLevel_eval_mono hle b
    simp only [VLevel.eval, Nat.max_def]; split <;> (try split) <;> omega
  | .imax a b => by
    have h1 := bc_vLevel_eval_mono hle a; have h2 := bc_vLevel_eval_mono hle b
    simp only [VLevel.eval]
    by_cases hb2 : b.eval v2 = 0
    · have hb1 : b.eval v1 = 0 := by omega
      simp [hb1, hb2]
    · by_cases hb1 : b.eval v1 = 0
      · simp [hb1, hb2]
      · simp only [hb1, hb2, ↓reduceIte, Nat.max_def]; split <;> (try split) <;> omega

private theorem bc_trExprS_pushLet_of_lc {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {fid : LkName} {ty' val' : VExpr} {e : LkExpr} {e' : VExpr}
    (hlc : lkExprLC e) (hfr : vLCtxFreshFVar Δ fid)
    (htr : TrExprS env lkenv lps Δ e e') :
    TrExprS env lkenv lps (Δ.pushLet (some fid) ty' val') e e' := by
  have hAux : ∀ {esMid : List (Option LkName × VLocalDecl)} {x : LkExpr} {x' : VExpr},
      (∀ p ∈ esMid, p.1 = none) → x.structLooseBVarRange ≤ esMid.length →
      TrExprS env lkenv lps ⟨esMid ++ Δ.entries⟩ x x' →
      TrExprS env lkenv lps ⟨esMid ++ (some fid, .vlet ty' val') :: Δ.entries⟩ x x' := by
    intro esMid x x' hMid hBvr htr0
    generalize hΔeq : (⟨esMid ++ Δ.entries⟩ : VLCtx) = Δ0 at htr0
    induction htr0 generalizing esMid with
    | @bvar _ i _ hlu =>
      subst hΔeq; simp only [LkExpr.structLooseBVarRange] at hBvr
      have go : ∀ (xs : List (Option LkName × VLocalDecl)) (j : Nat) (r : VExpr),
          j < xs.length → vLCtxLookupBVar (xs ++ Δ.entries) j = some r →
          vLCtxLookupBVar (xs ++ (some fid, .vlet ty' val') :: Δ.entries) j = some r := by
        intro xs; induction xs with
        | nil => intro _ _ hj; cases hj
        | cons hd tl ih =>
          intro j r hj h; rcases hd with ⟨_, d⟩; cases d with
          | vlam _ =>
            cases j with
            | zero => exact h
            | succ j' =>
              simp only [List.cons_append, vLCtxLookupBVar] at h ⊢
              cases h0 : vLCtxLookupBVar (tl ++ Δ.entries) j' with
              | none => rw [h0] at h; cases h
              | some r0 =>
                rw [h0] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
                rw [ih j' r0 (by simp at hj; omega) h0]; rfl
          | vlet _ _ =>
            cases j with
            | zero => exact h
            | succ j' => exact ih j' r (by simp at hj; omega) h
      exact .bvar (go esMid i _ (by omega) hlu)
    | @fvar _ id _ hlu =>
      subst hΔeq
      rw [VLCtx.lookupFVar,
        UnivTcInferCoreWpBase.vLCtxLookupFVar_skip_none_prefix esMid _ hMid] at hlu
      cases h0 : vLCtxLookupFVar Δ.entries id with
      | none => rw [h0] at hlu; cases hlu
      | some r0 =>
        rw [h0] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
        have hne : fid ≠ id := fun hEq => by
          subst hEq
          have hmem : ∃ entry ∈ Δ.entries, entry.1 = some fid := by
            have goM : ∀ (es : List (Option LkName × VLocalDecl)) (v0 : VExpr),
                vLCtxLookupFVar es fid = some v0 → ∃ entry ∈ es, entry.1 = some fid := by
              intro es; induction es with
              | nil => intro _ h; simp [vLCtxLookupFVar] at h
              | cons hd tl ih =>
                intro v0 h; rcases hd with ⟨o, d⟩; cases o with
                | none =>
                  cases d with
                  | vlam _ =>
                    simp only [vLCtxLookupFVar] at h
                    cases h1 : vLCtxLookupFVar tl fid with
                    | none => rw [h1] at h; cases h
                    | some w0 =>
                      obtain ⟨e1, hm1, he1⟩ := ih w0 h1
                      exact ⟨e1, List.mem_cons_of_mem _ hm1, he1⟩
                  | vlet _ _ =>
                    obtain ⟨e1, hm1, he1⟩ := ih v0 h
                    exact ⟨e1, List.mem_cons_of_mem _ hm1, he1⟩
                | some nm =>
                  by_cases he : nm = fid
                  · subst he; exact ⟨(some nm, d), List.mem_cons_self, rfl⟩
                  · have hbf : (nm == fid) = false := beq_eq_false_iff_ne.mpr he
                    cases d with
                    | vlam _ =>
                      simp only [vLCtxLookupFVar, hbf, Bool.false_eq_true, ↓reduceIte] at h
                      cases h1 : vLCtxLookupFVar tl fid with
                      | none => rw [h1] at h; cases h
                      | some w0 =>
                        obtain ⟨e1, hm1, he1⟩ := ih w0 h1
                        exact ⟨e1, List.mem_cons_of_mem _ hm1, he1⟩
                    | vlet _ _ =>
                      simp only [vLCtxLookupFVar, hbf, Bool.false_eq_true, ↓reduceIte] at h
                      obtain ⟨e1, hm1, he1⟩ := ih v0 h
                      exact ⟨e1, List.mem_cons_of_mem _ hm1, he1⟩
            exact goM Δ.entries r0 h0
          obtain ⟨entry, hm, he⟩ := hmem; exact hfr entry hm he
        have hbf : (fid == id) = false := beq_eq_false_iff_ne.mpr hne
        apply TrExprS.fvar
        rw [VLCtx.lookupFVar, UnivTcInferCoreWpBase.vLCtxLookupFVar_skip_none_prefix esMid _ hMid]
        simp only [vLCtxLookupFVar, hbf, Bool.false_eq_true, ↓reduceIte, h0, Option.map_some]
    | sort hu => exact .sort hu
    | const hus => exact .const hus
    | app _ _ ihf iha =>
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      exact .app (ihf hMid hBvr.1 hΔeq) (iha hMid hBvr.2 hΔeq)
    | lam _ _ ihd ihb =>
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      exact .lam (ihd hMid hBvr.1 hΔeq)
        (ihb (esMid := (none, .vlam _) :: esMid)
          (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hMid p))
          (by simp; omega) (by rw [← hΔeq]; rfl))
    | forallE _ _ ihd ihb =>
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      exact .forallE (ihd hMid hBvr.1 hΔeq)
        (ihb (esMid := (none, .vlam _) :: esMid)
          (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hMid p))
          (by simp; omega) (by rw [← hΔeq]; rfl))
    | letE _ _ hty hval _ iht ihv ihb =>
      subst hΔeq; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      have hvc : (⟨esMid ++ (some fid, .vlet ty' val') :: Δ.entries⟩ : VLCtx).toVCtx =
          (⟨esMid ++ Δ.entries⟩ : VLCtx).toVCtx := by
        simp [VLCtx.toVCtx, UnivTcInferCoreWpBase.vLCtxToVCtx_append, vLCtxToVCtx]
      exact .letE (iht hMid hBvr.1.1 rfl) (ihv hMid hBvr.1.2 rfl)
        (hvc.symm ▸ hty) (hvc.symm ▸ hval)
        (ihb (esMid := (none, .vlet _ _) :: esMid)
          (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hMid p))
          (by simp; omega) rfl)
    | lit => exact .lit
    | mdata _ ih => exact .mdata (ih hMid hBvr hΔeq)
    | proj _ hpe htp ih =>
      subst hΔeq
      have hvc : (⟨esMid ++ (some fid, .vlet ty' val') :: Δ.entries⟩ : VLCtx).toVCtx =
          (⟨esMid ++ Δ.entries⟩ : VLCtx).toVCtx := by
        simp [VLCtx.toVCtx, UnivTcInferCoreWpBase.vLCtxToVCtx_append, vLCtxToVCtx]
      exact .proj (ih hMid hBvr rfl) (hvc.symm ▸ hpe) (hvc.symm ▸ htp)
  simpa [VLCtx.pushLet] using hAux (esMid := []) (fun _ h => nomatch h)
    (by simpa [lkExprLC] using hlc) (by cases Δ; exact htr)

public section

/-- Anonymize all free-variable names in a `VLCtx`, keeping `toVCtx` identical! -/
@[expose] def v2VLCtxAnon (Δ : VLCtx) : VLCtx :=
  ⟨Δ.entries.map fun p => (none, p.2)⟩

theorem v2VLCtxAnon_toVCtx (Δ : VLCtx) : (v2VLCtxAnon Δ).toVCtx = Δ.toVCtx := by
  unfold v2VLCtxAnon VLCtx.toVCtx
  cases Δ with | mk es =>
    induction es with
    | nil => rfl
    | cons p rest ih => rcases p with ⟨_, d⟩; cases d <;> simp [vLCtxToVCtx, ih]

theorem v2VLCtxLookupFVar_anon_none (es : List (Option LkName × VLocalDecl)) (id : LkName) :
    vLCtxLookupFVar (es.map fun p => (none, p.2)) id = none := by
  induction es with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨_, d⟩; cases d <;> simp [vLCtxLookupFVar, ih]

theorem v2VLCtxLookupBVar_anon (es : List (Option LkName × VLocalDecl)) (i : Nat) :
    vLCtxLookupBVar (es.map fun p => (none, p.2)) i = vLCtxLookupBVar es i := by
  induction es generalizing i with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨_, d⟩; cases d <;> cases i <;> simp [vLCtxLookupBVar, ih]

/-- Fvar-free `TrExprS` is invariant under anonymizing `Δ`! -/
theorem v2TrExprS_noFVar_anon_iff {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {e : LkExpr} {e' : VExpr} (hNo : tcNoLitProjMData e = true)
    (hnf : lkExprNoFVar e = true) :
    TrExprS env lkenv lps (v2VLCtxAnon Δ) e e' ↔ TrExprS env lkenv lps Δ e e' := by
  have haux : ∀ (Δ1 Δ2 : VLCtx) {x : LkExpr} {x' : VExpr},
      (∀ i, Δ1.lookupBVar i = Δ2.lookupBVar i) → Δ1.toVCtx = Δ2.toVCtx →
      tcNoLitProjMData x = true → lkExprNoFVar x = true →
      TrExprS env lkenv lps Δ1 x x' → TrExprS env lkenv lps Δ2 x x' := by
    intro Δ1 Δ2 x x' hbv htc hnx hnfx htr
    induction htr generalizing Δ2 with
    | bvar hlu => exact .bvar (by rw [← hbv]; exact hlu)
    | fvar _ => simp [lkExprNoFVar] at hnfx
    | sort hu => exact .sort hu
    | const hus => exact .const hus
    | app _ _ ihf iha =>
      simp only [tcNoLitProjMData, lkExprNoFVar, Bool.and_eq_true] at hnx hnfx
      exact .app (ihf Δ2 hbv htc hnx.1 hnfx.1) (iha Δ2 hbv htc hnx.2 hnfx.2)
    | lam _ _ ihd ihb =>
      simp only [tcNoLitProjMData, lkExprNoFVar, Bool.and_eq_true] at hnx hnfx
      refine .lam (ihd Δ2 hbv htc hnx.1 hnfx.1)
        (ihb (Δ2.pushLam none _) (fun i => ?_)
          (by
            simp only [VLCtx.pushLam, VLCtx.toVCtx, vLCtxToVCtx]; exact congrArg _ htc)
            hnx.2 hnfx.2)
      cases i with
      | zero => rfl
      | succ j =>
        simp only [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar]
        exact congrArg _ (hbv j)
    | forallE _ _ ihd ihb =>
      simp only [tcNoLitProjMData, lkExprNoFVar, Bool.and_eq_true] at hnx hnfx
      refine .forallE (ihd Δ2 hbv htc hnx.1 hnfx.1)
        (ihb (Δ2.pushLam none _) (fun i => ?_)
          (by
            simp only [VLCtx.pushLam, VLCtx.toVCtx, vLCtxToVCtx]; exact congrArg _ htc)
            hnx.2 hnfx.2)
      cases i with
      | zero => rfl
      | succ j =>
        simp only [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar]
        exact congrArg _ (hbv j)
    | letE _ _ htyT hvalT _ iht ihv ihb =>
      simp only [tcNoLitProjMData, lkExprNoFVar, Bool.and_eq_true] at hnx hnfx
      refine .letE (iht Δ2 hbv htc hnx.1.1 hnfx.1.1) (ihv Δ2 hbv htc hnx.1.2 hnfx.1.2)
        (htc ▸ htyT) (htc ▸ hvalT)
        (ihb (Δ2.pushLet none _ _) (fun i => ?_)
          (by simp only [VLCtx.pushLet, VLCtx.toVCtx, vLCtxToVCtx]; exact htc) hnx.2 hnfx.2)
      cases i with
      | zero => rfl
      | succ j => simp only [VLCtx.pushLet, VLCtx.lookupBVar, vLCtxLookupBVar]; exact hbv j
    | lit | mdata _ | proj _ _ _ => simp [tcNoLitProjMData] at hnx
  exact ⟨haux (v2VLCtxAnon Δ) Δ (fun i => v2VLCtxLookupBVar_anon Δ.entries i) (v2VLCtxAnon_toVCtx Δ)
    hNo hnf,
    haux Δ (v2VLCtxAnon Δ) (fun i => (v2VLCtxLookupBVar_anon Δ.entries i).symm) (v2VLCtxAnon_toVCtx
      Δ).symm hNo hnf⟩

/-- Fvar-free `TrExprCastB` is invariant under anonymizing `Δ`! -/
theorem v2TrCastB_noFVar_anon_iff {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {e : LkExpr} {e' : VExpr}
    (hNo : tcNoLitProjMData e = true) (hnf : lkExprNoFVar e = true) :
    TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
      (v2VLCtxAnon Δ) e e' ↔
    TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ e e' := by
  have haux : ∀ (Δ1 Δ2 : VLCtx) {x : LkExpr} {x' : VExpr},
      (∀ i, Δ1.lookupBVar i = Δ2.lookupBVar i) → Δ1.toVCtx = Δ2.toVCtx →
      tcNoLitProjMData x = true → lkExprNoFVar x = true →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ1 x x' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ2 x x' := by
    intro Δ1 Δ2 x x' hbv htc hnx hnfx hcb
    induction hcb generalizing Δ2 with
    | bvar hlu => exact .bvar (by rw [← hbv]; exact hlu)
    | fvar _ => simp [lkExprNoFVar] at hnfx
    | sort hu => exact .sort hu
    | const hus => exact .const hus
    | app _ _ ihf iha =>
      simp only [tcNoLitProjMData, lkExprNoFVar, Bool.and_eq_true] at hnx hnfx
      exact .app (ihf Δ2 hbv htc hnx.1 hnfx.1) (iha Δ2 hbv htc hnx.2 hnfx.2)
    | lam _ _ ihd ihb =>
      simp only [tcNoLitProjMData, lkExprNoFVar, Bool.and_eq_true] at hnx hnfx
      refine .lam (ihd Δ2 hbv htc hnx.1 hnfx.1)
        (ihb (Δ2.pushLam none _) (fun i => ?_)
          (by
            simp only [VLCtx.pushLam, VLCtx.toVCtx, vLCtxToVCtx]; exact congrArg _ htc)
            hnx.2 hnfx.2)
      cases i with
      | zero => rfl
      | succ j =>
        simp only [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar]
        exact congrArg _ (hbv j)
    | forallE _ _ ihd ihb =>
      simp only [tcNoLitProjMData, lkExprNoFVar, Bool.and_eq_true] at hnx hnfx
      refine .forallE (ihd Δ2 hbv htc hnx.1 hnfx.1)
        (ihb (Δ2.pushLam none _) (fun i => ?_)
          (by
            simp only [VLCtx.pushLam, VLCtx.toVCtx, vLCtxToVCtx]; exact congrArg _ htc)
            hnx.2 hnfx.2)
      cases i with
      | zero => rfl
      | succ j =>
        simp only [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar]
        exact congrArg _ (hbv j)
    | letE _ _ hu htyT hvalT _ iht ihv ihb =>
      simp only [tcNoLitProjMData, lkExprNoFVar, Bool.and_eq_true] at hnx hnfx
      refine .letE (iht Δ2 hbv htc hnx.1.1 hnfx.1.1) (ihv Δ2 hbv htc hnx.1.2 hnfx.1.2)
        hu (htc ▸ htyT) (htc ▸ hvalT)
        (ihb (Δ2.pushLet none _ _) (fun i => ?_)
          (by simp only [VLCtx.pushLet, VLCtx.toVCtx, vLCtxToVCtx]; exact htc) hnx.2 hnfx.2)
      cases i with
      | zero => rfl
      | succ j => simp only [VLCtx.pushLet, VLCtx.lookupBVar, vLCtxLookupBVar]; exact hbv j
    | lit | mdata _ | proj _ _ _ => simp [tcNoLitProjMData] at hnx
  exact ⟨haux (v2VLCtxAnon Δ) Δ (fun i => v2VLCtxLookupBVar_anon Δ.entries i) (v2VLCtxAnon_toVCtx Δ)
    hNo hnf,
    haux Δ (v2VLCtxAnon Δ) (fun i => (v2VLCtxLookupBVar_anon Δ.entries i).symm) (v2VLCtxAnon_toVCtx
      Δ).symm hNo hnf⟩

theorem v2CtxCompatCastB_anon {bud env lkenv lps v fvSt} (Δ : VLCtx) :
    v2CtxCompatCastB bud env lkenv lps v fvSt (v2VLCtxAnon Δ) :=
  ⟨fun _ _ _ _ hlu => by simp [v2VLCtxAnon, VLCtx.lookupFVar, v2VLCtxLookupFVar_anon_none] at hlu,
   fun _ _ _ _ hlu => by simp [v2VLCtxAnon, VLCtx.lookupFVar, v2VLCtxLookupFVar_anon_none] at hlu⟩

/-- Every fvar appearing in ANY well-translated expression is bound in `Δ`! -/
theorem v2TrExprS_hasFVar_lookup_any {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} :
    ∀ {Δ : VLCtx} {e : LkExpr} {e' : VExpr},
      TrExprS env lkenv lps Δ e e' →
      ∀ id, v2LkExprHasFVar id e → Δ.lookupFVar id ≠ none := by
  intro Δ e e' htr
  induction htr with
  | bvar _ | sort _ | const _ | lit => intro _ h; exact False.elim h
  | @fvar _ fid _ hlu =>
    intro id hid; dsimp only [v2LkExprHasFVar] at hid; subst hid; simp [hlu]
  | app _ _ ihf iha =>
    intro id hid; rcases hid with h1 | h2
    · exact ihf id h1
    · exact iha id h2
  | lam _ _ ihd ihb | forallE _ _ ihd ihb =>
    intro id hid; rcases hid with h1 | h2
    · exact ihd id h1
    · have h := ihb id h2
      simpa [VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar] using h
  | letE _ _ _ _ _ iht ihv ihb =>
    intro id hid; rcases hid with h1 | h2 | h3
    · exact iht id h1
    · exact ihv id h2
    · have h := ihb id h3
      simpa [VLCtx.pushLet, VLCtx.lookupFVar, vLCtxLookupFVar] using h
  | mdata _ ih | proj _ _ _ ih => intro id hid; exact ih id hid

theorem v2TrExprS_hasFVar_lookup {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {e : LkExpr} {e' : VExpr} (_hNo : tcNoLitProjMData e = true)
    (htr : TrExprS env lkenv lps Δ e e') :
    ∀ id, v2LkExprHasFVar id e → Δ.lookupFVar id ≠ none :=
  v2TrExprS_hasFVar_lookup_any htr

theorem v2TrExprS_det_of_nonInd {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv) :
    ∀ {Δ : VLCtx} {e : LkExpr} {e1 e2 : VExpr},
      TrExprS env lkenv lps Δ e e1 → TrExprS env lkenv lps Δ e e2 → e1 = e2 := by
  intro Δ e e1 e2 h1 h2
  induction h1 generalizing e2 with
  | bvar hlu1 => cases h2 with | bvar hlu2 => exact Option.some.inj (hlu1.symm.trans hlu2)
  | fvar hlu1 => cases h2 with | fvar hlu2 => exact Option.some.inj (hlu1.symm.trans hlu2)
  | sort hu1 => cases h2 with | sort hu2 => exact congrArg VExpr.sort (Option.some.inj
    (hu1.symm.trans hu2))
  | const hus1 => cases h2 with | const hus2 => exact congrArg (VExpr.const _) (Option.some.inj
    (hus1.symm.trans hus2))
  | app _ _ ihf iha => cases h2 with | app hf2 ha2 => rw [ihf hf2, iha ha2]
  | lam _ _ ihd ihb =>
    cases h2 with | lam hd2 hb2 =>
      have hdEq := ihd hd2; subst hdEq; exact congrArg (VExpr.lam _) (ihb hb2)
  | forallE _ _ ihd ihb =>
    cases h2 with | forallE hd2 hb2 =>
      have hdEq := ihd hd2; subst hdEq; exact congrArg (VExpr.forallE _) (ihb hb2)
  | letE _ _ _ _ _ iht ihv ihb =>
    cases h2 with | letE ht2 hv2 _ _ hb2 =>
      have htEq := iht ht2; subst htEq; have hvEq := ihv hv2; subst hvEq; exact ihb hb2
  | lit => cases h2; rfl
  | mdata _ ih => cases h2 with | mdata h2' => exact ih h2'
  | proj _ _ hPr =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hInd, _⟩ := hPr; exact False.elim (hLkNi _ _ hInd)

/-- Determinism of `TrExprS` on `tcNoLitProjMData` expressions. -/
theorem v2TrExprS_det {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} :
    ∀ {Δ : VLCtx} {e : LkExpr} {e1 e2 : VExpr},
      tcNoLitProjMData e = true →
      TrExprS env lkenv lps Δ e e1 → TrExprS env lkenv lps Δ e e2 → e1 = e2 := by
  intro Δ e e1 e2 hNo h1 h2
  induction h1 generalizing e2 with
  | bvar hlu1 => cases h2 with | bvar hlu2 => exact Option.some.inj (hlu1.symm.trans hlu2)
  | fvar hlu1 => cases h2 with | fvar hlu2 => exact Option.some.inj (hlu1.symm.trans hlu2)
  | sort hu1 => cases h2 with | sort hu2 => exact congrArg VExpr.sort (Option.some.inj
    (hu1.symm.trans hu2))
  | const hus1 => cases h2 with | const hus2 => exact congrArg (VExpr.const _) (Option.some.inj
    (hus1.symm.trans hus2))
  | app _ _ ihf iha =>
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    cases h2 with | app hf2 ha2 => rw [ihf hNo.1 hf2, iha hNo.2 ha2]
  | lam _ _ ihd ihb =>
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    cases h2 with | lam hd2 hb2 =>
      have hdEq := ihd hNo.1 hd2; subst hdEq
      exact congrArg (VExpr.lam _) (ihb hNo.2 hb2)
  | forallE _ _ ihd ihb =>
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    cases h2 with | forallE hd2 hb2 =>
      have hdEq := ihd hNo.1 hd2; subst hdEq
      exact congrArg (VExpr.forallE _) (ihb hNo.2 hb2)
  | letE _ _ _ _ _ iht ihv ihb =>
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    cases h2 with | letE ht2 hv2 _ _ hb2 =>
      have htEq := iht hNo.1.1 ht2; subst htEq
      have hvEq := ihv hNo.1.2 hv2; subst hvEq
      exact ihb hNo.2 hb2
  | lit | mdata _ | proj _ _ _ => simp [tcNoLitProjMData] at hNo

/-- Keep only free-variable names satisfying `S` in `Δ`, preserving `toVCtx` and `lookupBVar`! -/
@[expose] noncomputable def v2VLCtxKeepSupp (S : LkName → Prop) (Δ : VLCtx) : VLCtx :=
  ⟨Δ.entries.map fun p => (p.1.bind fun nm => @ite _ (S nm) (Classical.propDecidable _) (some nm)
    none, p.2)⟩

theorem v2VLCtxKeepSupp_toVCtx (S : LkName → Prop) (Δ : VLCtx) :
    (v2VLCtxKeepSupp S Δ).toVCtx = Δ.toVCtx := by
  unfold v2VLCtxKeepSupp VLCtx.toVCtx
  cases Δ with | mk es =>
    induction es with
    | nil => rfl
    | cons p rest ih => rcases p with ⟨_, d⟩; cases d <;> simp [vLCtxToVCtx, ih]

theorem v2VLCtxKeepSupp_fresh (S : LkName → Prop) (Δ : VLCtx) {fid : LkName} (h : ¬ S fid) :
    vLCtxFreshFVar (v2VLCtxKeepSupp S Δ) fid := by
  intro entry hmem; unfold v2VLCtxKeepSupp at hmem
  obtain ⟨⟨o, d⟩, _, rfl⟩ := List.mem_map.mp hmem
  cases o with
  | none => simp
  | some nm =>
    simp only [Option.bind_some]; split <;> rename_i hm
    · intro hEq; injection hEq with hEq'; subst hEq'; exact h hm
    · simp

theorem v2VLCtxKeepSupp_lookupFVar (S : LkName → Prop) (Δ : VLCtx) (id : LkName) :
    (v2VLCtxKeepSupp S Δ).lookupFVar id =
      @ite _ (S id) (Classical.propDecidable _) (Δ.lookupFVar id) none := by
  unfold v2VLCtxKeepSupp VLCtx.lookupFVar
  cases Δ with | mk es =>
    induction es with
    | nil => split <;> rfl
    | cons p rest ih =>
      rcases p with ⟨o, d⟩
      cases o with
      | none =>
        cases d with
        | vlam _ => simp only [List.map_cons, Option.bind_none, vLCtxLookupFVar, ih]; split <;> rfl
        | vlet _ _ => simp only [List.map_cons, Option.bind_none, vLCtxLookupFVar, ih]
      | some nm =>
        by_cases hnm : S nm
        · by_cases hEq : nm = id
          · subst hEq; cases d <;> simp [vLCtxLookupFVar, hnm]
          · have hbf : (nm == id) = false := beq_eq_false_iff_ne.mpr hEq
            cases d with
            | vlam _ => simp only [List.map_cons, Option.bind_some, hnm, ↓reduceIte,
              vLCtxLookupFVar,
                hbf, Bool.false_eq_true, ih]; split <;> rfl
            | vlet _ _ => simp only [List.map_cons, Option.bind_some, hnm, ↓reduceIte,
              vLCtxLookupFVar,
                hbf, Bool.false_eq_true, ih]
        · by_cases hEq : nm = id
          · subst hEq; cases d <;> simp [vLCtxLookupFVar, hnm, ih]
          · have hbf : (nm == id) = false := beq_eq_false_iff_ne.mpr hEq
            cases d with
            | vlam _ => simp only [List.map_cons, Option.bind_some, hnm, ↓reduceIte,
              vLCtxLookupFVar,
                hbf, Bool.false_eq_true, ih]; split <;> rfl
            | vlet _ _ => simp only [List.map_cons, Option.bind_some, hnm, ↓reduceIte,
              vLCtxLookupFVar,
                hbf, Bool.false_eq_true, ih]

theorem v2VLCtxKeepSupp_lookupBVar (S : LkName → Prop) (Δ : VLCtx) (i : Nat) :
    (v2VLCtxKeepSupp S Δ).lookupBVar i = Δ.lookupBVar i := by
  unfold v2VLCtxKeepSupp VLCtx.lookupBVar
  cases Δ with | mk es =>
    induction es generalizing i with
    | nil => rfl
    | cons p rest ih => rcases p with ⟨_, d⟩; cases d <;> cases i <;> simp [vLCtxLookupBVar, ih]

theorem v2VLCtxKeepSupp_trExprS_iff {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {S : LkName → Prop} {Δ : VLCtx} {e : LkExpr} {e' : VExpr}
    (hIn : ∀ id, v2LkExprHasFVar id e → S id) :
    TrExprS env lkenv lps (v2VLCtxKeepSupp S Δ) e e' ↔ TrExprS env lkenv lps Δ e e' := by
  have haux : ∀ (Δ1 Δ2 : VLCtx) {x : LkExpr} {x' : VExpr},
      (∀ i, Δ1.lookupBVar i = Δ2.lookupBVar i) →
      (∀ id, S id → Δ1.lookupFVar id = Δ2.lookupFVar id) →
      Δ1.toVCtx = Δ2.toVCtx → (∀ id, v2LkExprHasFVar id x → S id) →
      TrExprS env lkenv lps Δ1 x x' → TrExprS env lkenv lps Δ2 x x' := by
    intro Δ1 Δ2 x x' hbv hfv htc hin htr
    induction htr generalizing Δ2 with
    | bvar hlu => exact .bvar (by rw [← hbv]; exact hlu)
    | @fvar _ id _ hlu => exact .fvar (by rw [← hfv id (hin id rfl)]; exact hlu)
    | sort hu => exact .sort hu
    | const hus => exact .const hus
    | app _ _ ihf iha =>
      exact .app (ihf Δ2 hbv hfv htc (fun id h => hin id (Or.inl h)))
        (iha Δ2 hbv hfv htc (fun id h => hin id (Or.inr h)))
    | lam _ _ ihd ihb =>
      refine .lam (ihd Δ2 hbv hfv htc (fun id h => hin id (Or.inl h)))
        (ihb (Δ2.pushLam none _) (fun i => ?_) (fun id hid => ?_)
          (by simp only [VLCtx.pushLam, VLCtx.toVCtx, vLCtxToVCtx]; exact congrArg _ htc)
          (fun id h => hin id (Or.inr h)))
      · cases i with
        | zero => rfl
        | succ j =>
          simp only [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar]; exact congrArg _ (hbv j)
      · simp only [VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar]; exact congrArg _ (hfv id hid)
    | forallE _ _ ihd ihb =>
      refine .forallE (ihd Δ2 hbv hfv htc (fun id h => hin id (Or.inl h)))
        (ihb (Δ2.pushLam none _) (fun i => ?_) (fun id hid => ?_)
          (by simp only [VLCtx.pushLam, VLCtx.toVCtx, vLCtxToVCtx]; exact congrArg _ htc)
          (fun id h => hin id (Or.inr h)))
      · cases i with
        | zero => rfl
        | succ j =>
          simp only [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar]; exact congrArg _ (hbv j)
      · simp only [VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar]; exact congrArg _ (hfv id hid)
    | letE _ _ htyT hvalT _ iht ihv ihb =>
      refine .letE (iht Δ2 hbv hfv htc (fun id h => hin id (Or.inl h)))
        (ihv Δ2 hbv hfv htc (fun id h => hin id (Or.inr (Or.inl h))))
        (htc ▸ htyT) (htc ▸ hvalT)
        (ihb (Δ2.pushLet none _ _) (fun i => ?_) (fun id hid => ?_)
          (by simp only [VLCtx.pushLet, VLCtx.toVCtx, vLCtxToVCtx]; exact htc)
          (fun id h => hin id (Or.inr (Or.inr h))))
      · cases i with
        | zero => rfl
        | succ j =>
          simp only [VLCtx.pushLet, VLCtx.lookupBVar, vLCtxLookupBVar]; exact hbv j
      · simp only [VLCtx.pushLet, VLCtx.lookupFVar, vLCtxLookupFVar]; exact hfv id hid
    | lit => exact .lit
    | mdata _ ih => exact .mdata (ih Δ2 hbv hfv htc hin)
    | proj _ heT hP ih => exact .proj (ih Δ2 hbv hfv htc hin) (htc ▸ heT) (htc ▸ hP)
  exact ⟨haux (v2VLCtxKeepSupp S Δ) Δ (v2VLCtxKeepSupp_lookupBVar S Δ)
      (fun id hid => by rw [v2VLCtxKeepSupp_lookupFVar, ite_eq_left hid])
      (v2VLCtxKeepSupp_toVCtx S Δ) hIn,
    haux Δ (v2VLCtxKeepSupp S Δ) (fun i => (v2VLCtxKeepSupp_lookupBVar S Δ i).symm)
      (fun id hid => by rw [v2VLCtxKeepSupp_lookupFVar, ite_eq_left hid])
      (v2VLCtxKeepSupp_toVCtx S Δ).symm hIn⟩

theorem v2VLCtxKeepSupp_trCastB_iff {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {S : LkName → Prop} {Δ : VLCtx} {e : LkExpr} {e' : VExpr}
    (hIn : ∀ id, v2LkExprHasFVar id e → S id) :
    TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
      (v2VLCtxKeepSupp S Δ) e e' ↔
    TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ e e' := by
  have haux : ∀ (Δ1 Δ2 : VLCtx) {x : LkExpr} {x' : VExpr},
      (∀ i, Δ1.lookupBVar i = Δ2.lookupBVar i) →
      (∀ id, S id → Δ1.lookupFVar id = Δ2.lookupFVar id) →
      Δ1.toVCtx = Δ2.toVCtx → (∀ id, v2LkExprHasFVar id x → S id) →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ1 x x' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ2 x x' := by
    intro Δ1 Δ2 x x' hbv hfv htc hin hcb
    induction hcb generalizing Δ2 with
    | bvar hlu => exact .bvar (by rw [← hbv]; exact hlu)
    | @fvar _ id _ hlu => exact .fvar (by rw [← hfv id (hin id rfl)]; exact hlu)
    | sort hu => exact .sort hu
    | const hus => exact .const hus
    | app _ _ ihf iha =>
      exact .app (ihf Δ2 hbv hfv htc (fun id h => hin id (Or.inl h)))
        (iha Δ2 hbv hfv htc (fun id h => hin id (Or.inr h)))
    | lam _ _ ihd ihb =>
      refine .lam (ihd Δ2 hbv hfv htc (fun id h => hin id (Or.inl h)))
        (ihb (Δ2.pushLam none _) (fun i => ?_) (fun id hid => ?_)
          (by simp only [VLCtx.pushLam, VLCtx.toVCtx, vLCtxToVCtx]; exact congrArg _ htc)
          (fun id h => hin id (Or.inr h)))
      · cases i with
        | zero => rfl
        | succ j =>
          simp only [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar]; exact congrArg _ (hbv j)
      · simp only [VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar]; exact congrArg _ (hfv id hid)
    | forallE _ _ ihd ihb =>
      refine .forallE (ihd Δ2 hbv hfv htc (fun id h => hin id (Or.inl h)))
        (ihb (Δ2.pushLam none _) (fun i => ?_) (fun id hid => ?_)
          (by simp only [VLCtx.pushLam, VLCtx.toVCtx, vLCtxToVCtx]; exact congrArg _ htc)
          (fun id h => hin id (Or.inr h)))
      · cases i with
        | zero => rfl
        | succ j =>
          simp only [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar]; exact congrArg _ (hbv j)
      · simp only [VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar]; exact congrArg _ (hfv id hid)
    | letE _ _ hu htyT hvalT _ iht ihv ihb =>
      refine .letE (iht Δ2 hbv hfv htc (fun id h => hin id (Or.inl h)))
        (ihv Δ2 hbv hfv htc (fun id h => hin id (Or.inr (Or.inl h))))
        hu (htc ▸ htyT) (htc ▸ hvalT)
        (ihb (Δ2.pushLet none _ _) (fun i => ?_) (fun id hid => ?_)
          (by simp only [VLCtx.pushLet, VLCtx.toVCtx, vLCtxToVCtx]; exact htc)
          (fun id h => hin id (Or.inr (Or.inr h))))
      · cases i with
        | zero => rfl
        | succ j =>
          simp only [VLCtx.pushLet, VLCtx.lookupBVar, vLCtxLookupBVar]; exact hbv j
      · simp only [VLCtx.pushLet, VLCtx.lookupFVar, vLCtxLookupFVar]; exact hfv id hid
    | lit => exact .lit
    | mdata _ ih => exact .mdata (ih Δ2 hbv hfv htc hin)
    | proj _ heT hP ih => exact .proj (ih Δ2 hbv hfv htc hin) (htc ▸ heT) (htc ▸ hP)
  exact ⟨haux (v2VLCtxKeepSupp S Δ) Δ (v2VLCtxKeepSupp_lookupBVar S Δ)
      (fun id hid => by rw [v2VLCtxKeepSupp_lookupFVar, ite_eq_left hid])
      (v2VLCtxKeepSupp_toVCtx S Δ) hIn,
    haux Δ (v2VLCtxKeepSupp S Δ) (fun i => (v2VLCtxKeepSupp_lookupBVar S Δ i).symm)
      (fun id hid => by rw [v2VLCtxKeepSupp_lookupFVar, ite_eq_left hid])
      (v2VLCtxKeepSupp_toVCtx S Δ).symm hIn⟩

theorem v2VLCtxKeepSupp_compat {bud env lkenv lps v fvSt} {S : LkName → Prop} {Δ : VLCtx}
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv) (hclS : v2FVarSuppClosed fvSt S)
    (hcp : SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
      False) lkenv lps v fvSt Δ) :
    SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v fvSt
      (v2VLCtxKeepSupp S Δ) := by
  have hcoh := v2Tc4_trExprCohSub_of_nonInd (bud := bud) (env := env) (lps := lps) (v := v) hLkNi
  have htc := v2VLCtxKeepSupp_toVCtx S Δ
  intro id d e0 hd hlu
  rw [v2VLCtxKeepSupp_lookupFVar] at hlu
  by_cases hid : S id
  · rw [ite_eq_left hid] at hlu
    have h0 := hcp id d e0 hd hlu
    cases d with
    | cdecl tyE =>
      obtain ⟨hlc0, _, ty', u0, htr0, he0, hu0Le, hS0⟩ := h0
      exact ⟨hlc0, hcoh _ _, ty', u0,
        (v2VLCtxKeepSupp_trExprS_iff (hclS.1 id tyE hd hid)).mpr htr0,
        htc.symm ▸ he0, hu0Le, htc.symm ▸ hS0⟩
    | ldecl tyE valE =>
      obtain ⟨h1, h2, _, _, ty', val', u0, htrT, htrV, he0, hu0Le, hS0, hEq0⟩ := h0
      exact ⟨h1, h2, hcoh _ _, hcoh _ _, ty', val', u0,
        (v2VLCtxKeepSupp_trExprS_iff (hclS.2 id tyE valE hd hid).1).mpr htrT,
        (v2VLCtxKeepSupp_trExprS_iff (hclS.2 id tyE valE hd hid).2).mpr htrV,
        htc.symm ▸ he0, hu0Le, htc.symm ▸ hS0, htc.symm ▸ hEq0⟩
  · rw [ite_eq_right hid] at hlu; cases hlu

theorem v2VLCtxKeepSupp_v2Compat {bud env lkenv lps v fvSt} {S : LkName → Prop} {Δ : VLCtx}
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv) (hclS : v2FVarSuppClosed fvSt S)
    (hcp : v2CtxCompatCastB bud env lkenv lps v fvSt Δ) :
    v2CtxCompatCastB bud env lkenv lps v fvSt (v2VLCtxKeepSupp S Δ) := by
  refine ⟨v2VLCtxKeepSupp_compat hLkNi hclS hcp.1, fun id d e0 hd hlu => ?_⟩
  rw [v2VLCtxKeepSupp_lookupFVar] at hlu
  by_cases hid : S id
  · rw [ite_eq_left hid] at hlu
    have h0 := hcp.2 id d e0 hd hlu
    cases d with
    | cdecl tyE =>
      intro ty' htr'
      exact (v2VLCtxKeepSupp_trCastB_iff (hclS.1 id tyE hd hid)).mpr
        (h0 ty' ((v2VLCtxKeepSupp_trExprS_iff (hclS.1 id tyE hd hid)).mp htr'))
    | ldecl tyE valE =>
      exact ⟨fun ty' htr' => (v2VLCtxKeepSupp_trCastB_iff (hclS.2 id tyE valE hd hid).1).mpr
          (h0.1 ty' ((v2VLCtxKeepSupp_trExprS_iff (hclS.2 id tyE valE hd hid).1).mp htr')),
        fun val' htr' => (v2VLCtxKeepSupp_trCastB_iff (hclS.2 id tyE valE hd hid).2).mpr
          (h0.2 val' ((v2VLCtxKeepSupp_trExprS_iff (hclS.2 id tyE valE hd hid).2).mp htr'))⟩
  · rw [ite_eq_right hid] at hlu; cases hlu

theorem v2FVarSuppClosed_of_compat {bud env lkenv lps v fvSt0 fvSt' Δ0}
    (hcp0 : SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
      False) lkenv lps v fvSt0 Δ0)
    (hDisj : ∀ id d, fvSt' id = some d → Δ0.lookupFVar id ≠ none → fvSt0 id = some d) :
    v2FVarSuppClosed fvSt' (fun id => Δ0.lookupFVar id ≠ none) := by
  refine ⟨fun id tyE hd hlu j hj => ?_, fun id tyE valE hd hlu => ?_⟩
  · cases h0 : Δ0.lookupFVar id with
    | none => exact absurd h0 hlu
    | some e0 =>
      obtain ⟨_, _, _, _, htrT, _, _, _⟩ := hcp0 id _ e0 (hDisj id _ hd hlu) h0
      exact v2TrExprS_hasFVar_lookup_any htrT j hj
  · cases h0 : Δ0.lookupFVar id with
    | none => exact absurd h0 hlu
    | some e0 =>
      obtain ⟨_, _, _, _, _, _, _, htrT, htrV, _, _, _, _⟩ := hcp0 id _ e0 (hDisj id _ hd hlu) h0
      exact ⟨fun j hj => v2TrExprS_hasFVar_lookup_any htrT j hj,
        fun j hj => v2TrExprS_hasFVar_lookup_any htrV j hj⟩

private def bcLiftEntries1 :
    List (Option LkName × VLocalDecl) → List (Option LkName × VLocalDecl)
  | [] => []
  | (o, .vlam ty) :: rest =>
    (o, .vlam (ty.liftN 1 (UnivTcInferCoreWpBase.vlamCount rest))) :: bcLiftEntries1 rest
  | (o, .vlet ty val) :: rest =>
    (o, .vlet (ty.liftN 1 (UnivTcInferCoreWpBase.vlamCount rest))
      (val.liftN 1 (UnivTcInferCoreWpBase.vlamCount rest))) :: bcLiftEntries1 rest

private theorem bcLiftEntries1_none :
    ∀ {es : List (Option LkName × VLocalDecl)}, (∀ p ∈ es, p.1 = none) →
      ∀ p ∈ bcLiftEntries1 es, p.1 = none
  | [], _, _, hm => nomatch hm
  | (o, d) :: rest, hn, p, hp => by
    have h0 : o = none := hn (o, d) List.mem_cons_self; subst h0
    have hr := bcLiftEntries1_none (es := rest) fun q hq => hn q (List.mem_cons_of_mem _ hq)
    cases d <;> exact (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hr p)

private theorem bcLiftEntries1_vlam :
    ∀ es : List (Option LkName × VLocalDecl),
      UnivTcInferCoreWpBase.vlamCount (bcLiftEntries1 es) = UnivTcInferCoreWpBase.vlamCount es
  | [] => rfl
  | (_, .vlam _) :: rest => by
    simp only [bcLiftEntries1, UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx, List.length_cons]
    exact congrArg Nat.succ (bcLiftEntries1_vlam rest)
  | (_, .vlet _ _) :: rest => bcLiftEntries1_vlam rest

private theorem bcCtxLift_pushLam (fid : LkName) (d' : VExpr)
    (esTail : List (Option LkName × VLocalDecl)) :
    ∀ esPre : List (Option LkName × VLocalDecl),
      CtxLift (UnivTcInferCoreWpBase.vlamCount esPre) 1
        (vLCtxToVCtx (esPre ++ esTail))
        (vLCtxToVCtx (bcLiftEntries1 esPre ++ (some fid, .vlam d') :: esTail)) := by
  intro esPre; induction esPre with
  | nil =>
    simp only [bcLiftEntries1, List.nil_append, UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx,
      List.length_nil]
    exact CtxLift.zero (Δ := [d']) rfl
  | cons entry _ ih =>
    rcases entry with ⟨_, d⟩; cases d with
    | vlam _ =>
      simp only [bcLiftEntries1, List.cons_append, UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx,
        List.length_cons]
      exact CtxLift.succ ih
    | vlet _ _ =>
      simp only [bcLiftEntries1, List.cons_append, UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx]
      exact ih

/-- Lift `TrExprCastB` across `pushLam (some fid) d'` on a locally-closed expression! -/
theorem v2TrCastB_pushLam_of_lc {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} (hcl : env.Closed) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    {Δ : VLCtx} {fid : LkName} {d' : VExpr} {e : LkExpr} {e' : VExpr}
    (hlc : lkExprLC e) (hfr : vLCtxFreshFVar Δ fid)
    (hcb : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ e e') :
    TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
      (Δ.pushLam (some fid) d') e (e'.liftN 1 0) := by
  have hAux : ∀ {esMid : List (Option LkName × VLocalDecl)} {x : LkExpr} {x' : VExpr},
      (∀ p ∈ esMid, p.1 = none) → x.structLooseBVarRange ≤ esMid.length →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        ⟨esMid ++ Δ.entries⟩ x x' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        ⟨bcLiftEntries1 esMid ++ (some fid, .vlam d') :: Δ.entries⟩ x
        (x'.liftN 1 (UnivTcInferCoreWpBase.vlamCount esMid)) := by
    intro esMid x x' hMid hBvr hcb0
    generalize hΔeq : (⟨esMid ++ Δ.entries⟩ : VLCtx) = Δ0 at hcb0
    induction hcb0 generalizing esMid with
    | @bvar _ i _ hlu =>
      subst hΔeq; simp only [LkExpr.structLooseBVarRange] at hBvr
      have go : ∀ (xs : List (Option LkName × VLocalDecl)) (j : Nat) (r : VExpr),
          j < xs.length → vLCtxLookupBVar (xs ++ Δ.entries) j = some r →
          vLCtxLookupBVar (bcLiftEntries1 xs ++ (some fid, .vlam d') :: Δ.entries) j =
            some (r.liftN 1 (UnivTcInferCoreWpBase.vlamCount xs)) := by
        intro xs; induction xs with
        | nil => intro _ _ hj; cases hj
        | cons hd tl ih =>
          intro j r hj h; rcases hd with ⟨_, d⟩; cases d with
          | vlam _ =>
            cases j with
            | zero =>
              simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at h; subst h
              simp [bcLiftEntries1, vLCtxLookupBVar, VExpr.liftN,
                UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx]
            | succ j' =>
              simp only [List.cons_append, vLCtxLookupBVar] at h
              cases h0 : vLCtxLookupBVar (tl ++ Δ.entries) j' with
              | none => rw [h0] at h; cases h
              | some r0 =>
                rw [h0] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
                have hrec := ih j' r0 (by simp at hj; omega) h0
                simp only [bcLiftEntries1, List.cons_append, vLCtxLookupBVar,
                  UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx, List.length_cons] at hrec ⊢
                rw [hrec, Option.map_some, Option.some.injEq]
                exact (VExpr.liftN_liftN_comm r0 1 1 0 (vLCtxToVCtx tl).length (Nat.zero_le _)).symm
          | vlet _ _ =>
            cases j with
            | zero =>
              simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at h; subst h
              simp [bcLiftEntries1, vLCtxLookupBVar, UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx]
            | succ j' =>
              simp only [List.cons_append, vLCtxLookupBVar] at h
              simpa [bcLiftEntries1, List.cons_append, vLCtxLookupBVar,
                UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx] using
                ih j' r (by simp at hj; omega) h
      exact .bvar (go esMid i _ (by omega) hlu)
    | @fvar _ id _ hlu =>
      subst hΔeq
      rw [VLCtx.lookupFVar,
        UnivTcInferCoreWpBase.vLCtxLookupFVar_skip_none_prefix esMid _ hMid] at hlu
      cases h0 : vLCtxLookupFVar Δ.entries id with
      | none => rw [h0] at hlu; cases hlu
      | some r0 =>
        rw [h0] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
        have hne : fid ≠ id := fun hEq => by
          subst hEq
          have hmem : ∃ entry ∈ Δ.entries, entry.1 = some fid := by
            have goM : ∀ (es : List (Option LkName × VLocalDecl)) (v0 : VExpr),
                vLCtxLookupFVar es fid = some v0 → ∃ entry ∈ es, entry.1 = some fid := by
              intro es; induction es with
              | nil => intro _ h; simp [vLCtxLookupFVar] at h
              | cons hd tl ih =>
                intro v0 h; rcases hd with ⟨o, d⟩; cases o with
                | none =>
                  cases d with
                  | vlam _ =>
                    simp only [vLCtxLookupFVar] at h
                    cases h1 : vLCtxLookupFVar tl fid with
                    | none => rw [h1] at h; cases h
                    | some w0 =>
                      obtain ⟨e1, hm1, he1⟩ := ih w0 h1
                      exact ⟨e1, List.mem_cons_of_mem _ hm1, he1⟩
                  | vlet _ _ =>
                    obtain ⟨e1, hm1, he1⟩ := ih v0 h
                    exact ⟨e1, List.mem_cons_of_mem _ hm1, he1⟩
                | some nm =>
                  by_cases he : nm = fid
                  · subst he; exact ⟨(some nm, d), List.mem_cons_self, rfl⟩
                  · have hbf : (nm == fid) = false := beq_eq_false_iff_ne.mpr he
                    cases d with
                    | vlam _ =>
                      simp only [vLCtxLookupFVar, hbf, Bool.false_eq_true, ↓reduceIte] at h
                      cases h1 : vLCtxLookupFVar tl fid with
                      | none => rw [h1] at h; cases h
                      | some w0 =>
                        obtain ⟨e1, hm1, he1⟩ := ih w0 h1
                        exact ⟨e1, List.mem_cons_of_mem _ hm1, he1⟩
                    | vlet _ _ =>
                      simp only [vLCtxLookupFVar, hbf, Bool.false_eq_true, ↓reduceIte] at h
                      obtain ⟨e1, hm1, he1⟩ := ih v0 h
                      exact ⟨e1, List.mem_cons_of_mem _ hm1, he1⟩
            exact goM Δ.entries r0 h0
          obtain ⟨entry, hm, he⟩ := hmem; exact hfr entry hm he
        have hbf : (fid == id) = false := beq_eq_false_iff_ne.mpr hne
        apply TrExprCastB.fvar
        rw [VLCtx.lookupFVar, UnivTcInferCoreWpBase.vLCtxLookupFVar_skip_none_prefix _ _
          (bcLiftEntries1_none hMid)]
        simp only [vLCtxLookupFVar, hbf, Bool.false_eq_true, ↓reduceIte, h0, Option.map_some,
          Option.some.injEq, bcLiftEntries1_vlam]
        rw [VExpr.liftN_liftN_same,
          VExpr.liftN_liftN_add r0 _ 1 0 (UnivTcInferCoreWpBase.vlamCount esMid)
            (Nat.zero_le _) (Nat.le_add_left _ _), Nat.add_comm]
    | sort hu => exact .sort hu
    | const hus => exact .const hus
    | app _ _ ihf iha =>
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      exact .app (ihf hMid hBvr.1 hΔeq) (iha hMid hBvr.2 hΔeq)
    | lam _ _ ihd ihb =>
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      exact .lam (ihd hMid hBvr.1 hΔeq)
        (ihb (esMid := (none, .vlam _) :: esMid)
          (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hMid p))
          (by simp; omega) (by rw [← hΔeq]; rfl))
    | forallE _ _ ihd ihb =>
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      exact .forallE (ihd hMid hBvr.1 hΔeq)
        (ihb (esMid := (none, .vlam _) :: esMid)
          (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hMid p))
          (by simp; omega) (by rw [← hΔeq]; rfl))
    | letE _ _ hu hty hval _ iht ihv ihb =>
      subst hΔeq; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      have hl := bcCtxLift_pushLam (fid := fid) d' Δ.entries esMid
      exact .letE (iht hMid hBvr.1.1 rfl) (ihv hMid hBvr.1.2 rfl) hu
        (hty.liftN hcl (fun h => False.elim h) hl)
        (hval.liftN hcl (fun h => False.elim h) hl)
        (ihb (esMid := (none, .vlet _ _) :: esMid)
          (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hMid p))
          (by simp; omega) rfl)
    | @lit _ l =>
      have hClLit : (Spec.trLit l).ClosedN 0 := by
        cases l with
        | natVal n => exact (Spec.trNatLit_wf 0 0 n).2
        | strVal bs => exact (Spec.trStrLit_wf 0 0 bs).2
      rw [VExpr.liftN_closed (VExpr.closedN_mono (Nat.zero_le _) hClLit)]; exact .lit
    | mdata _ ih => exact .mdata (ih hMid hBvr hΔeq)
    | proj _ _ hPr =>
      obtain ⟨_, _, _, _, _, _, _, _, _, hInd, _⟩ := hPr; exact False.elim (hLkNi _ _ hInd)
  simpa [VLCtx.pushLam, bcLiftEntries1, UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx] using
    hAux (esMid := []) (fun _ h => nomatch h) (by simpa [lkExprLC] using hlc)
      (by cases Δ; exact hcb)

/-- Lift `TrExprCastB` across `pushLet (some fid) ty' val'` on a locally-closed expression! -/
theorem v2TrCastB_pushLet_of_lc {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    {Δ : VLCtx} {fid : LkName} {ty' val' : VExpr} {e : LkExpr} {e' : VExpr}
    (hlc : lkExprLC e) (hfr : vLCtxFreshFVar Δ fid)
    (hcb : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ e e') :
    TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
      (Δ.pushLet (some fid) ty' val') e e' := by
  have hAux : ∀ {esMid : List (Option LkName × VLocalDecl)} {x : LkExpr} {x' : VExpr},
      (∀ p ∈ esMid, p.1 = none) → x.structLooseBVarRange ≤ esMid.length →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        ⟨esMid ++ Δ.entries⟩ x x' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        ⟨esMid ++ (some fid, .vlet ty' val') :: Δ.entries⟩ x x' := by
    intro esMid x x' hMid hBvr hcb0
    generalize hΔeq : (⟨esMid ++ Δ.entries⟩ : VLCtx) = Δ0 at hcb0
    induction hcb0 generalizing esMid with
    | @bvar _ i _ hlu =>
      subst hΔeq; simp only [LkExpr.structLooseBVarRange] at hBvr
      have go : ∀ (xs : List (Option LkName × VLocalDecl)) (j : Nat) (r : VExpr),
          j < xs.length → vLCtxLookupBVar (xs ++ Δ.entries) j = some r →
          vLCtxLookupBVar (xs ++ (some fid, .vlet ty' val') :: Δ.entries) j = some r := by
        intro xs; induction xs with
        | nil => intro _ _ hj; cases hj
        | cons hd tl ih =>
          intro j r hj h; rcases hd with ⟨_, d⟩; cases d with
          | vlam _ =>
            cases j with
            | zero => exact h
            | succ j' =>
              simp only [List.cons_append, vLCtxLookupBVar] at h ⊢
              cases h0 : vLCtxLookupBVar (tl ++ Δ.entries) j' with
              | none => rw [h0] at h; cases h
              | some r0 =>
                rw [h0] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
                rw [ih j' r0 (by simp at hj; omega) h0]; rfl
          | vlet _ _ =>
            cases j with
            | zero => exact h
            | succ j' => exact ih j' r (by simp at hj; omega) h
      exact .bvar (go esMid i _ (by omega) hlu)
    | @fvar _ id _ hlu =>
      subst hΔeq
      rw [VLCtx.lookupFVar,
        UnivTcInferCoreWpBase.vLCtxLookupFVar_skip_none_prefix esMid _ hMid] at hlu
      cases h0 : vLCtxLookupFVar Δ.entries id with
      | none => rw [h0] at hlu; cases hlu
      | some r0 =>
        rw [h0] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
        have hne : fid ≠ id := fun hEq => by
          subst hEq
          have hmem : ∃ entry ∈ Δ.entries, entry.1 = some fid := by
            have goM : ∀ (es : List (Option LkName × VLocalDecl)) (v0 : VExpr),
                vLCtxLookupFVar es fid = some v0 → ∃ entry ∈ es, entry.1 = some fid := by
              intro es; induction es with
              | nil => intro _ h; simp [vLCtxLookupFVar] at h
              | cons hd tl ih =>
                intro v0 h; rcases hd with ⟨o, d⟩; cases o with
                | none =>
                  cases d with
                  | vlam _ =>
                    simp only [vLCtxLookupFVar] at h
                    cases h1 : vLCtxLookupFVar tl fid with
                    | none => rw [h1] at h; cases h
                    | some w0 =>
                      obtain ⟨e1, hm1, he1⟩ := ih w0 h1
                      exact ⟨e1, List.mem_cons_of_mem _ hm1, he1⟩
                  | vlet _ _ =>
                    obtain ⟨e1, hm1, he1⟩ := ih v0 h
                    exact ⟨e1, List.mem_cons_of_mem _ hm1, he1⟩
                | some nm =>
                  by_cases he : nm = fid
                  · subst he; exact ⟨(some nm, d), List.mem_cons_self, rfl⟩
                  · have hbf : (nm == fid) = false := beq_eq_false_iff_ne.mpr he
                    cases d with
                    | vlam _ =>
                      simp only [vLCtxLookupFVar, hbf, Bool.false_eq_true, ↓reduceIte] at h
                      cases h1 : vLCtxLookupFVar tl fid with
                      | none => rw [h1] at h; cases h
                      | some w0 =>
                        obtain ⟨e1, hm1, he1⟩ := ih w0 h1
                        exact ⟨e1, List.mem_cons_of_mem _ hm1, he1⟩
                    | vlet _ _ =>
                      simp only [vLCtxLookupFVar, hbf, Bool.false_eq_true, ↓reduceIte] at h
                      obtain ⟨e1, hm1, he1⟩ := ih v0 h
                      exact ⟨e1, List.mem_cons_of_mem _ hm1, he1⟩
            exact goM Δ.entries r0 h0
          obtain ⟨entry, hm, he⟩ := hmem; exact hfr entry hm he
        have hbf : (fid == id) = false := beq_eq_false_iff_ne.mpr hne
        apply TrExprCastB.fvar
        rw [VLCtx.lookupFVar, UnivTcInferCoreWpBase.vLCtxLookupFVar_skip_none_prefix esMid _ hMid]
        simp only [vLCtxLookupFVar, hbf, Bool.false_eq_true, ↓reduceIte, h0, Option.map_some]
    | sort hu => exact .sort hu
    | const hus => exact .const hus
    | app _ _ ihf iha =>
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      exact .app (ihf hMid hBvr.1 hΔeq) (iha hMid hBvr.2 hΔeq)
    | lam _ _ ihd ihb =>
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      exact .lam (ihd hMid hBvr.1 hΔeq)
        (ihb (esMid := (none, .vlam _) :: esMid)
          (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hMid p))
          (by simp; omega) (by rw [← hΔeq]; rfl))
    | forallE _ _ ihd ihb =>
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      exact .forallE (ihd hMid hBvr.1 hΔeq)
        (ihb (esMid := (none, .vlam _) :: esMid)
          (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hMid p))
          (by simp; omega) (by rw [← hΔeq]; rfl))
    | letE _ _ hu hty hval _ iht ihv ihb =>
      subst hΔeq; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      have hvc : (⟨esMid ++ (some fid, .vlet ty' val') :: Δ.entries⟩ : VLCtx).toVCtx =
          (⟨esMid ++ Δ.entries⟩ : VLCtx).toVCtx := by
        simp [VLCtx.toVCtx, UnivTcInferCoreWpBase.vLCtxToVCtx_append, vLCtxToVCtx]
      exact .letE (iht hMid hBvr.1.1 rfl) (ihv hMid hBvr.1.2 rfl) hu
        (hvc.symm ▸ hty) (hvc.symm ▸ hval)
        (ihb (esMid := (none, .vlet _ _) :: esMid)
          (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hMid p))
          (by simp; omega) rfl)
    | lit => exact .lit
    | mdata _ ih => exact .mdata (ih hMid hBvr hΔeq)
    | proj _ _ hPr =>
      obtain ⟨_, _, _, _, _, _, _, _, _, hInd, _⟩ := hPr; exact False.elim (hLkNi _ _ hInd)
  simpa [VLCtx.pushLet] using hAux (esMid := []) (fun _ h => nomatch h)
    (by simpa [lkExprLC] using hlc) (by cases Δ; exact hcb)

/-- Lifting `SfCtxCompatCastB` across `pushLam (some fid) d'` when `fvSt fid = some (.cdecl dE)`! -/
theorem v2SfCtxCompat_pushLam_cdecl {bud env lkenv lps v fvSt Δ fid dE d' u}
    (hcl : env.Closed) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hcp : SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v fvSt Δ)
    (hfv : fvSt fid = some (.cdecl dE)) (hlc : lkExprLC dE)
    (hfresh : vLCtxFreshFVar Δ fid)
    (htr : TrExprS env lkenv lps Δ dE d') (huLe : u.eval v ≤ 8)
    (hSort : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx d' (.sort u)) :
    SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v fvSt
      (Δ.pushLam (some fid) d') := by
  have hcoh := v2Tc4_trExprCohSub_of_nonInd (bud := bud) (env := env) (lps := lps) (v := v) hLkNi
  have hL := CtxLift.zero (Δ := [d']) (Γ := Δ.toVCtx) rfl
  intro id d e0 hd hlu
  simp only [VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar] at hlu
  by_cases hEq : fid = id
  · subst hEq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlu
    subst hlu; rw [hfv] at hd; injection hd with hdEq; subst hdEq
    have htrLift : TrExprS env lkenv lps (Δ.pushLam (some fid) d') dE (d'.liftN 1 0) :=
      trExprS_pushLam_of_lc hcl hlc (fun _ h => by injection h with h'; exact h' ▸ hfresh) htr
    have hSortLift : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        (d' :: Δ.toVCtx) (d'.liftN 1 0) (.sort u) := by
      simpa [HasTypeCastB, VExpr.liftN] using hSort.liftN hcl (fun h => h.elim) hL
    exact ⟨hlc, hcoh _ _, d'.liftN 1 0, u, htrLift, .bvar .zero, huLe, hSortLift⟩
  · have hbf : (fid == id) = false := beq_eq_false_iff_ne.mpr hEq
    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hlu
    cases hlu0 : vLCtxLookupFVar Δ.entries id with
    | none => rw [hlu0] at hlu; cases hlu
    | some ePrev =>
      rw [hlu0] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
      have h0 := hcp id d ePrev hd (by simp [VLCtx.lookupFVar, hlu0])
      have hfr1 : ∀ x, some fid = some x → vLCtxFreshFVar Δ x :=
        fun _ h => by injection h with h'; exact h' ▸ hfresh
      cases d with
      | cdecl tyE =>
        obtain ⟨hlc0, _, ty', u0, htr0, he0, hu0Le, hS0⟩ := h0
        exact ⟨hlc0, hcoh _ _, ty'.liftN 1 0, u0, trExprS_pushLam_of_lc hcl hlc0 hfr1 htr0,
          he0.liftN hcl (fun h => h.elim) hL, hu0Le,
          by simpa [HasTypeCastB, VExpr.liftN, VLCtx.pushLam, VLCtx.toVCtx, vLCtxToVCtx] using
            hS0.liftN hcl (fun h => h.elim) hL⟩
      | ldecl tyE valE =>
        obtain ⟨hlc1, hlc2, _, _, ty', val', u0, htr1, htr2, he0, hu0Le, hS0, hEq0⟩ := h0
        exact ⟨hlc1, hlc2, hcoh _ _, hcoh _ _, ty'.liftN 1 0, val'.liftN 1 0, u0,
          trExprS_pushLam_of_lc hcl hlc1 hfr1 htr1, trExprS_pushLam_of_lc hcl hlc2 hfr1 htr2,
          he0.liftN hcl (fun h => h.elim) hL, hu0Le,
          by simpa [HasTypeCastB, VExpr.liftN, VLCtx.pushLam, VLCtx.toVCtx, vLCtxToVCtx] using
            hS0.liftN hcl (fun h => h.elim) hL,
          hEq0.liftN hcl (fun h => h.elim) hL⟩

/-- Lifting `v2CtxCompatCastB` across `pushLam (some fid) d'`! -/
theorem v2CtxCompatCastB_pushLam_cdecl {bud env lkenv lps v fvSt Δ fid dE d' u}
    (hcl : env.Closed) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hcp : v2CtxCompatCastB bud env lkenv lps v fvSt Δ)
    (hfv : fvSt fid = some (.cdecl dE)) (hlc : lkExprLC dE)
    (hfresh : vLCtxFreshFVar Δ fid)
    (htr : TrExprS env lkenv lps Δ dE d')
    (hcb : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ dE d')
    (huLe : u.eval v ≤ 8)
    (hSort : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx d' (.sort u)) :
    v2CtxCompatCastB bud env lkenv lps v fvSt (Δ.pushLam (some fid) d') := by
  refine ⟨v2SfCtxCompat_pushLam_cdecl hcl hLkNi hcp.1 hfv hlc hfresh htr huLe hSort,
    fun id d e0 hd hlu => ?_⟩
  simp only [VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar] at hlu
  by_cases hEq : fid = id
  · subst hEq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlu
    subst hlu; rw [hfv] at hd; injection hd with hdEq; subst hdEq
    intro ty' htr'
    have htrLift : TrExprS env lkenv lps (Δ.pushLam (some fid) d') dE (d'.liftN 1 0) :=
      trExprS_pushLam_of_lc hcl hlc (fun _ h => by injection h with h'; exact h' ▸ hfresh) htr
    have htyEq : ty' = d'.liftN 1 0 := v2TrExprS_det_of_nonInd hLkNi htr' htrLift
    subst htyEq; exact v2TrCastB_pushLam_of_lc hcl hLkNi hlc hfresh hcb
  · have hbf : (fid == id) = false := beq_eq_false_iff_ne.mpr hEq
    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hlu
    cases hlu0 : vLCtxLookupFVar Δ.entries id with
    | none => rw [hlu0] at hlu; cases hlu
    | some ePrev =>
      rw [hlu0] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
      have h0 := hcp.1 id d ePrev hd (by simp [VLCtx.lookupFVar, hlu0])
      have hc0 := hcp.2 id d ePrev hd (by simp [VLCtx.lookupFVar, hlu0])
      have hfr1 : ∀ x, some fid = some x → vLCtxFreshFVar Δ x :=
        fun _ h => by injection h with h'; exact h' ▸ hfresh
      cases d with
      | cdecl tyE =>
        obtain ⟨hlc0, _, ty0', _, htr0, _, _, _⟩ := h0
        intro ty' htr'
        have hEq1 : ty' = ty0'.liftN 1 0 :=
          v2TrExprS_det_of_nonInd hLkNi htr' (trExprS_pushLam_of_lc hcl hlc0 hfr1 htr0)
        subst hEq1; exact v2TrCastB_pushLam_of_lc hcl hLkNi hlc0 hfresh (hc0 ty0' htr0)
      | ldecl tyE valE =>
        obtain ⟨hlc1, hlc2, _, _, ty0', val0', _, htr1, htr2, _, _, _, _⟩ := h0
        refine ⟨fun ty' htr' => ?_, fun val' htr' => ?_⟩
        · have hEq1 : ty' = ty0'.liftN 1 0 :=
            v2TrExprS_det_of_nonInd hLkNi htr' (trExprS_pushLam_of_lc hcl hlc1 hfr1 htr1)
          subst hEq1; exact v2TrCastB_pushLam_of_lc hcl hLkNi hlc1 hfresh (hc0.1 ty0' htr1)
        · have hEq1 : val' = val0'.liftN 1 0 :=
            v2TrExprS_det_of_nonInd hLkNi htr' (trExprS_pushLam_of_lc hcl hlc2 hfr1 htr2)
          subst hEq1; exact v2TrCastB_pushLam_of_lc hcl hLkNi hlc2 hfresh (hc0.2 val0' htr2)

/-- Lifting `v2CtxCompatCastB` across `pushLet (some fid) ty' val'`! -/
theorem v2CtxCompatCastB_pushLet_ldecl {bud env lkenv lps v fvSt Δ fid tyE valE ty' val' u}
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hcp : v2CtxCompatCastB bud env lkenv lps v fvSt Δ)
    (hfv : fvSt fid = some (.ldecl tyE valE))
    (hlcT : lkExprLC tyE) (hlcV : lkExprLC valE)
    (hfresh : vLCtxFreshFVar Δ fid)
    (htrT : TrExprS env lkenv lps Δ tyE ty') (htrV : TrExprS env lkenv lps Δ valE val')
    (hcbT : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ tyE ty')
    (hcbV : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ valE val')
    (huLe : u.eval v ≤ 8)
    (hTySort : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx ty' (.sort u))
    (hValT : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx val' ty') :
    v2CtxCompatCastB bud env lkenv lps v fvSt (Δ.pushLet (some fid) ty' val') := by
  have hcoh := v2Tc4_trExprCohSub_of_nonInd (bud := bud) (env := env) (lps := lps) (v := v) hLkNi
  refine ⟨fun id d e0 hd hlu => ?_, fun id d e0 hd hlu => ?_⟩
  · simp only [VLCtx.pushLet, VLCtx.lookupFVar, vLCtxLookupFVar] at hlu
    by_cases hEq : fid = id
    · subst hEq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlu
      subst hlu; rw [hfv] at hd; injection hd with hdEq; subst hdEq
      exact ⟨hlcT, hlcV, hcoh _ _, hcoh _ _, ty', val', u,
        bc_trExprS_pushLet_of_lc hlcT hfresh htrT, bc_trExprS_pushLet_of_lc hlcV hfresh htrV,
        hValT, huLe, hTySort, hValT⟩
    · have hbf : (fid == id) = false := beq_eq_false_iff_ne.mpr hEq
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hlu
      have h0 := hcp.1 id d e0 hd (by simp [VLCtx.lookupFVar, hlu])
      cases d with
      | cdecl tE =>
        obtain ⟨hlc0, _, t', u0, htr0, he0, hu0Le, hS0⟩ := h0
        exact ⟨hlc0, hcoh _ _, t', u0, bc_trExprS_pushLet_of_lc hlc0 hfresh htr0, he0, hu0Le, hS0⟩
      | ldecl tE vE =>
        obtain ⟨hlc1, hlc2, _, _, t', v', u0, htr1, htr2, he0, hu0Le, hS0, hEq0⟩ := h0
        exact ⟨hlc1, hlc2, hcoh _ _, hcoh _ _, t', v', u0,
          bc_trExprS_pushLet_of_lc hlc1 hfresh htr1, bc_trExprS_pushLet_of_lc hlc2 hfresh htr2,
          he0, hu0Le, hS0, hEq0⟩
  · simp only [VLCtx.pushLet, VLCtx.lookupFVar, vLCtxLookupFVar] at hlu
    by_cases hEq : fid = id
    · subst hEq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlu
      subst hlu; rw [hfv] at hd; injection hd with hdEq; subst hdEq
      refine ⟨fun t' htr' => ?_, fun v' htr' => ?_⟩
      · have hEq1 : t' = ty' :=
          v2TrExprS_det_of_nonInd hLkNi htr' (bc_trExprS_pushLet_of_lc hlcT hfresh htrT)
        subst hEq1; exact v2TrCastB_pushLet_of_lc hLkNi hlcT hfresh hcbT
      · have hEq1 : v' = val' :=
          v2TrExprS_det_of_nonInd hLkNi htr' (bc_trExprS_pushLet_of_lc hlcV hfresh htrV)
        subst hEq1; exact v2TrCastB_pushLet_of_lc hLkNi hlcV hfresh hcbV
    · have hbf : (fid == id) = false := beq_eq_false_iff_ne.mpr hEq
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hlu
      have h0 := hcp.1 id d e0 hd (by simp [VLCtx.lookupFVar, hlu])
      have hc0 := hcp.2 id d e0 hd (by simp [VLCtx.lookupFVar, hlu])
      cases d with
      | cdecl tE =>
        obtain ⟨hlc0, _, t0', _, htr0, _, _, _⟩ := h0
        intro t' htr'
        have hEq1 : t' = t0' :=
          v2TrExprS_det_of_nonInd hLkNi htr' (bc_trExprS_pushLet_of_lc hlc0 hfresh htr0)
        subst t'; exact v2TrCastB_pushLet_of_lc hLkNi hlc0 hfresh (hc0 t0' htr0)
      | ldecl tE vE =>
        obtain ⟨hlc1, hlc2, _, _, t0', v0', _, htr1, htr2, _, _, _, _⟩ := h0
        refine ⟨fun t' htr' => ?_, fun v' htr' => ?_⟩
        · have hEq1 : t' = t0' :=
            v2TrExprS_det_of_nonInd hLkNi htr' (bc_trExprS_pushLet_of_lc hlc1 hfresh htr1)
          subst t'; exact v2TrCastB_pushLet_of_lc hLkNi hlc1 hfresh (hc0.1 t0' htr1)
        · have hEq1 : v' = v0' :=
            v2TrExprS_det_of_nonInd hLkNi htr' (bc_trExprS_pushLet_of_lc hlc2 hfresh htr2)
          subst v'; exact v2TrCastB_pushLet_of_lc hLkNi hlc2 hfresh (hc0.2 v0' htr2)

/-- Downward valuation transport for 19-rule `TrExprCastB (≤ 8)` on `.proj`-free expressions
(using `SfBudDownClosed bud` + `isDefEqCastB_down_val`)! -/
theorem v2TrCastB_down_val {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v1 v2 : Nat → Nat}
    (hDown : SfBudDownClosed bud) (hle : ∀ i, v1 i ≤ v2 i) :
    ∀ {Δ : VLCtx} {e : LkExpr} {e' : VExpr},
      tcNoLitProjMData e = true →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v2 Δ e e' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v1 Δ e e' := by
  intro Δ e e' hNo hcb
  induction hcb with
  | bvar h => exact .bvar h
  | fvar h => exact .fvar h
  | sort h => exact .sort h
  | const h => exact .const h
  | app _ _ ihf iha =>
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    exact .app (ihf hNo.1) (iha hNo.2)
  | lam _ _ ihd ihb =>
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    exact .lam (ihd hNo.1) (ihb hNo.2)
  | forallE _ _ ihd ihb =>
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    exact .forallE (ihd hNo.1) (ihb hNo.2)
  | letE _ _ hu hty hval _ iht ihv ihb =>
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    exact .letE (iht hNo.1.1) (ihv hNo.1.2)
      (Nat.le_trans (bc_vLevel_eval_mono hle _) hu)
      (isDefEqCastB_down_val hDown hle hty)
      (isDefEqCastB_down_val hDown hle hval) (ihb hNo.2)
  | lit | mdata _ _ | proj _ _ _ _ => simp [tcNoLitProjMData] at hNo

end

#assert_std3 v2VLCtxAnon
#assert_std3 v2VLCtxAnon_toVCtx
#assert_std3 v2VLCtxLookupFVar_anon_none
#assert_std3 v2VLCtxLookupBVar_anon
#assert_std3 v2TrExprS_noFVar_anon_iff
#assert_std3 v2TrCastB_noFVar_anon_iff
#assert_std3 v2CtxCompatCastB_anon
#assert_std3 v2TrExprS_hasFVar_lookup_any
#assert_std3 v2TrExprS_hasFVar_lookup
#assert_std3 v2TrExprS_det_of_nonInd
#assert_std3 v2TrExprS_det
#assert_std3 v2VLCtxKeepSupp
#assert_std3 v2VLCtxKeepSupp_toVCtx
#assert_std3 v2VLCtxKeepSupp_fresh
#assert_std3 v2VLCtxKeepSupp_lookupFVar
#assert_std3 v2VLCtxKeepSupp_lookupBVar
#assert_std3 v2VLCtxKeepSupp_trExprS_iff
#assert_std3 v2VLCtxKeepSupp_trCastB_iff
#assert_std3 v2VLCtxKeepSupp_compat
#assert_std3 v2VLCtxKeepSupp_v2Compat
#assert_std3 v2FVarSuppClosed_of_compat
#assert_std3 v2TrCastB_pushLam_of_lc
#assert_std3 v2TrCastB_pushLet_of_lc
#assert_std3 v2SfCtxCompat_pushLam_cdecl
#assert_std3 v2CtxCompatCastB_pushLam_cdecl
#assert_std3 v2CtxCompatCastB_pushLet_ldecl
#assert_std3 v2TrCastB_down_val

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2BindCastB
