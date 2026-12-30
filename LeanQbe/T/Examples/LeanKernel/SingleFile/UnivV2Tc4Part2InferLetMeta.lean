/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferLamMeta
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Bind
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lctx2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2WhnfMeta
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 18g-0: Pure `lkMkPiLetPure` Telescope Meta (`InferLetMeta`)
(`SingleFile/UnivV2Tc4Part2InferLetMeta`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Proves `v2SfCtxCompat_pushLet_ldecl` and pure multi-let soundness **`v2Ilet_mkPiLetPure_sound`**
for BOTH `io = false` and `io = true` (including top-boundary bare `.sort 8`, which `remDead = 1`
strips cleanly!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferLetMeta

open Core.Spec Core.Name Core.Expr Core.ProofsTwoZone
open Env.Spec
open _root_.LeanQbe.T.Examples.LeanKernel.Spec
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.Model
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open UnivTcFullCicBase (lkExprLC)
open UnivTcCicUnifiedWpBase (SfCtxCompatCastB)
open UnivTcInferCoreWpBase (vLCtxToVCtx_append)
open UnivTcInferCoreWpDefs (lkMkPiLetPure)
open UnivTcInferCoreWpBase2 (vLCtxOfBinders vLCtxAnonOfBinders trExprS_instantiateRev_fvars
  trExprS_abstract_fvars trExprS_lowerLooseBVars_deadLet lkExpr_instantiatePure_bvr_le
  lkExpr_abstractPure_bvr_le lkExpr_lowerLooseBVarsPure_deadLet_bvr)
open UnivTcInferCastBWpBase (TrExprCastB trExprCastB_instantiateRev_fvars
  trExprCastB_abstract_fvars trExprCastB_lowerLooseBVars_deadLet)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivV2TcTriadCloseInv (lkExprNoFVar v2TcLkEnvNonIndBound8 vExprLevelEquiv)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open UnivV2Tc4DischargeMetaCr (V2NonIndGEnvState v2ni_castB_to_env_isDefEq)
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lctx2
open UnivV2Tc4Part2Bind
open UnivV2Tc4Part2Core
open UnivV2Tc4Part2WhnfMeta
open UnivV2Tc4Part2InferMeta
open UnivV2Tc4Part2BindCastB
open UnivV2Tc4Part2InferLamMeta

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2InferLetMeta leaked arch imports: {arch.toList}"

private abbrev LetBItem := LkName × LkName × LkExpr × LkExpr × LkExpr × LkExpr × Bool

/-! ## 1. `pushLet` Compatibility & Pure `lkMkPiLetPure` Lemmas -/

private theorem ilet_trExprS_pushLet_lc {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {fv? : Option LkName} {ty' val' : VExpr} {x : LkExpr} {x' : VExpr}
    (hlc : lkExprLC x)
    (hfresh : ∀ fid, fv? = some fid → UnivTcDefEqStructWpBase.vLCtxFreshFVar Δ fid)
    (htr : TrExprS env lkenv lps Δ x x') :
    TrExprS env lkenv lps (Δ.pushLet fv? ty' val') x x' := by
  have hLookupFVarNone : ∀ (es : List (Option LkName × VLocalDecl)) (id : LkName),
      (∀ entry ∈ es, entry.1 ≠ some id) → vLCtxLookupFVar es id = none := by
    intro es id; induction es with
    | nil => intro _; rfl
    | cons p rest ih =>
      intro hall; rcases p with ⟨o, d⟩
      have hp := hall (o, d) List.mem_cons_self
      have ihr := ih fun e0 he0 => hall e0 (List.mem_cons_of_mem _ he0)
      cases o with
      | none => cases d <;> simp [vLCtxLookupFVar, ihr]
      | some nm =>
        have hne : (nm == id) = false := beq_eq_false_iff_ne.mpr fun h => hp (by simp [h])
        cases d <;> simp [vLCtxLookupFVar, hne, ihr]
  have hRec : ∀ {esMid esTail : List (Option LkName × VLocalDecl)} {y : LkExpr} {y' : VExpr},
      y.structLooseBVarRange ≤ esMid.length →
      (∀ fid, fv? = some fid → ∀ entry ∈ esTail, entry.1 ≠ some fid) →
      TrExprS env lkenv lps ⟨esMid ++ esTail⟩ y y' →
      TrExprS env lkenv lps ⟨esMid ++ (fv?, .vlet ty' val') :: esTail⟩ y y' := by
    intro esMid esTail y y' hb hfr htrY
    generalize hΔ : (⟨esMid ++ esTail⟩ : VLCtx) = Δ0 at htrY
    induction htrY generalizing esMid with
    | @bvar _ i _ hlu =>
      subst hΔ; simp only [LkExpr.structLooseBVarRange] at hb
      have hEq : vLCtxLookupBVar (esMid ++ (fv?, .vlet ty' val') :: esTail) i =
          vLCtxLookupBVar (esMid ++ esTail) i := by
        clear hlu hfr; induction esMid generalizing i with
        | nil => simp only [List.length_nil] at hb; omega
        | cons p rest ih =>
          rcases p with ⟨o, d⟩
          cases d with
          | vlam _ =>
            cases i with
            | zero => rfl
            | succ j =>
              simp only [List.cons_append, vLCtxLookupBVar]
              exact congrArg _ (ih (by simp only [List.length_cons] at hb; omega))
          | vlet _ _ =>
            cases i with
            | zero => rfl
            | succ j =>
              simp only [List.cons_append, vLCtxLookupBVar]
              exact ih (by simp only [List.length_cons] at hb; omega)
      exact .bvar (by rw [VLCtx.lookupBVar, hEq]; exact hlu)
    | @fvar _ fid e' hlu =>
      subst hΔ; simp only [VLCtx.lookupFVar] at hlu
      have hEq : vLCtxLookupFVar (esMid ++ (fv?, .vlet ty' val') :: esTail) fid = some e' := by
        clear hb
        induction esMid generalizing e' with
        | nil =>
          simp only [List.nil_append] at hlu ⊢
          cases fv? with
          | none => exact hlu
          | some nm =>
            by_cases hnm : nm = fid
            · subst hnm; rw [hLookupFVarNone esTail nm (hfr nm rfl)] at hlu; cases hlu
            · have hbf : (nm == fid) = false := beq_eq_false_iff_ne.mpr hnm
              simp only [vLCtxLookupFVar, hbf, Bool.false_eq_true, ↓reduceIte]; exact hlu
        | cons p rest ih =>
          rcases p with ⟨o, d⟩
          cases o with
          | none =>
            cases d with
            | vlam _ =>
              simp only [List.cons_append, vLCtxLookupFVar] at hlu ⊢
              cases h0 : vLCtxLookupFVar (rest ++ esTail) fid with
              | none => rw [h0] at hlu; cases hlu
              | some v0 =>
                rw [h0] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
                rw [ih h0]; rfl
            | vlet _ _ =>
              simp only [List.cons_append, vLCtxLookupFVar] at hlu ⊢; exact ih hlu
          | some nm =>
            by_cases hnm : (nm == fid) = true
            · cases d <;>
                (simp only [List.cons_append, vLCtxLookupFVar, hnm, ↓reduceIte] at hlu ⊢; exact hlu)
            · have hbf : (nm == fid) = false := Bool.eq_false_iff.mpr hnm
              cases d with
              | vlam _ =>
                simp only [List.cons_append, vLCtxLookupFVar, hbf, Bool.false_eq_true,
                  ↓reduceIte] at hlu ⊢
                cases h0 : vLCtxLookupFVar (rest ++ esTail) fid with
                | none => rw [h0] at hlu; cases hlu
                | some v0 =>
                  rw [h0] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
                  rw [ih h0]; rfl
              | vlet _ _ =>
                simp only [List.cons_append, vLCtxLookupFVar, hbf, Bool.false_eq_true,
                  ↓reduceIte] at hlu ⊢
                exact ih hlu
      exact .fvar hEq
    | sort hu => exact .sort hu
    | const hus => exact .const hus
    | app _ _ ihf iha =>
      subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      exact .app (ihf (by omega) rfl) (iha (by omega) rfl)
    | lam _ _ ihd ihb =>
      subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      exact .lam (ihd (by omega) rfl) (ihb (esMid := (none, .vlam _) :: esMid) (by simp; omega) rfl)
    | forallE _ _ ihd ihb =>
      subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      exact .forallE (ihd (by omega) rfl)
        (ihb (esMid := (none, .vlam _) :: esMid) (by simp; omega) rfl)
    | letE _ _ hty hval _ iht ihv ihb =>
      subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
      have hCtx : (⟨esMid ++ (fv?, .vlet ty' val') :: esTail⟩ : VLCtx).toVCtx =
          (⟨esMid ++ esTail⟩ : VLCtx).toVCtx := by
        simp [VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx]
      exact .letE (iht (by omega) rfl) (ihv (by omega) rfl) (hCtx.symm ▸ hty) (hCtx.symm ▸ hval)
        (ihb (esMid := (none, .vlet _ _) :: esMid) (by simp; omega) rfl)
    | lit => exact .lit
    | mdata _ ih => subst hΔ; exact .mdata (ih hb rfl)
    | proj _ heT hP ih =>
      subst hΔ
      have hCtx : (⟨esMid ++ (fv?, .vlet ty' val') :: esTail⟩ : VLCtx).toVCtx =
          (⟨esMid ++ esTail⟩ : VLCtx).toVCtx := by
        simp [VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx]
      exact .proj (ih hb rfl) (hCtx.symm ▸ heT) (hCtx.symm ▸ hP)
  exact hRec (esMid := []) (esTail := Δ.entries) (by simpa [lkExprLC] using hlc) hfresh
    (by cases Δ; exact htr)

public section

/-- Lifting `SfCtxCompatCastB` across `pushLet (some fid) ty' val'`! -/
theorem v2SfCtxCompat_pushLet_ldecl {bud env lkenv lps v fvSt Δ fid tyE valE ty' val' u}
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hcp : SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v fvSt Δ)
    (hfv : fvSt fid = some (.ldecl tyE valE)) (hlcT : lkExprLC tyE) (hlcV : lkExprLC valE)
    (hfresh : UnivTcDefEqStructWpBase.vLCtxFreshFVar Δ fid)
    (htrT : TrExprS env lkenv lps Δ tyE ty') (htrV : TrExprS env lkenv lps Δ valE val')
    (huLe : u.eval v ≤ 8)
    (hSort : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx ty' (.sort u))
    (hValT : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx val' ty') :
    SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v fvSt
      (Δ.pushLet (some fid) ty' val') := by
  have hcoh := v2Tc4_trExprCohSub_of_nonInd (bud := bud) (env := env) (lps := lps) (v := v) hLkNi
  have hfr1 : ∀ x, some fid = some x → UnivTcDefEqStructWpBase.vLCtxFreshFVar Δ x :=
    fun _ h => by injection h with h'; exact h' ▸ hfresh
  intro id d e0 hd hlu
  simp only [VLCtx.pushLet, VLCtx.lookupFVar, vLCtxLookupFVar] at hlu
  by_cases hEq : fid = id
  · subst hEq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlu
    subst hlu; rw [hfv] at hd; injection hd with hdEq; subst hdEq
    exact ⟨hlcT, hlcV, hcoh _ _, hcoh _ _, ty', val', u,
      ilet_trExprS_pushLet_lc hlcT hfr1 htrT, ilet_trExprS_pushLet_lc hlcV hfr1 htrV,
      hValT, huLe, hSort, hValT⟩
  · have hbf : (fid == id) = false := beq_eq_false_iff_ne.mpr hEq
    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hlu
    have h0 := hcp id d e0 hd (by simp [VLCtx.lookupFVar, hlu])
    cases d with
    | cdecl tE =>
      obtain ⟨hlc0, _, t', u0, htr0, he0, hu0Le, hS0⟩ := h0
      exact ⟨hlc0, hcoh _ _, t', u0, ilet_trExprS_pushLet_lc hlc0 hfr1 htr0, he0, hu0Le, hS0⟩
    | ldecl tE vE =>
      obtain ⟨h1, h2, _, _, t', v', u0, htrT0, htrV0, he0, hu0Le, hS0, hEq0⟩ := h0
      exact ⟨h1, h2, hcoh _ _, hcoh _ _, t', v', u0,
        ilet_trExprS_pushLet_lc h1 hfr1 htrT0, ilet_trExprS_pushLet_lc h2 hfr1 htrV0,
        he0, hu0Le, hS0, hEq0⟩

@[expose] def v2IletRebuild :
    List (LkName × LkName × LkExpr × LkExpr × LkExpr × LkExpr × Bool) → LkExpr → LkExpr
  | [], tail => tail
  | (_, ln, tyRaw, _, valRaw, _, nd) :: rest, tail =>
    .letE ln tyRaw valRaw (v2IletRebuild rest tail) nd

theorem v2IletRebuild_snoc
    (bs : List (LkName × LkName × LkExpr × LkExpr × LkExpr × LkExpr × Bool))
    (x : LkName × LkName × LkExpr × LkExpr × LkExpr × LkExpr × Bool) (tail : LkExpr) :
    v2IletRebuild (bs ++ [x]) tail =
      v2IletRebuild bs (.letE x.2.1 x.2.2.1 x.2.2.2.2.1 tail x.2.2.2.2.2.2) := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, v2IletRebuild, ih]

theorem v2Ilet_hasFVar_rebuild {id : LkName} :
    ∀ (bs : List (LkName × LkName × LkExpr × LkExpr × LkExpr × LkExpr × Bool)) (tail : LkExpr),
      v2LkExprHasFVar id (v2IletRebuild bs tail) ↔
        (∃ b ∈ bs, v2LkExprHasFVar id b.2.2.1 ∨ v2LkExprHasFVar id b.2.2.2.2.1) ∨
        v2LkExprHasFVar id tail
  | [], tail => by simp [v2IletRebuild]
  | b :: rest, tail => by
    simp only [v2IletRebuild, v2LkExprHasFVar, List.mem_cons]
    rw [v2Ilet_hasFVar_rebuild rest tail]
    exact ⟨fun h => by
        rcases h with ht | hv | ⟨x, hx, hfx⟩ | htl
        · exact Or.inl ⟨b, Or.inl rfl, Or.inl ht⟩
        · exact Or.inl ⟨b, Or.inl rfl, Or.inr hv⟩
        · exact Or.inl ⟨x, Or.inr hx, hfx⟩
        · exact Or.inr htl,
      fun h => by
        rcases h with ⟨x, rfl | hx, ht | hv⟩ | htl
        · exact Or.inl ht
        · exact Or.inr (Or.inl hv)
        · exact Or.inr (Or.inr (Or.inl ⟨x, hx, Or.inl ht⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨x, hx, Or.inr hv⟩))
        · exact Or.inr (Or.inr (Or.inr htl))⟩

theorem v2Ilet_mkPiLetPure_bvr_le (r1E : LkExpr) (fvs : List LkExpr) :
    ∀ (ds : List (LkName × LkExpr × LkExpr)) (acc : LkExpr),
      ds.length ≤ fvs.length →
      (∀ d ∈ ds, d.2.1.structLooseBVarRange = 0 ∧ d.2.2.structLooseBVarRange = 0) →
      acc.structLooseBVarRange ≤ fvs.length →
      (lkMkPiLetPure r1E fvs ds acc).structLooseBVarRange ≤ fvs.length - ds.length
  | [], _, _, _, hacc => by simpa [lkMkPiLetPure] using hacc
  | d :: rest, acc, hle, hds, hacc => by
    simp only [lkMkPiLetPure]
    have hrest := v2Ilet_mkPiLetPure_bvr_le r1E fvs rest acc (by simp at hle; omega)
      (fun x hx => hds x (List.mem_cons_of_mem _ hx)) hacc
    have hd0 := hds d List.mem_cons_self
    by_cases hlb : (lkMkPiLetPure r1E fvs rest acc).hasLooseBVar 0 = true
    · rw [ite_eq_left hlb]; simp only [LkExpr.structLooseBVarRange, Nat.max_le]
      have habT := lkExpr_abstractPure_bvr_le (fvs := fvs.take (fvs.length - (rest.length + 1)))
        (e := d.2.1) (off := 0) (by rw [hd0.1]; exact Nat.zero_le _)
      have habV := lkExpr_abstractPure_bvr_le (fvs := fvs.take (fvs.length - (rest.length + 1)))
        (e := d.2.2) (off := 0) (by rw [hd0.2]; exact Nat.zero_le _)
      simp only [List.length_take, Nat.zero_add, Nat.min_eq_left (Nat.sub_le _ _)] at habT habV
      simp only [List.length_cons] at hle ⊢; exact ⟨⟨by omega, by omega⟩, by omega⟩
    · rw [ite_eq_right hlb]
      have hnb : (lkMkPiLetPure r1E fvs rest acc).hasLooseBVar 0 = false :=
        Bool.eq_false_iff.mpr hlb
      have hlo := lkExpr_lowerLooseBVarsPure_deadLet_bvr (k := fvs.length - (rest.length + 1))
        hnb (by simp only [List.length_cons] at hle; omega)
      simp only [Nat.zero_add] at hlo
      simp only [List.length_cons] at hle ⊢; omega

theorem v2Ilet_mkPiLetPure_noLitProj (r1E : LkExpr) (fvs : List LkExpr) :
    ∀ (ds : List (LkName × LkExpr × LkExpr)) (acc : LkExpr),
      (∀ d ∈ ds, tcNoLitProjMData d.2.1 = true ∧ tcNoLitProjMData d.2.2 = true) →
      tcNoLitProjMData acc = true →
      tcNoLitProjMData (lkMkPiLetPure r1E fvs ds acc) = true
  | [], _, _, hacc => hacc
  | d :: rest, acc, hds, hacc => by
    simp only [lkMkPiLetPure]
    have hrest := v2Ilet_mkPiLetPure_noLitProj r1E fvs rest acc
      (fun x hx => hds x (List.mem_cons_of_mem _ hx)) hacc
    have hd0 := hds d List.mem_cons_self
    split
    · simp only [tcNoLitProjMData, Bool.and_eq_true]
      exact ⟨⟨v2Tc4_noLitProjMData_abstractPure _ d.2.1 0 hd0.1,
              v2Tc4_noLitProjMData_abstractPure _ d.2.2 0 hd0.2⟩, hrest⟩
    · exact v2Tc4_noLitProjMData_lowerLooseBVarsPure 1 _ 1 hrest

theorem v2Ilet_mkPiLetPure_sort (uE : LkLevel) (r1E : LkExpr) (fvs : List LkExpr) :
    ∀ (ds : List (LkName × LkExpr × LkExpr)),
      lkMkPiLetPure r1E fvs ds (.sort uE) = .sort uE
  | [] => rfl
  | _ :: rest => by
    simp only [lkMkPiLetPure, v2Ilet_mkPiLetPure_sort uE r1E fvs rest, LkExpr.hasLooseBVar,
      Bool.false_eq_true, ↓reduceIte]
    rfl

end

private theorem ilet_mkPiLetPure_sort7 {lps v} (r1E : LkExpr) (fvs : List LkExpr) :
    ∀ (ds : List (LkName × LkExpr × LkExpr)) (acc : LkExpr),
      (∀ d ∈ ds, v2Sort7Type lps v d.2.1 ∧ v2Sort6Bound lps v d.2.2) →
      v2Sort7Type lps v acc →
      v2Sort7Type lps v (lkMkPiLetPure r1E fvs ds acc)
  | [], _, _, hacc => hacc
  | d :: rest, acc, hds, hacc => by
    simp only [lkMkPiLetPure]
    have hrest := ilet_mkPiLetPure_sort7 r1E fvs rest acc
      (fun x hx => hds x (List.mem_cons_of_mem _ hx)) hacc
    have hd0 := hds d List.mem_cons_self
    split
    · exact ⟨v2Sort7Type_abstractPure _ d.2.1 0 hd0.1,
        v2Sort6Bound_abstractPure _ d.2.2 0 hd0.2, hrest⟩
    · exact v2Sort7Type_lowerLooseBVarsPure _ 1 1 hrest

private theorem ilet_mkPiLetPure_hasFVar {id : LkName} (r1E : LkExpr) (fids : List LkName) :
    ∀ (ds : List (LkName × LkExpr × LkExpr)) (acc : LkExpr),
      ds.length ≤ fids.length →
      v2LkExprHasFVar id (lkMkPiLetPure r1E (fids.map LkExpr.fvar) ds acc) →
      (∃ (j : Nat) (hj : j < ds.length),
        (v2LkExprHasFVar id ds[j].2.1 ∨ v2LkExprHasFVar id ds[j].2.2) ∧
        id ∉ fids.take (fids.length - (ds.length - j))) ∨
      v2LkExprHasFVar id acc
  | [], _, _, h => Or.inr h
  | d :: rest, acc, hle, h => by
    simp only [lkMkPiLetPure, List.length_map] at h
    split at h
    · simp only [v2LkExprHasFVar] at h
      rcases h with ht | hv | hrest
      · rw [← List.map_take] at ht
        obtain ⟨hdFv, hnot⟩ := v2LkExprHasFVar_abstractPure _ d.2.1 0 ht
        exact Or.inl ⟨0, by simp, Or.inl hdFv, by simpa using hnot⟩
      · rw [← List.map_take] at hv
        obtain ⟨hdFv, hnot⟩ := v2LkExprHasFVar_abstractPure _ d.2.2 0 hv
        exact Or.inl ⟨0, by simp, Or.inr hdFv, by simpa using hnot⟩
      · rcases ilet_mkPiLetPure_hasFVar r1E fids rest acc (by simp at hle; omega) hrest with
          ⟨j, hj, hdj, hnotj⟩ | hacc
        · exact Or.inl ⟨j + 1, by simp; omega, hdj,
            by simpa [show rest.length + 1 - (j + 1) = rest.length - j by omega] using hnotj⟩
        · exact Or.inr hacc
    · have hrest := (v2LkExprHasFVar_lowerLooseBVarsPure _ 1 1).mp h
      rcases ilet_mkPiLetPure_hasFVar r1E fids rest acc (by simp at hle; omega) hrest with
        ⟨j, hj, hdj, hnotj⟩ | hacc
      · exact Or.inl ⟨j + 1, by simp; omega, hdj,
          by simpa [show rest.length + 1 - (j + 1) = rest.length - j by omega] using hnotj⟩
      · exact Or.inr hacc

private theorem ilet_vLCtxToVCtx_lets :
    ∀ (bsV : List (LkName × VLocalDecl)) (Γ0 : List VExpr),
      (∀ p ∈ bsV, ∃ t v, p.2 = .vlet t v) →
      vLCtxToVCtx (vLCtxAnonOfBinders bsV) ++ Γ0 = Γ0
  | [], _, _ => rfl
  | p :: rest, Γ0, hall => by
    obtain ⟨t, v, hp⟩ := hall p List.mem_cons_self
    have hrec := ilet_vLCtxToVCtx_lets rest Γ0 fun q hq => hall q (List.mem_cons_of_mem _ hq)
    simp only [vLCtxAnonOfBinders, List.reverse_cons, List.map_append, List.map_singleton,
      vLCtxToVCtx_append, vLCtxToVCtx, hp, List.append_nil]
    exact hrec

private theorem ilet_trExprS_rebuild_iff {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} :
    ∀ (bs : List LetBItem) (tail : LkExpr) (Δ0 : VLCtx) (e' : VExpr),
      TrExprS env lkenv lps Δ0 (v2IletRebuild bs tail) e' ↔
        ∃ (tyVs valVs : List VExpr) (_ht : tyVs.length = bs.length)
          (_hv : valVs.length = bs.length),
          (∀ (j : Nat) (hj : j < bs.length),
            let pref := ((bs.take j).zip (tyVs.take j)).zipWith
              (fun p v => (p.1.1, VLocalDecl.vlet p.2 v)) (valVs.take j)
            TrExprS env lkenv lps ⟨vLCtxAnonOfBinders pref ++ Δ0.entries⟩
              bs[j].2.2.1 (tyVs[j]'(by omega)) ∧
            TrExprS env lkenv lps ⟨vLCtxAnonOfBinders pref ++ Δ0.entries⟩
              bs[j].2.2.2.2.1 (valVs[j]'(by omega)) ∧
            (∃ u, env.HasType lps.length Δ0.toVCtx (tyVs[j]'(by omega)) (.sort u)) ∧
            env.HasType lps.length Δ0.toVCtx (valVs[j]'(by omega)) (tyVs[j]'(by omega))) ∧
          let bsV := (bs.zip tyVs).zipWith (fun p v => (p.1.1, VLocalDecl.vlet p.2 v)) valVs
          TrExprS env lkenv lps ⟨vLCtxAnonOfBinders bsV ++ Δ0.entries⟩ tail e' := by
  intro bs; induction bs with
  | nil =>
    intro tail Δ0 e'; constructor
    · intro h; exact ⟨[], [], rfl, rfl, (fun _ hj => by cases hj), h⟩
    · rintro ⟨tyVs, valVs, ht, hv, _, htl⟩
      have h1 : tyVs = [] := List.eq_nil_of_length_eq_zero ht
      have h2 : valVs = [] := List.eq_nil_of_length_eq_zero hv
      subst h1; subst h2; exact htl
  | cons b rest ih =>
    intro tail Δ0 e'; simp only [v2IletRebuild]
    constructor
    · intro h; cases h with
      | @letE _ _ _ _ _ _ t' v' _ u htrT htrV htyT hvalT htrB =>
        obtain ⟨tyVs, valVs, ht, hv, hPrev, hTail⟩ := (ih tail (Δ0.pushLet none t' v') e').mp htrB
        refine ⟨t' :: tyVs, v' :: valVs, by simp [ht], by simp [hv], fun j hj => ?_, ?_⟩
        · cases j with
          | zero => simpa [vLCtxAnonOfBinders] using ⟨htrT, htrV, ⟨u, htyT⟩, hvalT⟩
          | succ j' =>
            have hj' : j' < rest.length := by simp at hj; omega
            have h1 := hPrev j' hj'
            simp only [VLCtx.pushLet, VLCtx.toVCtx, vLCtxToVCtx] at h1
            simpa [VLCtx.toVCtx, vLCtxAnonOfBinders, List.reverse_cons,
              List.map_append, List.append_assoc] using h1
        · simpa [vLCtxAnonOfBinders, VLCtx.pushLet, List.zipWith_cons_cons, List.zip_cons_cons,
            List.reverse_cons, List.map_append, List.append_assoc] using hTail
    · rintro ⟨tyVs, valVs, ht, hv, hDoms, hTail⟩
      cases tyVs with
      | nil => simp at ht
      | cons t' restT =>
        cases valVs with
        | nil => simp at hv
        | cons v' restV =>
          have h0 := hDoms 0 (by simp)
          simp only [List.take_zero, List.zip_nil_left, List.zipWith_nil_left, vLCtxAnonOfBinders,
            List.reverse_nil, List.map_nil, List.nil_append, List.getElem_cons_zero] at h0
          obtain ⟨htrT0, htrV0, ⟨u0, htyT0⟩, hvalT0⟩ := h0
          have htrT : TrExprS env lkenv lps Δ0 b.2.2.1 t' := by cases Δ0; exact htrT0
          have htrV : TrExprS env lkenv lps Δ0 b.2.2.2.2.1 v' := by cases Δ0; exact htrV0
          refine .letE htrT htrV htyT0 hvalT0 ((ih tail (Δ0.pushLet none t' v') e').mpr
            ⟨restT, restV, by simp at ht; exact ht, by simp at hv; exact hv, fun j hj => ?_, ?_⟩)
          · have h1 := hDoms (j + 1) (by simp; omega)
            simp only [List.take_succ_cons, List.zip_cons_cons, List.zipWith_cons_cons,
              vLCtxAnonOfBinders, List.reverse_cons, List.map_append, List.map_singleton,
              List.append_assoc, List.singleton_append, List.getElem_cons_succ] at h1
            simpa [VLCtx.pushLet, VLCtx.toVCtx, vLCtxToVCtx, vLCtxAnonOfBinders] using h1
          · simpa [vLCtxAnonOfBinders, VLCtx.pushLet, List.zip_cons_cons, List.zipWith_cons_cons,
              List.reverse_cons, List.map_append, List.append_assoc] using hTail

private theorem ilet_trExprS_eq_trCastB {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} (hLkNi : v2TcLkEnvNonIndBound8 lkenv) :
    ∀ {Δ : VLCtx} {e : LkExpr} {e1 e2 : VExpr},
      TrExprS env lkenv lps Δ e e1 →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ e e2 →
      e1 = e2 := by
  intro Δ e e1 e2 h1 h2
  induction h1 generalizing e2 with
  | bvar hl1 => cases h2 with | bvar hl2 => rw [hl1] at hl2; injection hl2
  | fvar hl1 => cases h2 with | fvar hl2 => rw [hl1] at hl2; injection hl2
  | sort hl1 => cases h2 with | sort hl2 => rw [hl1] at hl2; injection hl2 with h; rw [h]
  | const hl1 => cases h2 with | const hl2 => rw [hl1] at hl2; injection hl2 with h; rw [h]
  | app _ _ ihf iha => cases h2 with | app hf2 ha2 => rw [ihf hf2, iha ha2]
  | lam _ _ iht ihb =>
    cases h2 with | lam ht2 hb2 => have hty := iht ht2; subst hty; rw [ihb hb2]
  | forallE _ _ iht ihb =>
    cases h2 with | forallE ht2 hb2 => have hty := iht ht2; subst hty; rw [ihb hb2]
  | letE _ _ _ _ _ iht ihv ihb =>
    cases h2 with
    | letE ht2 hv2 _ _ _ hb2 =>
      have hty := iht ht2; have hval := ihv hv2; subst hty; subst hval; exact ihb hb2
  | lit => cases h2; rfl
  | mdata _ ih => cases h2 with | mdata hm2 => exact ih hm2
  | proj _ _ hPr =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hInd, _⟩ := hPr; exact False.elim (hLkNi _ _ hInd)

private theorem ilet_trExprCastB_rebuild_iff {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} :
    ∀ (bs : List LetBItem) (tail : LkExpr) (Δ0 : VLCtx) (e' : VExpr),
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        Δ0 (v2IletRebuild bs tail) e' ↔
        ∃ (tyVs valVs : List VExpr) (_ht : tyVs.length = bs.length)
          (_hv : valVs.length = bs.length),
          (∀ (j : Nat) (hj : j < bs.length),
            let pref := ((bs.take j).zip (tyVs.take j)).zipWith
              (fun p v => (p.1.1, VLocalDecl.vlet p.2 v)) (valVs.take j)
            TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
              ⟨vLCtxAnonOfBinders pref ++ Δ0.entries⟩ bs[j].2.2.1 (tyVs[j]'(by omega)) ∧
            TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
              ⟨vLCtxAnonOfBinders pref ++ Δ0.entries⟩ bs[j].2.2.2.2.1 (valVs[j]'(by omega)) ∧
            (∃ u, u.eval v ≤ 8 ∧ HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              lps.length v Δ0.toVCtx (tyVs[j]'(by omega)) (.sort u)) ∧
            HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              Δ0.toVCtx (valVs[j]'(by omega)) (tyVs[j]'(by omega))) ∧
          let bsV := (bs.zip tyVs).zipWith (fun p v => (p.1.1, VLocalDecl.vlet p.2 v)) valVs
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
            ⟨vLCtxAnonOfBinders bsV ++ Δ0.entries⟩ tail e' := by
  intro bs; induction bs with
  | nil =>
    intro tail Δ0 e'; constructor
    · intro h; exact ⟨[], [], rfl, rfl, (fun _ hj => by cases hj), h⟩
    · rintro ⟨tyVs, valVs, ht, hv, _, htl⟩
      have h1 : tyVs = [] := List.eq_nil_of_length_eq_zero ht
      have h2 : valVs = [] := List.eq_nil_of_length_eq_zero hv
      subst h1; subst h2; exact htl
  | cons b rest ih =>
    intro tail Δ0 e'; simp only [v2IletRebuild]
    constructor
    · intro h; cases h with
      | @letE _ _ _ _ _ _ t' v' _ u htrT htrV hu htyT hvalT htrB =>
        obtain ⟨tyVs, valVs, ht, hv, hPrev, hTail⟩ := (ih tail (Δ0.pushLet none t' v') e').mp htrB
        refine ⟨t' :: tyVs, v' :: valVs, by simp [ht], by simp [hv], fun j hj => ?_, ?_⟩
        · cases j with
          | zero => simpa [vLCtxAnonOfBinders] using ⟨htrT, htrV, ⟨u, hu, htyT⟩, hvalT⟩
          | succ j' =>
            have hj' : j' < rest.length := by simp at hj; omega
            have h1 := hPrev j' hj'
            simp only [VLCtx.pushLet, VLCtx.toVCtx, vLCtxToVCtx] at h1
            simpa [VLCtx.toVCtx, vLCtxAnonOfBinders, List.reverse_cons,
              List.map_append, List.append_assoc] using h1
        · simpa [vLCtxAnonOfBinders, VLCtx.pushLet, List.zipWith_cons_cons, List.zip_cons_cons,
            List.reverse_cons, List.map_append, List.append_assoc] using hTail
    · rintro ⟨tyVs, valVs, ht, hv, hDoms, hTail⟩
      cases tyVs with
      | nil => simp at ht
      | cons t' restT =>
        cases valVs with
        | nil => simp at hv
        | cons v' restV =>
          have h0 := hDoms 0 (by simp)
          simp only [List.take_zero, List.zip_nil_left, List.zipWith_nil_left, vLCtxAnonOfBinders,
            List.reverse_nil, List.map_nil, List.nil_append, List.getElem_cons_zero] at h0
          obtain ⟨htrT0, htrV0, ⟨u0, hu0, htyT0⟩, hvalT0⟩ := h0
          have htrT : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
              Δ0 b.2.2.1 t' := by cases Δ0; exact htrT0
          have htrV : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
              Δ0 b.2.2.2.2.1 v' := by cases Δ0; exact htrV0
          refine .letE htrT htrV hu0 htyT0 hvalT0 ((ih tail (Δ0.pushLet none t' v') e').mpr
            ⟨restT, restV, by simp at ht; exact ht, by simp at hv; exact hv, fun j hj => ?_, ?_⟩)
          · have h1 := hDoms (j + 1) (by simp; omega)
            simp only [List.take_succ_cons, List.zip_cons_cons, List.zipWith_cons_cons,
              vLCtxAnonOfBinders, List.reverse_cons, List.map_append, List.map_singleton,
              List.append_assoc, List.singleton_append, List.getElem_cons_succ] at h1
            simpa [VLCtx.pushLet, VLCtx.toVCtx, vLCtxToVCtx, vLCtxAnonOfBinders] using h1
          · simpa [vLCtxAnonOfBinders, VLCtx.pushLet, List.zip_cons_cons, List.zipWith_cons_cons,
              List.reverse_cons, List.map_append, List.append_assoc] using hTail

private theorem ilet_foldTrCastB {bud env lkenv lps v} {bs : List LetBItem} {r1E : LkExpr}
    (hnd : (bs.map Prod.fst).Nodup)
    (hDomLc : ∀ b ∈ bs, lkExprLC b.2.2.2.1 ∧ lkExprLC b.2.2.2.2.2.1) (hr1Lc : lkExprLC r1E)
    (Δ0 : VLCtx) (tyVs valVs : List VExpr) (r1' : VExpr)
    (htLen : tyVs.length = bs.length) (hvLen : valVs.length = bs.length) :
    let fvs := bs.map fun x => LkExpr.fvar x.1
    let decls := bs.map fun x => (x.2.1, x.2.2.2.1, x.2.2.2.2.2.1)
    let bsV := (bs.zip tyVs).zipWith (fun p v => (p.1.1, VLocalDecl.vlet p.2 v)) valVs
    (∀ (j : Nat) (hj : j < bs.length),
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        ⟨vLCtxOfBinders (bsV.take j) ++ Δ0.entries⟩ bs[j].2.2.2.1 (tyVs[j]'(by omega)) ∧
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        ⟨vLCtxOfBinders (bsV.take j) ++ Δ0.entries⟩ bs[j].2.2.2.2.2.1 (valVs[j]'(by omega)) ∧
      (∃ u, u.eval v ≤ 8 ∧ HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
        lps.length v Δ0.toVCtx (tyVs[j]'(by omega)) (.sort u)) ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        Δ0.toVCtx (valVs[j]'(by omega)) (tyVs[j]'(by omega))) →
    TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
      ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ r1E r1' →
    TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
      Δ0 (lkMkPiLetPure r1E fvs decls (r1E.abstractPure 0 fvs)) r1' := by
  intro fvs decls bsV hDomTr hR1Tr
  let fids := bs.map Prod.fst
  have hbsVLen : bsV.length = bs.length := by simp [bsV, htLen, hvLen]
  have hndV : (bsV.map Prod.fst).Nodup := by
    have : bsV.map Prod.fst = fids := by
      apply List.ext_getElem (by simp [fids, hbsVLen]); intro i hi1 hi2; simp [bsV, fids]
    rw [this]; exact hnd
  have hfvsV : bsV.map (fun p => LkExpr.fvar p.1) = fvs := by
    apply List.ext_getElem (by simp [fvs, hbsVLen]); intro i hi1 hi2; simp [bsV, fvs]
  have htrAbs0 : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
      ⟨vLCtxAnonOfBinders bsV ++ Δ0.entries⟩ (r1E.abstractPure 0 fvs) r1' := by
    rw [← hfvsV]; exact trExprCastB_abstract_fvars hndV hr1Lc hR1Tr
  have hwalk : ∀ (k : Nat) (_hk : k ≤ bs.length),
      let idx := bs.length - k
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        ⟨vLCtxAnonOfBinders (bsV.take idx) ++ Δ0.entries⟩
        (lkMkPiLetPure r1E fvs (decls.drop idx) (r1E.abstractPure 0 fvs)) r1' := by
    intro k; induction k with
    | zero =>
      intro _
      have hDropD : decls.drop bs.length = [] := List.drop_of_length_le (by simp [decls])
      have hTakeV : bsV.take bs.length = bsV := List.take_of_length_le (by omega)
      simpa [Nat.sub_zero, hDropD, hTakeV, lkMkPiLetPure] using htrAbs0
    | succ m ih =>
      intro hle
      have hlt : bs.length - (m + 1) < bs.length := by omega
      have hltD : bs.length - (m + 1) < decls.length := by simp [decls]; omega
      have hdropD : decls.drop (bs.length - (m + 1)) =
          decls[bs.length - (m + 1)]'hltD :: decls.drop (bs.length - m) := by
        rw [show bs.length - m = bs.length - (m + 1) + 1 by omega]
        exact List.drop_eq_getElem_cons hltD
      have htakeV : bsV.take (bs.length - m) =
          bsV.take (bs.length - (m + 1)) ++ [(bs[bs.length - (m + 1)]'hlt |>.1,
            VLocalDecl.vlet (tyVs[bs.length - (m + 1)]'(by omega))
              (valVs[bs.length - (m + 1)]'(by omega)))] := by
        rw [show bs.length - m = bs.length - (m + 1) + 1 by omega,
          List.take_succ_eq_append_getElem (by omega)]
        simp [bsV]
      have htrNext := ih (by omega)
      let prefV := bsV.take (bs.length - (m + 1))
      have htrNextP : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
          ((⟨vLCtxAnonOfBinders prefV ++ Δ0.entries⟩ : VLCtx).pushLet none
            (tyVs[bs.length - (m + 1)]'(by omega)) (valVs[bs.length - (m + 1)]'(by omega)))
          (lkMkPiLetPure r1E fvs (decls.drop (bs.length - m)) (r1E.abstractPure 0 fvs)) r1' := by
        simpa [VLCtx.pushLet, prefV, htakeV, vLCtxAnonOfBinders, List.reverse_append,
          List.map_append, List.append_assoc] using htrNext
      dsimp only; rw [hdropD]; simp only [lkMkPiLetPure]
      by_cases hlb : (lkMkPiLetPure r1E fvs (decls.drop (bs.length - m))
          (r1E.abstractPure 0 fvs)).hasLooseBVar 0 = true
      · rw [ite_eq_left hlb]
        have hndP : (prefV.map Prod.fst).Nodup := by
          have : prefV.map Prod.fst = fids.take (bs.length - (m + 1)) := by
            apply List.ext_getElem (by simp [prefV, hbsVLen, fids]); intro i hi1 hi2
            simp [prefV, bsV, fids]
          have hnd0 : fids.Nodup := hnd
          rw [this]
          exact (List.nodup_append.mp (List.take_append_drop (bs.length - (m + 1)) fids ▸ hnd0)).1
        have hfTake : prefV.map (fun p => LkExpr.fvar p.1) = fvs.take (bs.length - (m + 1)) := by
          apply List.ext_getElem (by simp [prefV, hbsVLen, fvs]); intro i hi1 hi2
          simp [prefV, bsV, fvs]
        obtain ⟨htrT, htrV, ⟨u0, hu0, htyT0⟩, hvalT0⟩ := hDomTr (bs.length - (m + 1)) hlt
        have htrTA : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
            ⟨vLCtxAnonOfBinders prefV ++ Δ0.entries⟩
            ((bs[bs.length - (m + 1)]'hlt).2.2.2.1.abstractPure 0 (fvs.take (bs.length - (m + 1))))
            (tyVs[bs.length - (m + 1)]'(by omega)) := by
          rw [← hfTake]
          exact trExprCastB_abstract_fvars hndP (hDomLc _ (List.getElem_mem hlt)).1 htrT
        have htrVA : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
            ⟨vLCtxAnonOfBinders prefV ++ Δ0.entries⟩
            ((bs[bs.length - (m + 1)]'hlt).2.2.2.2.2.1.abstractPure 0
              (fvs.take (bs.length - (m + 1))))
            (valVs[bs.length - (m + 1)]'(by omega)) := by
          rw [← hfTake]
          exact trExprCastB_abstract_fvars hndP (hDomLc _ (List.getElem_mem hlt)).2 htrV
        have hLenDrop2 : fvs.length - ((decls.drop (bs.length - m)).length + 1) =
            bs.length - (m + 1) := by simp [fvs, decls]; omega
        rw [hLenDrop2]
        have hVCtxEq : (⟨vLCtxAnonOfBinders prefV ++ Δ0.entries⟩ : VLCtx).toVCtx = Δ0.toVCtx := by
          simp only [VLCtx.toVCtx, vLCtxToVCtx_append]
          exact ilet_vLCtxToVCtx_lets prefV Δ0.toVCtx fun p hp => by
            have hp' := List.mem_of_mem_take hp
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp'
            simp only [bsV, List.getElem_zipWith]; exact ⟨_, _, rfl⟩
        exact .letE (by simpa [decls] using htrTA) (by simpa [decls] using htrVA) hu0
          (hVCtxEq.symm ▸ htyT0) (hVCtxEq.symm ▸ hvalT0) htrNextP
      · rw [ite_eq_right hlb]
        exact trExprCastB_lowerLooseBVars_deadLet (Bool.eq_false_iff.mpr hlb) htrNextP
  simpa [Nat.sub_self, vLCtxAnonOfBinders] using hwalk bs.length (Nat.le_refl _)

private theorem ilet_foldTr {env lkenv lps} {bs : List LetBItem} {r1E : LkExpr}
    (hnd : (bs.map Prod.fst).Nodup)
    (hDomLc : ∀ b ∈ bs, lkExprLC b.2.2.2.1 ∧ lkExprLC b.2.2.2.2.2.1) (hr1Lc : lkExprLC r1E)
    (Δ0 : VLCtx) (tyVs valVs : List VExpr) (r1' : VExpr)
    (htLen : tyVs.length = bs.length) (hvLen : valVs.length = bs.length) :
    let fvs := bs.map fun x => LkExpr.fvar x.1
    let decls := bs.map fun x => (x.2.1, x.2.2.2.1, x.2.2.2.2.2.1)
    let bsV := (bs.zip tyVs).zipWith (fun p v => (p.1.1, VLocalDecl.vlet p.2 v)) valVs
    (∀ (j : Nat) (hj : j < bs.length),
      TrExprS env lkenv lps ⟨vLCtxOfBinders (bsV.take j) ++ Δ0.entries⟩
        bs[j].2.2.2.1 (tyVs[j]'(by omega)) ∧
      TrExprS env lkenv lps ⟨vLCtxOfBinders (bsV.take j) ++ Δ0.entries⟩
        bs[j].2.2.2.2.2.1 (valVs[j]'(by omega)) ∧
      (∃ u, env.HasType lps.length Δ0.toVCtx (tyVs[j]'(by omega)) (.sort u)) ∧
      env.HasType lps.length Δ0.toVCtx (valVs[j]'(by omega)) (tyVs[j]'(by omega))) →
    TrExprS env lkenv lps ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ r1E r1' →
    TrExprS env lkenv lps Δ0 (lkMkPiLetPure r1E fvs decls (r1E.abstractPure 0 fvs)) r1' := by
  intro fvs decls bsV hDomTr hR1Tr
  let fids := bs.map Prod.fst
  have hbsVLen : bsV.length = bs.length := by simp [bsV, htLen, hvLen]
  have hndV : (bsV.map Prod.fst).Nodup := by
    have : bsV.map Prod.fst = fids := by
      apply List.ext_getElem (by simp [fids, hbsVLen]); intro i hi1 hi2; simp [bsV, fids]
    rw [this]; exact hnd
  have hfvsV : bsV.map (fun p => LkExpr.fvar p.1) = fvs := by
    apply List.ext_getElem (by simp [fvs, hbsVLen]); intro i hi1 hi2; simp [bsV, fvs]
  have htrAbs0 : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders bsV ++ Δ0.entries⟩
      (r1E.abstractPure 0 fvs) r1' := by
    rw [← hfvsV]; exact trExprS_abstract_fvars hndV hr1Lc hR1Tr
  have hwalk : ∀ (k : Nat) (_hk : k ≤ bs.length),
      let idx := bs.length - k
      TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (bsV.take idx) ++ Δ0.entries⟩
        (lkMkPiLetPure r1E fvs (decls.drop idx) (r1E.abstractPure 0 fvs)) r1' := by
    intro k; induction k with
    | zero =>
      intro _
      have hDropD : decls.drop bs.length = [] := List.drop_of_length_le (by simp [decls])
      have hTakeV : bsV.take bs.length = bsV := List.take_of_length_le (by omega)
      simpa [Nat.sub_zero, hDropD, hTakeV, lkMkPiLetPure] using htrAbs0
    | succ m ih =>
      intro hle
      have hlt : bs.length - (m + 1) < bs.length := by omega
      have hltD : bs.length - (m + 1) < decls.length := by simp [decls]; omega
      have hdropD : decls.drop (bs.length - (m + 1)) =
          decls[bs.length - (m + 1)]'hltD :: decls.drop (bs.length - m) := by
        rw [show bs.length - m = bs.length - (m + 1) + 1 by omega]
        exact List.drop_eq_getElem_cons hltD
      have htakeV : bsV.take (bs.length - m) =
          bsV.take (bs.length - (m + 1)) ++ [(bs[bs.length - (m + 1)]'hlt |>.1,
            VLocalDecl.vlet (tyVs[bs.length - (m + 1)]'(by omega))
              (valVs[bs.length - (m + 1)]'(by omega)))] := by
        rw [show bs.length - m = bs.length - (m + 1) + 1 by omega,
          List.take_succ_eq_append_getElem (by omega)]
        simp [bsV]
      have htrNext := ih (by omega)
      let prefV := bsV.take (bs.length - (m + 1))
      have htrNextP : TrExprS env lkenv lps
          ((⟨vLCtxAnonOfBinders prefV ++ Δ0.entries⟩ : VLCtx).pushLet none
            (tyVs[bs.length - (m + 1)]'(by omega)) (valVs[bs.length - (m + 1)]'(by omega)))
          (lkMkPiLetPure r1E fvs (decls.drop (bs.length - m)) (r1E.abstractPure 0 fvs)) r1' := by
        simpa [VLCtx.pushLet, prefV, htakeV, vLCtxAnonOfBinders, List.reverse_append,
          List.map_append, List.append_assoc] using htrNext
      dsimp only; rw [hdropD]; simp only [lkMkPiLetPure]
      by_cases hlb : (lkMkPiLetPure r1E fvs (decls.drop (bs.length - m))
          (r1E.abstractPure 0 fvs)).hasLooseBVar 0 = true
      · rw [ite_eq_left hlb]
        have hndP : (prefV.map Prod.fst).Nodup := by
          have : prefV.map Prod.fst = fids.take (bs.length - (m + 1)) := by
            apply List.ext_getElem (by simp [prefV, hbsVLen, fids]); intro i hi1 hi2
            simp [prefV, bsV, fids]
          have hnd0 : fids.Nodup := hnd
          rw [this]
          exact (List.nodup_append.mp (List.take_append_drop (bs.length - (m + 1)) fids ▸ hnd0)).1
        have hfTake : prefV.map (fun p => LkExpr.fvar p.1) = fvs.take (bs.length - (m + 1)) := by
          apply List.ext_getElem (by simp [prefV, hbsVLen, fvs]); intro i hi1 hi2
          simp [prefV, bsV, fvs]
        obtain ⟨htrT, htrV, ⟨u0, htyT0⟩, hvalT0⟩ := hDomTr (bs.length - (m + 1)) hlt
        have htrTA : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders prefV ++ Δ0.entries⟩
            ((bs[bs.length - (m + 1)]'hlt).2.2.2.1.abstractPure 0 (fvs.take (bs.length - (m + 1))))
            (tyVs[bs.length - (m + 1)]'(by omega)) := by
          rw [← hfTake]
          exact trExprS_abstract_fvars hndP (hDomLc _ (List.getElem_mem hlt)).1 htrT
        have htrVA : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders prefV ++ Δ0.entries⟩
            ((bs[bs.length - (m + 1)]'hlt).2.2.2.2.2.1.abstractPure 0
              (fvs.take (bs.length - (m + 1))))
            (valVs[bs.length - (m + 1)]'(by omega)) := by
          rw [← hfTake]
          exact trExprS_abstract_fvars hndP (hDomLc _ (List.getElem_mem hlt)).2 htrV
        have hLenDrop2 : fvs.length - ((decls.drop (bs.length - m)).length + 1) =
            bs.length - (m + 1) := by simp [fvs, decls]; omega
        rw [hLenDrop2]
        have hVCtxEq : (⟨vLCtxAnonOfBinders prefV ++ Δ0.entries⟩ : VLCtx).toVCtx = Δ0.toVCtx := by
          simp only [VLCtx.toVCtx, vLCtxToVCtx_append]
          exact ilet_vLCtxToVCtx_lets prefV Δ0.toVCtx fun p hp => by
            have hp' := List.mem_of_mem_take hp
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp'
            simp only [bsV, List.getElem_zipWith]; exact ⟨_, _, rfl⟩
        exact .letE (by simpa [decls] using htrTA) (by simpa [decls] using htrVA)
          (hVCtxEq.symm ▸ htyT0) (hVCtxEq.symm ▸ hvalT0) htrNextP
      · rw [ite_eq_right hlb]
        exact trExprS_lowerLooseBVars_deadLet (Bool.eq_false_iff.mpr hlb) htrNextP
  simpa [Nat.sub_self, vLCtxAnonOfBinders] using hwalk bs.length (Nat.le_refl _)

private theorem ilet_mkPiLetPure_ioFalse_build {bud env lkenv lps v fvSt}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    {bs : List LetBItem} {tailE r1E : LkExpr}
    (hnd : (bs.map Prod.fst).Nodup)
    (hFresh : ∀ b ∈ bs, ¬ v2LkExprHasFVar b.1 (v2IletRebuild bs tailE))
    (hTyInst : ∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.2.1 =
        bs[j].2.2.1.instantiatePure 0 ((bs.map fun x => LkExpr.fvar x.1).take j) true)
    (hValInst : ∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.2.2.2.1 =
        bs[j].2.2.2.2.1.instantiatePure 0 ((bs.map fun x => LkExpr.fvar x.1).take j) true)
    (hDomBvr : ∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.1.structLooseBVarRange ≤ j ∧ bs[j].2.2.2.2.1.structLooseBVarRange ≤ j)
    (hDomLc : ∀ b ∈ bs, lkExprLC b.2.2.2.1 ∧ lkExprLC b.2.2.2.2.2.1)
    (hStore : ∀ b ∈ bs, fvSt b.1 = some (.ldecl b.2.2.2.1 b.2.2.2.2.2.1))
    (hBvrTail : tailE.structLooseBVarRange ≤ bs.length)
    (hDomRels : ∀ (j : Nat) (hj : j < bs.length),
      ∃ ttE uE vtE,
        v2SemInferRel bud env lkenv lps v fvSt false bs[j].2.2.2.1 ttE ∧
        v2SemWhnfRel bud env lkenv lps v fvSt ttE (.sort uE) ∧
        v2SemInferRel bud env lkenv lps v fvSt false bs[j].2.2.2.2.2.1 vtE ∧
        v2SemDefEqRel bud env lkenv lps v fvSt vtE bs[j].2.2.2.1)
    (hRelBody : v2SemInferRel bud env lkenv lps v fvSt false
      (tailE.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) r1E)
    (Δ_b : VLCtx)
    (hwfB : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      lps.length v Δ_b.toVCtx)
    (hcpB : v2CtxCompatCastB bud env lkenv lps v fvSt Δ_b)
    (hFreshΔ : ∀ b ∈ bs, UnivTcDefEqStructWpBase.vLCtxFreshFVar Δ_b b.1)
    (hfvB : ∀ id, v2LkExprHasFVar id (v2IletRebuild bs tailE) → Δ_b.lookupFVar id ≠ none) :
    ∃ (tyVs valVs : List VExpr) (tail' r1' : VExpr) (uR : VLevel)
      (_ht : tyVs.length = bs.length) (_hv : valVs.length = bs.length),
      (∀ (j : Nat) (hj : j < bs.length),
        let pref := ((bs.take j).zip (tyVs.take j)).zipWith
          (fun p v => (p.1.1, VLocalDecl.vlet p.2 v)) (valVs.take j)
        TrExprS env lkenv lps ⟨vLCtxAnonOfBinders pref ++ Δ_b.entries⟩
          bs[j].2.2.1 (tyVs[j]'(by omega)) ∧
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
          ⟨vLCtxAnonOfBinders pref ++ Δ_b.entries⟩ bs[j].2.2.1 (tyVs[j]'(by omega)) ∧
        TrExprS env lkenv lps ⟨vLCtxOfBinders pref ++ Δ_b.entries⟩
          bs[j].2.2.2.1 (tyVs[j]'(by omega)) ∧
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
          ⟨vLCtxOfBinders pref ++ Δ_b.entries⟩ bs[j].2.2.2.1 (tyVs[j]'(by omega)) ∧
        TrExprS env lkenv lps ⟨vLCtxAnonOfBinders pref ++ Δ_b.entries⟩
          bs[j].2.2.2.2.1 (valVs[j]'(by omega)) ∧
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
          ⟨vLCtxAnonOfBinders pref ++ Δ_b.entries⟩ bs[j].2.2.2.2.1 (valVs[j]'(by omega)) ∧
        TrExprS env lkenv lps ⟨vLCtxOfBinders pref ++ Δ_b.entries⟩
          bs[j].2.2.2.2.2.1 (valVs[j]'(by omega)) ∧
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
          ⟨vLCtxOfBinders pref ++ Δ_b.entries⟩ bs[j].2.2.2.2.2.1 (valVs[j]'(by omega)) ∧
        (∃ u, u.eval v ≤ 8 ∧ HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
          lps.length v Δ_b.toVCtx (tyVs[j]'(by omega)) (.sort u)) ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ_b.toVCtx (valVs[j]'(by omega)) (tyVs[j]'(by omega)) ∧
        (∃ u, env.HasType lps.length Δ_b.toVCtx (tyVs[j]'(by omega)) (.sort u)) ∧
        env.HasType lps.length Δ_b.toVCtx (valVs[j]'(by omega)) (tyVs[j]'(by omega))) ∧
      let bsV := (bs.zip tyVs).zipWith (fun p v => (p.1.1, VLocalDecl.vlet p.2 v)) valVs
      TrExprS env lkenv lps ⟨vLCtxAnonOfBinders bsV ++ Δ_b.entries⟩ tailE tail' ∧
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        ⟨vLCtxAnonOfBinders bsV ++ Δ_b.entries⟩ tailE tail' ∧
      TrExprS env lkenv lps ⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩ r1E r1' ∧
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        ⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩ r1E r1' ∧
      uR.eval v ≤ 8 ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
        lps.length v Δ_b.toVCtx tail' r1' ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
        lps.length v Δ_b.toVCtx r1' (.sort uR) := by
  let fids := bs.map Prod.fst
  let fvs := bs.map fun x => LkExpr.fvar x.1
  have hPref : ∀ (k : Nat) (_hk : k ≤ bs.length),
      ∃ (tyVs valVs : List VExpr) (_ht : tyVs.length = k) (_hv : valVs.length = k),
        let bsV := ((bs.take k).zip tyVs).zipWith
          (fun p v => (p.1.1, VLocalDecl.vlet p.2 v)) valVs
        (⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩ : VLCtx).toVCtx = Δ_b.toVCtx ∧
        v2CtxCompatCastB bud env lkenv lps v fvSt ⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩ ∧
        ∀ (j : Nat) (hj : j < k),
          let pref := ((bs.take j).zip (tyVs.take j)).zipWith
            (fun p v => (p.1.1, VLocalDecl.vlet p.2 v)) (valVs.take j)
          TrExprS env lkenv lps ⟨vLCtxAnonOfBinders pref ++ Δ_b.entries⟩
            (bs[j]'(by omega)).2.2.1 (tyVs[j]'(by omega)) ∧
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
            ⟨vLCtxAnonOfBinders pref ++ Δ_b.entries⟩
            (bs[j]'(by omega)).2.2.1 (tyVs[j]'(by omega)) ∧
          TrExprS env lkenv lps ⟨vLCtxOfBinders pref ++ Δ_b.entries⟩
            (bs[j]'(by omega)).2.2.2.1 (tyVs[j]'(by omega)) ∧
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
            ⟨vLCtxOfBinders pref ++ Δ_b.entries⟩
            (bs[j]'(by omega)).2.2.2.1 (tyVs[j]'(by omega)) ∧
          TrExprS env lkenv lps ⟨vLCtxAnonOfBinders pref ++ Δ_b.entries⟩
            (bs[j]'(by omega)).2.2.2.2.1 (valVs[j]'(by omega)) ∧
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
            ⟨vLCtxAnonOfBinders pref ++ Δ_b.entries⟩
            (bs[j]'(by omega)).2.2.2.2.1 (valVs[j]'(by omega)) ∧
          TrExprS env lkenv lps ⟨vLCtxOfBinders pref ++ Δ_b.entries⟩
            (bs[j]'(by omega)).2.2.2.2.2.1 (valVs[j]'(by omega)) ∧
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
            ⟨vLCtxOfBinders pref ++ Δ_b.entries⟩
            (bs[j]'(by omega)).2.2.2.2.2.1 (valVs[j]'(by omega)) ∧
          (∃ u, u.eval v ≤ 8 ∧ HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
            lps.length v Δ_b.toVCtx (tyVs[j]'(by omega)) (.sort u)) ∧
          HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            Δ_b.toVCtx (valVs[j]'(by omega)) (tyVs[j]'(by omega)) ∧
          (∃ u, env.HasType lps.length Δ_b.toVCtx (tyVs[j]'(by omega)) (.sort u)) ∧
          env.HasType lps.length Δ_b.toVCtx (valVs[j]'(by omega)) (tyVs[j]'(by omega)) := by
    intro k; induction k with
    | zero => intro _; exact ⟨[], [], rfl, rfl, rfl, hcpB, fun _ hj => by cases hj⟩
    | succ m ih =>
      intro hmLe; obtain ⟨tyVs, valVs, htl, hvl, hCtxM, hcpM, hPrev⟩ := ih (by omega)
      have hmLt : m < bs.length := by omega
      let bsV := ((bs.take m).zip tyVs).zipWith
        (fun p v => (p.1.1, VLocalDecl.vlet p.2 v)) valVs
      let Δm : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩
      have hbsVLen : bsV.length = m := by simp [bsV, htl, hvl]; omega
      have hwfM : CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
          lps.length v Δm.toVCtx := hCtxM.symm ▸ hwfB
      have hndM : (bsV.map Prod.fst).Nodup := by
        have : bsV.map Prod.fst = fids.take m := by
          apply List.ext_getElem (by simp [hbsVLen, fids]; omega)
          intro i hi1 hi2; simp [bsV, fids]
        have hnd0 : fids.Nodup := hnd
        rw [this]; exact (List.nodup_append.mp (List.take_append_drop m fids ▸ hnd0)).1
      have hfvsM : bsV.map (fun p => LkExpr.fvar p.1) = fvs.take m := by
        apply List.ext_getElem (by simp [hbsVLen, fvs]; omega); intro i hi1 hi2; simp [bsV, fvs]
      have hFvM : ∀ (raw : LkExpr),
          (∀ id, v2LkExprHasFVar id raw → v2LkExprHasFVar id (v2IletRebuild bs tailE)) →
          ∀ id, v2LkExprHasFVar id (raw.instantiatePure 0 (fvs.take m) true) →
            Δm.lookupFVar id ≠ none := by
        intro raw hsub id hid
        rcases v2LkExprHasFVar_instPure _ true _ 0 hid with hRaw | ⟨a, ha, hai⟩
        · refine v2_lookupFVar_ofBinders_ne (fun p hp hEq => ?_) (hfvB id (hsub id hRaw))
          subst hEq
          have hm1 : bsV.map Prod.fst = fids.take m := by
            apply List.ext_getElem (by simp [hbsVLen, fids]; omega)
            intro i hi1 hi2; simp [bsV, fids]
          obtain ⟨b0, hb0, hb0Eq⟩ := List.mem_map.mp
            (List.mem_of_mem_take (hm1 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
          exact hFresh b0 hb0 (hb0Eq ▸ hsub _ hRaw)
        · rw [← hfvsM] at ha; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
          dsimp only [v2LkExprHasFVar] at hai; subst hai; exact v2_lookupFVar_ofBinders_mem hp
      obtain ⟨ttE, uE, vtE, hInfT, hWhnfT, hInfV, hDeqVT⟩ := hDomRels m hmLt
      obtain ⟨t', htrT, hcbT⟩ := (hInfT.2.2.2.2.2.1 rfl).2.2.1 Δm hwfM (fun _ => hcpM)
        (hTyInst m hmLt ▸ hFvM bs[m].2.2.1 fun id h => (v2Ilet_hasFVar_rebuild bs tailE).mpr
          (Or.inl ⟨bs[m], List.getElem_mem hmLt, Or.inl h⟩))
      obtain ⟨_, tt', uTt, htrTt, hcbTt, _, huTtLe, htTt, httS⟩ :=
        (hInfT.2.2.2.2.2.1 rfl).2.2.2 Δm t' hwfM (fun _ => hcpM) htrT
      obtain ⟨s', htrS, _, hdeqS⟩ :=
        hWhnfT.2.2.2.2.2.2 Δm tt' (.sort uTt) hwfM (fun _ => hcpM) htrTt hcbTt httS
      cases htrS with
      | @sort _ _ uT _ =>
        have htSort : HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
            lps.length v Δm.toVCtx t' (.sort uT) := .defeq huTtLe hdeqS htTt
        have huTLe : uT.eval v ≤ 8 := by
          have h7 :=
            v2_hasTypeCastB_sort_le7 G hvPos hwfM (IsDefEqCastB.trans (.symm hdeqS) hdeqS)
          omega
        obtain ⟨v', htrV, hcbV⟩ := (hInfV.2.2.2.2.2.1 rfl).2.2.1 Δm hwfM (fun _ => hcpM)
          (hValInst m hmLt ▸ hFvM bs[m].2.2.2.2.1 fun id h =>
            (v2Ilet_hasFVar_rebuild bs tailE).mpr
              (Or.inl ⟨bs[m], List.getElem_mem hmLt, Or.inr h⟩))
        obtain ⟨_, vt', uVt, htrVt, hcbVt, _, _, hvVt, hvtS⟩ :=
          (hInfV.2.2.2.2.2.1 rfl).2.2.2 Δm v' hwfM (fun _ => hcpM) htrV
        have hdeqV : IsDefEqCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
            lps.length v Δm.toVCtx vt' t' (.sort uT) :=
          (hDeqVT.2 Δm vt' t' hwfM (fun _ => hcpM) htrVt htrT hcbVt hcbT
            (.sort uVt) (.sort uT) hvtS htSort).2
        have hvT : HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
            lps.length v Δm.toVCtx v' t' := .defeq huTLe hdeqV hvVt
        have hFrT : ∀ p ∈ bsV, UnivTcInferCoreWpBase2.lkExprNoFVar p.1 bs[m].2.2.1 :=
            fun p hp => by
          have hm1 : bsV.map Prod.fst = fids.take m := by
            apply List.ext_getElem (by simp [hbsVLen, fids]; omega)
            intro i hi1 hi2; simp [bsV, fids]
          obtain ⟨b0, hb0, hb0Eq⟩ := List.mem_map.mp
            (List.mem_of_mem_take (hm1 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
          exact v2_noFVar_of_not_hasFVar fun hf =>
            hFresh b0 hb0 (hb0Eq ▸ (v2Ilet_hasFVar_rebuild bs tailE).mpr
              (Or.inl ⟨bs[m], List.getElem_mem hmLt, Or.inl hf⟩))
        have hFrV : ∀ p ∈ bsV, UnivTcInferCoreWpBase2.lkExprNoFVar p.1 bs[m].2.2.2.2.1 :=
            fun p hp => by
          have hm1 : bsV.map Prod.fst = fids.take m := by
            apply List.ext_getElem (by simp [hbsVLen, fids]; omega)
            intro i hi1 hi2; simp [bsV, fids]
          obtain ⟨b0, hb0, hb0Eq⟩ := List.mem_map.mp
            (List.mem_of_mem_take (hm1 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
          exact v2_noFVar_of_not_hasFVar fun hf =>
            hFresh b0 hb0 (hb0Eq ▸ (v2Ilet_hasFVar_rebuild bs tailE).mpr
              (Or.inl ⟨bs[m], List.getElem_mem hmLt, Or.inr hf⟩))
        have htrTRaw : TrExprS env lkenv lps
            ⟨vLCtxAnonOfBinders bsV ++ Δ_b.entries⟩ bs[m].2.2.1 t' := by
          have hAbs := trExprS_abstract_fvars hndM (hDomLc _ (List.getElem_mem hmLt)).1 htrT
          rw [hTyInst m hmLt, ← hfvsM,
            v2_absInv_instRev hndM bs[m].2.2.1 0
              (by simp [hbsVLen]; have := (hDomBvr m hmLt).1; omega) hFrT] at hAbs
          exact hAbs
        have hcbTRaw : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
            ⟨vLCtxAnonOfBinders bsV ++ Δ_b.entries⟩ bs[m].2.2.1 t' := by
          have hAbs := trExprCastB_abstract_fvars hndM (hDomLc _ (List.getElem_mem hmLt)).1 hcbT
          rw [hTyInst m hmLt, ← hfvsM,
            v2_absInv_instRev hndM bs[m].2.2.1 0
              (by simp [hbsVLen]; have := (hDomBvr m hmLt).1; omega) hFrT] at hAbs
          exact hAbs
        have htrVRaw : TrExprS env lkenv lps
            ⟨vLCtxAnonOfBinders bsV ++ Δ_b.entries⟩ bs[m].2.2.2.2.1 v' := by
          have hAbs := trExprS_abstract_fvars hndM (hDomLc _ (List.getElem_mem hmLt)).2 htrV
          rw [hValInst m hmLt, ← hfvsM,
            v2_absInv_instRev hndM bs[m].2.2.2.2.1 0
              (by simp [hbsVLen]; have := (hDomBvr m hmLt).2; omega) hFrV] at hAbs
          exact hAbs
        have hcbVRaw : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
            ⟨vLCtxAnonOfBinders bsV ++ Δ_b.entries⟩ bs[m].2.2.2.2.1 v' := by
          have hAbs := trExprCastB_abstract_fvars hndM (hDomLc _ (List.getElem_mem hmLt)).2 hcbV
          rw [hValInst m hmLt, ← hfvsM,
            v2_absInv_instRev hndM bs[m].2.2.2.2.1 0
              (by simp [hbsVLen]; have := (hDomBvr m hmLt).2; omega) hFrV] at hAbs
          exact hAbs
        have hStepEq : ((bs.take (m + 1)).zip (tyVs ++ [t'])).zipWith
            (fun p v => (p.1.1, VLocalDecl.vlet p.2 v)) (valVs ++ [v']) =
            bsV ++ [(bs[m].1, VLocalDecl.vlet t' v')] := by
          rw [List.take_succ_eq_append_getElem hmLt]
          apply List.ext_getElem (by simp [bsV, htl, hvl]; omega)
          intro i hi1 hi2; by_cases hiM : i < m
          · simp [bsV, List.getElem_append_left (by simp [hbsVLen]; omega : i < bsV.length),
              List.getElem_append_left (by omega : i < tyVs.length),
              List.getElem_append_left (by omega : i < valVs.length)]
          · have hiEq : i = m := by simp [hbsVLen] at hi2; omega
            subst i
            have htm : (bs.take m).length = m := by simp; omega
            simp only [List.getElem_zipWith, List.getElem_zip]
            rw [List.getElem_append_right (Nat.le_of_eq htm),
              List.getElem_append_right (Nat.le_of_eq htl),
              List.getElem_append_right (Nat.le_of_eq hvl),
              List.getElem_append_right (Nat.le_of_eq hbsVLen)]
            simp [htm, htl, hvl, hbsVLen]
        have hPushEq : (⟨vLCtxOfBinders (bsV ++ [(bs[m].1, VLocalDecl.vlet t' v')]) ++
            Δ_b.entries⟩ : VLCtx) = Δm.pushLet (some bs[m].1) t' v' := by
          simp [Δm, VLCtx.pushLet, vLCtxOfBinders, List.reverse_append]
        have hFrM : UnivTcDefEqStructWpBase.vLCtxFreshFVar Δm bs[m].1 := by
          intro entry hmem
          rcases List.mem_append.mp hmem with h1 | h2
          · unfold vLCtxOfBinders at h1; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
            have hp' := List.mem_reverse.mp hp
            have hm1 : bsV.map Prod.fst = fids.take m := by
              apply List.ext_getElem (by simp [hbsVLen, fids]; omega)
              intro i hi1 hi2; simp [bsV, fids]
            have hpm : p.1 ∈ fids.take m := hm1 ▸ List.mem_map.mpr ⟨p, hp', rfl⟩
            intro hEq; injection hEq with hEq'; rw [hEq'] at hpm
            have hndF : (fids.take m ++ fids.drop m).Nodup := by
              rw [List.take_append_drop]; exact hnd
            have hInDrop : bs[m].1 ∈ fids.drop m := by
              rw [List.drop_eq_getElem_cons (by simp [fids]; omega)]; simp [fids]
            exact (List.nodup_append.mp hndF).2.2 _ hpm _ hInDrop rfl
          · exact hFreshΔ bs[m] (List.getElem_mem hmLt) entry h2
        refine ⟨tyVs ++ [t'], valVs ++ [v'], by simp [htl], by simp [hvl], ?_, ?_, fun j hj => ?_⟩
        · rw [hStepEq, hPushEq]; simpa [VLCtx.pushLet, VLCtx.toVCtx, vLCtxToVCtx] using hCtxM
        · rw [hStepEq, hPushEq]
          exact v2CtxCompatCastB_pushLet_ldecl hLkNi hcpM (hStore _ (List.getElem_mem hmLt))
            (hDomLc _ (List.getElem_mem hmLt)).1 (hDomLc _ (List.getElem_mem hmLt)).2
            hFrM htrT htrV hcbT hcbV huTLe htSort hvT
        · by_cases hjM : j < m
          · have htk1 : (tyVs ++ [t']).take j = tyVs.take j :=
              List.take_append_of_le_length (by omega)
            have htk2 : (valVs ++ [v']).take j = valVs.take j :=
              List.take_append_of_le_length (by omega)
            simpa [htk1, htk2, List.getElem_append_left (by omega : j < tyVs.length),
              List.getElem_append_left (by omega : j < valVs.length)] using hPrev j hjM
          · have hjEq : j = m := by omega
            subst j
            have htk1 : (tyVs ++ [t']).take m = tyVs := by
              rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
            have htk2 : (valVs ++ [v']).take m = valVs := by
              rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
            have hTenv := v2ni_castB_to_env_isDefEq boundedHierarchy8 G hvPos hwfM htSort
            have hVenv := v2ni_castB_to_env_isDefEq boundedHierarchy8 G hvPos hwfM hvT
            simpa [htk1, htk2, bsV, htl, hvl] using
              ⟨htrTRaw, hcbTRaw, htrT, hcbT, htrVRaw, hcbVRaw, htrV, hcbV,
                ⟨uT, huTLe, hCtxM ▸ htSort⟩, hCtxM ▸ hvT, ⟨uT, hCtxM ▸ hTenv⟩, hCtxM ▸ hVenv⟩
  obtain ⟨tyVs, valVs, htl, hvl, hCtxAll, hcpAll, hDoms⟩ := hPref bs.length (Nat.le_refl _)
  rw [List.take_length] at hCtxAll hcpAll
  let bsV := (bs.zip tyVs).zipWith (fun p v => (p.1.1, VLocalDecl.vlet p.2 v)) valVs
  let Δall : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩
  have hbsVLen : bsV.length = bs.length := by simp [bsV, htl, hvl]
  have hwfAll : CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      lps.length v Δall.toVCtx := hCtxAll.symm ▸ hwfB
  have hndAll : (bsV.map Prod.fst).Nodup := by
    have : bsV.map Prod.fst = fids := by
      apply List.ext_getElem (by simp [hbsVLen, fids]); intro i hi1 hi2; simp [bsV, fids]
    rw [this]; exact hnd
  have hfvsAll : bsV.map (fun p => LkExpr.fvar p.1) = fvs := by
    apply List.ext_getElem (by simp [hbsVLen, fvs]); intro i hi1 hi2; simp [bsV, fvs]
  have hFvBody : ∀ id, v2LkExprHasFVar id (tailE.instantiatePure 0 fvs true) →
      Δall.lookupFVar id ≠ none := by
    intro id hid
    rcases v2LkExprHasFVar_instPure fvs true tailE 0 hid with ht | ⟨a, ha, hai⟩
    · refine v2_lookupFVar_ofBinders_ne (fun p hp hEq => ?_)
        (hfvB id ((v2Ilet_hasFVar_rebuild bs tailE).mpr (Or.inr ht)))
      subst hEq
      have hm1 : bsV.map Prod.fst = fids := by
        apply List.ext_getElem (by simp [hbsVLen, fids]); intro i hi1 hi2; simp [bsV, fids]
      obtain ⟨b0, hb0, hb0Eq⟩ := List.mem_map.mp (hm1 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
      exact hFresh b0 hb0 (hb0Eq ▸ (v2Ilet_hasFVar_rebuild bs tailE).mpr (Or.inr ht))
    · rw [← hfvsAll] at ha; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      dsimp only [v2LkExprHasFVar] at hai; subst hai; exact v2_lookupFVar_ofBinders_mem hp
  obtain ⟨tail', htrBody, hcbBody⟩ :=
    (hRelBody.2.2.2.2.2.1 rfl).2.2.1 Δall hwfAll (fun _ => hcpAll) hFvBody
  obtain ⟨_, r1', uR, htrR1, hcbR1, _, huRLe, hBodyT, hR1S⟩ :=
    (hRelBody.2.2.2.2.2.1 rfl).2.2.2 Δall tail' hwfAll (fun _ => hcpAll) htrBody
  have hlcBody : lkExprLC (tailE.instantiatePure 0 fvs true) := by
    have h0 := lkExpr_instantiatePure_bvr_le (subst := fvs) (rev := true)
      (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; rfl)
      (e := tailE) (off := 0) (by simp [fvs]; omega)
    unfold lkExprLC; omega
  have hFreshT : ∀ p ∈ bsV, UnivTcInferCoreWpBase2.lkExprNoFVar p.1 tailE := fun p hp => by
    have hm1 : bsV.map Prod.fst = fids := by
      apply List.ext_getElem (by simp [hbsVLen, fids]); intro i hi1 hi2; simp [bsV, fids]
    obtain ⟨b0, hb0, hb0Eq⟩ := List.mem_map.mp (hm1 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
    exact v2_noFVar_of_not_hasFVar fun hf =>
      hFresh b0 hb0 (hb0Eq ▸ (v2Ilet_hasFVar_rebuild bs tailE).mpr (Or.inr hf))
  have htrTailAnon : TrExprS env lkenv lps
      ⟨vLCtxAnonOfBinders bsV ++ Δ_b.entries⟩ tailE tail' := by
    have hAbsTr := trExprS_abstract_fvars hndAll hlcBody htrBody
    rw [← hfvsAll, v2_absInv_instRev hndAll tailE 0 (by simp [hbsVLen]; omega) hFreshT] at hAbsTr
    exact hAbsTr
  have hcbTailAnon : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
      ⟨vLCtxAnonOfBinders bsV ++ Δ_b.entries⟩ tailE tail' := by
    have hAbsCb := trExprCastB_abstract_fvars hndAll hlcBody hcbBody
    rw [← hfvsAll, v2_absInv_instRev hndAll tailE 0 (by simp [hbsVLen]; omega) hFreshT] at hAbsCb
    exact hAbsCb
  exact ⟨tyVs, valVs, tail', r1', uR, htl, hvl, hDoms, htrTailAnon, hcbTailAnon, htrR1, hcbR1,
    huRLe, hCtxAll ▸ hBodyT, hCtxAll ▸ hR1S⟩

private theorem ilet_mkPiLetPure_ioTrue_base {bud env lkenv lps v fvSt}
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    {bs : List LetBItem} {tailE r1E : LkExpr}
    (hnd : (bs.map Prod.fst).Nodup)
    (hFresh : ∀ b ∈ bs, ¬ v2LkExprHasFVar b.1 (v2IletRebuild bs tailE))
    (hTyInst : ∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.2.1 =
        bs[j].2.2.1.instantiatePure 0 ((bs.map fun x => LkExpr.fvar x.1).take j) true)
    (hValInst : ∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.2.2.2.1 =
        bs[j].2.2.2.2.1.instantiatePure 0 ((bs.map fun x => LkExpr.fvar x.1).take j) true)
    (hDomBvr : ∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.1.structLooseBVarRange ≤ j ∧ bs[j].2.2.2.2.1.structLooseBVarRange ≤ j)
    (hDomLc : ∀ b ∈ bs, lkExprLC b.2.2.2.1 ∧ lkExprLC b.2.2.2.2.2.1)
    (hStore : ∀ b ∈ bs, fvSt b.1 = some (.ldecl b.2.2.2.1 b.2.2.2.2.2.1))
    (hBvrTail : tailE.structLooseBVarRange ≤ bs.length)
    (hRelBody : v2SemInferRel bud env lkenv lps v fvSt true
      (tailE.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) r1E)
    {e0' T0 : VExpr} (Δ_b : VLCtx)
    (hwfB : CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      lps.length v Δ_b.toVCtx)
    (hcpB : v2CtxCompatCastB bud env lkenv lps v fvSt Δ_b)
    (hFreshΔ : ∀ b ∈ bs, UnivTcDefEqStructWpBase.vLCtxFreshFVar Δ_b b.1)
    (htrB : TrExprS env lkenv lps Δ_b (v2IletRebuild bs tailE) e0')
    (hcbB : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ_b
      (v2IletRebuild bs tailE) e0')
    (hTB : HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      lps.length v Δ_b.toVCtx e0' T0) :
    let fvs := bs.map fun x => LkExpr.fvar x.1
    let decls := bs.map fun x => (x.2.1, x.2.2.2.1, x.2.2.2.2.2.1)
    let resE := lkMkPiLetPure r1E fvs decls (r1E.abstractPure 0 fvs)
    ∃ r' r2, TrExprS env lkenv lps Δ_b resE r' ∧
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ_b resE r' ∧
      vExprLevelEquiv r' r2 ∧
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
        lps.length v Δ_b.toVCtx e0' r2 ∧
      ((∀ uE, resE ≠ .sort uE) →
        ∃ u : VLevel, u.eval v ≤ 8 ∧
          HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
            lps.length v Δ_b.toVCtx r2 (.sort u)) := by
  let fids := bs.map Prod.fst
  let fvs := bs.map fun x => LkExpr.fvar x.1
  let decls := bs.map fun x => (x.2.1, x.2.2.2.1, x.2.2.2.2.2.1)
  let resE := lkMkPiLetPure r1E fvs decls (r1E.abstractPure 0 fvs)
  obtain ⟨tyVs, valVs, htl, hvl, hDomsS, htrTailRaw⟩ :=
    (ilet_trExprS_rebuild_iff bs tailE Δ_b e0').mp htrB
  obtain ⟨tyVc, valVc, htlc, hvlc, hDomsC, hcbTailRaw⟩ :=
    (ilet_trExprCastB_rebuild_iff bs tailE Δ_b e0').mp hcbB
  have hEqLists : tyVs = tyVc ∧ valVs = valVc := by
    have hPrefEq : ∀ (k : Nat) (_hk : k ≤ bs.length),
        tyVs.take k = tyVc.take k ∧ valVs.take k = valVc.take k := by
      intro k; induction k with
      | zero => intro _; exact ⟨rfl, rfl⟩
      | succ m ih =>
        intro hmLe; have hmLt : m < bs.length := by omega
        obtain ⟨htEq, hvEq⟩ := ih (by omega)
        have htM : tyVs[m]'(by omega) = tyVc[m]'(by omega) := by
          have hS := (hDomsS m hmLt).1; have hC := (hDomsC m hmLt).1
          rw [htEq, hvEq] at hS; exact ilet_trExprS_eq_trCastB hLkNi hS hC
        have hvM : valVs[m]'(by omega) = valVc[m]'(by omega) := by
          have hS := (hDomsS m hmLt).2.1; have hC := (hDomsC m hmLt).2.1
          rw [htEq, hvEq] at hS; exact ilet_trExprS_eq_trCastB hLkNi hS hC
        rw [List.take_succ_eq_append_getElem (by omega : m < tyVs.length),
          List.take_succ_eq_append_getElem (by omega : m < tyVc.length),
          List.take_succ_eq_append_getElem (by omega : m < valVs.length),
          List.take_succ_eq_append_getElem (by omega : m < valVc.length),
          htEq, hvEq, htM, hvM]
        exact ⟨rfl, rfl⟩
    obtain ⟨h1, h2⟩ := hPrefEq bs.length (Nat.le_refl _)
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at h1
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at h2
    exact ⟨h1, h2⟩
  obtain ⟨rfl, rfl⟩ := hEqLists
  have hPeel : ∀ (k : Nat) (_hk : k ≤ bs.length),
      let bsV := ((bs.take k).zip (tyVs.take k)).zipWith
        (fun p v => (p.1.1, VLocalDecl.vlet p.2 v)) (valVs.take k)
      (⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩ : VLCtx).toVCtx = Δ_b.toVCtx ∧
      v2CtxCompatCastB bud env lkenv lps v fvSt ⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩ ∧
      ∀ (j : Nat) (hj : j < k),
        let pref := ((bs.take j).zip (tyVs.take j)).zipWith
          (fun p v => (p.1.1, VLocalDecl.vlet p.2 v)) (valVs.take j)
        TrExprS env lkenv lps ⟨vLCtxOfBinders pref ++ Δ_b.entries⟩
          (bs[j]'(by omega)).2.2.2.1 (tyVs[j]'(by omega)) ∧
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
          ⟨vLCtxOfBinders pref ++ Δ_b.entries⟩
          (bs[j]'(by omega)).2.2.2.1 (tyVs[j]'(by omega)) ∧
        TrExprS env lkenv lps ⟨vLCtxOfBinders pref ++ Δ_b.entries⟩
          (bs[j]'(by omega)).2.2.2.2.2.1 (valVs[j]'(by omega)) ∧
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
          ⟨vLCtxOfBinders pref ++ Δ_b.entries⟩
          (bs[j]'(by omega)).2.2.2.2.2.1 (valVs[j]'(by omega)) := by
    intro k; induction k with
    | zero => intro _; exact ⟨rfl, hcpB, fun _ hj => by cases hj⟩
    | succ m ih =>
      intro hmLe; have hmLt : m < bs.length := by omega
      obtain ⟨hCtxM, hcpM, hPrev⟩ := ih (by omega)
      let bsV := ((bs.take m).zip (tyVs.take m)).zipWith
        (fun p v => (p.1.1, VLocalDecl.vlet p.2 v)) (valVs.take m)
      let Δm : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩
      have hbsVLen : bsV.length = m := by simp [bsV, htl, hvl]; omega
      have hndM : (bsV.map Prod.fst).Nodup := by
        have : bsV.map Prod.fst = fids.take m := by
          apply List.ext_getElem (by simp [hbsVLen, fids]; omega)
          intro i hi1 hi2; simp [bsV, fids]
        have hnd0 : fids.Nodup := hnd
        rw [this]; exact (List.nodup_append.mp (List.take_append_drop m fids ▸ hnd0)).1
      have hfvsM : bsV.map (fun p => LkExpr.fvar p.1) = fvs.take m := by
        apply List.ext_getElem (by simp [hbsVLen, fvs]; omega); intro i hi1 hi2; simp [bsV, fvs]
      have hFrT : ∀ p ∈ bsV, UnivTcInferCoreWpBase2.lkExprNoFVar p.1 bs[m].2.2.1 :=
          fun p hp => by
        have hm1 : bsV.map Prod.fst = fids.take m := by
          apply List.ext_getElem (by simp [hbsVLen, fids]; omega)
          intro i hi1 hi2; simp [bsV, fids]
        obtain ⟨b0, hb0, hb0Eq⟩ := List.mem_map.mp
          (List.mem_of_mem_take (hm1 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
        exact v2_noFVar_of_not_hasFVar fun hf =>
          hFresh b0 hb0 (hb0Eq ▸ (v2Ilet_hasFVar_rebuild bs tailE).mpr
            (Or.inl ⟨bs[m], List.getElem_mem hmLt, Or.inl hf⟩))
      have hFrV : ∀ p ∈ bsV, UnivTcInferCoreWpBase2.lkExprNoFVar p.1 bs[m].2.2.2.2.1 :=
          fun p hp => by
        have hm1 : bsV.map Prod.fst = fids.take m := by
          apply List.ext_getElem (by simp [hbsVLen, fids]; omega)
          intro i hi1 hi2; simp [bsV, fids]
        obtain ⟨b0, hb0, hb0Eq⟩ := List.mem_map.mp
          (List.mem_of_mem_take (hm1 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
        exact v2_noFVar_of_not_hasFVar fun hf =>
          hFresh b0 hb0 (hb0Eq ▸ (v2Ilet_hasFVar_rebuild bs tailE).mpr
            (Or.inl ⟨bs[m], List.getElem_mem hmLt, Or.inr hf⟩))
      obtain ⟨htrTR, htrVR, _, _⟩ := hDomsS m hmLt
      obtain ⟨hcbTR, hcbVR, ⟨uT, huTLe, htyT0⟩, hvalT0⟩ := hDomsC m hmLt
      have htrT : TrExprS env lkenv lps Δm bs[m].2.2.2.1 (tyVs[m]'(by omega)) := by
        rw [hTyInst m hmLt, ← hfvsM]
        exact trExprS_instantiateRev_fvars hndM hFrT
          (by simp [hbsVLen]; have := (hDomBvr m hmLt).1; omega) htrTR
      have hcbT : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
          Δm bs[m].2.2.2.1 (tyVs[m]'(by omega)) := by
        rw [hTyInst m hmLt, ← hfvsM]
        exact trExprCastB_instantiateRev_fvars hndM hFrT
          (by simp [hbsVLen]; have := (hDomBvr m hmLt).1; omega) hcbTR
      have htrV : TrExprS env lkenv lps Δm bs[m].2.2.2.2.2.1 (valVs[m]'(by omega)) := by
        rw [hValInst m hmLt, ← hfvsM]
        exact trExprS_instantiateRev_fvars hndM hFrV
          (by simp [hbsVLen]; have := (hDomBvr m hmLt).2; omega) htrVR
      have hcbV : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
          Δm bs[m].2.2.2.2.2.1 (valVs[m]'(by omega)) := by
        rw [hValInst m hmLt, ← hfvsM]
        exact trExprCastB_instantiateRev_fvars hndM hFrV
          (by simp [hbsVLen]; have := (hDomBvr m hmLt).2; omega) hcbVR
      have hStepEq : ((bs.take (m + 1)).zip (tyVs.take (m + 1))).zipWith
          (fun p v => (p.1.1, VLocalDecl.vlet p.2 v)) (valVs.take (m + 1)) =
          bsV ++ [(bs[m].1, VLocalDecl.vlet (tyVs[m]'(by omega)) (valVs[m]'(by omega)))] := by
        rw [List.take_succ_eq_append_getElem hmLt,
          List.take_succ_eq_append_getElem (by omega : m < tyVs.length),
          List.take_succ_eq_append_getElem (by omega : m < valVs.length)]
        apply List.ext_getElem (by simp [bsV, htl, hvl]; omega)
        intro i hi1 hi2; by_cases hiM : i < m
        · simp [bsV, List.getElem_append_left (by simp [hbsVLen]; omega : i < bsV.length)]
        · have hiEq : i = m := by simp [hbsVLen] at hi2; omega
          subst i
          have htm : (bs.take m).length = m := by simp; omega
          have htyM : (tyVs.take m).length = m := by simp [htl]; omega
          have hvM : (valVs.take m).length = m := by simp [hvl]; omega
          simp only [List.getElem_zipWith, List.getElem_zip]
          rw [List.getElem_append_right (Nat.le_of_eq htm),
            List.getElem_append_right (Nat.le_of_eq htyM),
            List.getElem_append_right (Nat.le_of_eq hvM),
            List.getElem_append_right (Nat.le_of_eq hbsVLen)]
          simp [htm, htyM, hvM, hbsVLen]
      have hPushEq : (⟨vLCtxOfBinders (bsV ++
          [(bs[m].1, VLocalDecl.vlet (tyVs[m]'(by omega)) (valVs[m]'(by omega)))]) ++
          Δ_b.entries⟩ : VLCtx) =
          Δm.pushLet (some bs[m].1) (tyVs[m]'(by omega)) (valVs[m]'(by omega)) := by
        simp [Δm, VLCtx.pushLet, vLCtxOfBinders, List.reverse_append]
      have hFrM : UnivTcDefEqStructWpBase.vLCtxFreshFVar Δm bs[m].1 := by
        intro entry hmem
        rcases List.mem_append.mp hmem with h1 | h2
        · unfold vLCtxOfBinders at h1; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
          have hp' := List.mem_reverse.mp hp
          have hm1 : bsV.map Prod.fst = fids.take m := by
            apply List.ext_getElem (by simp [hbsVLen, fids]; omega)
            intro i hi1 hi2; simp [bsV, fids]
          have hpm : p.1 ∈ fids.take m := hm1 ▸ List.mem_map.mpr ⟨p, hp', rfl⟩
          intro hEq; injection hEq with hEq'; rw [hEq'] at hpm
          have hndF : (fids.take m ++ fids.drop m).Nodup := by
            rw [List.take_append_drop]; exact hnd
          have hInDrop : bs[m].1 ∈ fids.drop m := by
            rw [List.drop_eq_getElem_cons (by simp [fids]; omega)]; simp [fids]
          exact (List.nodup_append.mp hndF).2.2 _ hpm _ hInDrop rfl
        · exact hFreshΔ bs[m] (List.getElem_mem hmLt) entry h2
      refine ⟨?_, ?_, fun j hj => ?_⟩
      · rw [hStepEq, hPushEq]; simpa [VLCtx.pushLet, VLCtx.toVCtx, vLCtxToVCtx] using hCtxM
      · rw [hStepEq, hPushEq]
        exact v2CtxCompatCastB_pushLet_ldecl hLkNi hcpM (hStore _ (List.getElem_mem hmLt))
          (hDomLc _ (List.getElem_mem hmLt)).1 (hDomLc _ (List.getElem_mem hmLt)).2
          hFrM htrT htrV hcbT hcbV huTLe (hCtxM.symm ▸ htyT0) (hCtxM.symm ▸ hvalT0)
      · by_cases hjM : j < m
        · exact hPrev j hjM
        · have hjEq : j = m := by omega
          subst j; exact ⟨htrT, hcbT, htrV, hcbV⟩
  obtain ⟨hCtxAll, hcpAll, hDomsI⟩ := hPeel bs.length (Nat.le_refl _)
  have hTakeT : tyVs.take bs.length = tyVs := List.take_of_length_le (by omega)
  have hTakeV : valVs.take bs.length = valVs := List.take_of_length_le (by omega)
  rw [List.take_length, hTakeT, hTakeV] at hCtxAll hcpAll
  let bsV := (bs.zip tyVs).zipWith (fun p v => (p.1.1, VLocalDecl.vlet p.2 v)) valVs
  let Δall : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩
  have hbsVLen : bsV.length = bs.length := by simp [bsV, htl, hvl]
  have hwfAll : CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      lps.length v Δall.toVCtx := hCtxAll.symm ▸ hwfB
  have hndAll : (bsV.map Prod.fst).Nodup := by
    have : bsV.map Prod.fst = fids := by
      apply List.ext_getElem (by simp [hbsVLen, fids]); intro i hi1 hi2; simp [bsV, fids]
    rw [this]; exact hnd
  have hfvsAll : bsV.map (fun p => LkExpr.fvar p.1) = fvs := by
    apply List.ext_getElem (by simp [hbsVLen, fvs]); intro i hi1 hi2; simp [bsV, fvs]
  have hFreshT : ∀ p ∈ bsV, UnivTcInferCoreWpBase2.lkExprNoFVar p.1 tailE := fun p hp => by
    have hm1 : bsV.map Prod.fst = fids := by
      apply List.ext_getElem (by simp [hbsVLen, fids]); intro i hi1 hi2; simp [bsV, fids]
    obtain ⟨b0, hb0, hb0Eq⟩ := List.mem_map.mp (hm1 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
    exact v2_noFVar_of_not_hasFVar fun hf =>
      hFresh b0 hb0 (hb0Eq ▸ (v2Ilet_hasFVar_rebuild bs tailE).mpr (Or.inr hf))
  have htrBody : TrExprS env lkenv lps Δall (tailE.instantiatePure 0 fvs true) e0' := by
    rw [← hfvsAll]
    exact trExprS_instantiateRev_fvars hndAll hFreshT (by simp [hbsVLen]; omega) htrTailRaw
  have hcbBody : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
      Δall (tailE.instantiatePure 0 fvs true) e0' := by
    rw [← hfvsAll]
    exact trExprCastB_instantiateRev_fvars hndAll hFreshT (by simp [hbsVLen]; omega) hcbTailRaw
  obtain ⟨r1', r2, htrR1, hcbR1, hveqv, hBodyR2, hGoodR2⟩ :=
    hRelBody.2.2.2.2.2.2 rfl Δall e0' T0 hwfAll (fun _ => hcpAll) htrBody hcbBody
      (hCtxAll.symm ▸ hTB)
  have htrRes := ilet_foldTr hnd hDomLc hRelBody.2.1 Δ_b tyVs valVs r1' htl hvl
    (fun j hj => by
      have hi := hDomsI j hj; have hs := hDomsS j hj
      simpa [List.take_zipWith, List.zip] using ⟨hi.1, hi.2.2.1, hs.2.2.1, hs.2.2.2⟩) htrR1
  have hcbRes := ilet_foldTrCastB hnd hDomLc hRelBody.2.1 Δ_b tyVs valVs r1' htl hvl
    (fun j hj => by
      have hi := hDomsI j hj; have hc := hDomsC j hj
      simpa [List.take_zipWith, List.zip] using ⟨hi.2.1, hi.2.2.2, hc.2.2.1, hc.2.2.2⟩) hcbR1
  refine ⟨r1', r2, htrRes, hcbRes, hveqv, hCtxAll ▸ hBodyR2, fun hns => ?_⟩
  obtain ⟨u, huLe, hr2S⟩ := hGoodR2 fun uE hEq => by
    have hAbsS : r1E.abstractPure 0 fvs = .sort uE := by
      rw [hEq]; unfold LkExpr.abstractPure; split <;> rfl
    exact hns uE (by rw [hAbsS, v2Ilet_mkPiLetPure_sort])
  exact ⟨u, huLe, hCtxAll ▸ hr2S⟩

public section

/-- Pure multi-let soundness of `lkMkPiLetPure` (`remDead = 1`) for `v2SemInferRel` (BOTH
`io = false` and `io = true`, including top-boundary bare `.sort 8`!)! -/
theorem v2Ilet_mkPiLetPure_sound {bud env lkenv lps v fvSt io}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hcl : env.Closed) (hvPos : ∀ i < lps.length, 1 ≤ v i) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    {bs : List (LkName × LkName × LkExpr × LkExpr × LkExpr × LkExpr × Bool)} {tailE r1E : LkExpr}
    (hnd : (bs.map Prod.fst).Nodup)
    (hFresh : ∀ b ∈ bs, ¬ v2LkExprHasFVar b.1 (v2IletRebuild bs tailE))
    (hTyInst : ∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.2.1 =
        bs[j].2.2.1.instantiatePure 0 ((bs.map fun x => LkExpr.fvar x.1).take j) true)
    (hValInst : ∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.2.2.2.1 =
        bs[j].2.2.2.2.1.instantiatePure 0 ((bs.map fun x => LkExpr.fvar x.1).take j) true)
    (hDomBvr : ∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.1.structLooseBVarRange ≤ j ∧ bs[j].2.2.2.2.1.structLooseBVarRange ≤ j)
    (hDomNo : ∀ b ∈ bs, tcNoLitProjMData b.2.2.2.1 = true ∧ tcNoLitProjMData b.2.2.2.2.2.1 = true)
    (hDomS7 : ∀ b ∈ bs, v2Sort7Type lps v b.2.2.2.1 ∧ v2Sort6Bound lps v b.2.2.2.2.2.1)
    (hStore : ∀ b ∈ bs, fvSt b.1 = some (.ldecl b.2.2.2.1 b.2.2.2.2.2.1))
    (hNoTail : tcNoLitProjMData tailE = true)
    (hBvrTail : tailE.structLooseBVarRange ≤ bs.length)
    (hSuppB : ∃ S, v2FVarSuppClosed fvSt S ∧
      (∀ id, v2LkExprHasFVar id (v2IletRebuild bs tailE) → S id) ∧ ∀ b ∈ bs, ¬ S b.1)
    (hDomRels : io = false → ∀ (j : Nat) (hj : j < bs.length),
      ∃ ttE uE vtE,
        v2SemInferRel bud env lkenv lps v fvSt false bs[j].2.2.2.1 ttE ∧
        v2SemWhnfRel bud env lkenv lps v fvSt ttE (.sort uE) ∧
        v2SemInferRel bud env lkenv lps v fvSt false bs[j].2.2.2.2.2.1 vtE ∧
        v2SemDefEqRel bud env lkenv lps v fvSt vtE bs[j].2.2.2.1)
    (hRelBody : v2SemInferRel bud env lkenv lps v fvSt io
      (tailE.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) r1E) :
    let fvs := bs.map fun x => LkExpr.fvar x.1
    let decls := bs.map fun x => (x.2.1, x.2.2.2.1, x.2.2.2.2.2.1)
    v2SemInferRel bud env lkenv lps v fvSt io (v2IletRebuild bs tailE)
      (lkMkPiLetPure r1E fvs decls (r1E.abstractPure 0 fvs)) := by
  let fids := bs.map Prod.fst
  let fvs := bs.map fun x => LkExpr.fvar x.1
  let decls := bs.map fun x => (x.2.1, x.2.2.2.1, x.2.2.2.2.2.1)
  let resE := lkMkPiLetPure r1E fvs decls (r1E.abstractPure 0 fvs)
  have hfvsEq : fvs = fids.map LkExpr.fvar := by simp [fvs, fids, List.map_map, Function.comp_def]
  have hDomLc : ∀ b ∈ bs, lkExprLC b.2.2.2.1 ∧ lkExprLC b.2.2.2.2.2.1 := fun b hb => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    rw [hTyInst j hj, hValInst j hj]
    have h0 := lkExpr_instantiatePure_bvr_le (subst := fvs.take j) (rev := true)
      (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take ha); rfl)
      (e := bs[j].2.2.1) (off := 0) (by simp [fvs]; have := (hDomBvr j hj).1; omega)
    have h1 := lkExpr_instantiatePure_bvr_le (subst := fvs.take j) (rev := true)
      (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take ha); rfl)
      (e := bs[j].2.2.2.2.1) (off := 0) (by simp [fvs]; have := (hDomBvr j hj).2; omega)
    dsimp only [fvs] at h0 h1; unfold lkExprLC; omega
  have hNoE0 : tcNoLitProjMData (v2IletRebuild bs tailE) = true := by
    have hRec : ∀ (xs : List LetBItem),
        (∀ b ∈ xs, tcNoLitProjMData b.2.2.1 = true ∧ tcNoLitProjMData b.2.2.2.2.1 = true) →
        tcNoLitProjMData (v2IletRebuild xs tailE) = true := by
      intro xs; induction xs with
      | nil => intro _; exact hNoTail
      | cons b rest ihR =>
        intro hxs; simp only [v2IletRebuild, tcNoLitProjMData, Bool.and_eq_true]
        exact ⟨hxs b List.mem_cons_self, ihR fun x hx => hxs x (List.mem_cons_of_mem _ hx)⟩
    exact hRec bs fun b hb => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      exact ⟨v2_noLitProj_of_instPure _ _ 0 (hTyInst j hj ▸ (hDomNo _ (List.getElem_mem hj)).1),
        v2_noLitProj_of_instPure _ _ 0 (hValInst j hj ▸ (hDomNo _ (List.getElem_mem hj)).2)⟩
  have hNoRes : tcNoLitProjMData resE = true :=
    v2Ilet_mkPiLetPure_noLitProj r1E fvs decls (r1E.abstractPure 0 fvs)
      (fun d hd => by obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd; exact hDomNo b hb)
      (v2Tc4_noLitProjMData_abstractPure fvs r1E 0 hRelBody.1)
  have hLcRes : lkExprLC resE := by
    have habR1 := lkExpr_abstractPure_bvr_le (fvs := fvs) (e := r1E) (off := 0)
      (by simpa [lkExprLC] using hRelBody.2.1)
    have h1 := v2Ilet_mkPiLetPure_bvr_le r1E fvs decls (r1E.abstractPure 0 fvs)
      (by simp [fvs, decls])
      (fun d hd => by obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd; exact hDomLc b hb)
      (by simpa using habR1)
    simp only [fvs, decls, List.length_map, Nat.sub_self] at h1
    dsimp only [resE, fvs, decls, lkExprLC]; omega
  have hS7Or : v2Sort7OrBareSort lps v resE := by
    rcases hRelBody.2.2.1.1 with h7 | ⟨uE, hEqS⟩
    · exact v2Sort7OrBareSort_of_sort7 (ilet_mkPiLetPure_sort7 r1E fvs decls
        (r1E.abstractPure 0 fvs)
        (fun d hd => by obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd; exact hDomS7 b hb)
        (v2Sort7Type_abstractPure fvs r1E 0 h7))
    · have hAbsS : r1E.abstractPure 0 fvs = .sort uE := by
        rw [hEqS]; unfold LkExpr.abstractPure; split <;> rfl
      exact Or.inr ⟨uE, by dsimp only [resE]; rw [hAbsS, v2Ilet_mkPiLetPure_sort]⟩
  have hS6To7 : v2Sort6Bound lps v (v2IletRebuild bs tailE) → v2Sort7Type lps v resE := fun h6 => by
    have h6Tail : v2Sort6Bound lps v tailE := by
      have hRec : ∀ xs : List LetBItem, v2Sort6Bound lps v (v2IletRebuild xs tailE) →
          v2Sort6Bound lps v tailE := by
        intro xs; induction xs with | nil => exact id | cons _ _ ih => intro h; exact ih h.2.2
      exact hRec bs h6
    have hS7R1 := hRelBody.2.2.1.2 (v2Sort6Bound_instPure fvs true
      (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; trivial) 0 h6Tail)
    exact ilet_mkPiLetPure_sort7 r1E fvs decls (r1E.abstractPure 0 fvs)
      (fun d hd => by obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd; exact hDomS7 b hb)
      (v2Sort7Type_abstractPure fvs r1E 0 hS7R1)
  have hSuppRes : v2FVarSuppRel fvSt (v2IletRebuild bs tailE) resE := by
    intro S hclS hIn id hid
    let S' : LkName → Prop := fun x => S x ∨ x ∈ fids
    have hclS' : v2FVarSuppClosed fvSt S' := by
      refine ⟨fun x tyE hx hSx j hj => ?_, fun x tyE valE hx hSx => ?_⟩
      · rcases hSx with hS | hMem
        · exact Or.inl (hclS.1 x tyE hx hS j hj)
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hMem
          have hEq := hStore b hb; rw [hx] at hEq; cases hEq
      · rcases hSx with hS | hMem
        · exact ⟨fun j hj => Or.inl ((hclS.2 x tyE valE hx hS).1 j hj),
            fun j hj => Or.inl ((hclS.2 x tyE valE hx hS).2 j hj)⟩
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hMem
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
          have hEq := hStore bs[k] (List.getElem_mem hk)
          rw [hx] at hEq; injection hEq with hEq1; injection hEq1 with hEqT hEqV
          subst hEqT; subst hEqV
          refine ⟨fun j hj => ?_, fun j hj => ?_⟩
          · rw [hTyInst k hk] at hj
            rcases v2LkExprHasFVar_instPure _ true _ 0 hj with hRaw | ⟨a, ha, hai⟩
            · exact Or.inl (hIn j ((v2Ilet_hasFVar_rebuild bs tailE).mpr
                (Or.inl ⟨bs[k], List.getElem_mem hk, Or.inl hRaw⟩)))
            · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take ha)
              dsimp only [v2LkExprHasFVar] at hai; subst hai
              exact Or.inr (List.mem_map.mpr ⟨y, hy, rfl⟩)
          · rw [hValInst k hk] at hj
            rcases v2LkExprHasFVar_instPure _ true _ 0 hj with hRaw | ⟨a, ha, hai⟩
            · exact Or.inl (hIn j ((v2Ilet_hasFVar_rebuild bs tailE).mpr
                (Or.inl ⟨bs[k], List.getElem_mem hk, Or.inr hRaw⟩)))
            · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take ha)
              dsimp only [v2LkExprHasFVar] at hai; subst hai
              exact Or.inr (List.mem_map.mpr ⟨y, hy, rfl⟩)
    have hInBody : ∀ j, v2LkExprHasFVar j (tailE.instantiatePure 0 fvs true) → S' j := by
      intro j hj
      rcases v2LkExprHasFVar_instPure fvs true tailE 0 hj with ht | ⟨a, ha, haj⟩
      · exact Or.inl (hIn j ((v2Ilet_hasFVar_rebuild bs tailE).mpr (Or.inr ht)))
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
        dsimp only [v2LkExprHasFVar] at haj; subst haj
        exact Or.inr (List.mem_map.mpr ⟨y, hy, rfl⟩)
    dsimp only [resE] at hid; rw [hfvsEq] at hid
    rcases ilet_mkPiLetPure_hasFVar r1E fids decls (r1E.abstractPure 0 (fids.map LkExpr.fvar))
        (by simp [decls, fids]) hid with ⟨j, hj, hdj, hnotj⟩ | hacc
    · have hjB : j < bs.length := by simpa [decls] using hj
      rcases (by simpa [decls] using hdj :
          v2LkExprHasFVar id bs[j].2.2.2.1 ∨ v2LkExprHasFVar id bs[j].2.2.2.2.2.1) with hT | hV
      · rw [hTyInst j hjB] at hT
        rcases v2LkExprHasFVar_instPure _ true _ 0 hT with hRaw | ⟨a, ha, hai⟩
        · exact hIn id ((v2Ilet_hasFVar_rebuild bs tailE).mpr
            (Or.inl ⟨bs[j], List.getElem_mem hjB, Or.inl hRaw⟩))
        · have ha' : a ∈ (fids.take j).map LkExpr.fvar := by
            rw [List.map_take, ← hfvsEq]; exact ha
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha'
          dsimp only [v2LkExprHasFVar] at hai; subst hai
          have hlenEq : fids.length - (decls.length - j) = j := by simp [fids, decls]; omega
          rw [hlenEq] at hnotj; exact absurd hy hnotj
      · rw [hValInst j hjB] at hV
        rcases v2LkExprHasFVar_instPure _ true _ 0 hV with hRaw | ⟨a, ha, hai⟩
        · exact hIn id ((v2Ilet_hasFVar_rebuild bs tailE).mpr
            (Or.inl ⟨bs[j], List.getElem_mem hjB, Or.inr hRaw⟩))
        · have ha' : a ∈ (fids.take j).map LkExpr.fvar := by
            rw [List.map_take, ← hfvsEq]; exact ha
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha'
          dsimp only [v2LkExprHasFVar] at hai; subst hai
          have hlenEq : fids.length - (decls.length - j) = j := by simp [fids, decls]; omega
          rw [hlenEq] at hnotj; exact absurd hy hnotj
    · obtain ⟨hr1Fv, hnotAll⟩ := v2LkExprHasFVar_abstractPure fids r1E 0 hacc
      exact (hRelBody.2.2.2.1 S' hclS' hInBody id hr1Fv).resolve_right hnotAll
  refine ⟨hNoRes, hLcRes, ⟨hS7Or, hS6To7⟩, hSuppRes,
    fun hio1 uE hEq => ?_, fun hio0 => ?_, fun hio1 => ?_⟩
  · cases bs with
    | nil =>
      simp only [v2IletRebuild] at hEq
      have hEq' :
          tailE.instantiatePure 0
            (List.map (fun (x : LetBItem) => LkExpr.fvar x.1) []) true = .sort uE := by
        rw [List.map_nil, UnivTcInferCoreWpBase2.lkExpr_instantiatePure_nil]; exact hEq
      have hR := hRelBody.2.2.2.2.1 hio1 uE hEq'
      simp only [List.map_nil, lkMkPiLetPure]
      unfold LkExpr.abstractPure; simp only [List.isEmpty_nil, ↓reduceIte]; exact hR
    | cons _ _ => simp [v2IletRebuild] at hEq
  · subst hio0
    have hS7Res := ilet_mkPiLetPure_sort7 r1E fvs decls (r1E.abstractPure 0 fvs)
      (fun d hd => by obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd; exact hDomS7 b hb)
      (v2Sort7Type_abstractPure fvs r1E 0 (hRelBody.2.2.2.2.2.1 rfl).1)
    have hBuild := ilet_mkPiLetPure_ioFalse_build G hvPos hLkNi hnd hFresh hTyInst hValInst
      hDomBvr hDomLc hStore hBvrTail (hDomRels rfl) hRelBody
    refine ⟨hS7Res, fun hnf0 => ?_, fun Δ0 hwf0 hcp0 hfv0 => ?_,
      fun Δ0 e0' hwf0 hcp0 htr0 => ?_⟩
    · obtain ⟨tyVs, valVs, tail', _, _, htl, hvl, hDoms, htrT, hcbT, _, _, _, _, _⟩ :=
        hBuild .empty .nil v2CtxCompatCastB_empty
          (fun _ _ _ hmem => by cases hmem)
          (fun _ hid => False.elim (v2LkExprHasFVar_noFVar_false hnf0 hid))
      exact ⟨tail',
        (ilet_trExprS_rebuild_iff bs tailE .empty _).mpr
          ⟨tyVs, valVs, htl, hvl, (fun j hj => let h := hDoms j hj;
            ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩), htrT⟩,
        (ilet_trExprCastB_rebuild_iff bs tailE .empty _).mpr
          ⟨tyVs, valVs, htl, hvl, (fun j hj => let h := hDoms j hj;
            ⟨h.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩), hcbT⟩⟩
    · by_cases hnf0 : lkExprNoFVar (v2IletRebuild bs tailE) = true
      · obtain ⟨tyVs, valVs, tail', _, _, htl, hvl, hDoms, htrT, hcbT, _, _, _, _, _⟩ :=
          hBuild .empty .nil v2CtxCompatCastB_empty
            (fun _ _ _ hmem => by cases hmem)
            (fun _ hid => False.elim (v2LkExprHasFVar_noFVar_false hnf0 hid))
        exact ⟨tail',
          v2Tc4_trExprS_of_noFVar_empty hcl ((ilet_trExprS_rebuild_iff bs tailE .empty _).mpr
            ⟨tyVs, valVs, htl, hvl, (fun j hj => let h := hDoms j hj;
              ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩), htrT⟩),
          v2TrCastB_of_noFVar_empty hcl hNoE0 ((ilet_trExprCastB_rebuild_iff bs tailE .empty _).mpr
            ⟨tyVs, valVs, htl, hvl, (fun j hj => let h := hDoms j hj;
              ⟨h.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩), hcbT⟩)⟩
      · obtain ⟨S, hclS, hInS, hNotBs⟩ := hSuppB
        let Δc := v2VLCtxKeepSupp S Δ0
        obtain ⟨tyVs, valVs, tail', _, _, htl, hvl, hDoms, htrT, hcbT, _, _, _, _, _⟩ :=
          hBuild Δc (by rwa [v2VLCtxKeepSupp_toVCtx])
            (v2VLCtxKeepSupp_v2Compat hLkNi hclS (hcp0 (Bool.eq_false_iff.mpr hnf0)))
            (fun b hb => v2VLCtxKeepSupp_fresh S Δ0 (hNotBs b hb))
            (fun id hid => by
              rw [v2VLCtxKeepSupp_lookupFVar, ite_eq_left (hInS id hid)]; exact hfv0 id hid)
        exact ⟨tail',
          (v2VLCtxKeepSupp_trExprS_iff hInS).mp ((ilet_trExprS_rebuild_iff bs tailE Δc _).mpr
            ⟨tyVs, valVs, htl, hvl, (fun j hj => let h := hDoms j hj;
              ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩), htrT⟩),
          (v2VLCtxKeepSupp_trCastB_iff hInS).mp ((ilet_trExprCastB_rebuild_iff bs tailE Δc _).mpr
            ⟨tyVs, valVs, htl, hvl, (fun j hj => let h := hDoms j hj;
              ⟨h.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩), hcbT⟩)⟩
    · have hDet : ∀ (Δ_b : VLCtx),
          CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ_b.toVCtx →
          v2CtxCompatCastB bud env lkenv lps v fvSt Δ_b →
          (∀ b ∈ bs, UnivTcDefEqStructWpBase.vLCtxFreshFVar Δ_b b.1) →
          TrExprS env lkenv lps Δ_b (v2IletRebuild bs tailE) e0' →
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ_b
            (v2IletRebuild bs tailE) e0' ∧
          ∃ r' u, TrExprS env lkenv lps Δ_b resE r' ∧
            TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
              Δ_b resE r' ∧
            u.WF lps.length ∧ u.eval v ≤ 8 ∧
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              lps.length v Δ_b.toVCtx e0' r' ∧
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              lps.length v Δ_b.toVCtx r' (.sort u) := by
        intro Δ_b hwfB hcpB hFrB htrB
        obtain ⟨tyVs, valVs, tail', r1', uR, htl, hvl, hDoms, htrT, hcbT, htrR1, hcbR1,
            huRLe, hBodyT, hR1S⟩ :=
          hBuild Δ_b hwfB hcpB hFrB (v2TrExprS_hasFVar_lookup hNoE0 htrB)
        have heEq : e0' = tail' := v2TrExprS_det_of_nonInd hLkNi htrB
          ((ilet_trExprS_rebuild_iff bs tailE Δ_b _).mpr
            ⟨tyVs, valVs, htl, hvl, (fun j hj => let h := hDoms j hj;
              ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩), htrT⟩)
        subst e0'
        have hcbE0 : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
            Δ_b (v2IletRebuild bs tailE) tail' :=
          (ilet_trExprCastB_rebuild_iff bs tailE Δ_b _).mpr
            ⟨tyVs, valVs, htl, hvl, (fun j hj => let h := hDoms j hj;
              ⟨h.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩), hcbT⟩
        have htrRes := ilet_foldTr hnd hDomLc hRelBody.2.1 Δ_b tyVs valVs r1' htl hvl
          (fun j hj => by
            have h := hDoms j hj
            simpa [List.take_zipWith, List.zip] using
              ⟨h.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩) htrR1
        have hcbRes := ilet_foldTrCastB hnd hDomLc hRelBody.2.1 Δ_b tyVs valVs r1' htl hvl
          (fun j hj => by
            have h := hDoms j hj
            simpa [List.take_zipWith, List.zip] using
              ⟨h.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩) hcbR1
        exact ⟨hcbE0, r1', uR, htrRes, hcbRes,
          v2Tc4_isDefEqCastB_levelWF_type hwfB hR1S, huRLe, hBodyT, hR1S⟩
      by_cases hnf0 : lkExprNoFVar (v2IletRebuild bs tailE) = true
      · have hFrA : ∀ b ∈ bs, UnivTcDefEqStructWpBase.vLCtxFreshFVar (v2VLCtxAnon Δ0) b.1 :=
          fun _ _ entry hmem => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmem; simp
        obtain ⟨hcbE0A, r', u, htrResA, hcbResA, huWf, huLe, hT1, hS1⟩ :=
          hDet (v2VLCtxAnon Δ0) (by rwa [v2VLCtxAnon_toVCtx]) (v2CtxCompatCastB_anon Δ0) hFrA
            ((v2TrExprS_noFVar_anon_iff hNoE0 hnf0).mpr htr0)
        rw [v2VLCtxAnon_toVCtx] at hT1 hS1
        exact ⟨(v2TrCastB_noFVar_anon_iff hNoE0 hnf0).mp hcbE0A, r', u,
          (v2TrExprS_noFVar_anon_iff hNoRes (v2FVarSuppRel_noFVar hSuppRes hnf0)).mp htrResA,
          (v2TrCastB_noFVar_anon_iff hNoRes (v2FVarSuppRel_noFVar hSuppRes hnf0)).mp hcbResA,
          huWf, huLe, hT1, hS1⟩
      · obtain ⟨S, hclS, hInS, hNotBs⟩ := hSuppB
        let Δc := v2VLCtxKeepSupp S Δ0
        obtain ⟨hcbE0C, r', u, htrResC, hcbResC, huWf, huLe, hT1, hS1⟩ :=
          hDet Δc (by rwa [v2VLCtxKeepSupp_toVCtx])
            (v2VLCtxKeepSupp_v2Compat hLkNi hclS (hcp0 (Bool.eq_false_iff.mpr hnf0)))
            (fun b hb => v2VLCtxKeepSupp_fresh S Δ0 (hNotBs b hb))
            ((v2VLCtxKeepSupp_trExprS_iff hInS).mpr htr0)
        rw [v2VLCtxKeepSupp_toVCtx] at hT1 hS1
        exact ⟨(v2VLCtxKeepSupp_trCastB_iff hInS).mp hcbE0C, r', u,
          (v2VLCtxKeepSupp_trExprS_iff (hSuppRes S hclS hInS)).mp htrResC,
          (v2VLCtxKeepSupp_trCastB_iff (hSuppRes S hclS hInS)).mp hcbResC,
          huWf, huLe, hT1, hS1⟩
  · subst hio1; intro Δ0 e0' T0 hwf0 hcp0 htr0 hcb0 hT0
    have hBase := ilet_mkPiLetPure_ioTrue_base hLkNi hnd hFresh hTyInst hValInst hDomBvr hDomLc
      hStore hBvrTail hRelBody (e0' := e0') (T0 := T0)
    by_cases hnf0 : lkExprNoFVar (v2IletRebuild bs tailE) = true
    · have hFrA : ∀ b ∈ bs, UnivTcDefEqStructWpBase.vLCtxFreshFVar (v2VLCtxAnon Δ0) b.1 :=
        fun _ _ entry hmem => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmem; simp
      obtain ⟨r', r2, htrResA, hcbResA, hveqv, hT1, hG1⟩ :=
        hBase (v2VLCtxAnon Δ0) (by rwa [v2VLCtxAnon_toVCtx]) (v2CtxCompatCastB_anon Δ0) hFrA
          ((v2TrExprS_noFVar_anon_iff hNoE0 hnf0).mpr htr0)
          ((v2TrCastB_noFVar_anon_iff hNoE0 hnf0).mpr hcb0) (by rwa [v2VLCtxAnon_toVCtx])
      rw [v2VLCtxAnon_toVCtx] at hT1
      exact ⟨r', r2,
        (v2TrExprS_noFVar_anon_iff hNoRes (v2FVarSuppRel_noFVar hSuppRes hnf0)).mp htrResA,
        (v2TrCastB_noFVar_anon_iff hNoRes (v2FVarSuppRel_noFVar hSuppRes hnf0)).mp hcbResA,
        hveqv, hT1, fun hns =>
          let ⟨u, huLe, hS⟩ := hG1 hns; ⟨u, huLe, by rwa [v2VLCtxAnon_toVCtx] at hS⟩⟩
    · obtain ⟨S, hclS, hInS, hNotBs⟩ := hSuppB
      let Δc := v2VLCtxKeepSupp S Δ0
      obtain ⟨r', r2, htrResC, hcbResC, hveqv, hT1, hG1⟩ :=
        hBase Δc (by rwa [v2VLCtxKeepSupp_toVCtx])
          (v2VLCtxKeepSupp_v2Compat hLkNi hclS (hcp0 (Bool.eq_false_iff.mpr hnf0)))
          (fun b hb => v2VLCtxKeepSupp_fresh S Δ0 (hNotBs b hb))
          ((v2VLCtxKeepSupp_trExprS_iff hInS).mpr htr0)
          ((v2VLCtxKeepSupp_trCastB_iff hInS).mpr hcb0) (by rwa [v2VLCtxKeepSupp_toVCtx])
      rw [v2VLCtxKeepSupp_toVCtx] at hT1
      exact ⟨r', r2,
        (v2VLCtxKeepSupp_trExprS_iff (hSuppRes S hclS hInS)).mp htrResC,
        (v2VLCtxKeepSupp_trCastB_iff (hSuppRes S hclS hInS)).mp hcbResC,
        hveqv, hT1, fun hns =>
          let ⟨u, huLe, hS⟩ := hG1 hns; ⟨u, huLe, by rwa [v2VLCtxKeepSupp_toVCtx] at hS⟩⟩

end

#assert_std3 v2SfCtxCompat_pushLet_ldecl
#assert_std3 v2IletRebuild
#assert_std3 v2IletRebuild_snoc
#assert_std3 v2Ilet_hasFVar_rebuild
#assert_std3 v2Ilet_mkPiLetPure_bvr_le
#assert_std3 v2Ilet_mkPiLetPure_noLitProj
#assert_std3 v2Ilet_mkPiLetPure_sort
#assert_std3 v2Ilet_mkPiLetPure_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferLetMeta
