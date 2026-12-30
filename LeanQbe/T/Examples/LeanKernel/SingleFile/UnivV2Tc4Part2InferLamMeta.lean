/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2BindCastB
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Preds
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lctx2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Bind
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2WhnfMeta
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 18e-0: Shared Binder & Telescope Meta (`InferLamMeta`)
(`SingleFile/UnivV2Tc4Part2InferLamMeta`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Provides shared anonymous-`VLCtx`, `SfCtxCompatCastB`, `LkExprLevelsBound`, `lkAbstractScan`,
binder-context lookup, and pure multi-binder `lkMkPiLamPure` soundness lemmas reused across
`InferLam`, `InferPi`, and `InferLet`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferLamMeta

open Core.Spec Core.Name Core.Expr Core.ProofsTwoZone
open Env.Spec
open _root_.LeanQbe.T.Examples.LeanKernel.Spec
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.Model
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open UnivHeapDen hiding LkHeapDen
open UnivAlgExprWpInstCore (LkExprListLiveBvr)
open UnivTcFullCicBase (lkExprLC LkExprLevelsBound TcCastMeta)
open UnivTcCicUnifiedWpBase (SfCtxCompatCastB)
open UnivTcInferCastBWpBase (TrExprCastB trExprCastB_instantiateRev_fvars
  trExprCastB_abstract_fvars)
open UnivTcInferCoreWpBase (vLCtxToVCtx_append)
open UnivTcInferCoreWpDefs (lkMkPiLamPure)
open UnivTcInferCoreWpBase2 (vLCtxOfBinders vLCtxAnonOfBinders vLCtxToVCtx_ofBinders
  trExprS_instantiateRev_fvars trExprS_abstract_fvars lkExpr_instantiatePure_bvr_le
  lkExpr_abstractPure_bvr_le)
open UnivMetaCrNormGlue
open UnivMetaCrNormSound
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivGEnvIndBase (AmbientExt)
open UnivV2TcTriadCloseInv (lkExprNoFVar v2TcLkEnvNonIndBound8 vExprLevelEquiv)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData vExprLevelEquiv_refl)
open UnivV2Tc4DischargeMetaCr (V2NonIndGEnvState v2ni_get_model v2ni_ctxWfCastB_to_ctxWfB
  v2ni_castB_to_topB v2ni_isDefEqB_sem_type_inv_on)
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Preds
open UnivV2Tc4Part2Lctx2
open UnivV2Tc4Part2Bind
open UnivV2Tc4Part2Core
open UnivV2Tc4Part2WhnfMeta
open UnivV2Tc4Part2InferMeta
open UnivV2Tc4Part2BindCastB

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2InferLamMeta leaked arch imports: {arch.toList}"

/-! ## 1. Anonymous `VLCtx`, `SfCtxCompatCastB`, `LkExprLevelsBound`, & Binder Helpers -/

public section

theorem v2LevelsBound_lift {bud env lps v} :
    ∀ (e : LkExpr) (s d : Nat),
      LkExprLevelsBound (fun k => k ≤ 8) bud env lps v e →
      LkExprLevelsBound (fun k => k ≤ 8) bud env lps v (e.liftLooseBVarsPure s d) := by
  intro e; induction e with
  | bvar _ =>
    intro s d _; unfold LkExpr.liftLooseBVarsPure
    by_cases hd : d = 0
    · rw [ite_eq_left hd]; trivial
    · rw [ite_eq_right hd]; dsimp only; split <;> trivial
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro s d h; unfold LkExpr.liftLooseBVarsPure
    by_cases hd : d = 0
    · rw [ite_eq_left hd]; exact h
    · rw [ite_eq_right hd]; exact h
  | app _ _ ihf iha | lam _ _ _ _ ihf iha | forallE _ _ _ _ ihf iha =>
    intro s d h; unfold LkExpr.liftLooseBVarsPure
    by_cases hd : d = 0
    · rw [ite_eq_left hd]; exact h
    · rw [ite_eq_right hd]; exact ⟨ihf s d h.1, iha _ d h.2⟩
  | letE _ _ _ _ _ iht ihv ihb =>
    intro s d h; unfold LkExpr.liftLooseBVarsPure
    by_cases hd : d = 0
    · rw [ite_eq_left hd]; exact h
    · rw [ite_eq_right hd]; exact ⟨iht s d h.1, ihv s d h.2.1, ihb _ d h.2.2⟩
  | mdata _ _ ih | proj _ _ _ ih =>
    intro s d h; unfold LkExpr.liftLooseBVarsPure
    by_cases hd : d = 0
    · rw [ite_eq_left hd]; exact h
    · rw [ite_eq_right hd]; exact ih s d h

theorem v2LevelsBound_instPure {bud env lps v} (ss : List LkExpr) (rev : Bool)
    (hss : ∀ a ∈ ss, LkExprLevelsBound (fun k => k ≤ 8) bud env lps v a) :
    ∀ (e : LkExpr) (off : Nat),
      LkExprLevelsBound (fun k => k ≤ 8) bud env lps v e →
      LkExprLevelsBound (fun k => k ≤ 8) bud env lps v (e.instantiatePure off ss rev) := by
  intro e; induction e with
  | bvar i =>
    intro off _; unfold LkExpr.instantiatePure
    by_cases hemp : ss.isEmpty = true
    · rw [ite_eq_left hemp]; trivial
    · rw [ite_eq_right hemp]; dsimp only
      by_cases hlt : i < off
      · rw [ite_eq_left hlt]; trivial
      · rw [ite_eq_right hlt]
        by_cases hlt2 : i - off < ss.length
        · rw [ite_eq_left hlt2]
          cases hg : ss[if rev then ss.length - 1 - (i - off) else i - off]? with
          | none =>
            have hltI : (if rev then ss.length - 1 - (i - off) else i - off) < ss.length := by
              cases rev <;> simp <;> omega
            rw [List.getElem?_eq_getElem hltI] at hg; cases hg
          | some a =>
            simp only [List.getD, hg, Option.getD_some]
            by_cases hoff0 : off = 0
            · rw [ite_eq_left hoff0]; exact hss a (List.mem_of_getElem? hg)
            · rw [ite_eq_right hoff0]; exact v2LevelsBound_lift a 0 off (hss a (List.mem_of_getElem?
              hg))
        · rw [ite_eq_right hlt2]; trivial
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro off h; unfold LkExpr.instantiatePure
    by_cases hemp : ss.isEmpty = true
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]; exact h
  | app _ _ ihf iha | lam _ _ _ _ ihf iha | forallE _ _ _ _ ihf iha =>
    intro off h; unfold LkExpr.instantiatePure
    by_cases hemp : ss.isEmpty = true
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]; exact ⟨ihf off h.1, iha _ h.2⟩
  | letE _ _ _ _ _ iht ihv ihb =>
    intro off h; unfold LkExpr.instantiatePure
    by_cases hemp : ss.isEmpty = true
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]; exact ⟨iht off h.1, ihv off h.2.1, ihb _ h.2.2⟩
  | mdata _ _ ih | proj _ _ _ ih =>
    intro off h; unfold LkExpr.instantiatePure
    by_cases hemp : ss.isEmpty = true
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]; exact ih off h

theorem v2_noFVar_of_not_hasFVar {fid : LkName} :
    ∀ {e : LkExpr}, ¬ v2LkExprHasFVar fid e → UnivTcInferCoreWpBase2.lkExprNoFVar fid e := by
  intro e; induction e with
  | bvar _ | mvar _ | sort _ | const _ _ | lit _ => intro _; trivial
  | fvar id => intro h heq; subst heq; exact h rfl
  | app _ _ ihf iha | lam _ _ _ _ ihf iha | forallE _ _ _ _ ihf iha =>
    intro h; exact ⟨ihf fun h1 => h (Or.inl h1), iha fun h2 => h (Or.inr h2)⟩
  | letE _ _ _ _ _ iht ihv ihb =>
    intro h
    exact ⟨iht fun h1 => h (Or.inl h1), ihv fun h2 => h (Or.inr (Or.inl h2)),
      ihb fun h3 => h (Or.inr (Or.inr h3))⟩
  | mdata _ _ ih | proj _ _ _ ih => intro h; exact ih h

theorem v2_vExprLevelEquiv_foralls (domVs : List VExpr) {r1 r2 : VExpr}
    (h : vExprLevelEquiv r1 r2) :
    vExprLevelEquiv (VExpr.foralls domVs r1) (VExpr.foralls domVs r2) := by
  induction domVs with
  | nil => exact h
  | cons d _ ih => exact ⟨vExprLevelEquiv_refl d, ih⟩

end

private theorem v2_scan_none (off n : Nat) (id : LkName) :
    ∀ (xs : List (LkName × VLocalDecl)) (idx0 : Nat),
      (∀ p ∈ xs, p.1 ≠ id) →
      lkAbstractScan off n (.fvar id) (xs.map fun p => LkExpr.fvar p.1) idx0 = none
  | [], _, _ => rfl
  | q :: rest, idx0, hne => by
    simp only [List.map_cons, lkAbstractScan]
    rw [v2_scan_none off n id rest (idx0 + 1) (fun p hp => hne p (List.mem_cons_of_mem _ hp))]
    have hbf : (id == q.1) = false := beq_eq_false_iff_ne.mpr (Ne.symm (hne q List.mem_cons_self))
    simp [hbf]

private theorem v2_scan_mvar_none (off n : Nat) (id : LkName) :
    ∀ (xs : List (LkName × VLocalDecl)) (idx0 : Nat),
      lkAbstractScan off n (.mvar id) (xs.map fun p => LkExpr.fvar p.1) idx0 = none
  | [], _ => rfl
  | _ :: rest, idx0 => by
    simp only [List.map_cons, lkAbstractScan]
    rw [v2_scan_mvar_none off n id rest (idx0 + 1)]

private theorem v2_scan_getElem (off : Nat) :
    ∀ (xs : List (LkName × VLocalDecl)) (idx0 k0 : Nat),
      (xs.map Prod.fst).Nodup → (hk0 : k0 < xs.length) →
      lkAbstractScan off (idx0 + xs.length) (.fvar xs[k0].1)
        (xs.map fun p => LkExpr.fvar p.1) idx0 =
        some (off + (idx0 + xs.length) - (idx0 + k0) - 1)
  | [], _, _, _, h => nomatch h
  | q :: rest, idx0, k0, hnd, hk0 => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, lkAbstractScan]
    cases k0 with
    | zero =>
      simp only [List.getElem_cons_zero]
      have hNotR : ∀ p ∈ rest, p.1 ≠ q.1 := fun p hp hEq =>
        hnd.1 (hEq ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
      rw [v2_scan_none off _ q.1 rest (idx0 + 1) hNotR]
      simp [List.length_cons]
    | succ k1 =>
      simp only [List.getElem_cons_succ]
      have hk1 : k1 < rest.length := Nat.lt_of_succ_lt_succ hk0
      have hRec := v2_scan_getElem off rest (idx0 + 1) k1 hnd.2 hk1
      have hlen : (q :: rest).length = rest.length + 1 := rfl
      rw [hlen, show idx0 + (rest.length + 1) = idx0 + 1 + rest.length by omega, hRec]
      dsimp only; congr 1; omega

public section

theorem v2_absInv_instRev {bsV : List (LkName × VLocalDecl)}
    (hnd : (bsV.map Prod.fst).Nodup) :
    ∀ (x : LkExpr) (off : Nat),
      x.structLooseBVarRange ≤ off + bsV.length →
      (∀ p ∈ bsV, UnivTcInferCoreWpBase2.lkExprNoFVar p.1 x) →
      (x.instantiatePure off (bsV.map fun p => LkExpr.fvar p.1) true).abstractPure off
        (bsV.map fun p => LkExpr.fvar p.1) = x := by
  intro x; induction x with
  | bvar i =>
    intro off hb _
    by_cases hE : bsV = []
    · subst hE; simp [LkExpr.instantiatePure, LkExpr.abstractPure]
    · have hne : (bsV.map fun p => LkExpr.fvar p.1).isEmpty = false := by
        cases bsV with | nil => exact absurd rfl hE | cons _ _ => rfl
      unfold LkExpr.instantiatePure; rw [ite_eq_right (by rw [hne]; decide)]; dsimp only
      by_cases hlt : i < off
      · rw [ite_eq_left hlt]; unfold LkExpr.abstractPure; split <;> rfl
      · rw [ite_eq_right hlt]
        have hlt2 : i - off < (bsV.map fun p => LkExpr.fvar p.1).length := by
          simp [LkExpr.structLooseBVarRange] at hb; simp; omega
        rw [ite_eq_left hlt2]
        have hidxLt : bsV.length - 1 - (i - off) < bsV.length := by simp at hlt2; omega
        simp only [↓reduceIte, List.length_map, List.getD, List.getElem?_eq_getElem
          (by simp; omega :
          bsV.length - 1 - (i - off) < (bsV.map fun p => LkExpr.fvar p.1).length),
          List.getElem_map, Option.getD_some]
        have hLiftFv : (if off = 0 then LkExpr.fvar bsV[bsV.length - 1 - (i - off)].1
            else (LkExpr.fvar bsV[bsV.length - 1 - (i - off)].1).liftLooseBVarsPure 0 off) =
            .fvar bsV[bsV.length - 1 - (i - off)].1 := by
          by_cases h0 : off = 0
          · rw [ite_eq_left h0]
          · rw [ite_eq_right h0]; unfold LkExpr.liftLooseBVarsPure; rw [ite_eq_right h0]
        rw [hLiftFv]
        unfold LkExpr.abstractPure; rw [ite_eq_right (by rw [hne]; decide)]; dsimp only
        have hSc := v2_scan_getElem off bsV 0 (bsV.length - 1 - (i - off)) hnd hidxLt
        simp only [Nat.zero_add] at hSc
        simp only [LkExpr.structLooseBVarRange] at hb
        simp only [List.length_map] at hlt2
        rw [List.length_map, hSc]
        exact congrArg LkExpr.bvar (by omega)
  | fvar id =>
    intro off _ hfr
    unfold LkExpr.instantiatePure
    by_cases hE : (bsV.map fun p => LkExpr.fvar p.1).isEmpty = true
    · rw [ite_eq_left hE]; unfold LkExpr.abstractPure; rw [ite_eq_left hE]
    · rw [ite_eq_right hE]; unfold LkExpr.abstractPure; rw [ite_eq_right hE]
      dsimp only
      rw [v2_scan_none off _ id bsV 0 (fun p hp h => hfr p hp h.symm)]
  | mvar id =>
    intro off _ _
    unfold LkExpr.instantiatePure
    by_cases hE : (bsV.map fun p => LkExpr.fvar p.1).isEmpty = true
    · rw [ite_eq_left hE]; unfold LkExpr.abstractPure; rw [ite_eq_left hE]
    · rw [ite_eq_right hE]; unfold LkExpr.abstractPure; rw [ite_eq_right hE]
      dsimp only; rw [v2_scan_mvar_none]
  | sort _ | const _ _ | lit _ =>
    intro off _ _
    unfold LkExpr.instantiatePure
    by_cases hE : (bsV.map fun p => LkExpr.fvar p.1).isEmpty = true
    · rw [ite_eq_left hE]; unfold LkExpr.abstractPure; rw [ite_eq_left hE]
    · rw [ite_eq_right hE]; unfold LkExpr.abstractPure; rw [ite_eq_right hE]
  | app _ _ ihf iha | lam _ _ _ _ ihf iha | forallE _ _ _ _ ihf iha =>
    intro off hb hfr
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    unfold LkExpr.instantiatePure
    by_cases hE : (bsV.map fun p => LkExpr.fvar p.1).isEmpty = true
    · rw [ite_eq_left hE]; unfold LkExpr.abstractPure; rw [ite_eq_left hE]
    · rw [ite_eq_right hE]; unfold LkExpr.abstractPure; rw [ite_eq_right hE]
      dsimp only; congr 1
      · exact ihf off (by omega) (fun p hp => (hfr p hp).1)
      · exact iha _ (by omega) (fun p hp => (hfr p hp).2)
  | letE _ _ _ _ _ iht ihv ihb =>
    intro off hb hfr
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    unfold LkExpr.instantiatePure
    by_cases hE : (bsV.map fun p => LkExpr.fvar p.1).isEmpty = true
    · rw [ite_eq_left hE]; unfold LkExpr.abstractPure; rw [ite_eq_left hE]
    · rw [ite_eq_right hE]; unfold LkExpr.abstractPure; rw [ite_eq_right hE]
      dsimp only; congr 1
      · exact iht off (by omega) (fun p hp => (hfr p hp).1)
      · exact ihv off (by omega) (fun p hp => (hfr p hp).2.1)
      · exact ihb _ (by omega) (fun p hp => (hfr p hp).2.2)
  | mdata _ _ ih | proj _ _ _ ih =>
    intro off hb hfr
    unfold LkExpr.instantiatePure
    by_cases hE : (bsV.map fun p => LkExpr.fvar p.1).isEmpty = true
    · rw [ite_eq_left hE]; unfold LkExpr.abstractPure; rw [ite_eq_left hE]
    · rw [ite_eq_right hE]; unfold LkExpr.abstractPure; rw [ite_eq_right hE]
      dsimp only; congr 1; exact ih off hb hfr

theorem v2_noLitProj_of_instPure (ss : List LkExpr) :
    ∀ (x : LkExpr) (off : Nat),
      tcNoLitProjMData (x.instantiatePure off ss true) = true → tcNoLitProjMData x = true := by
  intro x; induction x with
  | bvar _ | fvar _ | sort _ | const _ _ => intro _ _; rfl
  | mvar _ | lit _ | mdata _ _ _ | proj _ _ _ _ =>
    intro off h; unfold LkExpr.instantiatePure at h
    by_cases hE : ss.isEmpty = true
    · rw [ite_eq_left hE] at h; exact h
    · rw [ite_eq_right hE] at h; simp [tcNoLitProjMData] at h
  | app _ _ ihf iha | lam _ _ _ _ ihf iha | forallE _ _ _ _ ihf iha =>
    intro off h; unfold LkExpr.instantiatePure at h
    by_cases hE : ss.isEmpty = true
    · rw [ite_eq_left hE] at h; exact h
    · rw [ite_eq_right hE] at h; simp only [tcNoLitProjMData, Bool.and_eq_true] at h ⊢
      exact ⟨ihf off h.1, iha _ h.2⟩
  | letE _ _ _ _ _ iht ihv ihb =>
    intro off h; unfold LkExpr.instantiatePure at h
    by_cases hE : ss.isEmpty = true
    · rw [ite_eq_left hE] at h; exact h
    · rw [ite_eq_right hE] at h; simp only [tcNoLitProjMData, Bool.and_eq_true] at h ⊢
      exact ⟨⟨iht off h.1.1, ihv off h.1.2⟩, ihb _ h.2⟩

theorem v2_lookupFVar_ofBinders_ne {Δ_b : VLCtx} {id : LkName}
    {bsV : List (LkName × VLocalDecl)}
    (hNotMem : ∀ p ∈ bsV, p.1 ≠ id) (hInB : Δ_b.lookupFVar id ≠ none) :
    (⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩ : VLCtx).lookupFVar id ≠ none := by
  have hSk : ∀ (es : List (LkName × VLocalDecl)), (∀ p ∈ es, p.1 ≠ id) →
      vLCtxLookupFVar (es.map (fun p => (some p.1, p.2)) ++ Δ_b.entries) id =
      Option.map (fun e0 => e0.liftN (vLCtxToVCtx (es.map fun p => (some p.1, p.2))).length 0)
        (vLCtxLookupFVar Δ_b.entries id) := by
    intro es; induction es with
    | nil =>
      intro _; simp only [List.map_nil, List.nil_append, vLCtxToVCtx, List.length_nil]
      cases vLCtxLookupFVar Δ_b.entries id <;> simp [VExpr.liftN_zero]
    | cons p rest ihE =>
      intro hn
      have hne : (p.1 == id) = false := beq_eq_false_iff_ne.mpr (hn p List.mem_cons_self)
      have ihr := ihE (fun q hq => hn q (List.mem_cons_of_mem _ hq))
      cases hd : p.2 with
      | vlam _ =>
        simp only [List.map_cons, List.cons_append, vLCtxLookupFVar, hd, hne,
          Bool.false_eq_true, ↓reduceIte, ihr, vLCtxToVCtx, List.length_cons, Option.map_map]
        cases vLCtxLookupFVar Δ_b.entries id with
        | none => rfl
        | some v0 =>
          simp only [Option.map_some, Function.comp_def]
          exact congrArg some (VExpr.liftN_liftN_add v0 _ 1 0 0 (Nat.le_refl _) (Nat.zero_le _))
      | vlet _ _ =>
        simp only [List.map_cons, List.cons_append, vLCtxLookupFVar, hd, hne,
          Bool.false_eq_true, ↓reduceIte, ihr, vLCtxToVCtx]
  have hSkM := hSk bsV.reverse (fun p hp => hNotMem p (List.mem_reverse.mp hp))
  simp only [VLCtx.lookupFVar, vLCtxOfBinders, hSkM]
  cases hluB : vLCtxLookupFVar Δ_b.entries id with
  | none => exact absurd (by simpa [VLCtx.lookupFVar] using hluB) hInB
  | some _ => simp

theorem v2_lookupFVar_ofBinders_mem {Δ_b : VLCtx} {bsV : List (LkName × VLocalDecl)}
    {p : LkName × VLocalDecl} (hp : p ∈ bsV) :
    (⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩ : VLCtx).lookupFVar p.1 ≠ none := by
  have hFind : ∀ (es : List (LkName × VLocalDecl)), p ∈ es →
      vLCtxLookupFVar (es.map (fun x => (some x.1, x.2)) ++ Δ_b.entries) p.1 ≠ none := by
    intro es; induction es with
    | nil => intro h; cases h
    | cons q rest ihF =>
      intro hm0
      rcases q with ⟨q1, q2⟩
      by_cases hqp : q1 = p.1
      · have hbt : (q1 == p.1) = true := beq_iff_eq.mpr hqp
        cases q2 <;> simp [vLCtxLookupFVar, hbt]
      · have hne : (q1 == p.1) = false := beq_eq_false_iff_ne.mpr hqp
        have hMemR : p ∈ rest := (List.mem_cons.mp hm0).resolve_left fun h => hqp (by rw [h])
        cases q2 <;> simp [vLCtxLookupFVar, hne, ihF hMemR]
  exact hFind bsV.reverse (List.mem_reverse.mpr hp)

theorem v2_vCtxAnonEq :
    ∀ (bsV : List (LkName × VLocalDecl)) (domVs : List VExpr) (Γ0 : List VExpr)
      (_hlen : bsV.length = domVs.length),
      (∀ (j : Nat) (hj : j < bsV.length), bsV[j].2 = .vlam (domVs[j]'(by omega))) →
      vLCtxToVCtx (vLCtxAnonOfBinders bsV) ++ Γ0 = domVs.reverse ++ Γ0
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | p :: rest, d :: restV, Γ0, hlen, hEq => by
    have hp : p.2 = .vlam d := hEq 0 (by simp)
    have hrec := v2_vCtxAnonEq rest restV (d :: Γ0) (by simp at hlen; exact hlen)
      (fun j hj => hEq (j + 1) (by simp; omega))
    simp only [vLCtxAnonOfBinders, List.reverse_cons, List.map_append, List.map_singleton,
      vLCtxToVCtx_append, vLCtxToVCtx, hp, List.append_assoc, List.singleton_append]
    exact hrec

theorem v2_liveBvr_of_fvars {H : LkHeapMap} :
    ∀ {fids : List LkName} {ps : List (BitVec 64)} (_hlen : ps.length = fids.length),
      (∀ (i : Nat) (hi : i < ps.length), LiveExprIn H ps[i] (.fvar (fids[i]'(by omega)))) →
      LkExprListLiveBvr H (fids.map LkExpr.fvar) ps
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | _ :: _, _ :: _, hlen, hrel =>
    ⟨hrel 0 (by simp),
     v2_liveBvr_of_fvars (by simp at hlen; exact hlen)
       fun i hi => hrel (i + 1) (by simp; omega)⟩

theorem v2_bs_mem_Δ {bsV : List (LkName × VLocalDecl)} {Δ0 : VLCtx} :
    ∀ (j : Nat) (hj : j < bsV.length),
      ∃ vd, (some bsV[j].1, vd) ∈ vLCtxOfBinders bsV ++ Δ0.entries := fun j hj =>
  ⟨bsV[j].2, List.mem_append_left _ (by
    unfold vLCtxOfBinders
    exact List.mem_map.mpr ⟨bsV[j], List.mem_reverse.mpr (List.getElem_mem hj), rfl⟩)⟩

/-! ## 2. Pure Telescope Soundness for `lkMkPiLamPure` -/

@[expose] def v2IlamRebuild :
    List (LkName × LkName × LkExpr × LkExpr × LkBinderInfo) → LkExpr → LkExpr
  | [], tail => tail
  | (_, bn, dRaw, _, bi) :: rest, tail => .lam bn dRaw (v2IlamRebuild rest tail) bi

theorem v2IlamRebuild_snoc (bs : List (LkName × LkName × LkExpr × LkExpr × LkBinderInfo))
    (x : LkName × LkName × LkExpr × LkExpr × LkBinderInfo) (tail : LkExpr) :
    v2IlamRebuild (bs ++ [x]) tail =
      v2IlamRebuild bs (.lam x.2.1 x.2.2.1 tail x.2.2.2.2) := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, v2IlamRebuild, ih]

theorem v2Ilam_mkPiLamPure_bvr_le (r1E : LkExpr) (fvs : List LkExpr) :
    ∀ (ds : List (LkName × LkExpr × LkBinderInfo)) (acc : LkExpr),
      ds.length ≤ fvs.length →
      (∀ d ∈ ds, d.2.1.structLooseBVarRange = 0) →
      acc.structLooseBVarRange ≤ fvs.length →
      (lkMkPiLamPure r1E fvs ds acc).structLooseBVarRange ≤ fvs.length - ds.length
  | [], _, _, _, hacc => by simpa [lkMkPiLamPure] using hacc
  | d :: rest, acc, hle, hds, hacc => by
    simp only [lkMkPiLamPure, LkExpr.structLooseBVarRange, Nat.max_le]
    have hrest := v2Ilam_mkPiLamPure_bvr_le r1E fvs rest acc (by simp at hle; omega)
      (fun x hx => hds x (List.mem_cons_of_mem _ hx)) hacc
    have hd0 := hds d List.mem_cons_self
    have hab := lkExpr_abstractPure_bvr_le (fvs := fvs.take (fvs.length - (rest.length + 1)))
      (e := d.2.1) (off := 0) (by rw [hd0]; exact Nat.zero_le _)
    simp only [List.length_take, Nat.zero_add, Nat.min_eq_left (Nat.sub_le _ _)] at hab
    simp only [List.length_cons] at hle ⊢
    constructor <;> omega

theorem v2Ilam_mkPiLamPure_noLitProj (r1E : LkExpr) (fvs : List LkExpr) :
    ∀ (ds : List (LkName × LkExpr × LkBinderInfo)) (acc : LkExpr),
      (∀ d ∈ ds, tcNoLitProjMData d.2.1 = true) →
      tcNoLitProjMData acc = true →
      tcNoLitProjMData (lkMkPiLamPure r1E fvs ds acc) = true
  | [], _, _, hacc => hacc
  | d :: rest, acc, hds, hacc => by
    simp only [lkMkPiLamPure, tcNoLitProjMData, Bool.and_eq_true]
    exact ⟨v2Tc4_noLitProjMData_abstractPure _ d.2.1 0 (hds d List.mem_cons_self),
      v2Ilam_mkPiLamPure_noLitProj r1E fvs rest acc
        (fun x hx => hds x (List.mem_cons_of_mem _ hx)) hacc⟩

theorem v2Ilam_hasFVar_rebuild {id : LkName} :
    ∀ (bs : List (LkName × LkName × LkExpr × LkExpr × LkBinderInfo)) (tail : LkExpr),
      v2LkExprHasFVar id (v2IlamRebuild bs tail) ↔
        (∃ b ∈ bs, v2LkExprHasFVar id b.2.2.1) ∨ v2LkExprHasFVar id tail
  | [], tail => by simp [v2IlamRebuild]
  | b :: rest, tail => by
    simp only [v2IlamRebuild, v2LkExprHasFVar, List.mem_cons]
    rw [v2Ilam_hasFVar_rebuild rest tail]
    exact ⟨fun h => by
        rcases h with hb | ⟨x, hx, hfx⟩ | ht
        · exact Or.inl ⟨b, Or.inl rfl, hb⟩
        · exact Or.inl ⟨x, Or.inr hx, hfx⟩
        · exact Or.inr ht,
      fun h => by
        rcases h with ⟨x, rfl | hx, hfx⟩ | ht
        · exact Or.inl hfx
        · exact Or.inr (Or.inl ⟨x, hx, hfx⟩)
        · exact Or.inr (Or.inr ht)⟩

end

private abbrev LamBItem := LkName × LkName × LkExpr × LkExpr × LkBinderInfo

private theorem ilam_mkPiLamPure_sort7 {lps v} (r1E : LkExpr) (fvs : List LkExpr) :
    ∀ (ds : List (LkName × LkExpr × LkBinderInfo)) (acc : LkExpr),
      (∀ d ∈ ds, v2Sort7Type lps v d.2.1) →
      v2Sort7Type lps v acc →
      v2Sort7Type lps v (lkMkPiLamPure r1E fvs ds acc)
  | [], _, _, hacc => hacc
  | d :: rest, acc, hds, hacc => by
    simp only [lkMkPiLamPure, v2Sort7Type]
    exact ⟨v2Sort7Type_abstractPure _ d.2.1 0 (hds d List.mem_cons_self),
      ilam_mkPiLamPure_sort7 r1E fvs rest acc
        (fun x hx => hds x (List.mem_cons_of_mem _ hx)) hacc⟩

private theorem ilam_mkPiLamPure_hasFVar {id : LkName} (r1E : LkExpr) (fids : List LkName) :
    ∀ (ds : List (LkName × LkExpr × LkBinderInfo)) (acc : LkExpr),
      ds.length ≤ fids.length →
      v2LkExprHasFVar id (lkMkPiLamPure r1E (fids.map LkExpr.fvar) ds acc) →
      (∃ (j : Nat) (hj : j < ds.length),
        v2LkExprHasFVar id ds[j].2.1 ∧ id ∉ fids.take (fids.length - (ds.length - j))) ∨
      v2LkExprHasFVar id acc
  | [], _, _, h => Or.inr h
  | d :: rest, acc, hle, h => by
    simp only [lkMkPiLamPure, v2LkExprHasFVar, List.length_map] at h
    rcases h with hd | hrest
    · rw [← List.map_take] at hd
      obtain ⟨hdFv, hnot⟩ := v2LkExprHasFVar_abstractPure _ d.2.1 0 hd
      exact Or.inl ⟨0, by simp, hdFv,
        by simpa using hnot⟩
    · rcases ilam_mkPiLamPure_hasFVar r1E fids rest acc (by simp at hle; omega) hrest with
        ⟨j, hj, hdj, hnotj⟩ | hacc
      · exact Or.inl ⟨j + 1, by simp; omega, hdj,
          by simpa [show rest.length + 1 - (j + 1) = rest.length - j by omega] using hnotj⟩
      · exact Or.inr hacc

private theorem ilam_trExprS_rebuild_iff {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} :
    ∀ (bs : List LamBItem) (tail : LkExpr) (Δ0 : VLCtx) (e' : VExpr),
      TrExprS env lkenv lps Δ0 (v2IlamRebuild bs tail) e' ↔
        ∃ (domVs : List VExpr) (tail' : VExpr) (_hlen : domVs.length = bs.length),
          e' = VExpr.lams domVs tail' ∧
          (∀ (j : Nat) (hj : j < bs.length),
            let pref := (bs.take j).zipWith (fun b d => (b.1, VLocalDecl.vlam d)) (domVs.take j)
            TrExprS env lkenv lps ⟨vLCtxAnonOfBinders pref ++ Δ0.entries⟩
              bs[j].2.2.1 (domVs[j]'(by omega))) ∧
          TrExprS env lkenv lps
            ⟨vLCtxAnonOfBinders (bs.zipWith (fun b d => (b.1, VLocalDecl.vlam d)) domVs) ++
              Δ0.entries⟩ tail tail' := by
  intro bs; induction bs with
  | nil =>
    intro tail Δ0 e'; constructor
    · intro h; exact ⟨[], e', rfl, rfl, (fun _ hj => by cases hj), h⟩
    · rintro ⟨domVs, tail', hlen, rfl, _, ht⟩
      have hNil : domVs = [] := List.eq_nil_of_length_eq_zero hlen
      subst hNil; exact ht
  | cons b rest ih =>
    intro tail Δ0 e'; simp only [v2IlamRebuild]
    constructor
    · intro h; cases h with
      | @lam _ _ _ _ _ d' body' htrD htrB =>
        obtain ⟨domVs, tail', hlen, rfl, hDoms, hTail⟩ :=
          (ih tail (Δ0.pushLam none d') body').mp htrB
        refine ⟨d' :: domVs, tail', by simp [hlen], rfl, fun j hj => ?_, ?_⟩
        · cases j with
          | zero => simpa [vLCtxAnonOfBinders] using htrD
          | succ j' =>
            have hj' : j' < rest.length := by simp at hj; omega
            simpa [vLCtxAnonOfBinders, VLCtx.pushLam, List.zipWith_cons_cons,
              List.reverse_cons, List.map_append, List.append_assoc] using hDoms j' hj'
        · simpa [vLCtxAnonOfBinders, VLCtx.pushLam, List.zipWith_cons_cons,
            List.reverse_cons, List.map_append, List.append_assoc] using hTail
    · rintro ⟨domVs, tail', hlen, rfl, hDoms, hTail⟩
      cases domVs with
      | nil => simp at hlen
      | cons d' restVs =>
        have htrD : TrExprS env lkenv lps Δ0 b.2.2.1 d' := by
          cases Δ0; have h0 := hDoms 0 (by simp)
          simp only [List.take_zero, List.zipWith_nil_left, vLCtxAnonOfBinders, List.reverse_nil,
            List.map_nil, List.nil_append, List.getElem_cons_zero] at h0; exact h0
        refine .lam htrD ((ih tail (Δ0.pushLam none d') (VExpr.lams restVs tail')).mpr
          ⟨restVs, tail', by simp at hlen; exact hlen, rfl, fun j hj => ?_, ?_⟩)
        · have hj1 := hDoms (j + 1) (by simp; omega)
          simp only [List.take_succ_cons, List.zipWith_cons_cons, vLCtxAnonOfBinders,
            List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
            List.singleton_append, List.getElem_cons_succ] at hj1
          simpa [vLCtxAnonOfBinders, VLCtx.pushLam] using hj1
        · simpa [vLCtxAnonOfBinders, VLCtx.pushLam, List.zipWith_cons_cons,
            List.reverse_cons, List.map_append, List.append_assoc] using hTail

private theorem ilam_trExprCastB_rebuild_iff {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} :
    ∀ (bs : List LamBItem) (tail : LkExpr) (Δ0 : VLCtx) (e' : VExpr),
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ0
        (v2IlamRebuild bs tail) e' ↔
        ∃ (domVs : List VExpr) (tail' : VExpr) (_hlen : domVs.length = bs.length),
          e' = VExpr.lams domVs tail' ∧
          (∀ (j : Nat) (hj : j < bs.length),
            let pref := (bs.take j).zipWith (fun b d => (b.1, VLocalDecl.vlam d)) (domVs.take j)
            TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
              ⟨vLCtxAnonOfBinders pref ++ Δ0.entries⟩ bs[j].2.2.1 (domVs[j]'(by omega))) ∧
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
            ⟨vLCtxAnonOfBinders (bs.zipWith (fun b d => (b.1, VLocalDecl.vlam d)) domVs) ++
              Δ0.entries⟩ tail tail' := by
  intro bs; induction bs with
  | nil =>
    intro tail Δ0 e'; constructor
    · intro h; exact ⟨[], e', rfl, rfl, (fun _ hj => by cases hj), h⟩
    · rintro ⟨domVs, tail', hlen, rfl, _, ht⟩
      have hNil : domVs = [] := List.eq_nil_of_length_eq_zero hlen
      subst hNil; exact ht
  | cons b rest ih =>
    intro tail Δ0 e'; simp only [v2IlamRebuild]
    constructor
    · intro h; cases h with
      | @lam _ _ _ _ _ d' body' htrD htrB =>
        obtain ⟨domVs, tail', hlen, rfl, hDoms, hTail⟩ :=
          (ih tail (Δ0.pushLam none d') body').mp htrB
        refine ⟨d' :: domVs, tail', by simp [hlen], rfl, fun j hj => ?_, ?_⟩
        · cases j with
          | zero => simpa [vLCtxAnonOfBinders] using htrD
          | succ j' =>
            have hj' : j' < rest.length := by simp at hj; omega
            simpa [vLCtxAnonOfBinders, VLCtx.pushLam, List.zipWith_cons_cons,
              List.reverse_cons, List.map_append, List.append_assoc] using hDoms j' hj'
        · simpa [vLCtxAnonOfBinders, VLCtx.pushLam, List.zipWith_cons_cons,
            List.reverse_cons, List.map_append, List.append_assoc] using hTail
    · rintro ⟨domVs, tail', hlen, rfl, hDoms, hTail⟩
      cases domVs with
      | nil => simp at hlen
      | cons d' restVs =>
        have htrD : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
            Δ0 b.2.2.1 d' := by
          cases Δ0; have h0 := hDoms 0 (by simp)
          simp only [List.take_zero, List.zipWith_nil_left, vLCtxAnonOfBinders, List.reverse_nil,
            List.map_nil, List.nil_append, List.getElem_cons_zero] at h0; exact h0
        refine .lam htrD ((ih tail (Δ0.pushLam none d') (VExpr.lams restVs tail')).mpr
          ⟨restVs, tail', by simp at hlen; exact hlen, rfl, fun j hj => ?_, ?_⟩)
        · have hj1 := hDoms (j + 1) (by simp; omega)
          simp only [List.take_succ_cons, List.zipWith_cons_cons, vLCtxAnonOfBinders,
            List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
            List.singleton_append, List.getElem_cons_succ] at hj1
          simpa [vLCtxAnonOfBinders, VLCtx.pushLam] using hj1
        · simpa [vLCtxAnonOfBinders, VLCtx.pushLam, List.zipWith_cons_cons,
            List.reverse_cons, List.map_append, List.append_assoc] using hTail

private theorem ilam_foldTyping {bud env} {lps : List LkName} {v} :
    ∀ (Γ0 : List VExpr) (domVs : List VExpr) (us : List VLevel)
      (tail' r1' : VExpr) (uR : VLevel) (_hlen : domVs.length = us.length),
      (∀ (j : Nat) (hj : j < domVs.length),
        (us[j]'(by omega)).eval v ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          ((domVs.take j).reverse ++ Γ0) (domVs[j]'hj) (.sort (us[j]'(by omega)))) →
      uR.eval v ≤ 8 →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        (domVs.reverse ++ Γ0) tail' r1' →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        (domVs.reverse ++ Γ0) r1' (.sort uR) →
      ∃ uAll : VLevel, uAll.eval v ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Γ0 (VExpr.lams domVs tail') (VExpr.foralls domVs r1') ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Γ0 (VExpr.foralls domVs r1') (.sort uAll)
  | Γ0, [], _, tail', r1', uR, _, _, huR, hT, hS =>
    ⟨uR, huR, by simpa [VExpr.lams, VExpr.foralls] using hT, by simpa [VExpr.foralls] using hS⟩
  | Γ0, d :: rest, [], _, _, _, hlen, _, _, _, _ => by simp at hlen
  | Γ0, d :: rest, u0 :: usR, tail', r1', uR, hlen, hDoms, huR, hT, hS => by
    have ⟨hu0Le, hdS⟩ := hDoms 0 (by simp)
    simp only [List.take_zero, List.reverse_nil, List.nil_append,
      List.getElem_cons_zero] at hu0Le hdS
    have hDomsR : ∀ (j : Nat) (hj : j < rest.length),
        (usR[j]'(by simp at hlen; omega)).eval v ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          ((rest.take j).reverse ++ (d :: Γ0)) (rest[j]'hj)
          (.sort (usR[j]'(by simp at hlen; omega))) := fun j hj => by
      have h1 := hDoms (j + 1) (by simp; omega)
      simpa only [List.take_succ_cons, List.getElem_cons_succ, List.reverse_cons, List.append_assoc,
        List.singleton_append] using h1
    obtain ⟨uRest, huRestLe, hRestT, hRestS⟩ := ilam_foldTyping (d :: Γ0) rest usR tail' r1' uR
      (by simp at hlen; exact hlen) hDomsR huR
      (by simpa [List.reverse_cons, List.append_assoc] using hT)
      (by simpa [List.reverse_cons, List.append_assoc] using hS)
    have huIMaxLe : (VLevel.imax u0 uRest).eval v ≤ 8 := by
      simp only [VLevel.eval, Nat.max_def]; split <;> (try split) <;> omega
    exact ⟨.imax u0 uRest, huIMaxLe, .lamDF hu0Le hdS hRestT, .forallEDF hu0Le huRestLe hdS hRestS⟩

private theorem ilam_foldTr {env lkenv lps} {bs : List LamBItem} {r1E : LkExpr}
    (hnd : (bs.map Prod.fst).Nodup)
    (hDomLc : ∀ b ∈ bs, lkExprLC b.2.2.2.1) (hr1Lc : lkExprLC r1E)
    (Δ0 : VLCtx) (domVs : List VExpr) (r1' : VExpr) (hlen : domVs.length = bs.length) :
    let fvs := bs.map fun x => LkExpr.fvar x.1
    let decls := bs.map fun x => (x.2.1, x.2.2.2.1, x.2.2.2.2)
    let bsV := bs.zipWith (fun b d => (b.1, VLocalDecl.vlam d)) domVs
    (∀ (j : Nat) (hj : j < bs.length),
      TrExprS env lkenv lps ⟨vLCtxOfBinders (bsV.take j) ++ Δ0.entries⟩
        bs[j].2.2.2.1 (domVs[j]'(by omega))) →
    TrExprS env lkenv lps ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ r1E r1' →
    TrExprS env lkenv lps Δ0 (lkMkPiLamPure r1E fvs decls (r1E.abstractPure 0 fvs))
      (VExpr.foralls domVs r1') := by
  intro fvs decls bsV hDomTr hR1Tr
  let fids := bs.map Prod.fst
  have hndV : (bsV.map Prod.fst).Nodup := by
    have : bsV.map Prod.fst = fids := by
      apply List.ext_getElem (by simp [bsV, fids, hlen]); intro i hi1 hi2; simp [bsV, fids]
    rw [this]; exact hnd
  have hfvsV : bsV.map (fun p => LkExpr.fvar p.1) = fvs := by
    apply List.ext_getElem (by simp [bsV, fvs, hlen]); intro i hi1 hi2; simp [bsV, fvs]
  have htrAbs0 : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders bsV ++ Δ0.entries⟩
      (r1E.abstractPure 0 fvs) r1' := by
    rw [← hfvsV]; exact trExprS_abstract_fvars hndV hr1Lc hR1Tr
  have hwalk : ∀ (k : Nat) (_hk : k ≤ bs.length),
      let idx := bs.length - k
      TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (bsV.take idx) ++ Δ0.entries⟩
        (lkMkPiLamPure r1E fvs (decls.drop idx) (r1E.abstractPure 0 fvs))
        (VExpr.foralls (domVs.drop idx) r1') := by
    intro k; induction k with
    | zero =>
      intro _
      have hDropD : decls.drop bs.length = [] := List.drop_of_length_le (by simp [decls])
      have hDropV : domVs.drop bs.length = [] := List.drop_of_length_le (by omega)
      have hTakeV : bsV.take bs.length = bsV := List.take_of_length_le (by simp [bsV, hlen])
      simpa [Nat.sub_zero, hDropD, hDropV, hTakeV, lkMkPiLamPure, VExpr.foralls] using htrAbs0
    | succ m ih =>
      intro hle
      have hlt : bs.length - (m + 1) < bs.length := by omega
      have hltD : bs.length - (m + 1) < decls.length := by simp [decls]; omega
      have hltV : bs.length - (m + 1) < domVs.length := by omega
      have hdropD : decls.drop (bs.length - (m + 1)) =
          decls[bs.length - (m + 1)]'hltD :: decls.drop (bs.length - m) := by
        rw [show bs.length - m = bs.length - (m + 1) + 1 by omega]
        exact List.drop_eq_getElem_cons hltD
      have hdropV : domVs.drop (bs.length - (m + 1)) =
          domVs[bs.length - (m + 1)]'hltV :: domVs.drop (bs.length - m) := by
        rw [show bs.length - m = bs.length - (m + 1) + 1 by omega]
        exact List.drop_eq_getElem_cons hltV
      have htakeV : bsV.take (bs.length - m) =
          bsV.take (bs.length - (m + 1)) ++ [(bs[bs.length - (m + 1)]'hlt |>.1,
            VLocalDecl.vlam (domVs[bs.length - (m + 1)]'hltV))] := by
        rw [show bs.length - m = bs.length - (m + 1) + 1 by omega,
          List.take_succ_eq_append_getElem (by simp [bsV, hlen]; omega)]
        simp [bsV]
      have htrNext := ih (by omega)
      let prefV := bsV.take (bs.length - (m + 1))
      have hndP : (prefV.map Prod.fst).Nodup := by
        have : prefV.map Prod.fst = fids.take (bs.length - (m + 1)) := by
          apply List.ext_getElem (by simp [prefV, bsV, fids, hlen]); intro i hi1 hi2
          simp [prefV, bsV, fids]
        rw [this]
        have hndF : fids.Nodup := hnd
        exact (List.nodup_append.mp (List.take_append_drop (bs.length - (m + 1)) fids ▸ hndF)).1
      have hfTake : prefV.map (fun p => LkExpr.fvar p.1) = fvs.take (bs.length - (m + 1)) := by
        apply List.ext_getElem (by simp [prefV, bsV, fvs, hlen]); intro i hi1 hi2
        simp [prefV, bsV, fvs]
      have htrDomA : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders prefV ++ Δ0.entries⟩
          ((bs[bs.length - (m + 1)]'hlt).2.2.2.1.abstractPure 0 (fvs.take (bs.length - (m + 1))))
          (domVs[bs.length - (m + 1)]'hltV) := by
        rw [← hfTake]
        exact trExprS_abstract_fvars hndP (hDomLc _ (List.getElem_mem hlt))
          (hDomTr (bs.length - (m + 1)) hlt)
      dsimp only; rw [hdropD, hdropV]; simp only [lkMkPiLamPure, VExpr.foralls, List.foldr_cons]
      have hLenDrop2 : fvs.length - ((decls.drop (bs.length - m)).length + 1) =
          bs.length - (m + 1) := by simp [fvs, decls]; omega
      rw [hLenDrop2]
      refine .forallE (by simpa [decls] using htrDomA) ?_
      simpa [VExpr.foralls, VLCtx.pushLam, prefV, htakeV, vLCtxAnonOfBinders, List.reverse_append,
        List.map_append, List.append_assoc] using htrNext
  simpa [Nat.sub_self, vLCtxAnonOfBinders] using hwalk bs.length (Nat.le_refl _)

private theorem ilam_foldTrCastB {bud env lkenv lps v} {bs : List LamBItem} {r1E : LkExpr}
    (hnd : (bs.map Prod.fst).Nodup)
    (hDomLc : ∀ b ∈ bs, lkExprLC b.2.2.2.1) (hr1Lc : lkExprLC r1E)
    (Δ0 : VLCtx) (domVs : List VExpr) (r1' : VExpr) (hlen : domVs.length = bs.length) :
    let fvs := bs.map fun x => LkExpr.fvar x.1
    let decls := bs.map fun x => (x.2.1, x.2.2.2.1, x.2.2.2.2)
    let bsV := bs.zipWith (fun b d => (b.1, VLocalDecl.vlam d)) domVs
    (∀ (j : Nat) (hj : j < bs.length),
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        ⟨vLCtxOfBinders (bsV.take j) ++ Δ0.entries⟩ bs[j].2.2.2.1 (domVs[j]'(by omega))) →
    TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
      ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ r1E r1' →
    TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ0
      (lkMkPiLamPure r1E fvs decls (r1E.abstractPure 0 fvs)) (VExpr.foralls domVs r1') := by
  intro fvs decls bsV hDomTr hR1Tr
  let fids := bs.map Prod.fst
  have hndV : (bsV.map Prod.fst).Nodup := by
    have : bsV.map Prod.fst = fids := by
      apply List.ext_getElem (by simp [bsV, fids, hlen]); intro i hi1 hi2; simp [bsV, fids]
    rw [this]; exact hnd
  have hfvsV : bsV.map (fun p => LkExpr.fvar p.1) = fvs := by
    apply List.ext_getElem (by simp [bsV, fvs, hlen]); intro i hi1 hi2; simp [bsV, fvs]
  have htrAbs0 : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
      ⟨vLCtxAnonOfBinders bsV ++ Δ0.entries⟩ (r1E.abstractPure 0 fvs) r1' := by
    rw [← hfvsV]; exact trExprCastB_abstract_fvars hndV hr1Lc hR1Tr
  have hwalk : ∀ (k : Nat) (_hk : k ≤ bs.length),
      let idx := bs.length - k
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        ⟨vLCtxAnonOfBinders (bsV.take idx) ++ Δ0.entries⟩
        (lkMkPiLamPure r1E fvs (decls.drop idx) (r1E.abstractPure 0 fvs))
        (VExpr.foralls (domVs.drop idx) r1') := by
    intro k; induction k with
    | zero =>
      intro _
      have hDropD : decls.drop bs.length = [] := List.drop_of_length_le (by simp [decls])
      have hDropV : domVs.drop bs.length = [] := List.drop_of_length_le (by omega)
      have hTakeV : bsV.take bs.length = bsV := List.take_of_length_le (by simp [bsV, hlen])
      simpa [Nat.sub_zero, hDropD, hDropV, hTakeV, lkMkPiLamPure, VExpr.foralls] using htrAbs0
    | succ m ih =>
      intro hle
      have hlt : bs.length - (m + 1) < bs.length := by omega
      have hltD : bs.length - (m + 1) < decls.length := by simp [decls]; omega
      have hltV : bs.length - (m + 1) < domVs.length := by omega
      have hdropD : decls.drop (bs.length - (m + 1)) =
          decls[bs.length - (m + 1)]'hltD :: decls.drop (bs.length - m) := by
        rw [show bs.length - m = bs.length - (m + 1) + 1 by omega]
        exact List.drop_eq_getElem_cons hltD
      have hdropV : domVs.drop (bs.length - (m + 1)) =
          domVs[bs.length - (m + 1)]'hltV :: domVs.drop (bs.length - m) := by
        rw [show bs.length - m = bs.length - (m + 1) + 1 by omega]
        exact List.drop_eq_getElem_cons hltV
      have htakeV : bsV.take (bs.length - m) =
          bsV.take (bs.length - (m + 1)) ++ [(bs[bs.length - (m + 1)]'hlt |>.1,
            VLocalDecl.vlam (domVs[bs.length - (m + 1)]'hltV))] := by
        rw [show bs.length - m = bs.length - (m + 1) + 1 by omega,
          List.take_succ_eq_append_getElem (by simp [bsV, hlen]; omega)]
        simp [bsV]
      have htrNext := ih (by omega)
      let prefV := bsV.take (bs.length - (m + 1))
      have hndP : (prefV.map Prod.fst).Nodup := by
        have : prefV.map Prod.fst = fids.take (bs.length - (m + 1)) := by
          apply List.ext_getElem (by simp [prefV, bsV, fids, hlen]); intro i hi1 hi2
          simp [prefV, bsV, fids]
        rw [this]
        have hndF : fids.Nodup := hnd
        exact (List.nodup_append.mp (List.take_append_drop (bs.length - (m + 1)) fids ▸ hndF)).1
      have hfTake : prefV.map (fun p => LkExpr.fvar p.1) = fvs.take (bs.length - (m + 1)) := by
        apply List.ext_getElem (by simp [prefV, bsV, fvs, hlen]); intro i hi1 hi2
        simp [prefV, bsV, fvs]
      have htrDomA : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
          ⟨vLCtxAnonOfBinders prefV ++ Δ0.entries⟩
          ((bs[bs.length - (m + 1)]'hlt).2.2.2.1.abstractPure 0 (fvs.take (bs.length - (m + 1))))
          (domVs[bs.length - (m + 1)]'hltV) := by
        rw [← hfTake]
        exact trExprCastB_abstract_fvars hndP (hDomLc _ (List.getElem_mem hlt))
          (hDomTr (bs.length - (m + 1)) hlt)
      dsimp only; rw [hdropD, hdropV]; simp only [lkMkPiLamPure, VExpr.foralls, List.foldr_cons]
      have hLenDrop2 : fvs.length - ((decls.drop (bs.length - m)).length + 1) =
          bs.length - (m + 1) := by simp [fvs, decls]; omega
      rw [hLenDrop2]
      refine .forallE (by simpa [decls] using htrDomA) ?_
      simpa [VExpr.foralls, VLCtx.pushLam, prefV, htakeV, vLCtxAnonOfBinders, List.reverse_append,
        List.map_append, List.append_assoc] using htrNext
  simpa [Nat.sub_self, vLCtxAnonOfBinders] using hwalk bs.length (Nat.le_refl _)

public section

/-- Any well-typed `.sort l` in `HasTypeCastB (fun u => u ≤ 8)` satisfies `l.eval v ≤ 7`! -/
theorem v2_hasTypeCastB_sort_le7 {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {l : VLevel} {T : VExpr}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hvPos : ∀ i < U, 1 ≤ v i)
    (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (h : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ (.sort l) T) :
    l.eval v ≤ 7 := by
  obtain ⟨M, hM⟩ := v2ni_get_model boundedHierarchy8 G U v hvPos
  have hwfB := v2ni_ctxWfCastB_to_ctxWfB boundedHierarchy8 G hvPos hM hwf
  obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB boundedHierarchy8 bud env U v G.1 hvPos hM hwfB
  obtain ⟨T1, h1, _⟩ := (v2ni_castB_to_topB boundedHierarchy8 G hvPos hM hwf h).hasTypeB_l
  have hAmb0 : AmbientExt bud env bud env :=
    ⟨⟨fun _ _ h => h, fun _ h => h⟩, G.1, fun _ _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  have hEq := (v2ni_isDefEqB_sem_type_inv_on boundedHierarchy8 G hAmb0 hvPos hM h1
    hS0.to_envRel).1.2.1 l rfl
  have hGT := (gEval_sound_sem_isDefEqB boundedHierarchy8 bud env U v G.1 hvPos hM h1
    hS0.to_envRel).2.1
  have hBs : (VLevel.succ l).eval v ≤ 8 := by
    cases T1 with
    | sort _ =>
      have hlEq := gSort_inj_lvl boundedHierarchy8 bud env U v hEq
      rw [← hlEq v]; exact hGT.2
    | forallE _ _ => exact False.elim (gPi_ne_gSort boundedHierarchy8 bud env U v _ _ (.succ l) hEq)
    | bvar _ | const _ _ | app _ _ | lam _ _ =>
      obtain ⟨u, _, hBu, hmem⟩ := hGT
      rw [hEq] at hmem
      obtain ⟨_, _, _, _, _, _, _, _, hEqG, _⟩ :=
        mem_gSortCar_isGTypeAt boundedHierarchy8 bud env U v hmem
      have hLvl : decLvlSet boundedHierarchy8
          (gLvl boundedHierarchy8 (gSort boundedHierarchy8 bud env U v (.succ l))) u := by
        rw [hEqG, gLvl_gType, decLvlSet_encLvlSet]; exact fun _ => rfl
      unfold gSort at hLvl; dsimp only at hLvl
      rw [gLvl_gType, decLvlSet_encLvlSet] at hLvl
      have hev : (VLevel.succ l).eval v + 1 = u.eval v := hLvl v
      exact boundedHierarchy8.inBound_down (by omega) hBu
  simp only [VLevel.eval] at hBs; omega

/-- Every locally-closed `v2Sort6Bound` term that is well-typed in `HasTypeCastB (fun u => u ≤ 8)`
has a well-sorted type `T : Sort u` with `u.eval v ≤ 8` (never `Sort 8 : Sort 9`!). -/
theorem v2_sort6_hasTypeCastB_wellSorted {bud env lkenv lps v fvSt}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) :
    ∀ {Δ : VLCtx} {e : LkExpr} {e' T : VExpr},
      CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx →
      SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v fvSt Δ →
      (∀ id, v2LkExprHasFVar id e → fvSt id ≠ none) →
      lkExprLC e → tcNoLitProjMData e = true → v2Sort6Bound lps v e →
      TrExprS env lkenv lps Δ e e' →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e' T →
      ∃ u : VLevel, u.eval v ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx T (.sort u) := by
  have hcoh := v2Tc4_trExprCohSub_of_nonInd (bud := bud) (env := env) (lps := lps) (v := v) hLkNi
  have hLookupSort : ∀ {Γ : List VExpr} {i : Nat} {A : VExpr},
      CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Γ →
      VLookup Γ i A →
      ∃ u : VLevel, u.eval v ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lps.length v Γ A (.sort u) := by
    intro Γ i A hwf hl
    induction hl with
    | @zero Γ0 B =>
      cases hwf with
      | cons _ huB hBS =>
        refine ⟨_, huB, ?_⟩
        simpa [HasTypeCastB, VExpr.liftN] using hBS.liftN G.1 (fun h => h.elim) (CtxLift.zero (Δ :=
          [B]) (Γ := Γ0) rfl)
    | @succ Γ0 B j A0 _ ih =>
      cases hwf with
      | cons hwf0 _ _ =>
        obtain ⟨u, huLe, hA0S⟩ := ih hwf0
        refine ⟨u, huLe, ?_⟩
        simpa [HasTypeCastB, VExpr.liftN] using hA0S.liftN G.1 (fun h => h.elim) (CtxLift.zero (Δ :=
          [B]) (Γ := Γ0) rfl)
  have hCompatLam : ∀ {Δ : VLCtx} {D : VExpr},
      SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v fvSt Δ →
      SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v fvSt
        (Δ.pushLam none D) := by
    intro Δ D hcp id d e0 hd hlu
    simp only [VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar] at hlu
    cases h0 : vLCtxLookupFVar Δ.entries id with
    | none => rw [h0] at hlu; cases hlu
    | some ep =>
      rw [h0] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
      have hc := hcp id d ep hd (by simp [VLCtx.lookupFVar, h0])
      have hL := CtxLift.zero (Δ := [D]) (Γ := Δ.toVCtx) rfl
      cases d with
      | cdecl _ =>
        obtain ⟨hlc0, _, ty', u0, htr0, he0, hu0Le, hS0⟩ := hc
        exact ⟨hlc0, hcoh _ _, ty'.liftN 1 0, u0,
          UnivTcDefEqStructWpBase.trExprS_pushLam_of_lc G.1 hlc0 (fun _ h => by cases h) htr0,
          he0.liftN G.1 (fun h => h.elim) hL, hu0Le,
          by simpa [HasTypeCastB, VLCtx.pushLam, VLCtx.toVCtx, vLCtxToVCtx, VExpr.liftN] using
            hS0.liftN G.1 (fun h => h.elim) hL⟩
      | ldecl _ _ =>
        obtain ⟨h1, h2, _, _, ty', val', u0, htrT, htrV, he0, hu0Le, hS0, hEq0⟩ := hc
        exact ⟨h1, h2, hcoh _ _, hcoh _ _, ty'.liftN 1 0, val'.liftN 1 0, u0,
          UnivTcDefEqStructWpBase.trExprS_pushLam_of_lc G.1 h1 (fun _ h => by cases h) htrT,
          UnivTcDefEqStructWpBase.trExprS_pushLam_of_lc G.1 h2 (fun _ h => by cases h) htrV,
          he0.liftN G.1 (fun h => h.elim) hL, hu0Le,
          by simpa [HasTypeCastB, VLCtx.pushLam, VLCtx.toVCtx, vLCtxToVCtx, VExpr.liftN] using
            hS0.liftN G.1 (fun h => h.elim) hL,
          hEq0.liftN G.1 (fun h => h.elim) hL⟩
  have hTrPushLet : ∀ {Δ : VLCtx} {ty' val' : VExpr} {x : LkExpr} {x' : VExpr},
      lkExprLC x → TrExprS env lkenv lps Δ x x' →
      TrExprS env lkenv lps (Δ.pushLet none ty' val') x x' := by
    have hRec : ∀ {esMid esTail : List (Option LkName × VLocalDecl)} {ty' val' : VExpr}
        {x : LkExpr} {x' : VExpr},
        x.structLooseBVarRange ≤ esMid.length →
        TrExprS env lkenv lps ⟨esMid ++ esTail⟩ x x' →
        TrExprS env lkenv lps ⟨esMid ++ (none, .vlet ty' val') :: esTail⟩ x x' := by
      intro esMid esTail ty' val' x x' hb htr
      generalize hΔ : (⟨esMid ++ esTail⟩ : VLCtx) = Δ0 at htr
      induction htr generalizing esMid with
      | @bvar _ i _ hlu =>
        subst hΔ; simp only [LkExpr.structLooseBVarRange] at hb
        have hEq : vLCtxLookupBVar (esMid ++ (none, .vlet ty' val') :: esTail) i =
            vLCtxLookupBVar (esMid ++ esTail) i := by
          clear hlu; induction esMid generalizing i with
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
      | @fvar _ fid _ hlu =>
        subst hΔ
        have hEq : vLCtxLookupFVar (esMid ++ (none, .vlet ty' val') :: esTail) fid =
            vLCtxLookupFVar (esMid ++ esTail) fid := by
          clear hlu hb; induction esMid with
          | nil => rfl
          | cons p rest ih =>
            rcases p with ⟨o, d⟩; cases o with
            | none =>
              cases d with
              | vlam _ => simp only [List.cons_append, vLCtxLookupFVar]; exact congrArg _ ih
              | vlet _ _ => exact ih
            | some nm =>
              cases d with
              | vlam _ =>
                simp only [List.cons_append, vLCtxLookupFVar]
                by_cases hnm : (nm == fid) = true
                · rw [ite_eq_left hnm, ite_eq_left hnm]
                · rw [ite_eq_right hnm, ite_eq_right hnm]; exact congrArg _ ih
              | vlet _ _ =>
                simp only [List.cons_append, vLCtxLookupFVar]
                by_cases hnm : (nm == fid) = true
                · rw [ite_eq_left hnm, ite_eq_left hnm]
                · rw [ite_eq_right hnm, ite_eq_right hnm]; exact ih
        exact .fvar (by rw [VLCtx.lookupFVar, hEq]; exact hlu)
      | sort hu => exact .sort hu
      | const hus => exact .const hus
      | app _ _ ihf iha =>
        subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
        exact .app (ihf (by omega) rfl) (iha (by omega) rfl)
      | lam _ _ ihd ihb =>
        subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
        exact .lam (ihd (by omega) rfl) (ihb (esMid := (none, .vlam _) :: esMid)
          (by simp; omega) rfl)
      | forallE _ _ ihd ihb =>
        subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
        exact .forallE (ihd (by omega) rfl) (ihb (esMid := (none, .vlam _) :: esMid)
          (by simp; omega) rfl)
      | letE _ _ hty hval _ iht ihv ihb =>
        subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
        have hCtx : (⟨esMid ++ (none, .vlet ty' val') :: esTail⟩ : VLCtx).toVCtx =
            (⟨esMid ++ esTail⟩ : VLCtx).toVCtx := by
          simp [VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx]
        exact .letE (iht (by omega) rfl) (ihv (by omega) rfl) (hCtx.symm ▸ hty) (hCtx.symm ▸ hval)
          (ihb (esMid := (none, .vlet _ _) :: esMid) (by simp; omega) rfl)
      | lit => exact .lit
      | mdata _ ih => subst hΔ; exact .mdata (ih hb rfl)
      | proj _ heT hP ih =>
        subst hΔ
        have hCtx : (⟨esMid ++ (none, .vlet ty' val') :: esTail⟩ : VLCtx).toVCtx =
            (⟨esMid ++ esTail⟩ : VLCtx).toVCtx := by
          simp [VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx]
        exact .proj (ih hb rfl) (hCtx.symm ▸ heT) (hCtx.symm ▸ hP)
    intro Δ ty' val' x x' hlc htr
    exact hRec (esMid := []) (esTail := Δ.entries) (by simpa [lkExprLC] using hlc)
      (by cases Δ; exact htr)
  have hCompatLet : ∀ {Δ : VLCtx} {ty' val' : VExpr},
      SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v fvSt Δ →
      SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v fvSt
        (Δ.pushLet none ty' val') := by
    intro Δ ty' val' hcp id d e0 hd hlu
    simp only [VLCtx.pushLet, VLCtx.lookupFVar, vLCtxLookupFVar] at hlu
    have hc := hcp id d e0 hd (by simp [VLCtx.lookupFVar, hlu])
    cases d with
    | cdecl _ =>
      obtain ⟨hlc0, _, t0, u0, htr0, he0, hu0Le, hS0⟩ := hc
      exact ⟨hlc0, hcoh _ _, t0, u0, hTrPushLet hlc0 htr0, he0, hu0Le, hS0⟩
    | ldecl _ _ =>
      obtain ⟨h1, h2, _, _, t0, v0, u0, htrT, htrV, he0, hu0Le, hS0, hEq0⟩ := hc
      exact ⟨h1, h2, hcoh _ _, hcoh _ _, t0, v0, u0, hTrPushLet h1 htrT, hTrPushLet h2 htrV,
        he0, hu0Le, hS0, hEq0⟩
  have hConstSort : ∀ {Γ : List VExpr} {c : VName} {ls : List VLevel} {T : VExpr},
      (∀ l ∈ ls, l.WF lps.length) →
      CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Γ →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Γ (.const c ls) T →
      ∃ u : VLevel, u.eval v ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lps.length v Γ T (.sort u) := by
    intro Γ c ls T hw hwf hT
    obtain ⟨ci, hc, hl, hok⟩ := Spec.TcEnvMetaCastInv.isDefEqCastB_const_inv hConst hT
    obtain ⟨u, huLe, hTyEq⟩ := G.2.2.2.2.1 hvPos hc hl hl hw hw (VLevel.listEquiv_refl _) hok
    obtain ⟨w, _, hEqW, hTyB0⟩ := hTyEq.hasType_l
    have hwLe : w.eval v ≤ 8 := by rw [← hEqW v]; exact huLe
    have hTyC0 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v []
        (ci.type.instL ls) (.sort w) := UnivMetaCrNormTop.isDefEqB_to_isDefEqCastB hTyB0
    have hTyC : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Γ
        (ci.type.instL ls) (.sort w) := by
      have hw0 := hTyC0.liftN G.1 (fun h => h.elim) (CtxLift.zero (Δ := Γ) (Γ := []) rfl)
      rw [List.append_nil, VExpr.liftN_closed (VExpr.closedN_instL (G.1.1 c ci hc).2)] at hw0
      exact hw0
    have hCT : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Γ
        (.const c ls) (ci.type.instL ls) :=
      .constDF hc hl hl hw hw (VLevel.listEquiv_refl _) hok
    have hEq := v2Tc4_type_uniq_castB G hvPos hwf hCT hT hwLe hTyC
    exact ⟨w, hwLe, .trans (.symm hEq) hEq⟩
  have hAux : ∀ {esTail : List (Option LkName × VLocalDecl)} {Δ0 : VLCtx} {x : LkExpr} {x' : VExpr},
      TrExprS env lkenv lps Δ0 x x' →
      ∀ (esMid : List (Option LkName × VLocalDecl)) (T : VExpr),
      Δ0 = ⟨esMid ++ esTail⟩ →
      CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        (⟨esMid ++ esTail⟩ : VLCtx).toVCtx →
      SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v fvSt
        ⟨esMid ++ esTail⟩ →
      (∀ i v0, i < esMid.length → vLCtxLookupBVar (esMid ++ esTail) i = some v0 →
        ∀ T', HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          (⟨esMid ++ esTail⟩ : VLCtx).toVCtx v0 T' →
          ∃ u : VLevel, u.eval v ≤ 8 ∧
            HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              (⟨esMid ++ esTail⟩ : VLCtx).toVCtx T' (.sort u)) →
      (∀ id, v2LkExprHasFVar id x → fvSt id ≠ none) →
      x.structLooseBVarRange ≤ esMid.length → tcNoLitProjMData x = true → v2Sort6Bound lps v x →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        (⟨esMid ++ esTail⟩ : VLCtx).toVCtx x' T →
      ∃ u : VLevel, u.eval v ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          (⟨esMid ++ esTail⟩ : VLCtx).toVCtx T (.sort u) := by
    intro esTail Δ0 x x' htr
    induction htr with
    | @bvar _ i v0 hlu =>
      intro esMid T hΔ _ _ hBv _ hBvr _ _ hT
      subst hΔ; simp only [LkExpr.structLooseBVarRange] at hBvr
      exact hBv i v0 (by omega) hlu T hT
    | @fvar _ fid v0 hlu =>
      intro esMid T hΔ hwf hcp _ hFv _ _ _ hT
      subst hΔ; have hne := hFv fid rfl
      cases hfv : fvSt fid with
      | none => exact absurd hfv hne
      | some d =>
        have hc := hcp fid d v0 hfv hlu
        cases d with
        | cdecl _ =>
          obtain ⟨_, _, ty', u0, _, he0, hu0Le, hS0⟩ := hc
          have hEq := v2Tc4_type_uniq_castB G hvPos hwf he0 hT hu0Le hS0
          exact ⟨u0, hu0Le, .trans (.symm hEq) hEq⟩
        | ldecl _ _ =>
          obtain ⟨_, _, _, _, ty', _, u0, _, _, he0, hu0Le, hS0, _⟩ := hc
          have hEq := v2Tc4_type_uniq_castB G hvPos hwf he0 hT hu0Le hS0
          exact ⟨u0, hu0Le, .trans (.symm hEq) hEq⟩
    | @sort _ uE u' hu =>
      intro esMid T hΔ hwf _ _ _ _ _ hS6 hT
      subst hΔ
      have huLe6 : u'.eval v ≤ 6 := hS6 u' hu
      have huWf : u'.WF lps.length := Spec.lkLevelToVLevel_wf hu
      have hS1 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          (⟨esMid ++ esTail⟩ : VLCtx).toVCtx (.sort u') (.sort (.succ u')) :=
        .sortDF huWf huWf (fun _ => rfl) (by omega)
      have hS2 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          (⟨esMid ++ esTail⟩ : VLCtx).toVCtx (.sort (.succ u')) (.sort (.succ (.succ u'))) :=
        .sortDF huWf huWf (fun _ => rfl) (by simp only [VLevel.eval]; omega)
      have hEq := v2Tc4_type_uniq_castB G hvPos hwf hS1 hT (by simp only [VLevel.eval]; omega) hS2
      exact ⟨.succ (.succ u'), by simp only [VLevel.eval]; omega, .trans (.symm hEq) hEq⟩
    | const hus =>
      intro esMid T hΔ hwf _ _ _ _ _ _ hT
      subst hΔ; exact hConstSort (Spec.lkLevelsToVLevels_wf hus).2 hwf hT
    | app _ _ ihf _ =>
      intro esMid T hΔ hwf hcp hBv hFv hBvr hNo hS6 hT
      subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
      obtain ⟨A0, B0, hfT, haT⟩ := hmE.metaCast.app_inv hT
      obtain ⟨uPi, _, hPiS⟩ := ihf esMid _ rfl hwf hcp hBv (fun id h =>
        hFv id (Or.inl h)) (by omega) hNo.1 hS6.1 hfT
      obtain ⟨uA, huALe, hAS⟩ := hmE.metaCast.pi_inv hPiS
      obtain ⟨uB, huBLe, hBS⟩ := hmE.metaCast.pi_inv_cod hPiS
      have hBeta := IsDefEqCastB.beta huALe hAS hBS haT
      have hBInstS : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          (⟨esMid ++ esTail⟩ : VLCtx).toVCtx (B0.inst _ 0) (.sort uB) :=
        IsDefEqCastB.trans (.symm hBeta) hBeta
      have hEq := v2Tc4_type_uniq_castB G hvPos hwf (.appDF hfT haT) hT huBLe hBInstS
      exact ⟨uB, huBLe, .trans (.symm hEq) hEq⟩
    | @lam _ _ _ _ _ D body' _ _ _ ihb =>
      intro esMid T hΔ hwf hcp hBv hFv hBvr hNo hS6 hT
      subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
      obtain ⟨uD, B0, _, huDLe, hDS, hbB, hLamPi⟩ := v2Tc4_lam_inv G hvPos hwf hT
      have hwf1 : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          (⟨((none, .vlam D) :: esMid) ++ esTail⟩ : VLCtx).toVCtx := .cons hwf huDLe hDS
      have hBv1 : ∀ i v0, i < ((none, .vlam D) :: esMid).length →
          vLCtxLookupBVar (((none, .vlam D) :: esMid) ++ esTail) i = some v0 →
          ∀ T', HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            (⟨((none, .vlam D) :: esMid) ++ esTail⟩ : VLCtx).toVCtx v0 T' →
            ∃ u : VLevel, u.eval v ≤ 8 ∧
              HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
                (⟨((none, .vlam D) :: esMid) ++ esTail⟩ : VLCtx).toVCtx T' (.sort u) := by
        intro i v0 hi hlu T' hT'
        cases i with
        | zero =>
          simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at hlu; subst hlu
          obtain ⟨u, huLe, hAS⟩ := hLookupSort hwf1 .zero
          have hEq := v2Tc4_type_uniq_castB G hvPos hwf1 (.bvar .zero) hT' huLe hAS
          exact ⟨u, huLe, .trans (.symm hEq) hEq⟩
        | succ j =>
          simp only [List.cons_append, vLCtxLookupBVar] at hlu
          cases h0 : vLCtxLookupBVar (esMid ++ esTail) j with
          | none => rw [h0] at hlu; cases hlu
          | some w0 =>
            rw [h0] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
            have hL := CtxLift.zero (Δ := [D]) (Γ := (⟨esMid ++ esTail⟩ : VLCtx).toVCtx) rfl
            obtain ⟨T0, hT0⟩ := UnivV2Tc4DischargeMetaCr.v2ni_ctx_strengthen_castB
              boundedHierarchy8 G hvPos hwf1 hT'
            obtain ⟨u, huLe, hS0⟩ := hBv j w0
              (by simp only [List.length_cons] at hi; omega) h0 T0 hT0
            have hT0L := hT0.liftN G.1 (fun h => h.elim) hL
            have hS0L : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
              False) lps.length v
                (⟨((none, .vlam D) :: esMid) ++ esTail⟩ : VLCtx).toVCtx (T0.liftN 1 0) (.sort u)
                  := by
              simpa [HasTypeCastB, VLCtx.toVCtx, vLCtxToVCtx, VExpr.liftN] using
                hS0.liftN G.1 (fun h => h.elim) hL
            have hEq := v2Tc4_type_uniq_castB G hvPos hwf1 hT0L hT' huLe hS0L
            exact ⟨u, huLe, .trans (.symm hEq) hEq⟩
      obtain ⟨uB, huBLe, hBS⟩ := ihb ((none, .vlam D) :: esMid) B0 rfl hwf1 (hCompatLam hcp) hBv1
        (fun id h => hFv id (Or.inr h)) (by simp only [List.length_cons]; omega) hNo.2 hS6.2 hbB
      have hImLe : (VLevel.imax uD uB).eval v ≤ 8 := by
        simp only [VLevel.eval, Nat.max_def]; split <;> (try split) <;> omega
      have hPiS : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          (⟨esMid ++ esTail⟩ : VLCtx).toVCtx (.forallE D B0) (.sort (.imax uD uB)) :=
        .forallEDF huDLe huBLe hDS hBS
      have hEq := v2Tc4_type_uniq_castB G hvPos hwf hLamPi hT hImLe hPiS
      exact ⟨.imax uD uB, hImLe, .trans (.symm hEq) hEq⟩
    | @forallE _ _ _ _ _ D B' _ _ ihd ihb =>
      intro esMid T hΔ hwf hcp hBv hFv hBvr hNo hS6 hT
      subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
      obtain ⟨uD, huDLe, hDS⟩ := hmE.metaCast.pi_inv hT
      obtain ⟨uB, huBLe, hBS⟩ := hmE.metaCast.pi_inv_cod hT
      obtain ⟨u1, _, hSu1⟩ := ihd esMid _ rfl hwf hcp hBv (fun id h =>
        hFv id (Or.inl h)) (by omega) hNo.1 hS6.1 hDS
      have huD7 := v2_hasTypeCastB_sort_le7 G hvPos hwf hSu1
      have hwf1 : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          (⟨((none, .vlam D) :: esMid) ++ esTail⟩ : VLCtx).toVCtx := .cons hwf huDLe hDS
      have hBv1 : ∀ i v0, i < ((none, .vlam D) :: esMid).length →
          vLCtxLookupBVar (((none, .vlam D) :: esMid) ++ esTail) i = some v0 →
          ∀ T', HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            (⟨((none, .vlam D) :: esMid) ++ esTail⟩ : VLCtx).toVCtx v0 T' →
            ∃ u : VLevel, u.eval v ≤ 8 ∧
              HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
                (⟨((none, .vlam D) :: esMid) ++ esTail⟩ : VLCtx).toVCtx T' (.sort u) := by
        intro i v0 hi hlu T' hT'
        cases i with
        | zero =>
          simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at hlu; subst hlu
          obtain ⟨u, huLe, hAS⟩ := hLookupSort hwf1 .zero
          have hEq := v2Tc4_type_uniq_castB G hvPos hwf1 (.bvar .zero) hT' huLe hAS
          exact ⟨u, huLe, .trans (.symm hEq) hEq⟩
        | succ j =>
          simp only [List.cons_append, vLCtxLookupBVar] at hlu
          cases h0 : vLCtxLookupBVar (esMid ++ esTail) j with
          | none => rw [h0] at hlu; cases hlu
          | some w0 =>
            rw [h0] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
            have hL := CtxLift.zero (Δ := [D]) (Γ := (⟨esMid ++ esTail⟩ : VLCtx).toVCtx) rfl
            obtain ⟨T0, hT0⟩ := UnivV2Tc4DischargeMetaCr.v2ni_ctx_strengthen_castB
              boundedHierarchy8 G hvPos hwf1 hT'
            obtain ⟨u, huLe, hS0⟩ := hBv j w0
              (by simp only [List.length_cons] at hi; omega) h0 T0 hT0
            have hT0L := hT0.liftN G.1 (fun h => h.elim) hL
            have hS0L : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
              False) lps.length v
                (⟨((none, .vlam D) :: esMid) ++ esTail⟩ : VLCtx).toVCtx (T0.liftN 1 0) (.sort u)
                  := by
              simpa [HasTypeCastB, VLCtx.toVCtx, vLCtxToVCtx, VExpr.liftN] using
                hS0.liftN G.1 (fun h => h.elim) hL
            have hEq := v2Tc4_type_uniq_castB G hvPos hwf1 hT0L hT' huLe hS0L
            exact ⟨u, huLe, .trans (.symm hEq) hEq⟩
      obtain ⟨u2, _, hSu2⟩ := ihb ((none, .vlam D) :: esMid) _ rfl hwf1 (hCompatLam hcp) hBv1
        (fun id h => hFv id (Or.inr h)) (by simp only [List.length_cons]; omega) hNo.2 hS6.2 hBS
      have huB7 := v2_hasTypeCastB_sort_le7 G hvPos hwf1 hSu2
      have hIm7 : (VLevel.imax uD uB).eval v ≤ 7 := by
        simp only [VLevel.eval, Nat.max_def]; split <;> (try split) <;> omega
      have hPiS : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          (⟨esMid ++ esTail⟩ : VLCtx).toVCtx (.forallE D B') (.sort (.imax uD uB)) :=
        .forallEDF huDLe huBLe hDS hBS
      have hImWf : (VLevel.imax uD uB).WF lps.length :=
        ⟨v2Tc4_isDefEqCastB_levelWF_type hwf hDS, v2Tc4_isDefEqCastB_levelWF_type hwf1 hBS⟩
      have hSortIm : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          (⟨esMid ++ esTail⟩ : VLCtx).toVCtx (.sort (.imax uD uB)) (.sort (.succ (.imax uD uB))) :=
        .sortDF hImWf hImWf (fun _ => rfl) (by change (VLevel.imax uD uB).eval v + 1 ≤ 8; omega)
      have hEq := v2Tc4_type_uniq_castB G hvPos hwf hPiS hT
        (by change (VLevel.imax uD uB).eval v + 1 ≤ 8; omega) hSortIm
      exact ⟨.succ (.imax uD uB), by change (VLevel.imax uD uB).eval v + 1 ≤ 8; omega,
        .trans (.symm hEq) hEq⟩
    | @letE _ _ _ _ _ _ ty' val' _ _ _ _ _ _ _ iht ihv ihb =>
      intro esMid T hΔ hwf hcp hBv hFv hBvr hNo hS6 hT
      subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
      have hBv1 : ∀ i v0, i < ((none, .vlet ty' val') :: esMid).length →
          vLCtxLookupBVar (((none, .vlet ty' val') :: esMid) ++ esTail) i = some v0 →
          ∀ T', HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            (⟨((none, .vlet ty' val') :: esMid) ++ esTail⟩ : VLCtx).toVCtx v0 T' →
            ∃ u : VLevel, u.eval v ≤ 8 ∧
              HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
                (⟨((none, .vlet ty' val') :: esMid) ++ esTail⟩ : VLCtx).toVCtx T' (.sort u) := by
        intro i v0 hi hlu T' hT'
        cases i with
        | zero =>
          simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at hlu; subst hlu
          exact ihv esMid T' rfl hwf hcp hBv (fun id h =>
            hFv id (Or.inr (Or.inl h))) (by omega) hNo.1.2 hS6.2.1 hT'
        | succ j =>
          simp only [List.cons_append, vLCtxLookupBVar] at hlu
          exact hBv j v0 (by simp only [List.length_cons] at hi; omega) hlu T' hT'
      exact ihb ((none, .vlet ty' val') :: esMid) T rfl hwf (hCompatLet hcp) hBv1
        (fun id h => hFv id (Or.inr (Or.inr h)))
          (by simp only [List.length_cons]; omega) hNo.2 hS6.2.2 hT
    | lit | mdata _ | proj _ _ _ =>
      intro _ _ _ _ _ _ _ _ hNo; simp [tcNoLitProjMData] at hNo
  intro Δ e e' T hwf hcp hFv hlc hNo hS6 htr hT
  exact hAux (esTail := Δ.entries) htr [] T (by cases Δ; rfl) (by cases Δ; exact hwf)
    (by cases Δ; exact hcp) (fun _ _ hi => by cases hi) hFv (by simpa [lkExprLC] using hlc)
    hNo hS6 (by cases Δ; exact hT)

end

private theorem ilam_mkPiLamPure_io0 {bud env lkenv lps v fvSt}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hcl : env.Closed) (hvPos : ∀ i < lps.length, 1 ≤ v i) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    {bs : List LamBItem} {tailE r1E : LkExpr}
    (hnd : (bs.map Prod.fst).Nodup)
    (hFresh : ∀ b ∈ bs, ¬ v2LkExprHasFVar b.1 (v2IlamRebuild bs tailE))
    (hDomInst : ∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.2.1 = bs[j].2.2.1.instantiatePure 0 ((bs.map fun x => LkExpr.fvar x.1).take j) true)
    (hDomBvr : ∀ (j : Nat) (hj : j < bs.length), bs[j].2.2.1.structLooseBVarRange ≤ j)
    (hDomLc : ∀ b ∈ bs, lkExprLC b.2.2.2.1)
    (hStore : ∀ b ∈ bs, fvSt b.1 = some (.cdecl b.2.2.2.1))
    (hBvrTail : tailE.structLooseBVarRange ≤ bs.length)
    (hNoE0 : tcNoLitProjMData (v2IlamRebuild bs tailE) = true)
    (hNoRes : tcNoLitProjMData
      (lkMkPiLamPure r1E (bs.map fun x => LkExpr.fvar x.1)
        (bs.map fun x => (x.2.1, x.2.2.2.1, x.2.2.2.2))
        (r1E.abstractPure 0 (bs.map fun x => LkExpr.fvar x.1))) = true)
    (hS7Res : v2Sort7Type lps v
      (lkMkPiLamPure r1E (bs.map fun x => LkExpr.fvar x.1)
        (bs.map fun x => (x.2.1, x.2.2.2.1, x.2.2.2.2))
        (r1E.abstractPure 0 (bs.map fun x => LkExpr.fvar x.1))))
    (hSuppRes : v2FVarSuppRel fvSt (v2IlamRebuild bs tailE)
      (lkMkPiLamPure r1E (bs.map fun x => LkExpr.fvar x.1)
        (bs.map fun x => (x.2.1, x.2.2.2.1, x.2.2.2.2))
        (r1E.abstractPure 0 (bs.map fun x => LkExpr.fvar x.1))))
    (hSuppB : ∃ S, v2FVarSuppClosed fvSt S ∧
      (∀ id, v2LkExprHasFVar id (v2IlamRebuild bs tailE) → S id) ∧ ∀ b ∈ bs, ¬ S b.1)
    (hDomRels : ∀ (j : Nat) (hj : j < bs.length),
      ∃ dtE uE, v2SemInferRel bud env lkenv lps v fvSt false bs[j].2.2.2.1 dtE ∧
        v2SemWhnfRel bud env lkenv lps v fvSt dtE (.sort uE))
    (hRelBody : v2SemInferRel bud env lkenv lps v fvSt false
      (tailE.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) r1E) :
    let fvs := bs.map fun x => LkExpr.fvar x.1
    let decls := bs.map fun x => (x.2.1, x.2.2.2.1, x.2.2.2.2)
    let resE := lkMkPiLamPure r1E fvs decls (r1E.abstractPure 0 fvs)
    v2Sort7Type lps v resE ∧
    (lkExprNoFVar (v2IlamRebuild bs tailE) = true →
      ∃ e', TrExprS env lkenv lps .empty (v2IlamRebuild bs tailE) e' ∧
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v .empty
          (v2IlamRebuild bs tailE) e') ∧
    (∀ (Δ0 : VLCtx),
      CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ0.toVCtx →
      (lkExprNoFVar (v2IlamRebuild bs tailE) = false →
        v2CtxCompatCastB bud env lkenv lps v fvSt Δ0) →
      (∀ id, v2LkExprHasFVar id (v2IlamRebuild bs tailE) → Δ0.lookupFVar id ≠ none) →
      ∃ e', TrExprS env lkenv lps Δ0 (v2IlamRebuild bs tailE) e' ∧
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ0
          (v2IlamRebuild bs tailE) e') ∧
    (∀ (Δ0 : VLCtx) (e0' : VExpr),
      CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ0.toVCtx →
      (lkExprNoFVar (v2IlamRebuild bs tailE) = false →
        v2CtxCompatCastB bud env lkenv lps v fvSt Δ0) →
      TrExprS env lkenv lps Δ0 (v2IlamRebuild bs tailE) e0' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ0
        (v2IlamRebuild bs tailE) e0' ∧
      ∃ r' u, TrExprS env lkenv lps Δ0 resE r' ∧
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ0 resE r' ∧
        u.WF lps.length ∧ u.eval v ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ0.toVCtx e0' r' ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ0.toVCtx r' (.sort u)) := by
  let fids := bs.map Prod.fst
  let fvs := bs.map fun x => LkExpr.fvar x.1
  let decls := bs.map fun x => (x.2.1, x.2.2.2.1, x.2.2.2.2)
  let resE := lkMkPiLamPure r1E fvs decls (r1E.abstractPure 0 fvs)
  have hBuildIo0 : ∀ (Δ_b : VLCtx),
      CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ_b.toVCtx →
      v2CtxCompatCastB bud env lkenv lps v fvSt Δ_b →
      (∀ b ∈ bs, UnivTcDefEqStructWpBase.vLCtxFreshFVar Δ_b b.1) →
      (∀ id, v2LkExprHasFVar id (v2IlamRebuild bs tailE) → Δ_b.lookupFVar id ≠ none) →
      ∃ (domVs : List VExpr) (us : List VLevel) (tail' : VExpr) (r1' : VExpr) (uR : VLevel)
        (_hdl : domVs.length = bs.length) (_hul : us.length = bs.length),
        (∀ (j : Nat) (hj : j < bs.length),
          let pref := (bs.take j).zipWith (fun b d => (b.1, VLocalDecl.vlam d)) (domVs.take j)
          (us[j]'(by omega)).eval v ≤ 8 ∧
          TrExprS env lkenv lps ⟨vLCtxAnonOfBinders pref ++ Δ_b.entries⟩
            bs[j].2.2.1 (domVs[j]'(by omega)) ∧
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
            ⟨vLCtxAnonOfBinders pref ++ Δ_b.entries⟩ bs[j].2.2.1 (domVs[j]'(by omega)) ∧
          TrExprS env lkenv lps ⟨vLCtxOfBinders pref ++ Δ_b.entries⟩
            bs[j].2.2.2.1 (domVs[j]'(by omega)) ∧
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
            ⟨vLCtxOfBinders pref ++ Δ_b.entries⟩ bs[j].2.2.2.1 (domVs[j]'(by omega)) ∧
          HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            (vLCtxToVCtx (vLCtxAnonOfBinders pref ++ Δ_b.entries))
            (domVs[j]'(by omega)) (.sort (us[j]'(by omega)))) ∧
        let bsV := bs.zipWith (fun b d => (b.1, VLocalDecl.vlam d)) domVs
        TrExprS env lkenv lps ⟨vLCtxAnonOfBinders bsV ++ Δ_b.entries⟩ tailE tail' ∧
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
          ⟨vLCtxAnonOfBinders bsV ++ Δ_b.entries⟩ tailE tail' ∧
        TrExprS env lkenv lps ⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩ r1E r1' ∧
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
          ⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩ r1E r1' ∧
        uR.eval v ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          (vLCtxToVCtx (vLCtxAnonOfBinders bsV ++ Δ_b.entries)) tail' r1' ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          (vLCtxToVCtx (vLCtxAnonOfBinders bsV ++ Δ_b.entries)) r1' (.sort uR) := by
    intro Δ_b hwfB hcpB hFreshΔ hfvB
    have hPref : ∀ (k : Nat) (_hk : k ≤ bs.length),
        ∃ (domVs : List VExpr) (us : List VLevel)
          (_hdl : domVs.length = k) (_hul : us.length = k),
          let bsV := (bs.take k).zipWith (fun b d => (b.1, VLocalDecl.vlam d)) domVs
          CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            (⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩ : VLCtx).toVCtx ∧
          v2CtxCompatCastB bud env lkenv lps v fvSt ⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩ ∧
          ∀ (j : Nat) (hj : j < k),
            let pref := (bs.take j).zipWith (fun b d => (b.1, VLocalDecl.vlam d)) (domVs.take j)
            (us[j]'(by omega)).eval v ≤ 8 ∧
            TrExprS env lkenv lps ⟨vLCtxAnonOfBinders pref ++ Δ_b.entries⟩
              (bs[j]'(by omega)).2.2.1 (domVs[j]'(by omega)) ∧
            TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
              ⟨vLCtxAnonOfBinders pref ++ Δ_b.entries⟩
              (bs[j]'(by omega)).2.2.1 (domVs[j]'(by omega)) ∧
            TrExprS env lkenv lps ⟨vLCtxOfBinders pref ++ Δ_b.entries⟩
              (bs[j]'(by omega)).2.2.2.1 (domVs[j]'(by omega)) ∧
            TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
              ⟨vLCtxOfBinders pref ++ Δ_b.entries⟩
              (bs[j]'(by omega)).2.2.2.1 (domVs[j]'(by omega)) ∧
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              (vLCtxToVCtx (vLCtxAnonOfBinders pref ++ Δ_b.entries))
              (domVs[j]'(by omega)) (.sort (us[j]'(by omega))) := by
      intro k; induction k with
      | zero => intro _; exact ⟨[], [], rfl, rfl, hwfB, hcpB, fun _ hj => by cases hj⟩
      | succ m ih =>
        intro hmLe; obtain ⟨domVs, us, hdl, hul, hwfM, hcpM, hPrev⟩ := ih (by omega)
        have hmLt : m < bs.length := by omega
        let bsV := (bs.take m).zipWith (fun b d => (b.1, VLocalDecl.vlam d)) domVs
        let Δm : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩
        have hndM : (bsV.map Prod.fst).Nodup := by
          have : bsV.map Prod.fst = fids.take m := by
            apply List.ext_getElem (by simp [bsV, fids, hdl]); intro i hi1 hi2; simp [bsV, fids]
          have hndF : fids.Nodup := hnd
          rw [this]; exact (List.nodup_append.mp (List.take_append_drop m fids ▸ hndF)).1
        have hfvsM : bsV.map (fun p => LkExpr.fvar p.1) = fvs.take m := by
          apply List.ext_getElem (by simp [bsV, fvs, hdl]); intro i hi1 hi2; simp [bsV, fvs]
        have hFvM : ∀ id, v2LkExprHasFVar id bs[m].2.2.2.1 → Δm.lookupFVar id ≠ none := by
          intro id hid; rw [hDomInst m hmLt] at hid
          rcases v2LkExprHasFVar_instPure _ true _ 0 hid with hRaw | ⟨a, ha, hai⟩
          · have hInB := hfvB id ((v2Ilam_hasFVar_rebuild bs tailE).mpr
              (Or.inl ⟨bs[m], List.getElem_mem hmLt, hRaw⟩))
            refine v2_lookupFVar_ofBinders_ne (fun p hp hEq => ?_) hInB
            subst hEq
            have hm1 : bsV.map Prod.fst = fids.take m := by
              apply List.ext_getElem (by simp [bsV, fids, hdl]); intro i hi1 hi2; simp [bsV, fids]
            obtain ⟨b0, hb0, hb0Eq⟩ := List.mem_map.mp
              (List.mem_of_mem_take (hm1 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
            exact hFresh b0 hb0 (hb0Eq ▸ (v2Ilam_hasFVar_rebuild bs tailE).mpr
              (Or.inl ⟨bs[m], List.getElem_mem hmLt, hRaw⟩))
          · rw [← hfvsM] at ha; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
            dsimp only [v2LkExprHasFVar] at hai; subst hai
            exact v2_lookupFVar_ofBinders_mem hp
        obtain ⟨dtE, uE, hInfD, hWhnfD⟩ := hDomRels m hmLt
        obtain ⟨d', htrD, hcbD⟩ := (hInfD.2.2.2.2.2.1 rfl).2.2.1 Δm hwfM (fun _ => hcpM) hFvM
        obtain ⟨_, dt', uDt, htrDt, hcbDt, _, huDtLe, hdDt, hdtS⟩ :=
          (hInfD.2.2.2.2.2.1 rfl).2.2.2 Δm d' hwfM (fun _ => hcpM) htrD
        obtain ⟨s', htrS, _, hdeqS⟩ :=
          hWhnfD.2.2.2.2.2.2 Δm dt' (.sort uDt) hwfM (fun _ => hcpM) htrDt hcbDt hdtS
        cases htrS with
        | @sort _ _ uD _ =>
          have hdSort : HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False)
              lps.length v Δm.toVCtx d' (.sort uD) := .defeq huDtLe hdeqS hdDt
          have huDLe : uD.eval v ≤ 8 := by
            have h7 := v2_hasTypeCastB_sort_le7 G hvPos hwfM (IsDefEqCastB.trans (.symm hdeqS)
              hdeqS)
            omega
          have hFreshM : ∀ p ∈ bsV, UnivTcInferCoreWpBase2.lkExprNoFVar p.1 bs[m].2.2.1 :=
            fun p hp => by
            have hm1 : bsV.map Prod.fst = fids.take m := by
              apply List.ext_getElem (by simp [bsV, fids, hdl]); intro i hi1 hi2; simp [bsV, fids]
            obtain ⟨b0, hb0, hb0Eq⟩ := List.mem_map.mp
              (List.mem_of_mem_take (hm1 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
            exact v2_noFVar_of_not_hasFVar fun hf =>
              hFresh b0 hb0 (hb0Eq ▸ (v2Ilam_hasFVar_rebuild bs tailE).mpr
                (Or.inl ⟨bs[m], List.getElem_mem hmLt, hf⟩))
          have htrRaw : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders bsV ++ Δ_b.entries⟩
              bs[m].2.2.1 d' := by
            have hAbsTr := trExprS_abstract_fvars hndM (hDomLc _ (List.getElem_mem hmLt)) htrD
            rw [hDomInst m hmLt, ← hfvsM,
              v2_absInv_instRev hndM bs[m].2.2.1 0
                (by simp [bsV, hdl]; have := hDomBvr m hmLt; omega) hFreshM]
              at hAbsTr
            exact hAbsTr
          have hcbRaw : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
              ⟨vLCtxAnonOfBinders bsV ++ Δ_b.entries⟩ bs[m].2.2.1 d' := by
            have hAbsCb := trExprCastB_abstract_fvars hndM (hDomLc _ (List.getElem_mem hmLt)) hcbD
            rw [hDomInst m hmLt, ← hfvsM,
              v2_absInv_instRev hndM bs[m].2.2.1 0
                (by simp [bsV, hdl]; have := hDomBvr m hmLt; omega) hFreshM]
              at hAbsCb
            exact hAbsCb
          have hStepEq : (bs.take (m + 1)).zipWith (fun b d => (b.1, VLocalDecl.vlam d))
              (domVs ++ [d']) = bsV ++ [(bs[m].1, VLocalDecl.vlam d')] := by
            rw [List.take_succ_eq_append_getElem hmLt]
            apply List.ext_getElem (by simp [bsV, hdl]; omega)
            intro i hi1 hi2; by_cases hiM : i < m
            · simp [bsV, List.getElem_append_left (by simp [bsV, hdl]; omega : i < bsV.length),
                List.getElem_append_left (by omega : i < domVs.length)]
            · have hiEq : i = m := by simp [bsV, hdl] at hi2; omega
              subst i
              have htm : (bs.take m).length = m := by simp; omega
              have hbvLen : bsV.length = m := by simp [bsV, hdl]; omega
              simp only [List.getElem_zipWith]
              rw [List.getElem_append_right (Nat.le_of_eq htm),
                List.getElem_append_right (Nat.le_of_eq hdl),
                List.getElem_append_right (Nat.le_of_eq hbvLen)]
              simp [htm, hdl, hbvLen]
          have hPushEq : (⟨vLCtxOfBinders (bsV ++ [(bs[m].1, VLocalDecl.vlam d')]) ++
              Δ_b.entries⟩ : VLCtx) = Δm.pushLam (some bs[m].1) d' := by
            simp [Δm, VLCtx.pushLam, vLCtxOfBinders, List.reverse_append]
          have hFrM : UnivTcDefEqStructWpBase.vLCtxFreshFVar Δm bs[m].1 := by
            intro entry hmem
            rcases List.mem_append.mp hmem with h1 | h2
            · unfold vLCtxOfBinders at h1
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
              have hp' := List.mem_reverse.mp hp
              have hm1 : bsV.map Prod.fst = fids.take m := by
                apply List.ext_getElem (by simp [bsV, fids, hdl]); intro i hi1 hi2; simp [bsV, fids]
              have hpm : p.1 ∈ fids.take m := hm1 ▸ List.mem_map.mpr ⟨p, hp', rfl⟩
              intro hEq; injection hEq with hEq'; rw [hEq'] at hpm
              have hndF : (fids.take m ++ fids.drop m).Nodup := by
                rw [List.take_append_drop]; exact hnd
              have hInDrop : bs[m].1 ∈ fids.drop m := by
                rw [List.drop_eq_getElem_cons (by simp [fids]; omega)]; simp [fids]
              exact (List.nodup_append.mp hndF).2.2 _ hpm _ hInDrop rfl
            · exact hFreshΔ bs[m] (List.getElem_mem hmLt) entry h2
          refine ⟨domVs ++ [d'], us ++ [uD], by simp [hdl], by simp [hul], ?_, ?_, fun j hj => ?_⟩
          · rw [hStepEq, hPushEq]; exact .cons hwfM huDLe hdSort
          · rw [hStepEq, hPushEq]
            exact v2CtxCompatCastB_pushLam_cdecl hcl hLkNi hcpM
              (hStore _ (List.getElem_mem hmLt)) (hDomLc _ (List.getElem_mem hmLt))
              hFrM htrD hcbD huDLe hdSort
          · by_cases hjM : j < m
            · have htk : (domVs ++ [d']).take j = domVs.take j :=
                List.take_append_of_le_length (by omega)
              simpa [htk, List.getElem_append_left (by omega : j < domVs.length),
                List.getElem_append_left (by omega : j < us.length)] using hPrev j hjM
            · have hjEq : j = m := by omega
              subst j
              have htk : (domVs ++ [d']).take m = domVs := by
                rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
              have hVCtxEq : vLCtxToVCtx (vLCtxAnonOfBinders bsV ++ Δ_b.entries) = Δm.toVCtx := by
                simp only [Δm, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders]
              simpa [htk, bsV, hdl, hul, hVCtxEq] using ⟨huDLe, htrRaw, hcbRaw, htrD, hcbD, hdSort⟩
    obtain ⟨domVs, us, hdl, hul, hwfAll, hcpAll, hDoms⟩ := hPref bs.length (Nat.le_refl _)
    rw [List.take_length] at hwfAll hcpAll
    let bsV := bs.zipWith (fun b d => (b.1, VLocalDecl.vlam d)) domVs
    let Δall : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩
    have hndAll : (bsV.map Prod.fst).Nodup := by
      have : bsV.map Prod.fst = fids := by
        apply List.ext_getElem (by simp [bsV, fids, hdl]); intro i hi1 hi2; simp [bsV, fids]
      rw [this]; exact hnd
    have hfvsAll : bsV.map (fun p => LkExpr.fvar p.1) = fvs := by
      apply List.ext_getElem (by simp [bsV, fvs, hdl]); intro i hi1 hi2; simp [bsV, fvs]
    have hFvBody : ∀ id, v2LkExprHasFVar id (tailE.instantiatePure 0 fvs true) →
        Δall.lookupFVar id ≠ none := by
      intro id hid
      rcases v2LkExprHasFVar_instPure fvs true tailE 0 hid with ht | ⟨a, ha, hai⟩
      · have hInB := hfvB id ((v2Ilam_hasFVar_rebuild bs tailE).mpr (Or.inr ht))
        refine v2_lookupFVar_ofBinders_ne (fun p hp hEq => ?_) hInB
        subst hEq
        have hm1 : bsV.map Prod.fst = fids := by
          apply List.ext_getElem (by simp [bsV, fids, hdl]); intro i hi1 hi2; simp [bsV, fids]
        obtain ⟨b0, hb0, hb0Eq⟩ := List.mem_map.mp (hm1 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
        exact hFresh b0 hb0 (hb0Eq ▸ (v2Ilam_hasFVar_rebuild bs tailE).mpr (Or.inr ht))
      · rw [← hfvsAll] at ha; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        dsimp only [v2LkExprHasFVar] at hai; subst hai
        exact v2_lookupFVar_ofBinders_mem hp
    obtain ⟨tail', htrBody, hcbBody⟩ := (hRelBody.2.2.2.2.2.1 rfl).2.2.1 Δall hwfAll (fun _ =>
      hcpAll) hFvBody
    obtain ⟨_, r1', uR, htrR1, hcbR1, _, huRLe, hBodyT, hR1S⟩ :=
      (hRelBody.2.2.2.2.2.1 rfl).2.2.2 Δall tail' hwfAll (fun _ => hcpAll) htrBody
    have hlcBody : lkExprLC (tailE.instantiatePure 0 fvs true) := by
      have h0 := lkExpr_instantiatePure_bvr_le (subst := fvs) (rev := true)
        (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; rfl)
        (e := tailE) (off := 0) (by simp [fvs]; omega)
      unfold lkExprLC; omega
    have hFreshT : ∀ p ∈ bsV, UnivTcInferCoreWpBase2.lkExprNoFVar p.1 tailE := fun p hp => by
      have hm1 : bsV.map Prod.fst = fids := by
        apply List.ext_getElem (by simp [bsV, fids, hdl]); intro i hi1 hi2; simp [bsV, fids]
      obtain ⟨b0, hb0, hb0Eq⟩ := List.mem_map.mp (hm1 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
      exact v2_noFVar_of_not_hasFVar fun hf =>
        hFresh b0 hb0 (hb0Eq ▸ (v2Ilam_hasFVar_rebuild bs tailE).mpr (Or.inr hf))
    have htrTailAnon : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders bsV ++
      Δ_b.entries⟩ tailE tail' := by
      have hAbsTr := trExprS_abstract_fvars hndAll hlcBody htrBody
      rw [← hfvsAll, v2_absInv_instRev hndAll tailE 0 (by simp [bsV, hdl]; omega) hFreshT] at hAbsTr
      exact hAbsTr
    have hcbTailAnon : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        ⟨vLCtxAnonOfBinders bsV ++ Δ_b.entries⟩ tailE tail' := by
      have hAbsCb := trExprCastB_abstract_fvars hndAll hlcBody hcbBody
      rw [← hfvsAll, v2_absInv_instRev hndAll tailE 0 (by simp [bsV, hdl]; omega) hFreshT] at hAbsCb
      exact hAbsCb
    have hVCtxEq : vLCtxToVCtx (vLCtxAnonOfBinders bsV ++ Δ_b.entries) = Δall.toVCtx := by
      simp only [Δall, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders]
    exact ⟨domVs, us, tail', r1', uR, hdl, hul, hDoms, htrTailAnon, hcbTailAnon, htrR1, hcbR1,
      huRLe,
      hVCtxEq.symm ▸ hBodyT, hVCtxEq.symm ▸ hR1S⟩
  refine ⟨hS7Res, fun hnf0 => ?_, fun Δ0 hwf0 hcp0 hfv0 => ?_, fun Δ0 e0' hwf0 hcp0 htr0 => ?_⟩
  · obtain ⟨domVs, _, tail', _, _, hdl, _, hDoms, htrT, hcbT, _, _, _, _, _⟩ :=
      hBuildIo0 .empty .nil v2CtxCompatCastB_empty
        (fun _ _ _ hmem => by cases hmem)
        (fun _ hid => False.elim (v2LkExprHasFVar_noFVar_false hnf0 hid))
    exact ⟨VExpr.lams domVs tail',
      (ilam_trExprS_rebuild_iff bs tailE .empty _).mpr
        ⟨domVs, tail', hdl, rfl, (fun j hj => (hDoms j hj).2.1), htrT⟩,
      (ilam_trExprCastB_rebuild_iff bs tailE .empty _).mpr
        ⟨domVs, tail', hdl, rfl, (fun j hj => (hDoms j hj).2.2.1), hcbT⟩⟩
  · by_cases hnf0 : lkExprNoFVar (v2IlamRebuild bs tailE) = true
    · obtain ⟨domVs, _, tail', _, _, hdl, _, hDoms, htrT, hcbT, _, _, _, _, _⟩ :=
        hBuildIo0 .empty .nil v2CtxCompatCastB_empty
          (fun _ _ _ hmem => by cases hmem)
          (fun _ hid => False.elim (v2LkExprHasFVar_noFVar_false hnf0 hid))
      exact ⟨_, v2Tc4_trExprS_of_noFVar_empty hcl ((ilam_trExprS_rebuild_iff bs tailE .empty _).mpr
          ⟨domVs, tail', hdl, rfl, (fun j hj => (hDoms j hj).2.1), htrT⟩),
        v2TrCastB_of_noFVar_empty hcl hNoE0 ((ilam_trExprCastB_rebuild_iff bs tailE .empty _).mpr
          ⟨domVs, tail', hdl, rfl, (fun j hj => (hDoms j hj).2.2.1), hcbT⟩)⟩
    · obtain ⟨S, hclS, hInS, hNotBs⟩ := hSuppB
      let Δc := v2VLCtxKeepSupp S Δ0
      obtain ⟨domVs, _, tail', _, _, hdl, _, hDoms, htrT, hcbT, _, _, _, _, _⟩ :=
        hBuildIo0 Δc (by rwa [v2VLCtxKeepSupp_toVCtx])
          (v2VLCtxKeepSupp_v2Compat hLkNi hclS (hcp0 (Bool.eq_false_iff.mpr hnf0)))
          (fun b hb => v2VLCtxKeepSupp_fresh S Δ0 (hNotBs b hb))
          (fun id hid => by
            rw [v2VLCtxKeepSupp_lookupFVar, ite_eq_left (hInS id hid)]; exact hfv0 id hid)
      exact ⟨VExpr.lams domVs tail',
        (v2VLCtxKeepSupp_trExprS_iff hInS).mp ((ilam_trExprS_rebuild_iff bs tailE Δc _).mpr
          ⟨domVs, tail', hdl, rfl, (fun j hj => (hDoms j hj).2.1), htrT⟩),
        (v2VLCtxKeepSupp_trCastB_iff hInS).mp ((ilam_trExprCastB_rebuild_iff bs tailE Δc _).mpr
          ⟨domVs, tail', hdl, rfl, (fun j hj => (hDoms j hj).2.2.1), hcbT⟩)⟩
  · have hDet : ∀ (Δ_b : VLCtx),
        CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ_b.toVCtx →
        v2CtxCompatCastB bud env lkenv lps v fvSt Δ_b →
        (∀ b ∈ bs, UnivTcDefEqStructWpBase.vLCtxFreshFVar Δ_b b.1) →
        TrExprS env lkenv lps Δ_b (v2IlamRebuild bs tailE) e0' →
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ_b
          (v2IlamRebuild bs tailE) e0' ∧
        ∃ r' u, TrExprS env lkenv lps Δ_b resE r' ∧
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ_b resE r' ∧
          u.WF lps.length ∧ u.eval v ≤ 8 ∧
          HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            Δ_b.toVCtx e0' r' ∧
          HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            Δ_b.toVCtx r' (.sort u) := by
      intro Δ_b hwfB hcpB hFrB htrB
      obtain ⟨domVs, us, tail', r1', uR, hdl, hul, hDoms, htrT, hcbT, htrR1, hcbR1, huRLe, hBodyT,
        hR1S⟩ :=
        hBuildIo0 Δ_b hwfB hcpB hFrB (v2TrExprS_hasFVar_lookup hNoE0 htrB)
      have heEq : e0' = VExpr.lams domVs tail' := v2TrExprS_det hNoE0 htrB
        ((ilam_trExprS_rebuild_iff bs tailE Δ_b _).mpr
          ⟨domVs, tail', hdl, rfl, (fun j hj => (hDoms j hj).2.1), htrT⟩)
      subst heEq
      have hcbE0 : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ_b
          (v2IlamRebuild bs tailE) (VExpr.lams domVs tail') :=
        (ilam_trExprCastB_rebuild_iff bs tailE Δ_b _).mpr
          ⟨domVs, tail', hdl, rfl, (fun j hj => (hDoms j hj).2.2.1), hcbT⟩
      have htrRes := ilam_foldTr hnd hDomLc hRelBody.2.1 Δ_b domVs r1' hdl
        (fun j hj => by simpa [List.take_zipWith] using (hDoms j hj).2.2.2.1) htrR1
      have hcbRes := ilam_foldTrCastB hnd hDomLc hRelBody.2.1 Δ_b domVs r1' hdl
        (fun j hj => by simpa [List.take_zipWith] using (hDoms j hj).2.2.2.2.1) hcbR1
      have hDomsV : ∀ (j : Nat) (hj : j < domVs.length),
          (us[j]'(by omega)).eval v ≤ 8 ∧
          HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            ((domVs.take j).reverse ++ Δ_b.toVCtx) (domVs[j]'hj)
            (.sort (us[j]'(by omega))) := fun j hj => by
        have h1 := hDoms j (by omega)
        have hveq : vLCtxToVCtx (vLCtxAnonOfBinders
              ((bs.take j).zipWith (fun b d => (b.1, VLocalDecl.vlam d)) (domVs.take j)) ++
              Δ_b.entries) = (domVs.take j).reverse ++ Δ_b.toVCtx := by
          rw [vLCtxToVCtx_append]
          exact v2_vCtxAnonEq _ (domVs.take j) Δ_b.toVCtx (by simp [hdl]) (fun _ _ => by simp)
        exact ⟨h1.1, hveq ▸ h1.2.2.2.2.2⟩
      have hveqAll : vLCtxToVCtx (vLCtxAnonOfBinders
            (bs.zipWith (fun b d => (b.1, VLocalDecl.vlam d)) domVs) ++ Δ_b.entries) =
          domVs.reverse ++ Δ_b.toVCtx := by
        rw [vLCtxToVCtx_append]
        exact v2_vCtxAnonEq _ domVs Δ_b.toVCtx (by simp [hdl]) (fun _ _ => by simp)
      obtain ⟨uAll, huAllLe, hLamT, hPiS⟩ :=
        ilam_foldTyping Δ_b.toVCtx domVs us tail' r1' uR (by omega) hDomsV huRLe
          (hveqAll ▸ hBodyT) (hveqAll ▸ hR1S)
      exact ⟨hcbE0, VExpr.foralls domVs r1', uAll, htrRes, hcbRes,
        v2Tc4_isDefEqCastB_levelWF_type hwfB hPiS, huAllLe, hLamT, hPiS⟩
    by_cases hnf0 : lkExprNoFVar (v2IlamRebuild bs tailE) = true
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

private theorem ilam_mkPiLamPure_io1 {bud env lkenv lps v fvSt}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hcl : env.Closed) (hvPos : ∀ i < lps.length, 1 ≤ v i) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    {bs : List LamBItem} {tailE r1E : LkExpr}
    (hnd : (bs.map Prod.fst).Nodup)
    (hFresh : ∀ b ∈ bs, ¬ v2LkExprHasFVar b.1 (v2IlamRebuild bs tailE))
    (hDomInst : ∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.2.1 = bs[j].2.2.1.instantiatePure 0 ((bs.map fun x => LkExpr.fvar x.1).take j) true)
    (hDomBvr : ∀ (j : Nat) (hj : j < bs.length), bs[j].2.2.1.structLooseBVarRange ≤ j)
    (hDomLc : ∀ b ∈ bs, lkExprLC b.2.2.2.1)
    (hStore : ∀ b ∈ bs, fvSt b.1 = some (.cdecl b.2.2.2.1))
    (hNoTail : tcNoLitProjMData tailE = true)
    (hBvrTail : tailE.structLooseBVarRange ≤ bs.length)
    (hS6Tail : v2Sort6Bound lps v tailE)
    (hFvTail : ∀ id, v2LkExprHasFVar id tailE → fvSt id ≠ none)
    (hNoE0 : tcNoLitProjMData (v2IlamRebuild bs tailE) = true)
    (hNoRes : tcNoLitProjMData
      (lkMkPiLamPure r1E (bs.map fun x => LkExpr.fvar x.1)
        (bs.map fun x => (x.2.1, x.2.2.2.1, x.2.2.2.2))
        (r1E.abstractPure 0 (bs.map fun x => LkExpr.fvar x.1))) = true)
    (hSuppRes : v2FVarSuppRel fvSt (v2IlamRebuild bs tailE)
      (lkMkPiLamPure r1E (bs.map fun x => LkExpr.fvar x.1)
        (bs.map fun x => (x.2.1, x.2.2.2.1, x.2.2.2.2))
        (r1E.abstractPure 0 (bs.map fun x => LkExpr.fvar x.1))))
    (hSuppB : ∃ S, v2FVarSuppClosed fvSt S ∧
      (∀ id, v2LkExprHasFVar id (v2IlamRebuild bs tailE) → S id) ∧ ∀ b ∈ bs, ¬ S b.1)
    (hRelBody : v2SemInferRel bud env lkenv lps v fvSt true
      (tailE.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) r1E) :
    let fvs := bs.map fun x => LkExpr.fvar x.1
    let decls := bs.map fun x => (x.2.1, x.2.2.2.1, x.2.2.2.2)
    let resE := lkMkPiLamPure r1E fvs decls (r1E.abstractPure 0 fvs)
    ∀ (Δ0 : VLCtx) (e0' T0 : VExpr),
      CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ0.toVCtx →
      (lkExprNoFVar (v2IlamRebuild bs tailE) = false →
        v2CtxCompatCastB bud env lkenv lps v fvSt Δ0) →
      TrExprS env lkenv lps Δ0 (v2IlamRebuild bs tailE) e0' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ0
        (v2IlamRebuild bs tailE) e0' →
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        Δ0.toVCtx e0' T0 →
      ∃ r' r2, TrExprS env lkenv lps Δ0 resE r' ∧
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ0 resE r' ∧
        vExprLevelEquiv r' r2 ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ0.toVCtx e0' r2 ∧
        ((∀ uE, resE ≠ .sort uE) →
          ∃ u : VLevel, u.eval v ≤ 8 ∧
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              Δ0.toVCtx r2 (.sort u)) := by
  let fids := bs.map Prod.fst
  intro fvs decls resE Δ0 e0' T0 hwf0 hcp0 htr0 hcb0 hT0
  have hIo1Base : ∀ (Δ_b : VLCtx),
      CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ_b.toVCtx →
      v2CtxCompatCastB bud env lkenv lps v fvSt Δ_b →
      (∀ b ∈ bs, UnivTcDefEqStructWpBase.vLCtxFreshFVar Δ_b b.1) →
      TrExprS env lkenv lps Δ_b (v2IlamRebuild bs tailE) e0' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ_b
        (v2IlamRebuild bs tailE) e0' →
      HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        Δ_b.toVCtx e0' T0 →
      ∃ r' r2, TrExprS env lkenv lps Δ_b resE r' ∧
        TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ_b resE r' ∧
        vExprLevelEquiv r' r2 ∧
        HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          Δ_b.toVCtx e0' r2 ∧
        ((∀ uE, resE ≠ .sort uE) →
          ∃ u : VLevel, u.eval v ≤ 8 ∧
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              Δ_b.toVCtx r2 (.sort u)) := by
    intro Δ_b hwfB hcpB hFreshΔ htrB hcbB hTB
    obtain ⟨domVs, tail', hdl, rfl, hDomsRaw, htrTailRaw⟩ :=
      (ilam_trExprS_rebuild_iff bs tailE Δ_b e0').mp htrB
    obtain ⟨domVc, tailc, hdlc, hEqLams, hDomsCbRaw, hcbTailRaw⟩ :=
      (ilam_trExprCastB_rebuild_iff bs tailE Δ_b _).mp hcbB
    have hEqDomTail : domVs = domVc ∧ tail' = tailc := by
      have haux : ∀ (xs ys : List VExpr) (a b : VExpr), xs.length = ys.length →
          VExpr.lams xs a = VExpr.lams ys b → xs = ys ∧ a = b := by
        intro xs; induction xs with
        | nil =>
          intro ys a b hl h; have hnil : ys = [] := List.eq_nil_of_length_eq_zero hl.symm
          subst hnil; exact ⟨rfl, h⟩
        | cons x xr ih =>
          intro ys a b hl h; cases ys with
          | nil => cases hl
          | cons y yr =>
            injection h with hxy hrest
            obtain ⟨hrr, hab⟩ := ih yr a b (Nat.succ.inj hl) hrest
            exact ⟨by rw [hxy, hrr], hab⟩
      exact haux domVs domVc tail' tailc (hdl.trans hdlc.symm) hEqLams
    obtain ⟨rfl, rfl⟩ := hEqDomTail
    have hPeel : ∀ (k : Nat) (_hk : k ≤ bs.length),
        let bsV := (bs.take k).zipWith (fun b d => (b.1, VLocalDecl.vlam d)) (domVs.take k)
        ∃ (us : List VLevel) (Tcur : VExpr) (_hul : us.length = k),
          CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            (⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩ : VLCtx).toVCtx ∧
          v2CtxCompatCastB bud env lkenv lps v fvSt ⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩ ∧
          HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            ((domVs.take k).reverse ++ Δ_b.toVCtx)
            (VExpr.lams (domVs.drop k) tail') Tcur ∧
          ∀ (j : Nat) (hj : j < k),
            let pref := (bs.take j).zipWith (fun b d => (b.1, VLocalDecl.vlam d)) (domVs.take j)
            (us[j]'(by omega)).eval v ≤ 8 ∧
            TrExprS env lkenv lps ⟨vLCtxOfBinders pref ++ Δ_b.entries⟩
              (bs[j]'(by omega)).2.2.2.1 (domVs[j]'(by omega)) ∧
            TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
              ⟨vLCtxOfBinders pref ++ Δ_b.entries⟩
              (bs[j]'(by omega)).2.2.2.1 (domVs[j]'(by omega)) ∧
            HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              ((domVs.take j).reverse ++ Δ_b.toVCtx) (domVs[j]'(by omega))
              (.sort (us[j]'(by omega))) := by
      intro k; induction k with
      | zero => intro _; exact ⟨[], T0, rfl, hwfB, hcpB, by simpa using hTB, fun _ hj =>
        by cases hj⟩
      | succ m ih =>
        intro hmLe; have hmLt : m < bs.length := by omega
        obtain ⟨us, Tcur, hul, hwfM, hcpM, hTcur, hPrev⟩ := ih (by omega)
        let bsV := (bs.take m).zipWith (fun b d => (b.1, VLocalDecl.vlam d)) (domVs.take m)
        let Δm : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩
        have hVCtxM : (domVs.take m).reverse ++ Δ_b.toVCtx = Δm.toVCtx := by
          simp only [Δm, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders]
          exact (v2_vCtxAnonEq bsV (domVs.take m) Δ_b.toVCtx (by simp [bsV, hdl])
            (fun _ _ => by simp [bsV])).symm
        rw [List.drop_eq_getElem_cons (by omega : m < domVs.length), VExpr.lams] at hTcur
        obtain ⟨uD, Bcur, _, huDLe, hdS, hBodyT, _⟩ := v2Tc4_lam_inv G hvPos (hVCtxM ▸ hwfM) hTcur
        have hndM : (bsV.map Prod.fst).Nodup := by
          have : bsV.map Prod.fst = fids.take m := by
            apply List.ext_getElem (by simp [bsV, fids, hdl]); intro i hi1 hi2; simp [bsV, fids]
          have hndF : fids.Nodup := hnd
          rw [this]; exact (List.nodup_append.mp (List.take_append_drop m fids ▸ hndF)).1
        have hfvsM : bsV.map (fun p => LkExpr.fvar p.1) = fvs.take m := by
          apply List.ext_getElem (by simp [bsV, fvs, hdl]); intro i hi1 hi2; simp [bsV, fvs]
        have hFreshM : ∀ p ∈ bsV, UnivTcInferCoreWpBase2.lkExprNoFVar p.1 bs[m].2.2.1 := fun p hp =>
          by
          have hm1 : bsV.map Prod.fst = fids.take m := by
            apply List.ext_getElem (by simp [bsV, fids, hdl]); intro i hi1 hi2; simp [bsV, fids]
          obtain ⟨b0, hb0, hb0Eq⟩ := List.mem_map.mp
            (List.mem_of_mem_take (hm1 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
          exact v2_noFVar_of_not_hasFVar fun hf =>
            hFresh b0 hb0 (hb0Eq ▸ (v2Ilam_hasFVar_rebuild bs tailE).mpr
              (Or.inl ⟨bs[m], List.getElem_mem hmLt, hf⟩))
        have htrDInst : TrExprS env lkenv lps Δm bs[m].2.2.2.1 (domVs[m]'(by omega)) := by
          rw [hDomInst m hmLt, ← hfvsM]
          exact trExprS_instantiateRev_fvars hndM hFreshM
            (by simp [bsV, hdl]; have := hDomBvr m hmLt; omega) (hDomsRaw m hmLt)
        have hcbDInst : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
            Δm bs[m].2.2.2.1 (domVs[m]'(by omega)) := by
          rw [hDomInst m hmLt, ← hfvsM]
          exact trExprCastB_instantiateRev_fvars hndM hFreshM
            (by simp [bsV, hdl]; have := hDomBvr m hmLt; omega) (hDomsCbRaw m hmLt)
        have hStepEq : (bs.take (m + 1)).zipWith (fun b d => (b.1, VLocalDecl.vlam d))
            (domVs.take (m + 1)) = bsV ++ [(bs[m].1, VLocalDecl.vlam (domVs[m]'(by omega)))] := by
          rw [List.take_succ_eq_append_getElem hmLt,
            List.take_succ_eq_append_getElem (by omega : m < domVs.length)]
          apply List.ext_getElem (by simp [bsV, hdl]; omega)
          intro i hi1 hi2; by_cases hiM : i < m
          · simp [bsV, List.getElem_append_left (by simp [bsV, hdl]; omega : i < bsV.length)]
          · have hiEq : i = m := by simp [bsV, hdl] at hi2; omega
            subst i
            simp [bsV, List.getElem_append_right (by simp [bsV, hdl]; omega : bsV.length ≤ m),
              show (bs.take m).length = m by simp; omega,
              show (domVs.take m).length = m by simp [hdl]; omega]
        have hPushEq : (⟨vLCtxOfBinders (bsV ++ [(bs[m].1,
          VLocalDecl.vlam (domVs[m]'(by omega)))]) ++
            Δ_b.entries⟩ : VLCtx) = Δm.pushLam (some bs[m].1) (domVs[m]'(by omega)) := by
          simp [Δm, VLCtx.pushLam, vLCtxOfBinders, List.reverse_append]
        have hdSM : HasTypeCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            Δm.toVCtx (domVs[m]'(by omega)) (.sort uD) := hVCtxM ▸ hdS
        have hFrM : UnivTcDefEqStructWpBase.vLCtxFreshFVar Δm bs[m].1 := by
          intro entry hmem
          rcases List.mem_append.mp hmem with h1 | h2
          · unfold vLCtxOfBinders at h1
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
            have hp' := List.mem_reverse.mp hp
            have hm1 : bsV.map Prod.fst = fids.take m := by
              apply List.ext_getElem (by simp [bsV, fids, hdl]); intro i hi1 hi2; simp [bsV, fids]
            have hpm : p.1 ∈ fids.take m := hm1 ▸ List.mem_map.mpr ⟨p, hp', rfl⟩
            intro hEq; injection hEq with hEq'; rw [hEq'] at hpm
            have hndF : (fids.take m ++ fids.drop m).Nodup := by
              rw [List.take_append_drop]; exact hnd
            have hInDrop : bs[m].1 ∈ fids.drop m := by
              rw [List.drop_eq_getElem_cons (by simp [fids]; omega)]; simp [fids]
            exact (List.nodup_append.mp hndF).2.2 _ hpm _ hInDrop rfl
          · exact hFreshΔ bs[m] (List.getElem_mem hmLt) entry h2
        refine ⟨us ++ [uD], Bcur, by simp [hul], ?_, ?_, ?_, fun j hj => ?_⟩
        · rw [hStepEq, hPushEq]; exact .cons hwfM huDLe hdSM
        · rw [hStepEq, hPushEq]
          exact v2CtxCompatCastB_pushLam_cdecl hcl hLkNi hcpM
            (hStore _ (List.getElem_mem hmLt)) (hDomLc _ (List.getElem_mem hmLt))
            hFrM htrDInst hcbDInst huDLe hdSM
        · rw [List.take_succ_eq_append_getElem (by omega : m < domVs.length), List.reverse_append]
          simpa [VExpr.lams, List.append_assoc] using hBodyT
        · by_cases hjM : j < m
          · simpa [List.getElem_append_left (by omega : j < us.length)] using hPrev j hjM
          · have hjEq : j = m := by omega
            subst j
            have hGetU : (us ++ [uD])[m]'(by simp [hul]) = uD := by
              rw [List.getElem_append_right (Nat.le_of_eq hul)]; simp [hul]
            rw [hGetU]; exact ⟨huDLe, htrDInst, hcbDInst, hdS⟩
    obtain ⟨us, Ttail, hul, hwfAll, hcpAll, hTtail, hDomsI⟩ := hPeel bs.length (Nat.le_refl _)
    have hTakeD : domVs.take bs.length = domVs := List.take_of_length_le (by omega)
    have hDropD : domVs.drop bs.length = [] := List.drop_of_length_le (by omega)
    rw [List.take_length, hTakeD] at hwfAll hcpAll
    rw [hTakeD, hDropD, VExpr.lams] at hTtail
    let bsV := bs.zipWith (fun b d => (b.1, VLocalDecl.vlam d)) domVs
    let Δall : VLCtx := ⟨vLCtxOfBinders bsV ++ Δ_b.entries⟩
    have hndAll : (bsV.map Prod.fst).Nodup := by
      have : bsV.map Prod.fst = fids := by
        apply List.ext_getElem (by simp [bsV, fids, hdl]); intro i hi1 hi2; simp [bsV, fids]
      rw [this]; exact hnd
    have hfvsAll : bsV.map (fun p => LkExpr.fvar p.1) = fvs := by
      apply List.ext_getElem (by simp [bsV, fvs, hdl]); intro i hi1 hi2; simp [bsV, fvs]
    have hFreshT : ∀ p ∈ bsV, UnivTcInferCoreWpBase2.lkExprNoFVar p.1 tailE := fun p hp => by
      have hm1 : bsV.map Prod.fst = fids := by
        apply List.ext_getElem (by simp [bsV, fids, hdl]); intro i hi1 hi2; simp [bsV, fids]
      obtain ⟨b0, hb0, hb0Eq⟩ := List.mem_map.mp (hm1 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
      exact v2_noFVar_of_not_hasFVar fun hf =>
        hFresh b0 hb0 (hb0Eq ▸ (v2Ilam_hasFVar_rebuild bs tailE).mpr (Or.inr hf))
    have htrBodyInst : TrExprS env lkenv lps Δall (tailE.instantiatePure 0 fvs true) tail' := by
      rw [← hfvsAll]
      exact trExprS_instantiateRev_fvars hndAll hFreshT (by simp [bsV, hdl]; omega) htrTailRaw
    have hcbBodyInst : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        Δall (tailE.instantiatePure 0 fvs true) tail' := by
      rw [← hfvsAll]
      exact trExprCastB_instantiateRev_fvars hndAll hFreshT (by simp [bsV, hdl]; omega) hcbTailRaw
    have hVCtxAll : domVs.reverse ++ Δ_b.toVCtx = Δall.toVCtx := by
      simp only [Δall, VLCtx.toVCtx, vLCtxToVCtx_append, vLCtxToVCtx_ofBinders]
      exact (v2_vCtxAnonEq bsV domVs Δ_b.toVCtx (by simp [bsV, hdl]) (fun _ _ =>
        by simp [bsV])).symm
    obtain ⟨r1', r2, htrR1, hcbR1, hveqv, hBodyR2, hGoodR2⟩ :=
      hRelBody.2.2.2.2.2.2 rfl Δall tail' Ttail hwfAll (fun _ => hcpAll) htrBodyInst hcbBodyInst
        (hVCtxAll ▸ hTtail)
    have htrRes := ilam_foldTr hnd hDomLc hRelBody.2.1 Δ_b domVs r1' hdl
      (fun j hj => by simpa [List.take_zipWith] using (hDomsI j hj).2.1) htrR1
    have hcbRes := ilam_foldTrCastB hnd hDomLc hRelBody.2.1 Δ_b domVs r1' hdl
      (fun j hj => by simpa [List.take_zipWith] using (hDomsI j hj).2.2.1) hcbR1
    cases hBs : bs with
    | nil =>
      have hNilD : domVs = [] := List.eq_nil_of_length_eq_zero (by rw [hdl, hBs]; rfl)
      subst hNilD
      simp only [VExpr.lams, VExpr.foralls, List.reverse_nil,
        List.nil_append] at htrRes hcbRes hBodyR2 hVCtxAll ⊢
      refine ⟨r1', r2, htrRes, hcbRes, hveqv, hVCtxAll ▸ hBodyR2, fun hns => ?_⟩
      obtain ⟨uR, huRLe, hr2S⟩ := hGoodR2 fun uE hEq =>
        hns uE (by simp [resE, fvs, decls, hBs, lkMkPiLamPure, LkExpr.abstractPure, hEq])
      exact ⟨uR, huRLe, hVCtxAll ▸ hr2S⟩
    | cons _ _ =>
      have hlcBody : lkExprLC (tailE.instantiatePure 0 fvs true) := by
        have h0 := lkExpr_instantiatePure_bvr_le (subst := fvs) (rev := true)
          (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; rfl)
          (e := tailE) (off := 0) (by simp [fvs]; omega)
        unfold lkExprLC; omega
      have hNoBody : tcNoLitProjMData (tailE.instantiatePure 0 fvs true) = true :=
        v2Tc4_noLitProjMData_instPure fvs true
          (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; rfl) tailE 0 hNoTail
      have hS6Body : v2Sort6Bound lps v (tailE.instantiatePure 0 fvs true) :=
        v2Sort6Bound_instPure fvs true
          (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; trivial) 0 hS6Tail
      have hFvBody : ∀ id, v2LkExprHasFVar id (tailE.instantiatePure 0 fvs true) →
        fvSt id ≠ none := by
        intro id hid
        rcases v2LkExprHasFVar_instPure fvs true tailE 0 hid with ht | ⟨a, ha, hai⟩
        · exact hFvTail id ht
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
          dsimp only [v2LkExprHasFVar] at hai; subst hai; rw [hStore b hb]; simp
      obtain ⟨uR, huRLe, hr2S⟩ := v2_sort6_hasTypeCastB_wellSorted G hmE hConst hLkNi hvPos hwfAll
        hcpAll.1 hFvBody hlcBody hNoBody hS6Body htrBodyInst hBodyR2
      obtain ⟨uAll, huAllLe, hLamT, hPiS⟩ :=
        ilam_foldTyping Δ_b.toVCtx domVs us tail' r2 uR (by omega)
          (fun j hj => ⟨(hDomsI j (by omega)).1, (hDomsI j (by omega)).2.2.2⟩)
          huRLe (hVCtxAll ▸ hBodyR2) (hVCtxAll ▸ hr2S)
      exact ⟨VExpr.foralls domVs r1', VExpr.foralls domVs r2, htrRes, hcbRes,
        v2_vExprLevelEquiv_foralls domVs hveqv, hLamT, fun _ => ⟨uAll, huAllLe, hPiS⟩⟩
  by_cases hnf0 : lkExprNoFVar (v2IlamRebuild bs tailE) = true
  · have hFrA : ∀ b ∈ bs, UnivTcDefEqStructWpBase.vLCtxFreshFVar (v2VLCtxAnon Δ0) b.1 :=
      fun _ _ entry hmem => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmem; simp
    obtain ⟨r', r2, htrResA, hcbResA, hveqv, hT1, hG1⟩ :=
      hIo1Base (v2VLCtxAnon Δ0) (by rwa [v2VLCtxAnon_toVCtx]) (v2CtxCompatCastB_anon Δ0) hFrA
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
      hIo1Base Δc (by rwa [v2VLCtxKeepSupp_toVCtx])
        (v2VLCtxKeepSupp_v2Compat hLkNi hclS (hcp0 (Bool.eq_false_iff.mpr hnf0)))
        (fun b hb => v2VLCtxKeepSupp_fresh S Δ0 (hNotBs b hb))
        ((v2VLCtxKeepSupp_trExprS_iff hInS).mpr htr0)
        ((v2VLCtxKeepSupp_trCastB_iff hInS).mpr hcb0) (by rwa [v2VLCtxKeepSupp_toVCtx])
    rw [v2VLCtxKeepSupp_toVCtx] at hT1
    exact ⟨r', r2,
      (v2VLCtxKeepSupp_trExprS_iff (hSuppRes S hclS hInS)).mp htrResC,
      (v2VLCtxKeepSupp_trCastB_iff (hSuppRes S hclS hInS)).mp hcbResC,
      hveqv, hT1,
      fun hns => let ⟨u, huLe, hS⟩ := hG1 hns; ⟨u, huLe, by rwa [v2VLCtxKeepSupp_toVCtx] at hS⟩⟩

public section

/-- Pure multi-binder soundness of `lkMkPiLamPure` for `v2SemInferRel` (BOTH `io = false` and
`io = true`!), using `v2VLCtxAnon` on fvar-free `e0E` and `v2FVarSuppRel` for support closure! -/
theorem v2Ilam_mkPiLamPure_sound {bud env lkenv lps v fvSt io}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hcl : env.Closed) (hvPos : ∀ i < lps.length, 1 ≤ v i) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    {bs : List (LkName × LkName × LkExpr × LkExpr × LkBinderInfo)} {tailE r1E : LkExpr}
    (hnd : (bs.map Prod.fst).Nodup)
    (hFresh : ∀ b ∈ bs, ¬ v2LkExprHasFVar b.1 (v2IlamRebuild bs tailE))
    (hDomInst : ∀ (j : Nat) (hj : j < bs.length),
      bs[j].2.2.2.1 = bs[j].2.2.1.instantiatePure 0 ((bs.map fun x => LkExpr.fvar x.1).take j) true)
    (hDomBvr : ∀ (j : Nat) (hj : j < bs.length), bs[j].2.2.1.structLooseBVarRange ≤ j)
    (hDomNo : ∀ b ∈ bs, tcNoLitProjMData b.2.2.2.1 = true)
    (hDomS7 : ∀ b ∈ bs, v2Sort7Type lps v b.2.2.2.1)
    (hStore : ∀ b ∈ bs, fvSt b.1 = some (.cdecl b.2.2.2.1))
    (hNoTail : tcNoLitProjMData tailE = true)
    (hBvrTail : tailE.structLooseBVarRange ≤ bs.length)
    (hS6Tail : v2Sort6Bound lps v tailE)
    (hFvTail : ∀ id, v2LkExprHasFVar id tailE → fvSt id ≠ none)
    (hSuppB : ∃ S, v2FVarSuppClosed fvSt S ∧
      (∀ id, v2LkExprHasFVar id (v2IlamRebuild bs tailE) → S id) ∧ ∀ b ∈ bs, ¬ S b.1)
    (hDomRels : io = false → ∀ (j : Nat) (hj : j < bs.length),
      ∃ dtE uE, v2SemInferRel bud env lkenv lps v fvSt false bs[j].2.2.2.1 dtE ∧
        v2SemWhnfRel bud env lkenv lps v fvSt dtE (.sort uE))
    (hRelBody : v2SemInferRel bud env lkenv lps v fvSt io
      (tailE.instantiatePure 0 (bs.map fun x => LkExpr.fvar x.1) true) r1E) :
    let fvs := bs.map fun x => LkExpr.fvar x.1
    let decls := bs.map fun x => (x.2.1, x.2.2.2.1, x.2.2.2.2)
    v2SemInferRel bud env lkenv lps v fvSt io (v2IlamRebuild bs tailE)
      (lkMkPiLamPure r1E fvs decls (r1E.abstractPure 0 fvs)) := by
  let fids := bs.map Prod.fst
  let fvs := bs.map fun x => LkExpr.fvar x.1
  let decls := bs.map fun x => (x.2.1, x.2.2.2.1, x.2.2.2.2)
  let resE := lkMkPiLamPure r1E fvs decls (r1E.abstractPure 0 fvs)
  have hfvsEq : fvs = fids.map LkExpr.fvar := by simp [fvs, fids, List.map_map, Function.comp_def]
  have hDomLc : ∀ b ∈ bs, lkExprLC b.2.2.2.1 := fun b hb => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb; rw [hDomInst j hj]
    have h0 := lkExpr_instantiatePure_bvr_le (subst := fvs.take j) (rev := true)
      (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take ha); rfl)
      (e := bs[j].2.2.1) (off := 0) (by simp [fvs]; have := hDomBvr j hj; omega)
    dsimp only [fvs] at h0; unfold lkExprLC; omega
  have hNoE0 : tcNoLitProjMData (v2IlamRebuild bs tailE) = true := by
    have hRec : ∀ (xs : List LamBItem), (∀ b ∈ xs, tcNoLitProjMData b.2.2.1 = true) →
        tcNoLitProjMData (v2IlamRebuild xs tailE) = true := by
      intro xs; induction xs with
      | nil => intro _; exact hNoTail
      | cons b rest ihR =>
        intro hxs; simp only [v2IlamRebuild, tcNoLitProjMData, Bool.and_eq_true]
        exact ⟨hxs b List.mem_cons_self, ihR fun x hx => hxs x (List.mem_cons_of_mem _ hx)⟩
    exact hRec bs fun b hb => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      exact v2_noLitProj_of_instPure _ _ 0 (hDomInst j hj ▸ hDomNo _ (List.getElem_mem hj))
  have hNoRes : tcNoLitProjMData resE = true :=
    v2Ilam_mkPiLamPure_noLitProj r1E fvs decls (r1E.abstractPure 0 fvs)
      (fun d hd => by obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd; exact hDomNo b hb)
      (v2Tc4_noLitProjMData_abstractPure fvs r1E 0 hRelBody.1)
  have hLcRes : lkExprLC resE := by
    have habR1 := lkExpr_abstractPure_bvr_le (fvs := fvs) (e := r1E) (off := 0)
      (by simpa [lkExprLC] using hRelBody.2.1)
    have h1 := v2Ilam_mkPiLamPure_bvr_le r1E fvs decls (r1E.abstractPure 0 fvs)
      (by simp [fvs, decls])
      (fun d hd => by obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd; exact hDomLc b hb)
      (by simpa using habR1)
    simp only [fvs, decls, List.length_map, Nat.sub_self] at h1
    dsimp only [resE, fvs, decls, lkExprLC]; omega
  have hS6Body : v2Sort6Bound lps v (tailE.instantiatePure 0 fvs true) :=
    v2Sort6Bound_instPure fvs true
      (fun a ha => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; trivial) 0 hS6Tail
  have hS7R1 : v2Sort7Type lps v r1E := hRelBody.2.2.1.2 hS6Body
  have hS7Res : v2Sort7Type lps v resE :=
    ilam_mkPiLamPure_sort7 r1E fvs decls (r1E.abstractPure 0 fvs)
      (fun d hd => by obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd; exact hDomS7 b hb)
      (v2Sort7Type_abstractPure fvs r1E 0 hS7R1)
  have hSuppRes : v2FVarSuppRel fvSt (v2IlamRebuild bs tailE) resE := by
    intro S hclS hIn id hid
    let S' : LkName → Prop := fun x => S x ∨ x ∈ fids
    have hclS' : v2FVarSuppClosed fvSt S' := by
      refine ⟨fun x tyE hx hSx j hj => ?_, fun x tyE valE hx hSx => ?_⟩
      · rcases hSx with hS | hMem
        · exact Or.inl (hclS.1 x tyE hx hS j hj)
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hMem
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
          have hEq := hStore bs[k] (List.getElem_mem hk)
          rw [hx] at hEq; injection hEq with hEq1; injection hEq1 with hEq2; subst hEq2
          rw [hDomInst k hk] at hj
          rcases v2LkExprHasFVar_instPure _ true _ 0 hj with hRaw | ⟨a, ha, hai⟩
          · exact Or.inl (hIn j ((v2Ilam_hasFVar_rebuild bs tailE).mpr
              (Or.inl ⟨bs[k], List.getElem_mem hk, hRaw⟩)))
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take ha)
            dsimp only [v2LkExprHasFVar] at hai; subst hai
            exact Or.inr (List.mem_map.mpr ⟨y, hy, rfl⟩)
      · rcases hSx with hS | hMem
        · exact ⟨fun j hj => Or.inl ((hclS.2 x tyE valE hx hS).1 j hj),
            fun j hj => Or.inl ((hclS.2 x tyE valE hx hS).2 j hj)⟩
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hMem
          have hEq := hStore b hb; rw [hx] at hEq; cases hEq
    have hInBody : ∀ j, v2LkExprHasFVar j (tailE.instantiatePure 0 fvs true) → S' j := by
      intro j hj
      rcases v2LkExprHasFVar_instPure fvs true tailE 0 hj with ht | ⟨a, ha, haj⟩
      · exact Or.inl (hIn j ((v2Ilam_hasFVar_rebuild bs tailE).mpr (Or.inr ht)))
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
        dsimp only [v2LkExprHasFVar] at haj; subst haj
        exact Or.inr (List.mem_map.mpr ⟨y, hy, rfl⟩)
    dsimp only [resE] at hid; rw [hfvsEq] at hid
    rcases ilam_mkPiLamPure_hasFVar r1E fids decls (r1E.abstractPure 0 (fids.map LkExpr.fvar))
        (by simp [decls, fids]) hid with ⟨j, hj, hdj, hnotj⟩ | hacc
    · have hjB : j < bs.length := by simpa [decls] using hj
      have hdj' : v2LkExprHasFVar id bs[j].2.2.2.1 := by simpa [decls] using hdj
      rw [hDomInst j hjB] at hdj'
      rcases v2LkExprHasFVar_instPure _ true _ 0 hdj' with hRaw | ⟨a, ha, hai⟩
      · exact hIn id ((v2Ilam_hasFVar_rebuild bs tailE).mpr
          (Or.inl ⟨bs[j], List.getElem_mem hjB, hRaw⟩))
      · have ha' : a ∈ (fids.take j).map LkExpr.fvar := by
          rw [List.map_take, ← hfvsEq]; exact ha
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha'
        dsimp only [v2LkExprHasFVar] at hai; subst hai
        have hlenEq : fids.length - (decls.length - j) = j := by simp [fids, decls]; omega
        rw [hlenEq] at hnotj; exact absurd hy hnotj
    · obtain ⟨hr1Fv, hnotAll⟩ := v2LkExprHasFVar_abstractPure fids r1E 0 hacc
      exact (hRelBody.2.2.2.1 S' hclS' hInBody id hr1Fv).resolve_right hnotAll
  refine ⟨hNoRes, hLcRes, ⟨v2Sort7OrBareSort_of_sort7 hS7Res, fun _ => hS7Res⟩, hSuppRes,
    fun hio1 uE hEq => ?_, fun hio0 => ?_, fun hio1 => ?_⟩
  · cases bs with
    | nil =>
      simp only [v2IlamRebuild] at hEq
      have hEq' : tailE.instantiatePure 0 (List.map (fun (x : LamBItem) =>
        LkExpr.fvar x.1) []) true = .sort uE := by
        rw [List.map_nil, UnivTcInferCoreWpBase2.lkExpr_instantiatePure_nil]; exact hEq
      have hR := hRelBody.2.2.2.2.1 hio1 uE hEq'
      simp only [List.map_nil, lkMkPiLamPure]
      unfold LkExpr.abstractPure; simp only [List.isEmpty_nil, ↓reduceIte]; exact hR
    | cons _ _ => simp [v2IlamRebuild] at hEq
  · subst hio0
    exact ilam_mkPiLamPure_io0 G hcl hvPos hLkNi hnd hFresh hDomInst hDomBvr hDomLc hStore hBvrTail
      hNoE0 hNoRes hS7Res hSuppRes hSuppB (hDomRels rfl) hRelBody
  · subst hio1
    exact ilam_mkPiLamPure_io1 G hmE hConst hcl hvPos hLkNi hnd hFresh hDomInst hDomBvr hDomLc
      hStore
      hNoTail hBvrTail hS6Tail hFvTail hNoE0 hNoRes hSuppRes hSuppB hRelBody

end

#assert_std3 v2_hasTypeCastB_sort_le7
#assert_std3 v2_sort6_hasTypeCastB_wellSorted
#assert_std3 v2LevelsBound_lift
#assert_std3 v2LevelsBound_instPure
#assert_std3 v2_noFVar_of_not_hasFVar
#assert_std3 v2_vExprLevelEquiv_foralls
#assert_std3 v2_absInv_instRev
#assert_std3 v2_noLitProj_of_instPure
#assert_std3 v2_lookupFVar_ofBinders_ne
#assert_std3 v2_lookupFVar_ofBinders_mem
#assert_std3 v2_vCtxAnonEq
#assert_std3 v2_liveBvr_of_fvars
#assert_std3 v2_bs_mem_Δ
#assert_std3 v2IlamRebuild
#assert_std3 v2IlamRebuild_snoc
#assert_std3 v2Ilam_mkPiLamPure_bvr_le
#assert_std3 v2Ilam_mkPiLamPure_noLitProj
#assert_std3 v2Ilam_hasFVar_rebuild
#assert_std3 v2Ilam_mkPiLamPure_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferLamMeta
