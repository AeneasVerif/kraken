/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Infer1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2BindCastB
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferLamMeta
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2InferPiMeta
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lctx2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 19b: Pure Semantic Combinators for `v2SemDefEqRel`
(`SingleFile/UnivV2Tc4Part2DefEqMeta`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Pure CIC/meta combinators closing `v2SemDefEqRel`, `v2DefEqPre`, and `v2DefEqSortOk` for Cut #3
(`DefEq1`, `DefEqBind`, `DefEqDelta`, `DefEqCut`):
- `v2SemDefEqRel_of_anyType`, `v2SemDefEqRel_refl`, `v2SemDefEqRel_of_eqv`
- `v2SemDefEqRel_of_sort_equiv`, `v2SemDefEqRel_of_const_equiv`
- `v2SemDefEqRel_of_whnf_l`, `v2SemDefEqRel_of_whnf_r`
- `v2SemDefEqRel_of_pset_hit`, `v2SemDefEqRel_of_proofIrrel`
- `v2SemDefEqRel_app_congr`, `v2SemDefEqRel_of_appSpine`, `v2SemDefEqRel_of_eta`
- `v2_sort7_hasTypeCastB_sortOrWellSorted`, `v2_sort7_hasTypeCastB_pi_wellSorted`
- `v2DefEqPre_symm`, `v2DefEqSortOk_symm`, `v2DefEqPre_of_whnf_l`, `v2DefEqPre_of_whnf_r`
- `v2DefEqPre_to_whnfPre_l`, `v2DefEqPre_to_whnfPre_r`,
  `v2DefEqPre_to_inferPre_l`, `v2DefEqPre_to_inferPre_r`
- `v2Sem_isProp_false_of_sort`, `v2Sem_lam_not_sort`,
  `v2Sem_noKernelHook_of_defEqPre_l`, `v2Sem_noKernelHook_of_defEqPre_r`,
  `v2DefEqPre_app_split`, `v2DefEqPre_appSpine`, `v2DefEqPre_eta`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DefEqMeta

open Core.Spec Core.Name Core.Expr Core.ProofsTwoZone
open Env.Spec
open _root_.LeanQbe.T.Examples.LeanKernel.Spec
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.Model
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open _root_.LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open UnivTcFullCicBase (lkExprLC TcCastMeta)
open UnivTcCicEnvWpBase (SfFVarStore trExprS_of_eqv)
open UnivTcCicUnifiedWpBase (SfCtxCompatCastB)
open UnivTcCicEnvWpCacheBase (lkExpr_eqv_symm)
open UnivTcInferCastBWpBase (TrExprCastB)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivV2TcTriadCloseInv (lkExprNoFVar lkExprFVarsGenFresh v2TcLkEnvNonIndBound8
  v2TcEnvNoKernelHookShadow v2TcKernelHookRoots vExprLevelEquiv vNameRootStr)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData vExprLevelEquiv_symm)
open UnivV2Tc4DischargeMetaCr (V2NonIndGEnvState v2ni_pi_sort_disj)
open UnivV2Tc4DischargeInv (lkExpr_eqv_fvar_props)
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Cache
open UnivV2Tc4Part2DeltaMeta
open UnivV2Tc4Part2Core
open UnivV2Tc4Part2Infer1
open UnivV2Tc4Part2BindCastB
open UnivV2Tc4Part2InferLamMeta
open UnivV2Tc4Part2InferPiMeta

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2DefEqMeta leaked arch imports: {arch.toList}"

private theorem dm_eqv_sort {u1 u2 : LkLevel} (h : (LkExpr.sort u1).eqv (.sort u2) = true) :
    u1 = u2 := by
  simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at h; exact h

private theorem dm_trExprS_pushLam_none_of_lc {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} (hcl : env.Closed) {Δ : VLCtx} {d' : VExpr} {e : LkExpr} {e' : VExpr}
    (hlc : lkExprLC e) (htr : TrExprS env lkenv lps Δ e e') :
    TrExprS env lkenv lps (Δ.pushLam none d') e (e'.liftN 1 0) :=
  UnivTcDefEqStructWpBase.trExprS_pushLam_of_lc hcl hlc (fun _ h => by cases h) htr

private def dmLiftEntries1 : List (Option LkName × VLocalDecl) → List (Option LkName × VLocalDecl)
  | [] => []
  | (fv?, .vlam ty) :: rest =>
      (fv?, .vlam (ty.liftN 1 (UnivTcInferCoreWpBase.vlamCount rest))) :: dmLiftEntries1 rest
  | (fv?, .vlet ty val) :: rest =>
      (fv?, .vlet (ty.liftN 1 (UnivTcInferCoreWpBase.vlamCount rest))
        (val.liftN 1 (UnivTcInferCoreWpBase.vlamCount rest))) :: dmLiftEntries1 rest

private theorem dmLiftEntries1_vlamCount (es : List (Option LkName × VLocalDecl)) :
    UnivTcInferCoreWpBase.vlamCount (dmLiftEntries1 es) = UnivTcInferCoreWpBase.vlamCount es := by
  induction es with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨_, d⟩; cases d with
    | vlam ty =>
      simp only [dmLiftEntries1, UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx, List.length_cons]
      exact congrArg Nat.succ ih
    | vlet _ _ =>
      simp only [dmLiftEntries1, UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx]
      exact ih

private theorem dmLiftEntries1_ctxLift {Γ : List VExpr} {d' : VExpr}
    (es : List (Option LkName × VLocalDecl)) :
    CtxLift (UnivTcInferCoreWpBase.vlamCount es) 1
      (vLCtxToVCtx es ++ Γ) (vLCtxToVCtx (dmLiftEntries1 es) ++ d' :: Γ) := by
  induction es with
  | nil => exact CtxLift.zero (Δ := [d']) rfl
  | cons hd tl ih =>
    rcases hd with ⟨_, d⟩
    cases d with
    | vlam ty =>
      simpa [dmLiftEntries1, vLCtxToVCtx, UnivTcInferCoreWpBase.vlamCount] using
        CtxLift.succ (A := ty) ih
    | vlet _ _ =>
      simpa [dmLiftEntries1, vLCtxToVCtx, UnivTcInferCoreWpBase.vlamCount] using ih

private theorem dm_trCastB_pushLam_none_of_lc {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} (hcl : env.Closed)
    {Δ : VLCtx} {d' : VExpr} {e : LkExpr} {e' : VExpr}
    (hNo : tcNoLitProjMData e = true) (hlc : lkExprLC e)
    (hcb : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ e e') :
    TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
      (Δ.pushLam none d') e (e'.liftN 1 0) := by
  have hAux : ∀ {esMid : List (Option LkName × VLocalDecl)} {x : LkExpr} {x' : VExpr},
      (∀ p ∈ esMid, p.1 = none) → tcNoLitProjMData x = true →
      x.structLooseBVarRange ≤ esMid.length →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lkenv lps v ⟨esMid ++ Δ.entries⟩ x x' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        ⟨dmLiftEntries1 esMid ++ (none, .vlam d') :: Δ.entries⟩ x
        (x'.liftN 1 (UnivTcInferCoreWpBase.vlamCount esMid)) := by
    intro esMid x x' hMid hNoX hBvr hcb0
    generalize hΔeq : (⟨esMid ++ Δ.entries⟩ : VLCtx) = Δ0 at hcb0
    induction hcb0 generalizing esMid with
    | @bvar _ i _ hlu =>
      subst hΔeq; simp only [LkExpr.structLooseBVarRange] at hBvr
      have go : ∀ (xs : List (Option LkName × VLocalDecl)) (j : Nat) (r : VExpr),
          j < xs.length → vLCtxLookupBVar (xs ++ Δ.entries) j = some r →
          vLCtxLookupBVar (dmLiftEntries1 xs ++ (none, .vlam d') :: Δ.entries) j =
            some (r.liftN 1 (UnivTcInferCoreWpBase.vlamCount xs)) := by
        intro xs; induction xs with
        | nil => intro _ _ hj; cases hj
        | cons hd tl ih =>
          intro j r hj h; rcases hd with ⟨_, d⟩; cases d with
          | vlam ty =>
            cases j with
            | zero =>
              simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at h
              subst h
              simp [dmLiftEntries1, List.cons_append, vLCtxLookupBVar,
                UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx, VExpr.liftN]
            | succ j' =>
              simp only [List.cons_append, vLCtxLookupBVar] at h
              cases h0 : vLCtxLookupBVar (tl ++ Δ.entries) j' with
              | none => rw [h0] at h; cases h
              | some r0 =>
                rw [h0] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
                have hrec := ih j' r0 (by simp at hj; omega) h0
                simp only [dmLiftEntries1, List.cons_append, vLCtxLookupBVar,
                  UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx, List.length_cons] at hrec ⊢
                rw [hrec, Option.map_some, Option.some.injEq]
                exact (VExpr.liftN_liftN_comm r0 1 1 0 (vLCtxToVCtx tl).length (Nat.zero_le _)).symm
          | vlet ty val =>
            cases j with
            | zero =>
              simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at h
              subst h
              simp [dmLiftEntries1, vLCtxLookupBVar, UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx]
            | succ j' =>
              simp only [List.cons_append, vLCtxLookupBVar] at h
              simpa [dmLiftEntries1, List.cons_append, vLCtxLookupBVar,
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
        have hMidL : ∀ p ∈ dmLiftEntries1 esMid, p.1 = none := by
          clear h0 hBvr; induction esMid with
          | nil => intro _ h; cases h
          | cons hd tl ih =>
            rcases hd with ⟨o, d⟩
            have ho : o = none := hMid (o, d) List.mem_cons_self
            subst ho
            have iht := ih fun p hp => hMid p (List.mem_cons_of_mem _ hp)
            cases d <;>
              (intro p hp; rcases List.mem_cons.mp hp with rfl | htl; rfl; exact iht p htl)
        apply TrExprCastB.fvar
        rw [VLCtx.lookupFVar,
          UnivTcInferCoreWpBase.vLCtxLookupFVar_skip_none_prefix (dmLiftEntries1 esMid) _ hMidL,
          dmLiftEntries1_vlamCount]
        simp only [vLCtxLookupFVar, h0, Option.map_some, Option.some.injEq]
        rw [VExpr.liftN_liftN_same,
          VExpr.liftN_liftN_add r0 _ 1 0 (UnivTcInferCoreWpBase.vlamCount esMid)
            (Nat.zero_le _) (Nat.le_add_left _ _), Nat.add_comm]
    | sort hu => exact .sort hu
    | const hus => exact .const hus
    | app _ _ ihf iha =>
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoX
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      exact .app (ihf hMid hNoX.1 hBvr.1 hΔeq) (iha hMid hNoX.2 hBvr.2 hΔeq)
    | lam _ _ ihd ihb =>
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoX
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      exact .lam (ihd hMid hNoX.1 hBvr.1 hΔeq)
        (ihb (esMid := (none, .vlam _) :: esMid)
          (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hMid p))
          hNoX.2 (by simp; omega) (by rw [← hΔeq]; rfl))
    | forallE _ _ ihd ihb =>
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoX
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      exact .forallE (ihd hMid hNoX.1 hBvr.1 hΔeq)
        (ihb (esMid := (none, .vlam _) :: esMid)
          (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hMid p))
          hNoX.2 (by simp; omega) (by rw [← hΔeq]; rfl))
    | letE _ _ hu hty hval _ iht ihv ihb =>
      subst hΔeq
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNoX
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      have hL := dmLiftEntries1_ctxLift (Γ := Δ.toVCtx) (d' := d') esMid
      have hvc0 : (⟨esMid ++ Δ.entries⟩ : VLCtx).toVCtx = vLCtxToVCtx esMid ++ Δ.toVCtx :=
        UnivTcInferCoreWpBase.vLCtxToVCtx_append esMid Δ.entries
      have hvc1 : (⟨dmLiftEntries1 esMid ++ (none, .vlam d') :: Δ.entries⟩ : VLCtx).toVCtx =
          vLCtxToVCtx (dmLiftEntries1 esMid) ++ d' :: Δ.toVCtx := by
        simp [VLCtx.toVCtx, UnivTcInferCoreWpBase.vLCtxToVCtx_append, vLCtxToVCtx]
      refine .letE (iht hMid hNoX.1.1 hBvr.1.1 rfl) (ihv hMid hNoX.1.2 hBvr.1.2 rfl) hu
        (by rw [hvc1]; simpa [HasTypeCastB, VExpr.liftN] using (hvc0 ▸ hty).liftN hcl (fun h =>
          False.elim h) hL)
        (by rw [hvc1]; exact (hvc0 ▸ hval).liftN hcl (fun h => False.elim h) hL)
        (ihb (esMid := (none, .vlet _ _) :: esMid)
          (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hMid p))
          hNoX.2 (by simp; omega) rfl)
    | lit | mdata _ | proj _ _ _ _ => simp [tcNoLitProjMData] at hNoX
  simpa [VLCtx.pushLam, dmLiftEntries1, UnivTcInferCoreWpBase.vlamCount, vLCtxToVCtx] using
    hAux (esMid := []) (fun _ h => nomatch h) hNo (by simpa [lkExprLC] using hlc) hcb

private theorem dm_sort_eval_le7 {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env) (hvPos : ∀ i < U, 1 ≤ v i)
    {Γ : List VExpr} {u : VLevel} {A : VExpr}
    (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (h : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ (.sort u) A) :
    u.eval v + 1 ≤ 8 := by
  have h7 := v2_hasTypeCastB_sort_le7 G hvPos hwf h; omega

private theorem dm_trExprS_levelWF {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} :
    ∀ {esMid esTail : List (Option LkName × VLocalDecl)} {e : LkExpr} {e' : VExpr},
      (∀ i v0, i < esMid.length → vLCtxLookupBVar (esMid ++ esTail) i = some v0 →
        v0.LevelWF lps.length) →
      (∀ id v0, vLCtxLookupFVar (esMid ++ esTail) id = some v0 → v0.LevelWF lps.length) →
      e.structLooseBVarRange ≤ esMid.length → tcNoLitProjMData e = true →
      TrExprS env lkenv lps ⟨esMid ++ esTail⟩ e e' → e'.LevelWF lps.length := by
  intro esMid esTail e e' hBv hFv hBvr hNo htr
  generalize hΔ : (⟨esMid ++ esTail⟩ : VLCtx) = Δ0 at htr
  induction htr generalizing esMid with
  | bvar hlu =>
    subst hΔ; simp only [LkExpr.structLooseBVarRange] at hBvr
    exact hBv _ _ (by omega) hlu
  | fvar hlu =>
    subst hΔ; exact hFv _ _ hlu
  | sort hu => exact Spec.lkLevelToVLevel_wf hu
  | const hus => exact (Spec.lkLevelsToVLevels_wf hus).2
  | app _ _ ihf iha =>
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    exact ⟨ihf hBv hFv hBvr.1 hNo.1 hΔ, iha hBv hFv hBvr.2 hNo.2 hΔ⟩
  | lam _ _ ihd ihb =>
    subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    have hd := ihd hBv hFv hBvr.1 hNo.1 rfl
    refine ⟨hd, ihb (esMid := (none, .vlam _) :: esMid) ?_ ?_ (by simp; omega) hNo.2 rfl⟩
    · intro i v0 hi hlu
      cases i with
      | zero =>
        simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at hlu; subst hlu
        trivial
      | succ j =>
        simp only [List.cons_append, vLCtxLookupBVar] at hlu
        cases h0 : vLCtxLookupBVar (esMid ++ esTail) j with
        | none => rw [h0] at hlu; cases hlu
        | some w0 =>
          rw [h0] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
          exact VExpr.levelWF_liftN (hBv j w0 (by simp at hi; omega) h0)
    · intro id v0 hlu
      simp only [List.cons_append, vLCtxLookupFVar] at hlu
      cases h0 : vLCtxLookupFVar (esMid ++ esTail) id with
      | none => rw [h0] at hlu; cases hlu
      | some w0 =>
        rw [h0] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
        exact VExpr.levelWF_liftN (hFv id w0 h0)
  | forallE _ _ ihd ihb =>
    subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    have hd := ihd hBv hFv hBvr.1 hNo.1 rfl
    refine ⟨hd, ihb (esMid := (none, .vlam _) :: esMid) ?_ ?_ (by simp; omega) hNo.2 rfl⟩
    · intro i v0 hi hlu
      cases i with
      | zero =>
        simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at hlu; subst hlu
        trivial
      | succ j =>
        simp only [List.cons_append, vLCtxLookupBVar] at hlu
        cases h0 : vLCtxLookupBVar (esMid ++ esTail) j with
        | none => rw [h0] at hlu; cases hlu
        | some w0 =>
          rw [h0] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
          exact VExpr.levelWF_liftN (hBv j w0 (by simp at hi; omega) h0)
    · intro id v0 hlu
      simp only [List.cons_append, vLCtxLookupFVar] at hlu
      cases h0 : vLCtxLookupFVar (esMid ++ esTail) id with
      | none => rw [h0] at hlu; cases hlu
      | some w0 =>
        rw [h0] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
        exact VExpr.levelWF_liftN (hFv id w0 h0)
  | letE _ _ _ _ _ _ ihv ihb =>
    subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
    have hv := ihv hBv hFv hBvr.1.2 hNo.1.2 rfl
    refine ihb (esMid := (none, .vlet _ _) :: esMid) ?_ ?_ (by simp; omega) hNo.2 rfl
    · intro i v0 hi hlu
      cases i with
      | zero =>
        simp only [List.cons_append, vLCtxLookupBVar, Option.some.injEq] at hlu; subst hlu
        exact hv
      | succ j => exact hBv j v0 (by simp at hi; omega) hlu
    · intro id v0 hlu; exact hFv id v0 hlu
  | lit | mdata _ | proj _ _ _ => simp [tcNoLitProjMData] at hNo

private theorem dm_levelWF_of_tr_compat {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {fvSt : SfFVarStore} {Δ : VLCtx} {eE : LkExpr} {r' : VExpr}
    (hNo : tcNoLitProjMData eE = true) (hlc : lkExprLC eE)
    (hIn : ∀ id, v2LkExprHasFVar id eE → fvSt id ≠ none)
    (hcp : lkExprNoFVar eE = false → v2CtxCompatCastB bud env lkenv lps v fvSt Δ)
    (htr : TrExprS env lkenv lps Δ eE r') : r'.LevelWF lps.length := by
  by_cases hnf : lkExprNoFVar eE = true
  · have htrA := (v2TrExprS_noFVar_anon_iff hNo hnf).mpr htr
    exact dm_trExprS_levelWF (esMid := []) (esTail := (v2VLCtxAnon Δ).entries)
      (fun _ _ hi => by cases hi)
      (fun id _ hlu => by
        simp only [List.nil_append, v2VLCtxAnon] at hlu
        rw [v2VLCtxLookupFVar_anon_none] at hlu; cases hlu)
      (by simpa [lkExprLC] using hlc) hNo htrA
  · have hnfF : lkExprNoFVar eE = false := by cases h : lkExprNoFVar eE <;> simp_all
    have hcpΔ := hcp hnfF
    let S : LkName → Prop := fun id => fvSt id ≠ none
    have htrK := (v2VLCtxKeepSupp_trExprS_iff (S := S) (fun id hid => hIn id hid)).mpr htr
    refine dm_trExprS_levelWF (esMid := []) (esTail := (v2VLCtxKeepSupp S Δ).entries)
      (fun _ _ hi => by cases hi) (fun id v0 hlu => ?_)
      (by simpa [lkExprLC] using hlc) hNo htrK
    simp only [List.nil_append] at hlu
    have hlk := v2VLCtxKeepSupp_lookupFVar S Δ id
    by_cases hS : S id
    · rw [VLCtx.lookupFVar, hlu, ite_eq_left hS] at hlk
      cases hfv : fvSt id with
      | none => exact absurd hfv hS
      | some d =>
        have hc := hcpΔ.1 id d v0 hfv hlk.symm
        cases d with
        | cdecl _ =>
          obtain ⟨_, _, _, _, _, hvT, _, _⟩ := hc
          exact (UnivTcFullCicSound.isDefEqCastB_levelWF hvT).1
        | ldecl _ _ =>
          obtain ⟨_, _, _, _, _, _, _, _, _, hvT, _, _, _⟩ := hc
          exact (UnivTcFullCicSound.isDefEqCastB_levelWF hvT).1
    · rw [VLCtx.lookupFVar, hlu, ite_eq_right hS] at hlk; cases hlk

public section

theorem v2TrCastB_pushLam_none_of_lc {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} (hcl : env.Closed)
    {Δ : VLCtx} {d' : VExpr} {e : LkExpr} {e' : VExpr}
    (hNo : tcNoLitProjMData e = true) (hlc : lkExprLC e)
    (hcb : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ e e') :
    TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
      (Δ.pushLam none d') e (e'.liftN 1 0) :=
  dm_trCastB_pushLam_none_of_lc hcl hNo hlc hcb

theorem v2Sem_sort_of_vExprEquiv {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {fvSt : SfFVarStore}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    {Δ : VLCtx} {eE : LkExpr} {r' r2 : VExpr} {u : VLevel}
    (hNo : tcNoLitProjMData eE = true) (hlc : lkExprLC eE)
    (hIn : ∀ id, v2LkExprHasFVar id eE → fvSt id ≠ none)
    (hcp : lkExprNoFVar eE = false → v2CtxCompatCastB bud env lkenv lps v fvSt Δ)
    (htr : TrExprS env lkenv lps Δ eE r')
    (hveqv : vExprLevelEquiv r' r2)
    (hr2S : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
      False) lps.length v Δ.toVCtx r2 (.sort u)) :
    IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
      False) lps.length v Δ.toVCtx r2 r' (.sort u) ∧
    HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
      False) lps.length v Δ.toVCtx r' (.sort u) := by
  have hrWf := dm_levelWF_of_tr_compat hNo hlc hIn hcp htr
  have hdeq := v2Tc4_vExprLevelEquiv_isDefEqCastB hmE G hConst (vExprLevelEquiv_symm hveqv) hrWf
    hr2S
  exact ⟨hdeq, .trans (.symm hdeq) hdeq⟩

/-! ## 1. `v2SemDefEqRel` Combinators -/

/-- Any single `IsDefEqCastB` witness at ANY type `T1` automatically implies both `At` and `As`
in `v2SemDefEqRel` via `IsDefEqCastB.defeq_cast`! -/
theorem v2SemDefEqRel_of_anyType {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {t' s' T1 At As : VExpr}
    (h : IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ t' s' T1)
    (ht : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ t' At)
    (hs : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ s' As) :
    IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ t' s' At ∧
    IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ t' s' As :=
  ⟨.defeq_cast h ht, .symm (.defeq_cast (.symm h) hs)⟩

theorem v2SemDefEqRel_refl {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {fvSt : SfFVarStore} {eE : LkExpr}
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv) :
    v2SemDefEqRel bud env lkenv lps v fvSt eE eE := by
  refine ⟨fun u1 u2 v1 v2 h1 h2 hv1 hv2 => ?_, fun Δ t' s' _ _ ht hs _ _ At As h1 h2 => ?_⟩
  · rw [h1] at h2; injection h2 with hu; subst hu; rw [hv1] at hv2; injection hv2 with hv; subst hv
    exact VLevel.equiv_refl _
  · have hEq : t' = s' := v2TrExprS_det_of_nonInd hLkNi ht hs; subst hEq
    exact ⟨h1, h2⟩

theorem v2SemDefEqRel_of_eqv {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {fvSt : SfFVarStore} {tE sE : LkExpr}
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv) (hEqv : tE.eqv sE = true) :
    v2SemDefEqRel bud env lkenv lps v fvSt tE sE := by
  refine ⟨fun u1 u2 v1 v2 h1 h2 hv1 hv2 => ?_, fun Δ t' s' _ _ ht hs _ _ At As h1 h2 => ?_⟩
  · subst h1; subst h2; have hu := dm_eqv_sort hEqv; subst hu
    rw [hv1] at hv2; injection hv2 with hv; subst hv; exact VLevel.equiv_refl _
  · have ht2 : TrExprS env lkenv lps Δ sE t' := trExprS_of_eqv hEqv ht
    have hEq : t' = s' := v2TrExprS_det_of_nonInd hLkNi ht2 hs; subst hEq
    exact ⟨h1, h2⟩

theorem v2SemDefEqRel_of_sort_equiv {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {fvSt : SfFVarStore}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env) (hvPos : ∀ i < lps.length, 1 ≤ v i)
    {u1 u2 : LkLevel}
    (hEqv : ∀ v1 v2, lkLevelToVLevel lps u1 = some v1 → lkLevelToVLevel lps u2 = some v2 →
      v1.Equiv v2) :
    v2SemDefEqRel bud env lkenv lps v fvSt (.sort u1) (.sort u2) := by
  refine ⟨fun a1 a2 v1 v2 h1 h2 hv1 hv2 => by
      injection h1 with ha1; injection h2 with ha2; subst ha1; subst ha2; exact hEqv v1 v2 hv1 hv2,
    fun Δ t' s' hwf _ ht hs _ _ At As h1 h2 => ?_⟩
  cases ht with
  | @sort _ _ v1 hv1 =>
    cases hs with
    | @sort _ _ v2 hv2 =>
      have hwf1 : v1.WF lps.length := by
        have := (UnivTcFullCicSound.isDefEqCastB_levelWF h1).1; simpa [VExpr.LevelWF] using this
      have hwf2 : v2.WF lps.length := by
        have := (UnivTcFullCicSound.isDefEqCastB_levelWF h2).1; simpa [VExpr.LevelWF] using this
      exact v2SemDefEqRel_of_anyType
        (.sortDF hwf1 hwf2 (hEqv v1 v2 hv1 hv2) (dm_sort_eval_le7 G hvPos hwf h1)) h1 h2

theorem v2SemDefEqRel_of_const_equiv {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {fvSt : SfFVarStore}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    {nm : LkName} {us1 us2 : List LkLevel}
    (hEqv : ∀ v1 v2, lkLevelsToVLevels lps us1 = some v1 → lkLevelsToVLevels lps us2 = some v2 →
      VLevel.ListEquiv v1 v2) :
    v2SemDefEqRel bud env lkenv lps v fvSt (.const nm us1) (.const nm us2) := by
  refine ⟨(fun _ _ _ _ h1 => by cases h1), fun Δ t' s' _ _ ht hs _ _ At As h1 h2 => ?_⟩
  cases ht with
  | @const _ _ _ v1 hv1 =>
    cases hs with
    | @const _ _ _ v2 hv2 =>
      have hveq : vExprLevelEquiv (.const (lkNameToVName nm) v1) (.const (lkNameToVName nm) v2) :=
        ⟨rfl, hEqv v1 v2 hv1 hv2⟩
      exact v2SemDefEqRel_of_anyType
        (v2Tc4_vExprLevelEquiv_isDefEqCastB hmE G hConst hveq
          (UnivTcFullCicSound.isDefEqCastB_levelWF h2).1 h1) h1 h2

theorem v2SemDefEqRel_of_whnf_l {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {fvSt : SfFVarStore} {tE t1E sE : LkExpr}
    (hw : v2SemWhnfRel bud env lkenv lps v fvSt tE t1E)
    (hd : v2SemDefEqRel bud env lkenv lps v fvSt t1E sE) :
    v2SemDefEqRel bud env lkenv lps v fvSt tE sE := by
  refine ⟨fun u1 u2 v1 v2 h1 h2 hv1 hv2 => hd.1 u1 u2 v1 v2 (hw.2.2.2.1 u1 h1) h2 hv1 hv2,
    fun Δ t' s' hwf hcp ht hs hcbT hcbS At As hT hS => ?_⟩
  have hcpT : lkExprNoFVar tE = false → v2CtxCompatCastB bud env lkenv lps v fvSt Δ :=
    fun h => hcp (Or.inl h)
  have hcp1 : (lkExprNoFVar t1E = false ∨ lkExprNoFVar sE = false) →
      v2CtxCompatCastB bud env lkenv lps v fvSt Δ := fun h => hcp (h.imp (fun h1 => by
    cases h0 : lkExprNoFVar tE with
    | false => rfl
    | true => rw [v2FVarSuppRel_noFVar hw.2.2.1 h0] at h1; cases h1) id)
  obtain ⟨t1', ht1, hcb1, hdeq1⟩ := hw.2.2.2.2.2.2 Δ t' At hwf hcpT ht hcbT hT
  have h12 := (hd.2 Δ t1' s' hwf hcp1 ht1 hs hcb1 hcbS At As
    (.trans (.symm hdeq1) hdeq1) hS).1
  exact v2SemDefEqRel_of_anyType (.trans hdeq1 h12) hT hS

theorem v2SemDefEqRel_of_whnf_r {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {fvSt : SfFVarStore} {tE sE s1E : LkExpr}
    (hw : v2SemWhnfRel bud env lkenv lps v fvSt sE s1E)
    (hd : v2SemDefEqRel bud env lkenv lps v fvSt tE s1E) :
    v2SemDefEqRel bud env lkenv lps v fvSt tE sE :=
  v2SemDefEqRel_symm (v2SemDefEqRel_of_whnf_l hw (v2SemDefEqRel_symm hd))

theorem v2SemDefEqRel_of_pset_hit {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {pfx0 pfx : LkName} {ng0 ngIdx : Nat}
    {fvSt : SfFVarStore} {a0 b0 tE sE : LkExpr}
    (hNoT : tcNoLitProjMData tE = true) (hNoS : tcNoLitProjMData sE = true)
    (hNotFrT : lkExprNoFVar tE = false → ¬ lkExprFVarsGenFresh pfx0 ng0 tE)
    (hNotFrS : lkExprNoFVar sE = false → ¬ lkExprFVarsGenFresh pfx0 ng0 sE)
    (hEqv : (a0.eqv tE = true ∧ b0.eqv sE = true) ∨ (a0.eqv sE = true ∧ b0.eqv tE = true))
    (hVal : v2Sem_psetEntryValid bud env lkenv lps v pfx0 pfx ng0 ngIdx fvSt .defEq a0 b0) :
    v2SemDefEqRel bud env lkenv lps v fvSt tE sE := by
  have hOf : ∀ {x0 y0 xE yE : LkExpr},
      tcNoLitProjMData xE = true → tcNoLitProjMData yE = true →
      (lkExprNoFVar xE = false → ¬ lkExprFVarsGenFresh pfx0 ng0 xE) →
      (lkExprNoFVar yE = false → ¬ lkExprFVarsGenFresh pfx0 ng0 yE) →
      x0.eqv xE = true → y0.eqv yE = true →
      v2Sem_psetEntryValid bud env lkenv lps v pfx0 pfx ng0 ngIdx fvSt .defEq x0 y0 →
      v2SemDefEqRel bud env lkenv lps v fvSt xE yE := by
    intro x0 y0 xE yE hNoX hNoY hnfFrX hnfFrY hx hy hV
    obtain ⟨_, _, hNmX0, hNmY0, hSort, hCl, hOp⟩ := hV
    have hFpX := lkExpr_eqv_fvar_props (pfx := pfx0) (idx :=
      ng0) hNmX0 (v2Tc4_noMData_of_noLitProjMData hNoX) hx
    have hFpY := lkExpr_eqv_fvar_props (pfx := pfx0) (idx :=
      ng0) hNmY0 (v2Tc4_noMData_of_noLitProjMData hNoY) hy
    refine ⟨fun u1 u2 v1 v2 h1 h2 hv1 hv2 => ?_, fun Δ t' s' hwf hcp ht hs hcbT hcbS At As hT hS =>
      ?_⟩
    · subst h1; subst h2
      cases x0 with
      | sort u1' =>
        cases y0 with
        | sort u2' =>
          have hxu := dm_eqv_sort hx; have hyu := dm_eqv_sort hy; subst hxu; subst hyu
          exact hSort u1' u2' v1 v2 rfl rfl hv1 hv2
        | _ => simp [LkExpr.eqv, LkExpr.eqWith] at hy
      | _ => simp [LkExpr.eqv, LkExpr.eqWith] at hx
    · have ht0 := trExprS_of_eqv (lkExpr_eqv_symm _ _ hx) ht
      have hs0 := trExprS_of_eqv (lkExpr_eqv_symm _ _ hy) hs
      have hcbT0 := v2TrCastB_of_eqv (lkExpr_eqv_symm _ _ hx) hcbT
      have hcbS0 := v2TrCastB_of_eqv (lkExpr_eqv_symm _ _ hy) hcbS
      cases hnx : lkExprNoFVar xE with
      | true =>
        cases hny : lkExprNoFVar yE with
        | true =>
          exact hCl (hFpX.1.trans hnx) (hFpY.1.trans hny) Δ t' s' hwf ht0 hs0 hcbT0 hcbS0 At As hT
            hS
        | false =>
          rcases hOp (Or.inr (hFpY.1.trans hny)) with ⟨_, hFrY0⟩ | hAll
          · exact False.elim (hnfFrY hny (hFpY.2.mp hFrY0))
          · exact hAll Δ t' s' hwf (hcp (Or.inr hny)) ht0 hs0 hcbT0 hcbS0 At As hT hS
      | false =>
        rcases hOp (Or.inl (hFpX.1.trans hnx)) with ⟨hFrX0, _⟩ | hAll
        · exact False.elim (hnfFrX hnx (hFpX.2.mp hFrX0))
        · exact hAll Δ t' s' hwf (hcp (Or.inl hnx)) ht0 hs0 hcbT0 hcbS0 At As hT hS
  rcases hEqv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hOf hNoT hNoS hNotFrT hNotFrS h1 h2 hVal
  · exact v2SemDefEqRel_symm (hOf hNoS hNoT hNotFrS hNotFrT h1 h2 hVal)

theorem v2SemDefEqRel_app_congr {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {fvSt : SfFVarStore}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    {f1E f2E a1E a2E : LkExpr}
    (hF : v2SemDefEqRel bud env lkenv lps v fvSt f1E f2E)
    (hA : v2SemDefEqRel bud env lkenv lps v fvSt a1E a2E) :
    v2SemDefEqRel bud env lkenv lps v fvSt (.app f1E a1E) (.app f2E a2E) := by
  refine ⟨(fun _ _ _ _ h1 => by cases h1), fun Δ t' s' hwf hcp ht hs hcbT hcbS At As h1 h2 => ?_⟩
  cases ht with
  | @app _ _ _ f1' a1' htrF1 htrA1 =>
    cases hs with
    | @app _ _ _ f2' a2' htrF2 htrA2 =>
      cases hcbT with
      | app hcbF1 hcbA1 =>
        cases hcbS with
        | app hcbF2 hcbA2 =>
          have hcpF : (lkExprNoFVar f1E = false ∨ lkExprNoFVar f2E = false) →
              v2CtxCompatCastB bud env lkenv lps v fvSt Δ := fun h => hcp (by
            rcases h with h1 | h2
            · exact Or.inl (by simp [lkExprNoFVar, h1])
            · exact Or.inr (by simp [lkExprNoFVar, h2]))
          have hcpA : (lkExprNoFVar a1E = false ∨ lkExprNoFVar a2E = false) →
              v2CtxCompatCastB bud env lkenv lps v fvSt Δ := fun h => hcp (by
            rcases h with h1 | h2
            · exact Or.inl (by simp [lkExprNoFVar, h1])
            · exact Or.inr (by simp [lkExprNoFVar, h2]))
          obtain ⟨A1, B1, hf1, ha1⟩ := hmE.metaCast.app_inv h1
          obtain ⟨A2, B2, hf2, ha2⟩ := hmE.metaCast.app_inv h2
          have hf12 := (hF.2 Δ f1' f2' hwf hcpF htrF1 htrF2 hcbF1 hcbF2
            (.forallE A1 B1) (.forallE A2 B2) hf1 hf2).1
          have ha12 := (hA.2 Δ a1' a2' hwf hcpA htrA1 htrA2 hcbA1 hcbA2 A1 A2 ha1 ha2).1
          exact v2SemDefEqRel_of_anyType (.appDF hf12 ha12) h1 h2

theorem v2SemDefEqRel_of_appSpine {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {fvSt : SfFVarStore}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    {f1E f2E : LkExpr} :
    ∀ {as1 as2 : List LkExpr}, as1.length = as2.length →
      v2SemDefEqRel bud env lkenv lps v fvSt f1E f2E →
      (∀ (i : Nat) (h1 : i < as1.length) (h2 : i < as2.length),
        v2SemDefEqRel bud env lkenv lps v fvSt as1[i] as2[i]) →
      v2SemDefEqRel bud env lkenv lps v fvSt (lkMkAppSpine f1E as1) (lkMkAppSpine f2E as2) := by
  intro as1; induction as1 generalizing f1E f2E with
  | nil =>
    intro as2 hlen hF _
    cases as2 with
    | nil => exact hF
    | cons _ _ => simp at hlen
  | cons a1 tl1 ih =>
    intro as2 hlen hF hArgs
    cases as2 with
    | nil => simp at hlen
    | cons a2 tl2 =>
      simp only [lkMkAppSpine, List.foldl_cons]
      refine ih (by simp at hlen; exact hlen)
        (v2SemDefEqRel_app_congr hmE hF (hArgs 0 (by simp) (by simp)))
        fun i h1 h2 => hArgs (i + 1) (by simp; omega) (by simp; omega)

/-! ## 2. Proof Irrelevance, Eta, and Well-Sortedness under `v2Sort7Type` -/

/-- Type uniqueness rules out `is_prop = true` on any type `t' : Sort u1`! -/
theorem v2Sem_isProp_false_of_sort {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env) (hvPos : ∀ i < U, 1 ≤ v i)
    {Γ : List VExpr} {t' ty' : VExpr} {u1 : VLevel}
    (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (htS : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ t' (.sort u1))
    (htTy : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ t' ty')
    (hTy0 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
      False) U v Γ ty' (.sort .zero)) :
    False := by
  have hdeq : IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
    False) U v Γ ty' (.sort u1) (.sort .zero) :=
    v2Tc4_type_uniq_castB G hvPos hwf htTy htS (by simp [VLevel.eval]) hTy0
  have hu1Zero : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
    False) U v Γ (.sort u1) (.sort .zero) :=
    .trans (.symm hdeq) hdeq
  have hu1Le7 : u1.eval v + 1 ≤ 8 := dm_sort_eval_le7 G hvPos hwf hu1Zero
  have hu1Wf : u1.WF U := by
    have := (UnivTcFullCicSound.isDefEqCastB_levelWF hu1Zero).1; simpa [VExpr.LevelWF] using this
  have hu1Succ : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ
      (.sort u1) (.sort (.succ u1)) := .sortDF hu1Wf hu1Wf (VLevel.equiv_refl _) hu1Le7
  have heq : (VLevel.succ u1).Equiv .zero := v2Tc4_type_uniq_sort G hvPos hwf hu1Succ hu1Zero
  have hv0 := heq v; simp [VLevel.eval] at hv0

/-- A lambda expression NEVER has a `.sort u` type in `HasTypeCastB (fun k => k ≤ 8)`. -/
theorem v2Sem_lam_not_sort {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env) (hvPos : ∀ i < U, 1 ≤ v i)
    {Γ : List VExpr} {D b : VExpr} {u : VLevel}
    (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (h : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
      False) U v Γ (.lam D b) (.sort u)) :
    False := by
  obtain ⟨_, B, _, _, _, _, hPi⟩ := v2Tc4_lam_inv G hvPos hwf h
  exact v2ni_pi_sort_disj boundedHierarchy8 G hvPos hwf hPi h

/-- Proof-irrelevance soundness for `v2SemDefEqRel` (universal in `Δ`!). -/
theorem v2SemDefEqRel_of_proofIrrel {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {fvSt : SfFVarStore}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i)
    {tE sE tTyE sTyE : LkExpr}
    (hInTTy : ∀ id, v2LkExprHasFVar id tTyE → fvSt id ≠ none)
    (hInSTy : ∀ id, v2LkExprHasFVar id sTyE → fvSt id ≠ none)
    (hInfT : v2SemInferRel bud env lkenv lps v fvSt true tE tTyE)
    (hInfS : v2SemInferRel bud env lkenv lps v fvSt true sE sTyE)
    (hTNotSort : ∀ u0, tTyE ≠ .sort u0)
    (hSNotSort8 : ∀ u0 u0', sTyE = .sort u0 → lkLevelToVLevel lps u0 = some u0' → u0'.eval v ≤ 7)
    (hPropT : ∀ (Δ1 : VLCtx) (e1' T1 : VExpr),
      CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ1.toVCtx →
      (lkExprNoFVar tTyE = false → v2CtxCompatCastB bud env lkenv lps v fvSt Δ1) →
      TrExprS env lkenv lps Δ1 tTyE e1' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ1 tTyE e1' →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Δ1.toVCtx e1' T1 →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Δ1.toVCtx e1' (.sort .zero))
    (hDeqTy : v2SemDefEqRel bud env lkenv lps v fvSt tTyE sTyE) :
    v2SemDefEqRel bud env lkenv lps v fvSt tE sE := by
  refine ⟨fun u1 _ _ _ h1 => False.elim (hTNotSort (.succ u1) (hInfT.2.2.2.2.1 rfl u1 h1)),
    fun Δ t' s' hwf hcp ht hs hcbT hcbS At As hT hS => ?_⟩
  have hcpT : lkExprNoFVar tE = false → v2CtxCompatCastB bud env lkenv lps v fvSt Δ :=
    fun h => hcp (Or.inl h)
  have hcpS : lkExprNoFVar sE = false → v2CtxCompatCastB bud env lkenv lps v fvSt Δ :=
    fun h => hcp (Or.inr h)
  have hcpTTy : lkExprNoFVar tTyE = false → v2CtxCompatCastB bud env lkenv lps v fvSt Δ :=
    fun h => hcpT (by
      cases h0 : lkExprNoFVar tE with
      | false => rfl
      | true => rw [v2FVarSuppRel_noFVar hInfT.2.2.2.1 h0] at h; cases h)
  have hcpSTy : lkExprNoFVar sTyE = false → v2CtxCompatCastB bud env lkenv lps v fvSt Δ :=
    fun h => hcpS (by
      cases h0 : lkExprNoFVar sE with
      | false => rfl
      | true => rw [v2FVarSuppRel_noFVar hInfS.2.2.2.1 h0] at h; cases h)
  obtain ⟨rT', rT2, htrRT, hcbRT, hveqT, htRT2, hGoodT⟩ :=
    hInfT.2.2.2.2.2.2 rfl Δ t' At hwf hcpT ht hcbT hT
  obtain ⟨uT, huTLe, hrT2S⟩ := hGoodT hTNotSort
  obtain ⟨hdeqRT2, hrT'S⟩ := v2Sem_sort_of_vExprEquiv hmE G hConst hInfT.1 hInfT.2.1 hInTTy hcpTTy
    htrRT hveqT hrT2S
  have htRT' : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
    False) lps.length v Δ.toVCtx t' rT' :=
    .defeq huTLe hdeqRT2 htRT2
  have hrT0 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
    False) lps.length v Δ.toVCtx rT' (.sort .zero) :=
    hPropT Δ rT' (.sort uT) hwf hcpTTy htrRT hcbRT hrT'S
  obtain ⟨rS', rS2, htrRS, hcbRS, hveqS, hsRS2, hGoodS⟩ :=
    hInfS.2.2.2.2.2.2 rfl Δ s' As hwf hcpS hs hcbS hS
  have hsRT' : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
    False) lps.length v Δ.toVCtx s' rT' := by
    by_cases hSs : ∃ u0, sTyE = .sort u0
    · obtain ⟨u0, hEqS⟩ := hSs
      rw [hEqS] at htrRS; cases htrRS with
      | @sort _ _ u0' hu0' =>
        have hu7 := hSNotSort8 u0 u0' hEqS hu0'
        have huWf := Spec.lkLevelToVLevel_wf hu0'
        have hrS'S : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lps.length v Δ.toVCtx
            (.sort u0') (.sort (.succ u0')) :=
          .sortDF huWf huWf (VLevel.equiv_refl _) (by change u0'.eval v + 1 ≤ 8; omega)
        have hdeqRS := (hDeqTy.2 Δ rT' (.sort u0') hwf
          (fun hor => hor.elim hcpTTy hcpSTy) htrRT (hEqS ▸ .sort hu0') hcbRT hcbRS
          (.sort .zero) (.sort (.succ u0')) hrT0 hrS'S).1
        have hu0Zero : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lps.length v Δ.toVCtx
            (.sort u0') (.sort .zero) := .trans (.symm hdeqRS) hdeqRS
        have heq0 := v2Tc4_type_uniq_sort G hvPos hwf hrS'S hu0Zero
        have hv0 := heq0 v; simp [VLevel.eval] at hv0
    · have hNotS : ∀ u0, sTyE ≠ .sort u0 := fun u0 h => hSs ⟨u0, h⟩
      obtain ⟨uS, huSLe, hrS2S⟩ := hGoodS hNotS
      obtain ⟨hdeqRS2, hrS'S⟩ := v2Sem_sort_of_vExprEquiv hmE G hConst hInfS.1 hInfS.2.1 hInSTy
        hcpSTy
        htrRS hveqS hrS2S
      have hsRS' : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Δ.toVCtx s' rS' :=
        .defeq huSLe hdeqRS2 hsRS2
      have hdeqTy := (hDeqTy.2 Δ rT' rS' hwf (fun hor => hor.elim hcpTTy hcpSTy)
        htrRT htrRS hcbRT hcbRS (.sort .zero) (.sort uS) hrT0 hrS'S).2
      exact .defeq huSLe (.symm hdeqTy) hsRS'
  exact v2SemDefEqRel_of_anyType (.proofIrrel hrT0 htRT' hsRT') hT hS

/-- Eta-expansion soundness for `v2SemDefEqRel` (universal in `Δ`!). -/
theorem v2SemDefEqRel_of_eta {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {fvSt : SfFVarStore}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hcl : env.Closed)
    {tE sE sTyE bd body : LkExpr} {bn : LkName} {bi : LkBinderInfo}
    (hNoS : tcNoLitProjMData sE = true) (hlcS : lkExprLC sE)
    (hInSTy : ∀ id, v2LkExprHasFVar id sTyE → fvSt id ≠ none)
    (hInfS : v2SemInferRel bud env lkenv lps v fvSt true sE sTyE)
    (hWhnfS : v2SemWhnfRel bud env lkenv lps v fvSt sTyE (.forallE bn bd body bi))
    (hDeqEta : v2SemDefEqRel bud env lkenv lps v fvSt tE (.lam bn bd (.app sE (.bvar 0)) bi)) :
    v2SemDefEqRel bud env lkenv lps v fvSt tE sE := by
  have hSNotSort : ∀ u0, sTyE ≠ .sort u0 := fun u0 hEq => by
    have h := hWhnfS.2.2.2.1 u0 hEq; cases h
  refine ⟨fun _ u2 _ _ _ h2 => False.elim (hSNotSort (.succ u2) (hInfS.2.2.2.2.1 rfl u2 h2)),
    fun Δ t' s' hwf hcp ht hs hcbT hcbS At As hT hS => ?_⟩
  have hcpS : lkExprNoFVar sE = false → v2CtxCompatCastB bud env lkenv lps v fvSt Δ :=
    fun h => hcp (Or.inr h)
  have hcpSTy : lkExprNoFVar sTyE = false → v2CtxCompatCastB bud env lkenv lps v fvSt Δ :=
    fun h => hcpS (by
      cases h0 : lkExprNoFVar sE with
      | false => rfl
      | true => rw [v2FVarSuppRel_noFVar hInfS.2.2.2.1 h0] at h; cases h)
  have hcpPi : lkExprNoFVar (.forallE bn bd body bi) = false →
      v2CtxCompatCastB bud env lkenv lps v fvSt Δ := fun h => hcpSTy (by
    cases h0 : lkExprNoFVar sTyE with
    | false => rfl
    | true => rw [v2FVarSuppRel_noFVar hWhnfS.2.2.1 h0] at h; cases h)
  have hcpEta : (lkExprNoFVar tE = false ∨ lkExprNoFVar (.lam bn bd (.app sE (.bvar 0)) bi) =
    false) →
      v2CtxCompatCastB bud env lkenv lps v fvSt Δ := fun hor => by
    rcases hor with h1 | h2
    · exact hcp (Or.inl h1)
    · simp only [lkExprNoFVar, Bool.and_true, Bool.and_eq_false_iff] at h2
      rcases h2 with hbd | hs0
      · exact hcpPi (by simp [lkExprNoFVar, hbd])
      · exact hcpS hs0
  obtain ⟨r', r2, htrR, hcbR, hveqv, hsR2, hGood⟩ :=
    hInfS.2.2.2.2.2.2 rfl Δ s' As hwf hcpS hs hcbS hS
  obtain ⟨u, huLe, hr2S⟩ := hGood hSNotSort
  obtain ⟨hdeqR2, hr'S⟩ := v2Sem_sort_of_vExprEquiv hmE G hConst hInfS.1 hInfS.2.1 hInSTy hcpSTy
    htrR hveqv hr2S
  have hsR' : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
    False) lps.length v Δ.toVCtx s' r' :=
    .defeq huLe hdeqR2 hsR2
  obtain ⟨pi', htrPi, hcbPi, hdeqPi⟩ := hWhnfS.2.2.2.2.2.2 Δ r' (.sort u) hwf hcpSTy htrR hcbR hr'S
  cases htrPi with
  | @forallE _ _ _ _ _ D' B' htrD _ =>
    cases hcbPi with
    | forallE hcbD _ =>
      have hPiS : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Δ.toVCtx
          (.forallE D' B') (.sort u) := .trans (.symm hdeqPi) hdeqPi
      have hsPi : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Δ.toVCtx
          s' (.forallE D' B') := .defeq huLe hdeqPi hsR'
      obtain ⟨uD, huDLe, hDS⟩ := hmE.metaCast.pi_inv hPiS
      let sEta' := VExpr.lam D' (.app (s'.liftN 1 0) (.bvar 0))
      have htrEta : TrExprS env lkenv lps Δ (.lam bn bd (.app sE (.bvar 0)) bi) sEta' :=
        .lam htrD (.app (dm_trExprS_pushLam_none_of_lc hcl hlcS hs) (.bvar rfl))
      have hcbEta : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ
          (.lam bn bd (.app sE (.bvar 0)) bi) sEta' :=
        .lam hcbD (.app (dm_trCastB_pushLam_none_of_lc hcl hNoS hlcS hcbS) (.bvar rfl))
      have hEtaS : IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Δ.toVCtx
          sEta' s' (.forallE D' B') := .eta huDLe hsPi hDS
      have hEtaT : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Δ.toVCtx
          sEta' (.forallE D' B') := .trans hEtaS (.symm hEtaS)
      have htEta := (hDeqEta.2 Δ t' sEta' hwf hcpEta ht htrEta hcbT hcbEta
        At (.forallE D' B') hT hEtaT).2
      exact v2SemDefEqRel_of_anyType (.trans htEta hEtaS) hT hS

private theorem dm_trExprS_pushLet {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {ty' val' : VExpr}
    {x : LkExpr} {x' : VExpr} (hlc : lkExprLC x) (htr : TrExprS env lkenv lps Δ x x') :
    TrExprS env lkenv lps (Δ.pushLet none ty' val') x x' := by
  have hRec : ∀ {esMid esTail : List (Option LkName × VLocalDecl)} {ty' val' : VExpr}
      {x : LkExpr} {x' : VExpr},
      x.structLooseBVarRange ≤ esMid.length →
      TrExprS env lkenv lps ⟨esMid ++ esTail⟩ x x' →
      TrExprS env lkenv lps ⟨esMid ++ (none, .vlet ty' val') :: esTail⟩ x x' := by
    intro esMid esTail ty' val' x x' hb htr
    generalize hΔ : (⟨esMid ++ esTail⟩ : VLCtx) = Δ0 at htr
    induction htr generalizing esMid with
    | bvar hlu =>
      subst hΔ; simp only [LkExpr.structLooseBVarRange] at hb
      have go : ∀ (xs : List (Option LkName × VLocalDecl)) (j : Nat) (r : VExpr),
          j < xs.length → vLCtxLookupBVar (xs ++ esTail) j = some r →
          vLCtxLookupBVar (xs ++ (none, .vlet ty' val') :: esTail) j = some r := by
        intro xs; induction xs with
        | nil => intro _ _ hj; cases hj
        | cons hd tl ih =>
          intro j r hj h; rcases hd with ⟨_, d⟩; cases d with
          | vlam _ =>
            cases j with
            | zero => exact h
            | succ j' =>
              simp only [List.cons_append, vLCtxLookupBVar] at h ⊢
              cases h0 : vLCtxLookupBVar (tl ++ esTail) j' with
              | none => rw [h0] at h; cases h
              | some r0 =>
                rw [h0] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
                rw [ih j' r0 (by simp at hj; omega) h0]; rfl
          | vlet _ _ =>
            cases j with
            | zero => exact h
            | succ j' => exact ih j' r (by simp at hj; omega) h
      exact .bvar (go esMid _ _ (by omega) hlu)
    | fvar hlu =>
      subst hΔ
      have goF : ∀ (xs : List (Option LkName × VLocalDecl)) (id : LkName) (r : VExpr),
          vLCtxLookupFVar (xs ++ esTail) id = some r →
          vLCtxLookupFVar (xs ++ (none, .vlet ty' val') :: esTail) id = some r := by
        intro xs; induction xs with
        | nil => intro id r h; exact h
        | cons hd tl ih =>
          intro id r h; rcases hd with ⟨o, d⟩
          cases o with
          | none =>
            cases d with
            | vlam _ =>
              simp only [List.cons_append, vLCtxLookupFVar] at h ⊢
              cases h0 : vLCtxLookupFVar (tl ++ esTail) id with
              | none => rw [h0] at h; cases h
              | some r0 =>
                rw [h0] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
                rw [ih id r0 h0]; rfl
            | vlet _ _ => exact ih id r h
          | some nm =>
            by_cases he : (nm == id) = true
            · cases d <;> simpa [List.cons_append, vLCtxLookupFVar, he] using h
            · have hf : (nm == id) = false := by cases h1 : (nm == id) <;> simp_all
              cases d with
              | vlam _ =>
                simp only [List.cons_append, vLCtxLookupFVar, hf, Bool.false_eq_true,
                  ↓reduceIte] at h ⊢
                cases h0 : vLCtxLookupFVar (tl ++ esTail) id with
                | none => rw [h0] at h; cases h
                | some r0 =>
                  rw [h0] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
                  rw [ih id r0 h0]; rfl
              | vlet _ _ =>
                simp only [List.cons_append, vLCtxLookupFVar, hf, Bool.false_eq_true,
                  ↓reduceIte] at h ⊢
                exact ih id r h
      exact .fvar (goF esMid _ _ hlu)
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
        simp [VLCtx.toVCtx, UnivTcInferCoreWpBase.vLCtxToVCtx_append, vLCtxToVCtx]
      exact .letE (iht (by omega) rfl) (ihv (by omega) rfl) (hCtx.symm ▸ hty) (hCtx.symm ▸ hval)
        (ihb (esMid := (none, .vlet _ _) :: esMid) (by simp; omega) rfl)
    | lit => exact .lit
    | mdata _ ih => subst hΔ; exact .mdata (ih hb rfl)
    | proj _ heT hP ih =>
      subst hΔ
      have hCtx : (⟨esMid ++ (none, .vlet ty' val') :: esTail⟩ : VLCtx).toVCtx =
          (⟨esMid ++ esTail⟩ : VLCtx).toVCtx := by
        simp [VLCtx.toVCtx, UnivTcInferCoreWpBase.vLCtxToVCtx_append, vLCtxToVCtx]
      exact .proj (ih hb rfl) (hCtx.symm ▸ heT) (hCtx.symm ▸ hP)
  exact hRec (esMid := []) (esTail := Δ.entries) (by simpa [lkExprLC] using hlc)
    (by cases Δ; exact htr)

/-- Every locally-closed `v2Sort7Type` expression well-typed in `HasTypeCastB (fun u => u ≤ 8)`
is EITHER a type (`e' : Sort u`) OR has a well-sorted type (`T : Sort u` with `u.eval v ≤ 8`)! -/
theorem v2_sort7_hasTypeCastB_sortOrWellSorted {bud env lkenv lps v fvSt}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) :
    ∀ {Δ : VLCtx} {e : LkExpr} {e' T : VExpr},
      CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx →
      SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v fvSt Δ →
      (∀ id, v2LkExprHasFVar id e → fvSt id ≠ none) →
      lkExprLC e → tcNoLitProjMData e = true → v2Sort7Type lps v e →
      TrExprS env lkenv lps Δ e e' →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e' T →
      (∃ u : VLevel, HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Δ.toVCtx e' (.sort u)) ∨
      (∃ u : VLevel, u.eval v ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
          False) lps.length v Δ.toVCtx T (.sort u)) := by
  have hcoh := UnivV2Tc4Part2Lctx2.v2Tc4_trExprCohSub_of_nonInd (bud := bud) (env := env) (lps :=
    lps) (v := v) hLkNi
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
      SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lkenv lps v fvSt (Δ.pushLam none D) := by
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
      TrExprS env lkenv lps (Δ.pushLet none ty' val') x x' := fun hlc htr =>
    dm_trExprS_pushLet hlc htr
  have hCompatLet : ∀ {Δ : VLCtx} {ty' val' : VExpr},
      SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v fvSt Δ →
      SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lkenv lps v fvSt (Δ.pushLet none ty' val') := by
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
      ∀ (is6 : Bool) (esMid : List (Option LkName × VLocalDecl)) (T : VExpr),
      Δ0 = ⟨esMid ++ esTail⟩ →
      CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v (⟨esMid ++ esTail⟩ : VLCtx).toVCtx →
      SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lkenv lps v fvSt ⟨esMid ++ esTail⟩ →
      (∀ i v0, i < esMid.length → vLCtxLookupBVar (esMid ++ esTail) i = some v0 →
        ∀ T', HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          (⟨esMid ++ esTail⟩ : VLCtx).toVCtx v0 T' →
          ∃ u : VLevel, u.eval v ≤ 8 ∧
            HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              (⟨esMid ++ esTail⟩ : VLCtx).toVCtx T' (.sort u)) →
      (∀ id, v2LkExprHasFVar id x → fvSt id ≠ none) →
      x.structLooseBVarRange ≤ esMid.length → tcNoLitProjMData x = true →
      (if is6 then v2Sort6Bound lps v x else v2Sort7Type lps v x) →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
        (⟨esMid ++ esTail⟩ : VLCtx).toVCtx x' T →
      if is6 then
        ∃ u : VLevel, u.eval v ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            (⟨esMid ++ esTail⟩ : VLCtx).toVCtx T (.sort u)
      else
        (∃ u : VLevel, HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          (⟨esMid ++ esTail⟩ : VLCtx).toVCtx x' (.sort u)) ∨
        (∃ u : VLevel, u.eval v ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            (⟨esMid ++ esTail⟩ : VLCtx).toVCtx T (.sort u)) := by
    intro esTail Δ0 x x' htr
    induction htr with
    | @bvar _ i v0 hlu =>
      intro is6 esMid T hΔ _ _ hBv _ hBvr _ _ hT
      subst hΔ; simp only [LkExpr.structLooseBVarRange] at hBvr
      have hr := hBv i v0 (by omega) hlu T hT
      cases is6
      · exact Or.inr hr
      · exact hr
    | @fvar _ fid v0 hlu =>
      intro is6 esMid T hΔ hwf hcp _ hFv _ _ _ hT
      subst hΔ; have hne := hFv fid rfl
      have hr : ∃ u : VLevel, u.eval v ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            (⟨esMid ++ esTail⟩ : VLCtx).toVCtx T (.sort u) := by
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
      cases is6
      · exact Or.inr hr
      · exact hr
    | @sort _ uE u' hu =>
      intro is6 esMid T hΔ hwf _ _ _ _ _ hSb hT
      subst hΔ; have huWf : u'.WF lps.length := Spec.lkLevelToVLevel_wf hu
      cases is6 with
      | true =>
        have huLe6 : u'.eval v ≤ 6 := hSb u' hu
        have hS1 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            (⟨esMid ++ esTail⟩ : VLCtx).toVCtx (.sort u') (.sort (.succ u')) :=
          .sortDF huWf huWf (fun _ => rfl) (by omega)
        have hS2 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            (⟨esMid ++ esTail⟩ : VLCtx).toVCtx (.sort (.succ u')) (.sort (.succ (.succ u'))) :=
          .sortDF huWf huWf (fun _ => rfl) (by simp only [VLevel.eval]; omega)
        have hEq := v2Tc4_type_uniq_castB G hvPos hwf hS1 hT (by simp only [VLevel.eval]; omega) hS2
        exact ⟨.succ (.succ u'), by simp only [VLevel.eval]; omega, .trans (.symm hEq) hEq⟩
      | false =>
        exact Or.inl ⟨.succ u', .sortDF huWf huWf (fun _ => rfl) (dm_sort_eval_le7 G hvPos hwf hT)⟩
    | const hus =>
      intro is6 esMid T hΔ hwf _ _ _ _ _ _ hT
      subst hΔ
      have hr := hConstSort (Spec.lkLevelsToVLevels_wf hus).2 hwf hT
      cases is6
      · exact Or.inr hr
      · exact hr
    | app _ _ ihf _ =>
      intro is6 esMid T hΔ hwf hcp hBv hFv hBvr hNo hSb hT
      subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
      obtain ⟨A0, B0, hfT, haT⟩ := hmE.metaCast.app_inv hT
      have hPiS : ∃ uPi : VLevel, uPi.eval v ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            (⟨esMid ++ esTail⟩ : VLCtx).toVCtx (.forallE A0 B0) (.sort uPi) := by
        cases is6 with
        | true => exact ihf true esMid _ rfl hwf hcp hBv (fun id h =>
          hFv id (Or.inl h)) (by omega) hNo.1 hSb.1 hfT
        | false =>
          rcases ihf false esMid _ rfl hwf hcp hBv (fun id h =>
            hFv id (Or.inl h)) (by omega) hNo.1 hSb.1 hfT with
            ⟨_, hfS⟩ | hOk
          · exact False.elim (v2ni_pi_sort_disj boundedHierarchy8 G hvPos hwf hfT hfS)
          · exact hOk
      obtain ⟨uPi, _, hPiS⟩ := hPiS
      obtain ⟨uA, huALe, hAS⟩ := hmE.metaCast.pi_inv hPiS
      obtain ⟨uB, huBLe, hBS⟩ := hmE.metaCast.pi_inv_cod hPiS
      have hBeta := IsDefEqCastB.beta huALe hAS hBS haT
      have hBInstS : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          (⟨esMid ++ esTail⟩ : VLCtx).toVCtx (B0.inst _ 0) (.sort uB) :=
        IsDefEqCastB.trans (.symm hBeta) hBeta
      have hEq := v2Tc4_type_uniq_castB G hvPos hwf (.appDF hfT haT) hT huBLe hBInstS
      have hr : ∃ u : VLevel, u.eval v ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            (⟨esMid ++ esTail⟩ : VLCtx).toVCtx T (.sort u) := ⟨uB, huBLe, .trans (.symm hEq) hEq⟩
      cases is6
      · exact Or.inr hr
      · exact hr
    | @lam _ _ _ body _ D body' _ _ _ ihb =>
      intro is6 esMid T hΔ hwf hcp hBv hFv hBvr hNo hSb hT
      subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
      have hS6B : v2Sort6Bound lps v body := by cases is6 <;> exact hSb.2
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
      obtain ⟨uB, huBLe, hBS⟩ := ihb true ((none, .vlam D) :: esMid) B0 rfl hwf1 (hCompatLam hcp)
        hBv1
        (fun id h => hFv id (Or.inr h)) (by simp only [List.length_cons]; omega) hNo.2 hS6B hbB
      have hImLe : (VLevel.imax uD uB).eval v ≤ 8 := by
        simp only [VLevel.eval, Nat.max_def]; split <;> (try split) <;> omega
      have hPiS : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
          (⟨esMid ++ esTail⟩ : VLCtx).toVCtx (.forallE D B0) (.sort (.imax uD uB)) :=
        .forallEDF huDLe huBLe hDS hBS
      have hEq := v2Tc4_type_uniq_castB G hvPos hwf hLamPi hT hImLe hPiS
      have hr : ∃ u : VLevel, u.eval v ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            (⟨esMid ++ esTail⟩ : VLCtx).toVCtx T (.sort u) :=
        ⟨.imax uD uB, hImLe, .trans (.symm hEq) hEq⟩
      cases is6
      · exact Or.inr hr
      · exact hr
    | @forallE _ _ _ _ _ D B' _ _ ihd ihb =>
      intro is6 esMid T hΔ hwf hcp hBv hFv hBvr hNo hSb hT
      subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
      obtain ⟨uD, huDLe, hDS⟩ := hmE.metaCast.pi_inv hT
      obtain ⟨uB, huBLe, hBS⟩ := hmE.metaCast.pi_inv_cod hT
      cases is6 with
      | false => exact Or.inl ⟨.imax uD uB, .forallEDF huDLe huBLe hDS hBS⟩
      | true =>
        obtain ⟨u1, _, hSu1⟩ := ihd true esMid _ rfl hwf hcp hBv (fun id h =>
          hFv id (Or.inl h)) (by omega) hNo.1 hSb.1 hDS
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
        obtain ⟨u2, _, hSu2⟩ := ihb true ((none, .vlam D) :: esMid) _ rfl hwf1 (hCompatLam hcp) hBv1
          (fun id h => hFv id (Or.inr h)) (by simp only [List.length_cons]; omega) hNo.2 hSb.2 hBS
        have huB7 := v2_hasTypeCastB_sort_le7 G hvPos hwf1 hSu2
        have hIm7 : (VLevel.imax uD uB).eval v ≤ 7 := by
          simp only [VLevel.eval, Nat.max_def]; split <;> (try split) <;> omega
        have hWfD := v2Tc4_isDefEqCastB_levelWF_type hwf hDS
        have hWfB := v2Tc4_isDefEqCastB_levelWF_type hwf1 hBS
        have hImWf : (VLevel.imax uD uB).WF lps.length := ⟨hWfD, hWfB⟩
        have hPiS1 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            (⟨esMid ++ esTail⟩ : VLCtx).toVCtx (.forallE D B') (.sort (.imax uD uB)) :=
          .forallEDF huDLe huBLe hDS hBS
        have hS2 : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            (⟨esMid ++ esTail⟩ : VLCtx).toVCtx (.sort (.imax uD uB)) (.sort (.succ (.imax uD uB)))
              :=
          .sortDF hImWf hImWf (fun _ => rfl) (by omega)
        have hSucc8 : (VLevel.succ (.imax uD uB)).eval v ≤ 8 := by
          change (VLevel.imax uD uB).eval v + 1 ≤ 8; omega
        have hEq := v2Tc4_type_uniq_castB G hvPos hwf hPiS1 hT hSucc8 hS2
        exact ⟨.succ (.imax uD uB), hSucc8, .trans (.symm hEq) hEq⟩
    | @letE _ _ _ val body _ ty' val' _ _ _ _ _ _ _ _ ihv ihb =>
      intro is6 esMid T hΔ hwf hcp hBv hFv hBvr hNo hSb hT
      subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hBvr
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo
      have hS6V : v2Sort6Bound lps v val := by cases is6 <;> exact hSb.2.1
      have hSbB : (if is6 then v2Sort6Bound lps v body else v2Sort7Type lps v body) := by
        cases is6 <;> exact hSb.2.2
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
          exact ihv true esMid T' rfl hwf hcp hBv (fun id h => hFv id (Or.inr (Or.inl h)))
            (by omega) hNo.1.2 hS6V hT'
        | succ j => exact hBv j v0 (by simp only [List.length_cons] at hi; omega) hlu T' hT'
      exact ihb is6 ((none, .vlet ty' val') :: esMid) T rfl hwf (hCompatLet hcp) hBv1
        (fun id h => hFv id (Or.inr (Or.inr h)))
          (by simp only [List.length_cons]; omega) hNo.2 hSbB hT
    | lit | mdata _ | proj _ _ _ => intro _ _ _ _ _ _ _ _ _ hNo; simp [tcNoLitProjMData] at hNo
  intro Δ e e' T hwf hcp hFv hlc hNo hS7 htr hT
  exact hAux (esTail := Δ.entries) (by cases Δ; exact htr) false [] T rfl hwf hcp
    (fun _ _ hi => by cases hi) hFv (by simpa [lkExprLC] using hlc) hNo hS7 hT

/-- Corollary: any `v2Sort7Type` expression of Pi type `∀ A, B` has well-sorted `A : Sort uA`,
`B : Sort uB`, and `(∀ A, B) : Sort (imax uA uB)` with `uA, uB, imax uA uB ≤ 8`! -/
theorem v2_sort7_hasTypeCastB_pi_wellSorted {bud env lkenv lps v fvSt}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hvPos : ∀ i < lps.length, 1 ≤ v i)
    {Δ : VLCtx} {e : LkExpr} {e' A B : VExpr}
    (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx)
    (hcp : SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v fvSt Δ)
    (hFv : ∀ id, v2LkExprHasFVar id e → fvSt id ≠ none)
    (hlc : lkExprLC e) (hNo : tcNoLitProjMData e = true) (hS7 : v2Sort7Type lps v e)
    (htr : TrExprS env lkenv lps Δ e e')
    (hPi : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
      False) lps.length v Δ.toVCtx e' (.forallE A B)) :
    ∃ uA uB : VLevel, uA.eval v ≤ 8 ∧ uB.eval v ≤ 8 ∧ (VLevel.imax uA uB).eval v ≤ 8 ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Δ.toVCtx A (.sort uA) ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v (A :: Δ.toVCtx) B (.sort uB) ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx
        (.forallE A B) (.sort (.imax uA uB)) := by
  rcases v2_sort7_hasTypeCastB_sortOrWellSorted G hmE hConst hLkNi hvPos
      hwf hcp hFv hlc hNo hS7 htr hPi with ⟨_, hS⟩ | ⟨_, _, hPiS⟩
  · exact False.elim (v2ni_pi_sort_disj boundedHierarchy8 G hvPos hwf hPi hS)
  · obtain ⟨uA, huALe, hAS⟩ := hmE.metaCast.pi_inv hPiS
    obtain ⟨uB, huBLe, hBS⟩ := hmE.metaCast.pi_inv_cod hPiS
    have hImLe : (VLevel.imax uA uB).eval v ≤ 8 := by
      simp only [VLevel.eval, Nat.max_def]; split <;> (try split) <;> omega
    exact ⟨uA, uB, huALe, huBLe, hImLe, hAS, hBS, .forallEDF huALe huBLe hAS hBS⟩

/-! ## 3. `v2DefEqPre` & `v2DefEqSortOk` Transport Combinators -/

theorem v2DefEqSortOk_symm {lps : List LkName} {v : Nat → Nat} {tE sE : LkExpr}
    (h : v2DefEqSortOk lps v tE sE) : v2DefEqSortOk lps v sE tE := by
  rcases h with ⟨h1, h2⟩ | ⟨n1, d1, b1, bi1, n2, d2, b2, bi2, ht, hs, hd1, hb1, hd2, hb2⟩
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr ⟨n2, d2, b2, bi2, n1, d1, b1, bi1, hs, ht, hd2, hb2, hd1, hb1⟩

theorem v2DefEqPre_symm {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {tE sE : LkExpr}
    (h : v2DefEqPre bud env lkenv lps v Δ tE sE) :
    v2DefEqPre bud env lkenv lps v Δ sE tE := by
  rcases h with ⟨t', s', At, As, u1, u2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ |
    ⟨t', s', u1, u2, h1, h2, h3, h4, h5, h6⟩ | ⟨u1, u2, v1, v2, h1, h2, h3, h4⟩
  · exact Or.inl ⟨s', t', As, At, u2, u1, h2, h1, h4, h3, h6, h5, h9, h10, h7, h8⟩
  · exact Or.inr (Or.inl ⟨s', t', u2, u1, h2, h1, h4, h3, h6, h5⟩)
  · exact Or.inr (Or.inr ⟨u2, u1, v2, v1, h2, h1, h4, h3⟩)

theorem v2DefEqPre_of_whnf_l {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {fvSt : SfFVarStore} {Δ : VLCtx} {tE t1E sE : LkExpr}
    (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx)
    (hcp : v2CtxCompatCastB bud env lkenv lps v fvSt Δ)
    (hw : v2SemWhnfRel bud env lkenv lps v fvSt tE t1E)
    (h : v2DefEqPre bud env lkenv lps v Δ tE sE) :
    v2DefEqPre bud env lkenv lps v Δ t1E sE := by
  rcases h with ⟨t', s', At, As, u1, u2, ht, hs, hcbT, hcbS, hT, hS, hu1, hAtS, hu2, hAsS⟩ |
    ⟨t', s', u1, u2, ht, hs, hcbT, hcbS, hT, hS⟩ | ⟨u1, u2, v1, v2, h1, h2, hv1, hv2⟩
  · obtain ⟨t1', ht1, hcb1, hdeq⟩ := hw.2.2.2.2.2.2 Δ t' At hwf (fun _ => hcp) ht hcbT hT
    exact Or.inl ⟨t1', s', At, As, u1, u2, ht1, hs, hcb1, hcbS,
      .trans (.symm hdeq) hdeq, hS, hu1, hAtS, hu2, hAsS⟩
  · obtain ⟨t1', ht1, hcb1, hdeq⟩ := hw.2.2.2.2.2.2 Δ t' (.sort u1) hwf (fun _ => hcp) ht hcbT hT
    exact Or.inr (Or.inl ⟨t1', s', u1, u2, ht1, hs, hcb1, hcbS, .trans (.symm hdeq) hdeq, hS⟩)
  · exact Or.inr (Or.inr ⟨u1, u2, v1, v2, hw.2.2.2.1 u1 h1, h2, hv1, hv2⟩)

theorem v2DefEqPre_of_whnf_r {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {fvSt : SfFVarStore} {Δ : VLCtx} {tE sE s1E : LkExpr}
    (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx)
    (hcp : v2CtxCompatCastB bud env lkenv lps v fvSt Δ)
    (hw : v2SemWhnfRel bud env lkenv lps v fvSt sE s1E)
    (h : v2DefEqPre bud env lkenv lps v Δ tE sE) :
    v2DefEqPre bud env lkenv lps v Δ tE s1E :=
  v2DefEqPre_symm (v2DefEqPre_of_whnf_l hwf hcp hw (v2DefEqPre_symm h))

theorem v2DefEqPre_to_whnfPre_l {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {tE sE : LkExpr}
    (h : v2DefEqPre bud env lkenv lps v Δ tE sE) :
    (∃ e' A_ty, TrExprS env lkenv lps Δ tE e' ∧
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ tE e' ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Δ.toVCtx e' A_ty) ∨
    ∃ uE, tE = .sort uE := by
  rcases h with ⟨t', _, At, _, _, _, ht, _, hcbT, _, hT, _, _, _, _, _⟩ |
    ⟨t', _, u1, _, ht, _, hcbT, _, hT, _⟩ | ⟨u1, _, _, _, h1, _, _, _⟩
  · exact Or.inl ⟨t', At, ht, hcbT, hT⟩
  · exact Or.inl ⟨t', .sort u1, ht, hcbT, hT⟩
  · exact Or.inr ⟨u1, h1⟩

theorem v2DefEqPre_to_whnfPre_r {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {tE sE : LkExpr}
    (h : v2DefEqPre bud env lkenv lps v Δ tE sE) :
    (∃ e' A_ty, TrExprS env lkenv lps Δ sE e' ∧
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ sE e' ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Δ.toVCtx e' A_ty) ∨
    ∃ uE, sE = .sort uE :=
  v2DefEqPre_to_whnfPre_l (v2DefEqPre_symm h)

theorem v2DefEqPre_to_inferPre_l {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {tE sE : LkExpr}
    (h : v2DefEqPre bud env lkenv lps v Δ tE sE) :
    (∃ e' T, TrExprS env lkenv lps Δ tE e' ∧
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ tE e' ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e' T) ∨
    ∃ uE u', tE = .sort uE ∧ lkLevelToVLevel lps uE = some u' := by
  rcases h with ⟨t', _, At, _, _, _, ht, _, hcbT, _, hT, _, _, _, _, _⟩ |
    ⟨t', _, u1, _, ht, _, hcbT, _, hT, _⟩ | ⟨u1, _, v1, _, h1, _, hv1, _⟩
  · exact Or.inl ⟨t', At, ht, hcbT, hT⟩
  · exact Or.inl ⟨t', .sort u1, ht, hcbT, hT⟩
  · exact Or.inr ⟨u1, v1, h1, hv1⟩

theorem v2DefEqPre_to_inferPre_r {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {tE sE : LkExpr}
    (h : v2DefEqPre bud env lkenv lps v Δ tE sE) :
    (∃ e' T, TrExprS env lkenv lps Δ sE e' ∧
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ sE e' ∧
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e' T) ∨
    ∃ uE u', sE = .sort uE ∧ lkLevelToVLevel lps uE = some u' :=
  v2DefEqPre_to_inferPre_l (v2DefEqPre_symm h)

/-- Under `v2DefEqPre` + `EnvUsesOnlyDeclared` + `v2TcEnvNoKernelHookShadow`, `tE` is NEVER
`Bool.true`, `Nat.zero`, or `Nat.succ _`! -/
theorem v2Sem_noKernelHook_of_defEqPre_l {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {tE sE : LkExpr}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hUses : EnvUsesOnlyDeclared env) (hNoSh : v2TcEnvNoKernelHookShadow lkenv env)
    (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx)
    (h : v2DefEqPre bud env lkenv lps v Δ tE sE) :
    (∀ us, tE ≠ .const (.str (.str .anonymous "Bool".toUTF8.toList) "true".toUTF8.toList) us) ∧
    (∀ us, tE ≠ .const (.str (.str .anonymous "Nat".toUTF8.toList) "zero".toUTF8.toList) us) ∧
    (∀ us aE, tE ≠ .app (.const (.str (.str .anonymous "Nat".toUTF8.toList) "succ".toUTF8.toList)
      us) aE) := by
  have hOfTy : ∀ {e' T}, TrExprS env lkenv lps Δ tE e' →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e' T →
      (∀ us, tE ≠ .const (.str (.str .anonymous "Bool".toUTF8.toList) "true".toUTF8.toList) us) ∧
      (∀ us, tE ≠ .const (.str (.str .anonymous "Nat".toUTF8.toList) "zero".toUTF8.toList) us) ∧
      (∀ us aE, tE ≠ .app (.const (.str (.str .anonymous "Nat".toUTF8.toList) "succ".toUTF8.toList)
        us) aE) := by
    intro e' T htr hT
    refine ⟨fun us hEq => ?_, fun us hEq => ?_, fun us aE hEq => ?_⟩
    · subst hEq
      have hnk := v2Tc4_not_kernelHook_const hUses hNoSh hwf htr hT
      have hr : vNameRootStr (lkNameToVName
          (.str (.str .anonymous "Bool".toUTF8.toList) "true".toUTF8.toList)) =
            some "Bool".toUTF8.toList := rfl
      rw [hr] at hnk; exact hnk (by simp [v2TcKernelHookRoots])
    · subst hEq
      have hnk := v2Tc4_not_kernelHook_const hUses hNoSh hwf htr hT
      have hr : vNameRootStr (lkNameToVName
          (.str (.str .anonymous "Nat".toUTF8.toList) "zero".toUTF8.toList)) =
            some "Nat".toUTF8.toList := rfl
      rw [hr] at hnk; exact hnk (by simp [v2TcKernelHookRoots])
    · subst hEq
      cases htr with
      | app htrF _ =>
        obtain ⟨_, _, hf, _⟩ := hmE.metaCast.app_inv hT
        have hnk := v2Tc4_not_kernelHook_const hUses hNoSh hwf htrF hf
        have hr : vNameRootStr (lkNameToVName
            (.str (.str .anonymous "Nat".toUTF8.toList) "succ".toUTF8.toList)) =
              some "Nat".toUTF8.toList := rfl
        rw [hr] at hnk; exact hnk (by simp [v2TcKernelHookRoots])
  rcases v2DefEqPre_to_whnfPre_l h with ⟨e', T, htr, _, hT⟩ | ⟨_, rfl⟩
  · exact hOfTy htr hT
  · exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ h => by cases h)⟩

theorem v2Sem_noKernelHook_of_defEqPre_r {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {tE sE : LkExpr}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hUses : EnvUsesOnlyDeclared env) (hNoSh : v2TcEnvNoKernelHookShadow lkenv env)
    (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx)
    (h : v2DefEqPre bud env lkenv lps v Δ tE sE) :
    (∀ us, sE ≠ .const (.str (.str .anonymous "Bool".toUTF8.toList) "true".toUTF8.toList) us) ∧
    (∀ us, sE ≠ .const (.str (.str .anonymous "Nat".toUTF8.toList) "zero".toUTF8.toList) us) ∧
    (∀ us aE, sE ≠ .app (.const (.str (.str .anonymous "Nat".toUTF8.toList) "succ".toUTF8.toList)
      us) aE) :=
  v2Sem_noKernelHook_of_defEqPre_l hmE hUses hNoSh hwf (v2DefEqPre_symm h)

/-- Decompose `v2DefEqPre` on `.app f1 a1` vs `.app f2 a2` into `(f1, f2)` and `(a1, a2)`. -/
theorem v2DefEqPre_app_split {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {fvSt : SfFVarStore} {Δ : VLCtx}
    {f1E a1E f2E a2E : LkExpr}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hvPos : ∀ i < lps.length, 1 ≤ v i)
    (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx)
    (hcp : SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v fvSt Δ)
    (hIn1 : ∀ id, v2LkExprHasFVar id f1E → fvSt id ≠ none)
    (hIn2 : ∀ id, v2LkExprHasFVar id f2E → fvSt id ≠ none)
    (hlc1 : lkExprLC (.app f1E a1E)) (hlc2 : lkExprLC (.app f2E a2E))
    (hNo1 : tcNoLitProjMData (.app f1E a1E) = true) (hNo2 : tcNoLitProjMData (.app f2E a2E) = true)
    (hS71 : v2Sort7Type lps v (.app f1E a1E)) (hS72 : v2Sort7Type lps v (.app f2E a2E))
    (h : v2DefEqPre bud env lkenv lps v Δ (.app f1E a1E) (.app f2E a2E)) :
    v2DefEqPre bud env lkenv lps v Δ f1E f2E ∧
    v2DefEqPre bud env lkenv lps v Δ a1E a2E := by
  simp only [lkExprLC, LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hlc1 hlc2
  simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo1 hNo2
  have hOf : ∀ {t' s' At As},
      TrExprS env lkenv lps Δ (.app f1E a1E) t' → TrExprS env lkenv lps Δ (.app f2E a2E) s' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lkenv lps v Δ (.app f1E a1E) t' →
      TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lkenv lps v Δ (.app f2E a2E) s' →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx t' At →
      HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx s' As →
      v2DefEqPre bud env lkenv lps v Δ f1E f2E ∧ v2DefEqPre bud env lkenv lps v Δ a1E a2E := by
    intro t' s' At As ht hs hcbT hcbS hT hS
    cases ht with | app htrF1 htrA1 =>
    cases hs with | app htrF2 htrA2 =>
    cases hcbT with | app hcbF1 hcbA1 =>
    cases hcbS with | app hcbF2 hcbA2 =>
    obtain ⟨A1, B1, hf1, ha1⟩ := hmE.metaCast.app_inv hT
    obtain ⟨A2, B2, hf2, ha2⟩ := hmE.metaCast.app_inv hS
    obtain ⟨uA1, uB1, huA1, _, hIm1, hA1S, _, hPi1S⟩ :=
      v2_sort7_hasTypeCastB_pi_wellSorted G hmE hConst hLkNi hvPos hwf hcp hIn1
        hlc1.1 hNo1.1 hS71.1 htrF1 hf1
    obtain ⟨uA2, uB2, huA2, _, hIm2, hA2S, _, hPi2S⟩ :=
      v2_sort7_hasTypeCastB_pi_wellSorted G hmE hConst hLkNi hvPos hwf hcp hIn2
        hlc2.1 hNo2.1 hS72.1 htrF2 hf2
    exact ⟨Or.inl ⟨_, _, .forallE A1 B1, .forallE A2 B2, .imax uA1 uB1, .imax uA2 uB2,
        htrF1, htrF2, hcbF1, hcbF2, hf1, hf2, hIm1, hPi1S, hIm2, hPi2S⟩,
      Or.inl ⟨_, _, A1, A2, uA1, uA2, htrA1, htrA2, hcbA1, hcbA2, ha1, ha2, huA1, hA1S, huA2, hA2S⟩⟩
  rcases h with ⟨_, _, _, _, _, _, ht, hs, hcbT, hcbS, hT, hS, _, _, _, _⟩ |
    ⟨_, _, _, _, ht, hs, hcbT, hcbS, hT, hS⟩ | ⟨_, _, _, _, h1, _, _, _⟩
  · exact hOf ht hs hcbT hcbS hT hS
  · exact hOf ht hs hcbT hcbS hT hS
  · cases h1

/-- Full application-spine decomposition of `v2DefEqPre`, `lkExprLC`, `tcNoLitProjMData`,
and `v2Sort7Type` for `lean__tc_is_def_eq_app` / `lean__tc_is_def_eq_args`! -/
theorem v2DefEqPre_appSpine {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {fvSt : SfFVarStore} {Δ : VLCtx}
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hvPos : ∀ i < lps.length, 1 ≤ v i)
    (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx)
    (hcp : SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v fvSt Δ)
    {f1E f2E : LkExpr} :
    ∀ {as1 as2 : List LkExpr}, as1.length = as2.length →
      (∀ id, v2LkExprHasFVar id (lkMkAppSpine f1E as1) → fvSt id ≠ none) →
      (∀ id, v2LkExprHasFVar id (lkMkAppSpine f2E as2) → fvSt id ≠ none) →
      lkExprLC (lkMkAppSpine f1E as1) → lkExprLC (lkMkAppSpine f2E as2) →
      tcNoLitProjMData (lkMkAppSpine f1E as1) = true →
      tcNoLitProjMData (lkMkAppSpine f2E as2) = true →
      v2Sort7Type lps v (lkMkAppSpine f1E as1) → v2Sort7Type lps v (lkMkAppSpine f2E as2) →
      v2DefEqPre bud env lkenv lps v Δ (lkMkAppSpine f1E as1) (lkMkAppSpine f2E as2) →
      v2DefEqPre bud env lkenv lps v Δ f1E f2E ∧
      lkExprLC f1E ∧ lkExprLC f2E ∧
      tcNoLitProjMData f1E = true ∧ tcNoLitProjMData f2E = true ∧
      v2Sort7Type lps v f1E ∧ v2Sort7Type lps v f2E ∧
      ∀ (i : Nat) (h1 : i < as1.length) (h2 : i < as2.length),
        v2DefEqPre bud env lkenv lps v Δ as1[i] as2[i] ∧
        lkExprLC as1[i] ∧ lkExprLC as2[i] ∧
        tcNoLitProjMData as1[i] = true ∧ tcNoLitProjMData as2[i] = true ∧
        v2Sort6Bound lps v as1[i] ∧ v2Sort6Bound lps v as2[i] := by
  have hGo : ∀ (n : Nat) (as1 as2 : List LkExpr), as1.length = n → as2.length = n →
      (∀ id, v2LkExprHasFVar id (lkMkAppSpine f1E as1) → fvSt id ≠ none) →
      (∀ id, v2LkExprHasFVar id (lkMkAppSpine f2E as2) → fvSt id ≠ none) →
      lkExprLC (lkMkAppSpine f1E as1) → lkExprLC (lkMkAppSpine f2E as2) →
      tcNoLitProjMData (lkMkAppSpine f1E as1) = true →
      tcNoLitProjMData (lkMkAppSpine f2E as2) = true →
      v2Sort7Type lps v (lkMkAppSpine f1E as1) → v2Sort7Type lps v (lkMkAppSpine f2E as2) →
      v2DefEqPre bud env lkenv lps v Δ (lkMkAppSpine f1E as1) (lkMkAppSpine f2E as2) →
      v2DefEqPre bud env lkenv lps v Δ f1E f2E ∧
      lkExprLC f1E ∧ lkExprLC f2E ∧
      tcNoLitProjMData f1E = true ∧ tcNoLitProjMData f2E = true ∧
      v2Sort7Type lps v f1E ∧ v2Sort7Type lps v f2E ∧
      ∀ (i : Nat) (h1 : i < as1.length) (h2 : i < as2.length),
        v2DefEqPre bud env lkenv lps v Δ as1[i] as2[i] ∧
        lkExprLC as1[i] ∧ lkExprLC as2[i] ∧
        tcNoLitProjMData as1[i] = true ∧ tcNoLitProjMData as2[i] = true ∧
        v2Sort6Bound lps v as1[i] ∧ v2Sort6Bound lps v as2[i] := by
    intro n; induction n with
    | zero =>
      intro as1 as2 h1 h2 _ _ hlc1 hlc2 hNo1 hNo2 hS71 hS72 hPre
      cases as1 with | cons _ _ => simp at h1 | nil =>
      cases as2 with | cons _ _ => simp at h2 | nil =>
      exact ⟨hPre, hlc1, hlc2, hNo1, hNo2, hS71, hS72, fun _ hi => by cases hi⟩
    | succ k ih =>
      intro as1 as2 h1 h2 hIn1 hIn2 hlc1 hlc2 hNo1 hNo2 hS71 hS72 hPre
      have hne1 : as1 ≠ [] := fun h => by subst h; simp at h1
      have hne2 : as2 ≠ [] := fun h => by subst h; simp at h2
      obtain ⟨p1, a1, rfl⟩ : ∃ p1 a1, as1 = p1 ++ [a1] := by
        rcases List.eq_nil_or_concat as1 with rfl | ⟨p1, a1, h⟩
        · exact absurd rfl hne1
        · exact ⟨p1, a1, by simpa [List.concat_eq_append] using h⟩
      obtain ⟨p2, a2, rfl⟩ : ∃ p2 a2, as2 = p2 ++ [a2] := by
        rcases List.eq_nil_or_concat as2 with rfl | ⟨p2, a2, h⟩
        · exact absurd rfl hne2
        · exact ⟨p2, a2, by simpa [List.concat_eq_append] using h⟩
      have hp1 : p1.length = k := by simp at h1; omega
      have hp2 : p2.length = k := by simp at h2; omega
      have hSp1 : lkMkAppSpine f1E (p1 ++ [a1]) = .app (lkMkAppSpine f1E p1) a1 := by
        simp [lkMkAppSpine, List.foldl_append]
      have hSp2 : lkMkAppSpine f2E (p2 ++ [a2]) = .app (lkMkAppSpine f2E p2) a2 := by
        simp [lkMkAppSpine, List.foldl_append]
      rw [hSp1] at hIn1 hlc1 hNo1 hS71 hPre
      rw [hSp2] at hIn2 hlc2 hNo2 hS72 hPre
      obtain ⟨hPreP, hPreA⟩ := v2DefEqPre_app_split G hmE hConst hLkNi hvPos hwf hcp
        (fun id hid => hIn1 id (Or.inl hid)) (fun id hid => hIn2 id (Or.inl hid))
        hlc1 hlc2 hNo1 hNo2 hS71 hS72 hPre
      simp only [lkExprLC, LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hlc1 hlc2
      simp only [tcNoLitProjMData, Bool.and_eq_true] at hNo1 hNo2
      obtain ⟨hF, hlcF1, hlcF2, hNoF1, hNoF2, hS7F1, hS7F2, hRest⟩ :=
        ih p1 p2 hp1 hp2 (fun id hid => hIn1 id (Or.inl hid)) (fun id hid => hIn2 id (Or.inl hid))
          hlc1.1 hlc2.1 hNo1.1 hNo2.1 hS71.1 hS72.1 hPreP
      refine ⟨hF, hlcF1, hlcF2, hNoF1, hNoF2, hS7F1, hS7F2, fun i hi1 hi2 => ?_⟩
      by_cases hilt : i < k
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        exact hRest i (by omega) (by omega)
      · have hik : i = k := by simp at hi1; omega
        subst hik
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp only [hp1, hp2, Nat.sub_self, List.getElem_cons_zero]
        exact ⟨hPreA, hlc1.2, hlc2.2, hNo1.2, hNo2.2, hS71.2, hS72.2⟩
  intro as1 as2 hlen
  exact hGo as1.length as1 as2 rfl hlen.symm

/-- Eta-expansion precondition transport for `try_eta_expansion_core(t, s)`! -/
theorem v2DefEqPre_eta {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {fvSt : SfFVarStore} {Δ : VLCtx}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (G : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hConst : Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hcl : env.Closed)
    {tE sE sTyE bd body : LkExpr} {bn1 bn : LkName} {bd1 body1 : LkExpr} {bi1 bi : LkBinderInfo}
    (htLam : tE = .lam bn1 bd1 body1 bi1)
    (hwf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx)
    (hFv7 : v2FvStSort7 lps v fvSt)
    (hcp : v2CtxCompatCastB bud env lkenv lps v fvSt Δ)
    (hNoS : tcNoLitProjMData sE = true) (hlcS : lkExprLC sE)
    (hS7T : v2Sort7OrBareSort lps v tE) (hS7S : v2Sort7OrBareSort lps v sE)
    (hInSTy : ∀ id, v2LkExprHasFVar id sTyE → fvSt id ≠ none)
    (hInfS : v2SemInferRel bud env lkenv lps v fvSt true sE sTyE)
    (hWhnfS : v2SemWhnfRel bud env lkenv lps v fvSt sTyE (.forallE bn bd body bi))
    (hPre : v2DefEqPre bud env lkenv lps v Δ tE sE) :
    v2DefEqSortOk lps v tE (.lam bn bd (.app sE (.bvar 0)) bi) ∧
    v2DefEqPre bud env lkenv lps v Δ tE (.lam bn bd (.app sE (.bvar 0)) bi) := by
  have hSNotSort : ∀ u0, sTyE ≠ .sort u0 := fun u0 hEq => by
    have h := hWhnfS.2.2.2.1 u0 hEq; cases h
  have hsNotSort : ∀ u0, sE ≠ .sort u0 := fun u0 hEq =>
    hSNotSort (.succ u0) (hInfS.2.2.2.2.1 rfl u0 hEq)
  have hS7T' : v2Sort7Type lps v tE := by
    rcases hS7T with h | ⟨_, hEq⟩
    · exact h
    · rw [htLam] at hEq; cases hEq
  have hS7S' : v2Sort7Type lps v sE := by
    rcases hS7S with h | ⟨u0, hEq⟩
    · exact h
    · exact absurd hEq (hsNotSort u0)
  have hS7Bd : v2Sort7Type lps v bd := by
    have hSTy7 : v2Sort7Type lps v sTyE := by
      rcases hInfS.2.2.1.1 with h | ⟨u0, hEq⟩
      · exact h
      · exact absurd hEq (hSNotSort u0)
    have hPi7 : v2Sort7Type lps v (.forallE bn bd body bi) :=
      hWhnfS.2.2.2.2.1 (fun _ => hFv7) hSTy7
    exact hPi7.1
  refine ⟨?_, ?_⟩
  · subst htLam
    exact Or.inr ⟨bn1, bd1, body1, bi1, bn, bd, .app sE (.bvar 0), bi, rfl, rfl,
      v2Sort6Bound_to_sort7Type hS7T'.1, v2Sort6Bound_to_sort7Type hS7T'.2,
      hS7Bd, ⟨hS7S', trivial⟩⟩
  · rcases hPre with ⟨t', s', At, As, u1, u2, ht, hs, hcbT, hcbS, hT, hS, hu1, hAtS, _, _⟩ |
      ⟨t', _, u1, _, ht, _, _, _, hT, _⟩ | ⟨_, _, _, _, h1, _, _, _⟩
    · obtain ⟨r', r2, htrR, hcbR, hveqv, hsR2, hGood⟩ :=
        hInfS.2.2.2.2.2.2 rfl Δ s' As hwf (fun _ => hcp) hs hcbS hS
      obtain ⟨u, huLe, hr2S⟩ := hGood hSNotSort
      obtain ⟨hdeqR2, hr'S⟩ := v2Sem_sort_of_vExprEquiv hmE G hConst hInfS.1 hInfS.2.1 hInSTy
        (fun _ => hcp) htrR hveqv hr2S
      have hsR' : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
        False) lps.length v Δ.toVCtx s' r' :=
        .defeq huLe hdeqR2 hsR2
      obtain ⟨pi', htrPi, hcbPi, hdeqPi⟩ := hWhnfS.2.2.2.2.2.2 Δ r' (.sort u) hwf (fun _ => hcp)
        htrR hcbR hr'S
      cases htrPi with
      | @forallE _ _ _ _ _ D' B' htrD _ =>
        cases hcbPi with
        | forallE hcbD _ =>
          have hPiS : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
            False) lps.length v Δ.toVCtx
              (.forallE D' B') (.sort u) := .trans (.symm hdeqPi) hdeqPi
          have hsPi : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
            False) lps.length v Δ.toVCtx
              s' (.forallE D' B') := .defeq huLe hdeqPi hsR'
          obtain ⟨uD, huDLe, hDS⟩ := hmE.metaCast.pi_inv hPiS
          let sEta' := VExpr.lam D' (.app (s'.liftN 1 0) (.bvar 0))
          have htrEta : TrExprS env lkenv lps Δ (.lam bn bd (.app sE (.bvar 0)) bi) sEta' :=
            .lam htrD (.app (dm_trExprS_pushLam_none_of_lc hcl hlcS hs) (.bvar rfl))
          have hcbEta : TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
            False) lkenv lps v Δ
              (.lam bn bd (.app sE (.bvar 0)) bi) sEta' :=
            .lam hcbD (.app (dm_trCastB_pushLam_none_of_lc hcl hNoS hlcS hcbS) (.bvar rfl))
          have hEtaS : IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
            False) lps.length v Δ.toVCtx
              sEta' s' (.forallE D' B') := .eta huDLe hsPi hDS
          have hEtaT : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
            False) lps.length v Δ.toVCtx
              sEta' (.forallE D' B') := .trans hEtaS (.symm hEtaS)
          exact Or.inl ⟨t', sEta', At, .forallE D' B', u1, u, ht, htrEta, hcbT, hcbEta,
            hT, hEtaT, hu1, hAtS, huLe, hPiS⟩
    · rw [htLam] at ht; cases ht with
      | lam _ _ => exact False.elim (v2Sem_lam_not_sort G hvPos hwf hT)
    · rw [htLam] at h1; cases h1

end

#assert_std3 v2TrCastB_pushLam_none_of_lc
#assert_std3 v2Sem_sort_of_vExprEquiv
#assert_std3 v2SemDefEqRel_of_anyType
#assert_std3 v2SemDefEqRel_refl
#assert_std3 v2SemDefEqRel_of_eqv
#assert_std3 v2SemDefEqRel_of_sort_equiv
#assert_std3 v2SemDefEqRel_of_const_equiv
#assert_std3 v2SemDefEqRel_of_whnf_l
#assert_std3 v2SemDefEqRel_of_whnf_r
#assert_std3 v2SemDefEqRel_of_pset_hit
#assert_std3 v2SemDefEqRel_app_congr
#assert_std3 v2SemDefEqRel_of_appSpine
#assert_std3 v2Sem_isProp_false_of_sort
#assert_std3 v2Sem_lam_not_sort
#assert_std3 v2SemDefEqRel_of_proofIrrel
#assert_std3 v2SemDefEqRel_of_eta
#assert_std3 v2_sort7_hasTypeCastB_sortOrWellSorted
#assert_std3 v2_sort7_hasTypeCastB_pi_wellSorted
#assert_std3 v2DefEqSortOk_symm
#assert_std3 v2DefEqPre_symm
#assert_std3 v2DefEqPre_of_whnf_l
#assert_std3 v2DefEqPre_of_whnf_r
#assert_std3 v2DefEqPre_to_whnfPre_l
#assert_std3 v2DefEqPre_to_whnfPre_r
#assert_std3 v2DefEqPre_to_inferPre_l
#assert_std3 v2DefEqPre_to_inferPre_r
#assert_std3 v2Sem_noKernelHook_of_defEqPre_l
#assert_std3 v2Sem_noKernelHook_of_defEqPre_r
#assert_std3 v2DefEqPre_app_split
#assert_std3 v2DefEqPre_appSpine
#assert_std3 v2DefEqPre_eta

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DefEqMeta
