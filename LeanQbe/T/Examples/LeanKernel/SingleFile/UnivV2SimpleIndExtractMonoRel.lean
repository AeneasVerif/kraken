/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractMonoRec
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Monomorphization Expression & DefEq Correspondence
(`SingleFile/UnivV2SimpleIndExtractMonoRel`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`maxHeartbeats`, ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`) syntactic correspondence
between `v2DeclMono decl us` and `decl` transferring `evalExpr` and `SemHasType` across all
synthesized constant types (`indTypeExpr`, `ctorTypeExpr`, `recTypeExpr`) and `VDefEq`s
(`iotaDefEqs`, `structEtaDefEq?`, `projRedDefEqs`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractMonoRel

open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractMono
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractMonoRec

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndExtractMonoRel leaked arch imports: {arch.toList}"

public section

/-! ## 1. `v2MonoExprRel`, `evalExpr`, & `SemHasType` Transfer -/

/-- Exact structural correspondence between monomorphized expressions over `v2DeclMono decl us`
and original polymorphic expressions over `decl` at valuation `(v_m, v_d)`. -/
@[expose] def v2MonoExprRel (decl : VInductDecl) (us : List Nat) (v_m v_d : Nat → Nat) :
    VExpr → VExpr → Prop
  | .bvar i1, .bvar i2 => i1 = i2
  | .sort l1, .sort l2 => l1.eval v_m = l2.eval v_d
  | .const nm1 ls1, .const nm2 ls2 =>
      nm1 = nm2 ∧
      ((nm1 ∉ decl.allDeclaredNames ∧ ls1.map (VLevel.eval v_m) = ls2.map (VLevel.eval v_d)) ∨
       (nm1 ∈ decl.indNames ∧ ls1 = [] ∧ ls2.map (VLevel.eval v_d) = us) ∨
       (nm1 ∈ (decl.types.flatMap fun it => it.ctors.map VInductCtor.name) ∧ ls1 = [] ∧
         ls2.map (VLevel.eval v_d) = us) ∨
       (nm1 ∈ (decl.types.map fun it => it.name.mkRec) ∧
         ∃ u_m, ls1.map (VLevel.eval v_m) = [u_m] ∧ ls2.map (VLevel.eval v_d) = u_m :: us))
  | .app f1 a1, .app f2 a2 =>
      v2MonoExprRel decl us v_m v_d f1 f2 ∧ v2MonoExprRel decl us v_m v_d a1 a2
  | .lam A1 b1, .lam A2 b2 =>
      v2MonoExprRel decl us v_m v_d A1 A2 ∧ v2MonoExprRel decl us v_m v_d b1 b2
  | .forallE A1 B1, .forallE A2 B2 =>
      v2MonoExprRel decl us v_m v_d A1 A2 ∧ v2MonoExprRel decl us v_m v_d B1 B2
  | _, _ => False

theorem v2MonoExprRel_eval_eq {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {decl : VInductDecl} {us : List Nat} {v_m v_d : Nat → Nat}
    (hInd : ∀ nm ∈ decl.indNames,
      (addInductInterp H M (v2DeclMono decl us)).val nm [] = (addInductInterp H M decl).val nm us)
    (hCtor : ∀ nm ∈ (decl.types.flatMap fun it => it.ctors.map VInductCtor.name),
      (addInductInterp H M (v2DeclMono decl us)).val nm [] = (addInductInterp H M decl).val nm us)
    (hRec : ∀ nm ∈ (decl.types.map fun it => it.name.mkRec), ∀ u_m,
      (addInductInterp H M (v2DeclMono decl us)).val nm [u_m] =
      (addInductInterp H M decl).val nm (u_m :: us)) :
    ∀ {e1 e2 : VExpr} {ρ : List H.Val},
      v2MonoExprRel decl us v_m v_d e1 e2 →
      evalExpr H (addInductInterp H M (v2DeclMono decl us)) v_m ρ e1 =
      evalExpr H (addInductInterp H M decl) v_d ρ e2
  | .bvar _, .bvar _, _, h => by subst h; rfl
  | .sort _, .sort _, _, h => by
    have hS : ∀ k1 k2 : Nat, k1 = k2 →
        @dite _ (InBound k1) (Classical.propDecidable _) (fun hk => H.USetoid k1 hk) (fun _ =>
          H.empty) =
        @dite _ (InBound k2) (Classical.propDecidable _) (fun hk => H.USetoid k2 hk) (fun _ =>
          H.empty) := by
      rintro _ _ rfl; rfl
    exact hS _ _ h
  | .const nm1 ls1, .const nm2 ls2, _, h => by
    rcases h with ⟨rfl, hcases⟩
    simp only [evalExpr]
    rcases hcases with ⟨hNotIn, hLs⟩ | ⟨hI, rfl, hLs⟩ | ⟨hC, rfl, hLs⟩ | ⟨hR, u_m, hL1, hL2⟩
    · have hNotInM : nm1 ∉ (v2DeclMono decl us).allDeclaredNames := by
        rw [v2DeclMono_allDeclaredNames]; exact hNotIn
      rw [addInductInterp_old hNotInM, addInductInterp_old hNotIn, hLs]
    · rw [List.map_nil, hLs]; exact hInd nm1 hI
    · rw [List.map_nil, hLs]; exact hCtor nm1 hC
    · rw [hL1, hL2]; exact hRec nm1 hR u_m
  | .app _ _, .app _ _, _, ⟨h1, h2⟩ => by
    simp only [evalExpr, v2MonoExprRel_eval_eq hInd hCtor hRec h1,
      v2MonoExprRel_eval_eq hInd hCtor hRec h2]
  | .lam _ _, .lam _ _, _, ⟨h1, h2⟩ => by
    simp only [evalExpr, v2MonoExprRel_eval_eq hInd hCtor hRec h1]
    congr 1; funext x; exact v2MonoExprRel_eval_eq hInd hCtor hRec h2
  | .forallE _ _, .forallE _ _, _, ⟨h1, h2⟩ => by
    simp only [evalExpr, v2MonoExprRel_eval_eq hInd hCtor hRec h1]
    congr 1; funext x; exact v2MonoExprRel_eval_eq hInd hCtor hRec h2
  | .bvar _, .sort _, _, h | .bvar _, .const _ _, _, h | .bvar _, .app _ _, _, h
  | .bvar _, .lam _ _, _, h | .bvar _, .forallE _ _, _, h
  | .sort _, .bvar _, _, h | .sort _, .const _ _, _, h | .sort _, .app _ _, _, h
  | .sort _, .lam _ _, _, h | .sort _, .forallE _ _, _, h
  | .const _ _, .bvar _, _, h | .const _ _, .sort _, _, h | .const _ _, .app _ _, _, h
  | .const _ _, .lam _ _, _, h | .const _ _, .forallE _ _, _, h
  | .app _ _, .bvar _, _, h | .app _ _, .sort _, _, h | .app _ _, .const _ _, _, h
  | .app _ _, .lam _ _, _, h | .app _ _, .forallE _ _, _, h
  | .lam _ _, .bvar _, _, h | .lam _ _, .sort _, _, h | .lam _ _, .const _ _, _, h
  | .lam _ _, .app _ _, _, h | .lam _ _, .forallE _ _, _, h
  | .forallE _ _, .bvar _, _, h | .forallE _ _, .sort _, _, h | .forallE _ _, .const _ _, _, h
  | .forallE _ _, .app _ _, _, h | .forallE _ _, .lam _ _, _, h => False.elim h

theorem v2MonoExprRel_semHasType {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {env : Spec.VEnv} {M : ConstInterp H} {decl : VInductDecl} {us : List Nat}
    {v_m v_d : Nat → Nat}
    (hInd : ∀ nm ∈ decl.indNames,
      (addInductInterp H M (v2DeclMono decl us)).val nm [] = (addInductInterp H M decl).val nm us)
    (hCtor : ∀ nm ∈ (decl.types.flatMap fun it => it.ctors.map VInductCtor.name),
      (addInductInterp H M (v2DeclMono decl us)).val nm [] = (addInductInterp H M decl).val nm us)
    (hRec : ∀ nm ∈ (decl.types.map fun it => it.name.mkRec), ∀ u_m,
      (addInductInterp H M (v2DeclMono decl us)).val nm [u_m] =
      (addInductInterp H M decl).val nm (u_m :: us))
    (hConstTy : ∀ nm ls1 ls2,
      v2MonoExprRel decl us v_m v_d (.const nm ls1) (.const nm ls2) →
      match ((v2DeclMono decl us).addInduct env).constants nm,
        (decl.addInduct env).constants nm with
      | some ci1, some ci2 =>
        evalExpr H (addInductInterp H M (v2DeclMono decl us)) v_m [] (ci1.type.instL ls1) =
        evalExpr H (addInductInterp H M decl) v_d [] (ci2.type.instL ls2)
      | none, none => True
      | _, _ => False) :
    ∀ {e1 e2 : VExpr} {ρ ρT : List H.Val} {T : H.Val},
      v2MonoExprRel decl us v_m v_d e1 e2 →
      SemHasType H ((v2DeclMono decl us).addInduct env)
        (addInductInterp H M (v2DeclMono decl us)) v_m ρ ρT e1 T →
      SemHasType H (decl.addInduct env) (addInductInterp H M decl) v_d ρ ρT e2 T
  | .bvar _, .bvar _, _, _, _, h, hs => by subst h; exact hs
  | .sort _, .sort _, _, _, _, _, hs => hs
  | .const nm1 ls1, .const nm2 ls2, _, _, _, h, hs => by
    rcases h with ⟨rfl, hcases⟩
    have hCT := hConstTy nm1 ls1 ls2 ⟨rfl, hcases⟩
    simp only [SemHasType] at hs ⊢
    cases h1 : ((v2DeclMono decl us).addInduct env).constants nm1 with
    | none =>
      cases h2 : (decl.addInduct env).constants nm1 with
      | none => trivial
      | some _ => rw [h1, h2] at hCT; exact False.elim hCT
    | some ci1 =>
      cases h2 : (decl.addInduct env).constants nm1 with
      | none => rw [h1, h2] at hCT; exact False.elim hCT
      | some ci2 => rw [h1, h2] at hCT; rw [h1] at hs; dsimp only at hs ⊢; rwa [← hCT]
  | .app _ _, .app _ _, _, _, _, ⟨h1, h2⟩, ⟨A, B, hR, hT, hf, ha, hsf⟩ =>
    ⟨A, B, hR, by rwa [← v2MonoExprRel_eval_eq hInd hCtor hRec h2],
      by rwa [← v2MonoExprRel_eval_eq hInd hCtor hRec h1],
      by rwa [← v2MonoExprRel_eval_eq hInd hCtor hRec h2],
      v2MonoExprRel_semHasType hInd hCtor hRec hConstTy h1 hsf⟩
  | .lam A1 b1, .lam A2 b2, ρ, _, _, ⟨h1, h2⟩, ⟨B, hR, hT, hmem, hb⟩ => by
    have hAeq := v2MonoExprRel_eval_eq (ρ := ρ) hInd hCtor hRec h1
    have hLeq := v2MonoExprRel_eval_eq (e1 := .lam A1 b1) (e2 := .lam A2 b2) (ρ := ρ)
      hInd hCtor hRec ⟨h1, h2⟩
    exact ⟨B, hAeq ▸ hR, hAeq ▸ hT, hLeq ▸ hAeq ▸ hmem, fun x hx =>
      hAeq ▸ v2MonoExprRel_semHasType hInd hCtor hRec hConstTy h2 (hb x (hAeq.symm ▸ hx))⟩
  | .forallE _ _, .forallE _ _, _, _, _, _, hs => hs
  | .bvar _, .sort _, _, _, _, h, _ | .bvar _, .const _ _, _, _, _, h, _
  | .bvar _, .app _ _, _, _, _, h, _ | .bvar _, .lam _ _, _, _, _, h, _
  | .bvar _, .forallE _ _, _, _, _, h, _ | .sort _, .bvar _, _, _, _, h, _
  | .sort _, .const _ _, _, _, _, h, _ | .sort _, .app _ _, _, _, _, h, _
  | .sort _, .lam _ _, _, _, _, h, _ | .sort _, .forallE _ _, _, _, _, h, _
  | .const _ _, .bvar _, _, _, _, h, _ | .const _ _, .sort _, _, _, _, h, _
  | .const _ _, .app _ _, _, _, _, h, _ | .const _ _, .lam _ _, _, _, _, h, _
  | .const _ _, .forallE _ _, _, _, _, h, _ | .app _ _, .bvar _, _, _, _, h, _
  | .app _ _, .sort _, _, _, _, h, _ | .app _ _, .const _ _, _, _, _, h, _
  | .app _ _, .lam _ _, _, _, _, h, _ | .app _ _, .forallE _ _, _, _, _, h, _
  | .lam _ _, .bvar _, _, _, _, h, _ | .lam _ _, .sort _, _, _, _, h, _
  | .lam _ _, .const _ _, _, _, _, h, _ | .lam _ _, .app _ _, _, _, _, h, _
  | .lam _ _, .forallE _ _, _, _, _, h, _ | .forallE _ _, .bvar _, _, _, _, h, _
  | .forallE _ _, .sort _, _, _, _, h, _ | .forallE _ _, .const _ _, _, _, _, h, _
  | .forallE _ _, .app _ _, _, _, _, h, _ | .forallE _ _, .lam _ _, _, _, _, h, _ => False.elim h

private theorem monoExprRel_of_noNew {decl : VInductDecl} {us : List Nat} {v_m v_d : Nat → Nat}
    (hEqV : ∀ l : VLevel, (l.inst (us.map v2LevelOfNat)).eval v_m = l.eval v_d) :
    ∀ {e : VExpr}, e.hasConst (fun n => decl.allDeclaredNames.contains n) = false →
      v2MonoExprRel decl us v_m v_d (e.instL (us.map v2LevelOfNat)) e
  | .bvar _, _ => rfl
  | .sort l, _ => hEqV l
  | .const nm ls, hno => by
    have hNotIn : nm ∉ decl.allDeclaredNames := fun hm => by
      have h1 : decl.allDeclaredNames.contains nm = true := List.contains_iff_mem.mpr hm
      rw [VExpr.hasConst, h1] at hno; cases hno
    refine ⟨rfl, Or.inl ⟨hNotIn, ?_⟩⟩
    rw [List.map_map]; apply List.map_congr_left; intro l _; exact hEqV l
  | .app _ _, hno | .lam _ _, hno | .forallE _ _, hno => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hno
    exact ⟨monoExprRel_of_noNew hEqV hno.1, monoExprRel_of_noNew hEqV hno.2⟩

private theorem monoExprRel_liftN {decl : VInductDecl} {us : List Nat} {v_m v_d : Nat → Nat}
    {n k : Nat} : ∀ {e1 e2 : VExpr}, v2MonoExprRel decl us v_m v_d e1 e2 →
      v2MonoExprRel decl us v_m v_d (e1.liftN n k) (e2.liftN n k)
  | .bvar _, .bvar _, h => by subst h; simp only [VExpr.liftN]; split <;> rfl
  | .sort _, .sort _, h => h
  | .const _ _, .const _ _, h => h
  | .app _ _, .app _ _, ⟨h1, h2⟩ | .lam _ _, .lam _ _, ⟨h1, h2⟩
  | .forallE _ _, .forallE _ _, ⟨h1, h2⟩ => ⟨monoExprRel_liftN h1, monoExprRel_liftN h2⟩
  | .bvar _, .sort _, h | .bvar _, .const _ _, h | .bvar _, .app _ _, h
  | .bvar _, .lam _ _, h | .bvar _, .forallE _ _, h
  | .sort _, .bvar _, h | .sort _, .const _ _, h | .sort _, .app _ _, h
  | .sort _, .lam _ _, h | .sort _, .forallE _ _, h
  | .const _ _, .bvar _, h | .const _ _, .sort _, h | .const _ _, .app _ _, h
  | .const _ _, .lam _ _, h | .const _ _, .forallE _ _, h
  | .app _ _, .bvar _, h | .app _ _, .sort _, h | .app _ _, .const _ _, h
  | .app _ _, .lam _ _, h | .app _ _, .forallE _ _, h
  | .lam _ _, .bvar _, h | .lam _ _, .sort _, h | .lam _ _, .const _ _, h
  | .lam _ _, .app _ _, h | .lam _ _, .forallE _ _, h
  | .forallE _ _, .bvar _, h | .forallE _ _, .sort _, h | .forallE _ _, .const _ _, h
  | .forallE _ _, .app _ _, h | .forallE _ _, .lam _ _, h => False.elim h

private theorem monoExprRel_inst {decl : VInductDecl} {us : List Nat} {v_m v_d : Nat → Nat} :
    ∀ {e1 e2 a1 a2 : VExpr} {k : Nat},
      v2MonoExprRel decl us v_m v_d e1 e2 → v2MonoExprRel decl us v_m v_d a1 a2 →
      v2MonoExprRel decl us v_m v_d (e1.inst a1 k) (e2.inst a2 k)
  | .bvar i1, .bvar i2, _, _, _, h, ha => by
    subst h; simp only [VExpr.inst]; split
    · rfl
    · split; exact monoExprRel_liftN ha; rfl
  | .sort _, .sort _, _, _, _, h, _ => h
  | .const _ _, .const _ _, _, _, _, h, _ => h
  | .app _ _, .app _ _, _, _, _, ⟨h1, h2⟩, ha
  | .lam _ _, .lam _ _, _, _, _, ⟨h1, h2⟩, ha
  | .forallE _ _, .forallE _ _, _, _, _, ⟨h1, h2⟩, ha =>
    ⟨monoExprRel_inst h1 ha, monoExprRel_inst h2 ha⟩
  | .bvar _, .sort _, _, _, _, h, _ | .bvar _, .const _ _, _, _, _, h, _
  | .bvar _, .app _ _, _, _, _, h, _ | .bvar _, .lam _ _, _, _, _, h, _
  | .bvar _, .forallE _ _, _, _, _, h, _ | .sort _, .bvar _, _, _, _, h, _
  | .sort _, .const _ _, _, _, _, h, _ | .sort _, .app _ _, _, _, _, h, _
  | .sort _, .lam _ _, _, _, _, h, _ | .sort _, .forallE _ _, _, _, _, h, _
  | .const _ _, .bvar _, _, _, _, h, _ | .const _ _, .sort _, _, _, _, h, _
  | .const _ _, .app _ _, _, _, _, h, _ | .const _ _, .lam _ _, _, _, _, h, _
  | .const _ _, .forallE _ _, _, _, _, h, _ | .app _ _, .bvar _, _, _, _, h, _
  | .app _ _, .sort _, _, _, _, h, _ | .app _ _, .const _ _, _, _, _, h, _
  | .app _ _, .lam _ _, _, _, _, h, _ | .app _ _, .forallE _ _, _, _, _, h, _
  | .lam _ _, .bvar _, _, _, _, h, _ | .lam _ _, .sort _, _, _, _, h, _
  | .lam _ _, .const _ _, _, _, _, h, _ | .lam _ _, .app _ _, _, _, _, h, _
  | .lam _ _, .forallE _ _, _, _, _, h, _ | .forallE _ _, .bvar _, _, _, _, h, _
  | .forallE _ _, .sort _, _, _, _, h, _ | .forallE _ _, .const _ _, _, _, _, h, _
  | .forallE _ _, .app _ _, _, _, _, h, _ | .forallE _ _, .lam _ _, _, _, _, h, _ => False.elim h

private theorem monoExprRel_instList {decl : VInductDecl} {us : List Nat} {v_m v_d : Nat → Nat} :
    ∀ {e1 e2 : VExpr} {es1 es2 : List VExpr},
      v2MonoExprRel decl us v_m v_d e1 e2 → es1.length = es2.length →
      (∀ (i : Nat) (h1 : i < es1.length) (h2 : i < es2.length),
        v2MonoExprRel decl us v_m v_d (es1[i]'h1) (es2[i]'h2)) →
      v2MonoExprRel decl us v_m v_d (e1.instList es1) (e2.instList es2)
  | _, _, [], [], he, _, _ => he
  | _, _, _ :: _, [], _, hl, _ => by cases hl
  | _, _, [], _ :: _, _, hl, _ => by cases hl
  | _, _, a1 :: r1, a2 :: r2, he, hl, ha => by
    have hL : r1.length = r2.length := Nat.succ.inj hl
    simp only [VExpr.instList, hL]
    exact monoExprRel_instList
      (monoExprRel_inst he (ha 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))) hL
      (fun i h1 h2 => ha (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))

private theorem monoExprRel_apps {decl : VInductDecl} {us : List Nat} {v_m v_d : Nat → Nat} :
    ∀ {f1 f2 : VExpr} {as1 as2 : List VExpr},
      v2MonoExprRel decl us v_m v_d f1 f2 → as1.length = as2.length →
      (∀ (i : Nat) (h1 : i < as1.length) (h2 : i < as2.length),
        v2MonoExprRel decl us v_m v_d (as1[i]'h1) (as2[i]'h2)) →
      v2MonoExprRel decl us v_m v_d (VExpr.apps f1 as1) (VExpr.apps f2 as2)
  | _, _, [], [], hf, _, _ => hf
  | _, _, _ :: _, [], _, hl, _ => by cases hl
  | _, _, [], _ :: _, _, hl, _ => by cases hl
  | f1, f2, a1 :: r1, a2 :: r2, hf, hl, ha =>
    monoExprRel_apps (f1 := .app f1 a1) (f2 := .app f2 a2)
      ⟨hf, ha 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)⟩ (Nat.succ.inj hl)
      (fun i h1 h2 => ha (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))

private theorem monoExprRel_lams {decl : VInductDecl} {us : List Nat} {v_m v_d : Nat → Nat} :
    ∀ {ts1 ts2 : List VExpr} {b1 b2 : VExpr},
      ts1.length = ts2.length →
      (∀ (i : Nat) (h1 : i < ts1.length) (h2 : i < ts2.length),
        v2MonoExprRel decl us v_m v_d (ts1[i]'h1) (ts2[i]'h2)) →
      v2MonoExprRel decl us v_m v_d b1 b2 →
      v2MonoExprRel decl us v_m v_d (VExpr.lams ts1 b1) (VExpr.lams ts2 b2)
  | [], [], _, _, _, _, hb => hb
  | _ :: _, [], _, _, hl, _, _ => by cases hl
  | [], _ :: _, _, _, hl, _, _ => by cases hl
  | _ :: _, _ :: _, _, _, hl, ht, hb =>
    ⟨ht 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _),
     monoExprRel_lams (Nat.succ.inj hl)
       (fun i h1 h2 => ht (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)) hb⟩

private theorem monoExprRel_foralls {decl : VInductDecl} {us : List Nat} {v_m v_d : Nat → Nat} :
    ∀ {ts1 ts2 : List VExpr} {b1 b2 : VExpr},
      ts1.length = ts2.length →
      (∀ (i : Nat) (h1 : i < ts1.length) (h2 : i < ts2.length),
        v2MonoExprRel decl us v_m v_d (ts1[i]'h1) (ts2[i]'h2)) →
      v2MonoExprRel decl us v_m v_d b1 b2 →
      v2MonoExprRel decl us v_m v_d (VExpr.foralls ts1 b1) (VExpr.foralls ts2 b2)
  | [], [], _, _, _, _, hb => hb
  | _ :: _, [], _, _, hl, _, _ => by cases hl
  | [], _ :: _, _, _, hl, _, _ => by cases hl
  | _ :: _, _ :: _, _, _, hl, ht, hb =>
    ⟨ht 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _),
     monoExprRel_foralls (Nat.succ.inj hl)
       (fun i h1 h2 => ht (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)) hb⟩

private theorem bvar_mem_of_bvars_r : ∀ n off x, x ∈ VExpr.bvars n off → ∃ q, x = .bvar q
  | 0, _, _, h => nomatch h
  | m + 1, off, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨_, rfl⟩
    · exact bvar_mem_of_bvars_r m off x hx'

private theorem monoExprRel_bvars_eq {decl : VInductDecl} {us : List Nat} {v_m v_d : Nat → Nat}
    {a b : List VExpr} (hab : a = b) (hBv : ∀ e ∈ b, ∃ q, e = .bvar q)
    (i : Nat) (h1 : i < a.length) (h2 : i < b.length) :
    v2MonoExprRel decl us v_m v_d (a[i]'h1) (b[i]'h2) := by
  subst hab; obtain ⟨q, hq⟩ := hBv _ (List.getElem_mem h2); rw [hq]; rfl

private theorem v2Level_inst_nil_ofNat (us : List Nat) (l : VLevel) :
    (l.inst (us.map v2LevelOfNat)).inst [] = l.inst (us.map v2LevelOfNat) := by
  have h1 : ∀ a : VLevel, a.WF 0 → a.inst [] = a := by
    intro a; induction a with
    | zero => intro _; rfl
    | succ _ ih => intro hw; simp [VLevel.inst, ih hw]
    | max _ _ ihx ihy | imax _ _ ihx ihy => intro hw; simp [VLevel.inst, ihx hw.1, ihy hw.2]
    | param i => intro hw; exact False.elim (Nat.not_lt_zero i hw)
  exact h1 _ (v2Level_inst_ofNat_wf 0 us l)

private theorem v2Expr_instL_nil_ofNat (us : List Nat) (e : VExpr) :
    (e.instL (us.map v2LevelOfNat)).instL [] = e.instL (us.map v2LevelOfNat) := by
  induction e with
  | bvar _ => rfl
  | sort l => simp [VExpr.instL, v2Level_inst_nil_ofNat]
  | const nm ls =>
    simp only [VExpr.instL, List.map_map]; congr 1
    apply List.map_congr_left; intro l _; exact v2Level_inst_nil_ofNat us l
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 => simp [VExpr.instL, ih1, ih2]

/-! ## 2. Structural Correspondences on Synthesized Types & `VDefEq`s -/

theorem v2Decl_allInterp_mono_eq {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : Spec.VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hwfbSem : v2InductWFBSem InBound bud env decl okInd)
    (hNR : v2NonRecEnvTyped InBound bud env decl okInd)
    (hLE : decl.largeElim = true) (hNo : ¬ decl.CanLargeElim)
    (hlen : us.length = decl.uvars) (hok : okInd us) :
    let dm := v2DeclMono decl us
    (∀ nm ∈ decl.indNames,
      (addInductInterp H M dm).val nm [] = (addInductInterp H M decl).val nm us) ∧
    (∀ nm ∈ (decl.types.flatMap fun it => it.ctors.map VInductCtor.name),
      (addInductInterp H M dm).val nm [] = (addInductInterp H M decl).val nm us) ∧
    (∀ nm ∈ (decl.types.map fun it => it.name.mkRec), ∀ u_m,
      (addInductInterp H M dm).val nm [u_m] = (addInductInterp H M decl).val nm (u_m :: us)) := by
  intro dm
  have hSem := hwfbSem.1.2.2.2.2.2.2.2.1 hLE
  obtain ⟨it, c, hts, hcs, _, _⟩ := v2NotCanLargeElim_shape hSem hNo
  let ls := us.map v2LevelOfNat
  let cM : VInductCtor := ⟨c.name, c.fields.map (·.instL ls), c.fieldSorts.map (·.inst ls),
    c.indices.map (·.instL ls)⟩
  let itM : VInductType := ⟨it.name, it.indices.map (·.instL ls), [cM]⟩
  have htsM : dm.types = [itM] := by simp [dm, v2DeclMono, itM, cM, ls, hts, hcs]
  have hnd := hwfbSem.1.2.2.1
  simp only [VInductDecl.allDeclaredNames, hts, hcs, List.map_cons,
    List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
    List.nil_append, List.nodup_cons, List.mem_cons, not_or] at hnd
  have hNeIC : it.name ≠ c.name := hnd.1.1
  have hNeIR : it.name ≠ it.name.mkRec := hnd.1.2.1
  have hNeCR : c.name ≠ it.name.mkRec := hnd.2.1.1
  have hNoP : ∀ p ∈ decl.params, p.hasConst (fun n => (env.constants n).isNone) = false :=
    vTelescopeWF_usesOnlyDeclared huses (fun _ h => False.elim (List.not_mem_nil h))
      hwfbSem.1.2.2.2.2.1
  have hNoPInd : ∀ p ∈ decl.params, decl.hasIndOcc p = false := fun p hp =>
    hasConst_mono (fun n hn => by
      have hm : n ∈ decl.allDeclaredNames := by
        simp only [VInductDecl.allDeclaredNames, List.mem_append]
        exact Or.inl (Or.inl (List.contains_iff_mem.mp hn))
      rw [hwfbSem.1.2.2.2.1 n hm]; rfl) (hNoP p hp)
  refine ⟨?_, ?_, ?_⟩
  · intro nm hnm
    have hEq : nm = it.name := by simpa [VInductDecl.indNames, hts] using hnm
    subst hEq
    have hNR1 : findRecIdx dm it.name = none := by
      simp [findRecIdx, findRecIdx.go, htsM, itM, beq_eq_false_iff_ne.mpr hNeIR.symm]
    have hNR2 : findRecIdx decl it.name = none := by
      simp [findRecIdx, findRecIdx.go, hts, beq_eq_false_iff_ne.mpr hNeIR.symm]
    dsimp only [addInductInterp]; rw [hNR1, hNR2]
    rw [addCtorsInterp_single_miss htsM rfl hNeIC, addCtorsInterp_single_miss hts hcs hNeIC]
    exact v2DeclMono_addIndTypesInterp_eq H M us hNR.1 hts
  · intro nm hnm
    have hEq : nm = c.name := by simpa [hts, hcs] using hnm
    subst hEq
    have hNR1 : findRecIdx dm c.name = none := by
      simp [findRecIdx, findRecIdx.go, htsM, itM, beq_eq_false_iff_ne.mpr hNeCR.symm]
    have hNR2 : findRecIdx decl c.name = none := by
      simp [findRecIdx, findRecIdx.go, hts, beq_eq_false_iff_ne.mpr hNeCR.symm]
    dsimp only [addInductInterp]; rw [hNR1, hNR2]
    exact v2DeclMono_addCtorsInterp_eq H M us hNR.1 hts hcs hNoPInd
  · intro nm hnm u_m
    have hEq : nm = it.name.mkRec := by simpa [hts] using hnm
    subst hEq
    exact v2DeclMono_addInductInterp_rec_eq hcl huses hM hwfbSem hNR hLE hNo hlen hok hts hcs

theorem v2Mono_noNew_parts {env : Spec.VEnv} {decl : VInductDecl} {it : VInductType}
    {c : VInductCtor} (huses : EnvUsesOnlyDeclared env)
    (hwfbSem : v2InductWFSem env decl) (hNR : decl.isRec = false)
    (hts : decl.types = [it]) (hcs : it.ctors = [c]) :
    (∀ p ∈ decl.params, p.hasConst (fun n => decl.allDeclaredNames.contains n) = false) ∧
    (∀ idx ∈ it.indices, idx.hasConst (fun n => decl.allDeclaredNames.contains n) = false) ∧
    (∀ f ∈ c.fields, f.hasConst (fun n => decl.allDeclaredNames.contains n) = false) ∧
    (∀ idx ∈ c.indices, idx.hasConst (fun n => decl.allDeclaredNames.contains n) = false) := by
  have hFromEnv : ∀ e : VExpr, e.hasConst (fun n => (env.constants n).isNone) = false →
      e.hasConst (fun n => decl.allDeclaredNames.contains n) = false := fun e he =>
    hasConst_mono (fun n hn => by
      rw [hwfbSem.2.2.2.1 n (List.contains_iff_mem.mp hn)]; rfl) he
  have hP0 := vTelescopeWF_usesOnlyDeclared huses (fun _ h => False.elim (List.not_mem_nil h))
    hwfbSem.2.2.2.2.1
  have hI0 := vTelescopeWF_usesOnlyDeclared huses (fun T hT => hP0 T (List.mem_reverse.mp hT))
    (hwfbSem.2.2.2.2.2.1 it (by rw [hts]; exact List.mem_cons_self))
  have hIndToEnv : ∀ e : VExpr,
      e.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false →
      decl.hasIndOcc e = false →
      e.hasConst (fun n => decl.allDeclaredNames.contains n) = false := by
    intro e he hno
    have hE0 : e.hasConst (fun n => (env.constants n).isNone) = false := by
      clear hP0 hI0 hFromEnv
      induction e with
      | bvar _ | sort _ => rfl
      | const nm _ =>
        simp only [VExpr.hasConst, VInductDecl.hasIndOcc] at he hno ⊢
        have hNeI : nm ≠ it.name := fun h => by subst h; simp [VInductDecl.indNames, hts] at hno
        simpa [VInductDecl.addIndTypes, hts, Spec.VEnv.addConstRaw, hNeI] using he
      | app _ _ iha ihb | lam _ _ iha ihb | forallE _ _ iha ihb =>
        simp only [VExpr.hasConst, VInductDecl.hasIndOcc, Bool.or_eq_false_iff] at he hno ⊢
        exact ⟨iha he.1 hno.1, ihb he.2 hno.2⟩
    exact hFromEnv e hE0
  have hLiftEnv : ∀ e : VExpr, e.hasConst (fun n => (env.constants n).isNone) = false →
      e.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false := fun e he =>
    hasConst_mono (fun n hn => by
      by_cases h1 : n = it.name
      · subst h1; simp [VInductDecl.addIndTypes, hts, Spec.VEnv.addConstRaw] at hn
      · simpa [VInductDecl.addIndTypes, hts, Spec.VEnv.addConstRaw, h1] using hn) he
  have hUsesInd : EnvUsesOnlyDeclared (decl.addIndTypes env) := by
    refine ⟨fun nm ci hc => ?_, fun df hdf => ?_⟩
    · by_cases hEq : nm = it.name
      · subst hEq
        simp only [VInductDecl.addIndTypes, hts, List.foldl_cons, List.foldl_nil,
          Spec.VEnv.addConstRaw, ↓reduceIte, Option.some.injEq] at hc
        subst hc
        exact hLiftEnv _ (hasConst_foralls (fun a ha => by
          rcases List.mem_append.mp ha with h1 | h2; exact hP0 a h1; exact hI0 a h2) rfl)
      · simp only [VInductDecl.addIndTypes, hts, List.foldl_cons, List.foldl_nil,
          Spec.VEnv.addConstRaw, hEq, ↓reduceIte] at hc
        exact hLiftEnv _ (huses.1 nm ci hc)
    · simp only [VInductDecl.addIndTypes, hts, List.foldl_cons, List.foldl_nil,
        Spec.VEnv.addConstRaw] at hdf
      have hd := huses.2 df hdf
      exact ⟨hLiftEnv _ hd.1, hLiftEnv _ hd.2.1, hLiftEnv _ hd.2.2⟩
  have hC0 := hwfbSem.2.2.2.2.2.2.1 it (by rw [hts]; exact List.mem_cons_self) c
    (by rw [hcs]; exact List.mem_cons_self)
  have hNoF := (nonRec_fields_noOcc hNR (by rw [hts]; exact List.mem_cons_self)
    (by rw [hcs]; exact List.mem_cons_self)).1
  have hCFUses : ∀ {fi Γ fs us},
      (∀ T ∈ Γ, T.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false) →
      VCtorFieldsWF decl (decl.addIndTypes env) fi Γ fs us →
      ∀ f ∈ fs, f.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false := by
    intro fi Γ fs us hΓ hcf; induction hcf with
    | nil => intro _ hm; cases hm
    | cons _ _ hFty _ _ ih =>
      intro f hf; have hU := (isDefEq_usesOnlyDeclared hUsesInd hΓ hFty).1
      rcases List.mem_cons.mp hf with rfl | hf'
      · exact hU
      · exact ih (fun T hT => by
          rcases List.mem_cons.mp hT with rfl | hT'; exact hU; exact hΓ T hT') f hf'
  have hPLift : ∀ T ∈ decl.params.reverse,
      T.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false := fun T hT =>
    hLiftEnv T (hP0 T (List.mem_reverse.mp hT))
  have hFInd := hCFUses hPLift hC0.1
  have hIAUses : ∀ {prev args tele},
      VIndexArgsWF (decl.addIndTypes env) decl.uvars decl.numParams c.fields.length
        (c.fields.reverse ++ decl.params.reverse) prev args tele →
      ∀ a ∈ args, a.hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) = false := by
    intro prev args tele hia; induction hia with
    | nil => intro _ hm; cases hm
    | cons ha _ ih =>
      intro a hmem
      have hU := (isDefEq_usesOnlyDeclared hUsesInd (fun T hT => by
        rcases List.mem_append.mp hT with h1 | h2
        · exact hFInd T (List.mem_reverse.mp h1)
        · exact hPLift T h2) ha).1
      rcases List.mem_cons.mp hmem with rfl | hm'; exact hU; exact ih a hm'
  exact ⟨fun p hp => hFromEnv p (hP0 p hp), fun idx hidx => hFromEnv idx (hI0 idx hidx),
    fun f hf => hIndToEnv f (hFInd f hf) (hNoF f hf),
    fun idx hidx => hIndToEnv idx (hIAUses hC0.2.2 idx hidx) (hC0.2.1 idx hidx)⟩

private theorem monoExprRel_mkStructProjs {decl : VInductDecl} {us : List Nat}
    {it : VInductType} {c : VInductCtor} (hts : decl.types = [it]) (_hcs : it.ctors = [c])
    (hNoF : ∀ f ∈ c.fields, f.hasConst (fun n => decl.allDeclaredNames.contains n) = false)
    (hlen : us.length = decl.uvars) :
    let ls := us.map v2LevelOfNat
    let v_d := fun i => us.getD i 0
    ∀ (i : Nat), i ≤ c.fields.length →
      ∀ (ps1 ps2 : List VExpr) (s1 s2 : VExpr),
        ps1.length = ps2.length →
        (∀ (k : Nat) (h1 : k < ps1.length) (h2 : k < ps2.length),
          v2MonoExprRel decl us (fun _ => 0) v_d (ps1[k]'h1) (ps2[k]'h2)) →
        v2MonoExprRel decl us (fun _ => 0) v_d s1 s2 →
        (mkStructProjs it.name (c.fields.map (·.instL ls)) (c.fieldSorts.map (·.inst ls))
          ps1 [] s1 i).length =
        (mkStructProjs it.name c.fields c.fieldSorts ps2 decl.indLvls s2 i).length ∧
        ∀ (k : Nat) (h1 : k < _) (h2 : k < _),
          v2MonoExprRel decl us (fun _ => 0) v_d
            ((mkStructProjs it.name (c.fields.map (·.instL ls)) (c.fieldSorts.map (·.inst ls))
              ps1 [] s1 i)[k]'h1)
            ((mkStructProjs it.name c.fields c.fieldSorts ps2 decl.indLvls s2 i)[k]'h2) := by
  intro ls v_d i
  have hLvlsEv : decl.indLvls.map (VLevel.eval v_d) = us := by
    apply List.ext_getElem (by simp [VInductDecl.indLvls, VLevel.params_length, hlen])
    intro j _ hj2
    simp only [VInductDecl.indLvls, List.getElem_map, VLevel.params, List.getElem_range,
      VLevel.eval, v_d, List.getD, List.getElem?_eq_getElem hj2, Option.getD_some]
  have hInstId : ∀ l : VLevel, (l.inst decl.indLvls).eval v_d = l.eval v_d := fun l => by
    rw [VLevel.eval_inst]; congr 1; funext j
    by_cases hj : j < decl.uvars
    · simp only [VInductDecl.indLvls, List.getD, VLevel.params, List.getElem?_map,
        List.getElem?_range hj, Option.map_some, Option.getD_some, VLevel.eval]
    · have hNone1 : (VLevel.params decl.uvars)[j]? = none :=
        List.getElem?_eq_none (by rw [VLevel.params_length]; omega)
      have hNone2 : us[j]? = none := List.getElem?_eq_none (by omega)
      simp only [VInductDecl.indLvls, List.getD, hNone1, Option.getD_none, VLevel.eval, v_d, hNone2]
  have hEvFld : ∀ (e : VExpr), e.hasConst (fun n => decl.allDeclaredNames.contains n) = false →
      v2MonoExprRel decl us (fun _ => 0) v_d ((e.instL ls).instL []) (e.instL decl.indLvls) := by
    intro e hno; rw [v2Expr_instL_nil_ofNat]
    have hL : ∀ l : VLevel, (l.inst ls).eval (fun _ => 0) = (l.inst decl.indLvls).eval v_d :=
      fun l => by rw [v2Level_inst_ofNat_eval, hInstId]
    induction e with
    | bvar _ => rfl
    | sort l => exact hL l
    | const nm ul =>
      have hNotIn : nm ∉ decl.allDeclaredNames := fun hm => by
        have h1 : decl.allDeclaredNames.contains nm = true := List.contains_iff_mem.mpr hm
        rw [VExpr.hasConst, h1] at hno; cases hno
      refine ⟨rfl, Or.inl ⟨hNotIn, ?_⟩⟩
      simp only [List.map_map]; apply List.map_congr_left; intro l _; exact hL l
    | app _ _ iha ihb | lam _ _ iha ihb | forallE _ _ iha ihb =>
      simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hno
      exact ⟨iha hno.1, ihb hno.2⟩
  induction i with
  | zero => intro _ _ _ _ _ _ _ _; exact ⟨rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ i ih =>
    intro hi ps1 ps2 s1 s2 hplen hps hs
    have hlt : i < c.fields.length := Nat.lt_of_succ_le hi
    obtain ⟨hPL, hPM⟩ := ih (Nat.le_of_lt hlt) ps1 ps2 s1 s2 hplen hps hs
    obtain ⟨hP1L, hP1M⟩ := ih (Nat.le_of_lt hlt) (ps1.map (fun p => p.liftN 1 0))
      (ps2.map (fun p => p.liftN 1 0)) (.bvar 0) (.bvar 0) (by simp [hplen])
      (fun k h1 h2 => by
        simp only [List.getElem_map]
        exact monoExprRel_liftN (hps k (by simpa using h1) (by simpa using h2))) rfl
    have hProj1 : v2MonoExprRel decl us (fun _ => 0) v_d
        (mkStructProj it.name (c.fields.map (·.instL ls)) (c.fieldSorts.map (·.inst
          ls)) ps1 [] s1 i)
        (mkStructProj it.name c.fields c.fieldSorts ps2 decl.indLvls s2 i) := by
      unfold mkStructProj
      have hRecHead : v2MonoExprRel decl us (fun _ => 0) v_d
          (.const it.name.mkRec
            [((c.fieldSorts.map (VLevel.inst ls)).getD i VLevel.zero).inst []])
          (.const it.name.mkRec ((c.fieldSorts.getD i .zero).inst decl.indLvls :: decl.indLvls)) :=
            by
        refine ⟨rfl, Or.inr (Or.inr (Or.inr ⟨by simp [hts], (c.fieldSorts.getD i .zero).eval v_d,
          ?_, by simp [hInstId, hLvlsEv]⟩))⟩
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
        by_cases hiS : i < c.fieldSorts.length
        · rw [List.getD, List.getElem?_map, List.getElem?_eq_getElem hiS, Option.map_some,
            Option.getD_some, v2Level_inst_nil_ofNat, v2Level_inst_ofNat_eval, List.getD,
            List.getElem?_eq_getElem hiS, Option.getD_some]
        · rw [List.getD, List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_lt hiS),
            Option.map_none, Option.getD_none, List.getD,
            List.getElem?_eq_none (Nat.le_of_not_lt hiS), Option.getD_none]; rfl
      apply monoExprRel_apps hRecHead (by simp [hplen])
      intro k h1 h2
      by_cases hk : k < ps1.length
      · rw [List.getElem_append_left hk, List.getElem_append_left (by omega)]
        exact hps k hk (by omega)
      · rw [List.getElem_append_right (Nat.le_of_not_lt hk), List.getElem_append_right (by omega)]
        have hsub : k - ps1.length = 0 ∨ k - ps1.length = 1 ∨ k - ps1.length = 2 := by
          simp at h1; omega
        rcases hsub with h0 | h1' | h2'
        · simp only [← hplen, h0, List.getElem_cons_zero]
          refine ⟨?_, ?_⟩
          · exact monoExprRel_apps (f1 := .const it.name []) (f2 := .const it.name decl.indLvls)
              ⟨rfl, Or.inr (Or.inl ⟨by simp [VInductDecl.indNames, hts], rfl, hLvlsEv⟩)⟩ hplen hps
          · have hFi : (c.fields.map (·.instL ls)).getD i (.sort .zero) =
                (c.fields.getD i (.sort .zero)).instL ls := by
              rw [List.getD, List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some,
                Option.getD_some, List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            rw [hFi]
            apply monoExprRel_instList (hEvFld _ (by
              rw [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
              exact hNoF _ (List.getElem_mem hlt))) (by simp [hplen, hP1L])
            intro j hj1 hj2
            by_cases hj : j < ps1.length
            · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega)]
              simp only [List.getElem_map]; exact monoExprRel_liftN (hps j hj (by omega))
            · rw [List.getElem_append_right (by simp; omega),
              List.getElem_append_right (by simp; omega)]
              simp only [List.length_map, hplen]
              exact hP1M (j - ps2.length)
                (by simp only [List.length_append, List.length_map, hplen, ls] at hj1 ⊢; omega)
                (by simp only [List.length_append, List.length_map] at hj2; omega)
        · simp only [← hplen, h1', List.getElem_cons_succ, List.getElem_cons_zero]
          apply monoExprRel_lams (by simp)
          · intro j _ hj2
            have hjLt : j < c.fields.length := by simpa using hj2
            simp only [List.getElem_mapIdx, List.getElem_map]
            apply monoExprRel_instList (hEvFld _ (hNoF _ (List.getElem_mem hjLt))) (by simp [hplen])
            intro m _ hm2
            by_cases hm : m < ps1.length
            · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega)]
              simp only [List.getElem_map]; exact monoExprRel_liftN (hps m hm (by omega))
            · rw [List.getElem_append_right (by simp; omega),
              List.getElem_append_right (by simp; omega)]
              simp only [List.length_map, hplen]
              exact monoExprRel_bvars_eq rfl (bvar_mem_of_bvars_r j 0) (m - ps2.length)
                (by simp only [List.length_append, List.length_map,
                  VExpr.bvars_length] at hm2 ⊢; omega)
                (by simp only [List.length_append, List.length_map,
                  VExpr.bvars_length] at hm2 ⊢; omega)
          · simp only [List.length_map]; rfl
        · simp only [← hplen, h2', List.getElem_cons_succ, List.getElem_cons_zero]; exact hs
    refine ⟨by simp [mkStructProjs, hPL], fun k h1 h2 => ?_⟩
    simp only [mkStructProjs] at h1 h2 ⊢
    by_cases hk : k < (mkStructProjs it.name (c.fields.map (·.instL ls))
        (c.fieldSorts.map (·.inst ls)) ps1 [] s1 i).length
    · rw [List.getElem_append_left hk, List.getElem_append_left (by omega)]
      exact hPM k hk (by omega)
    · rw [List.getElem_append_right (Nat.le_of_not_lt hk), List.getElem_append_right (by omega)]
      have h1' : k < (mkStructProjs it.name (c.fields.map (·.instL ls))
          (c.fieldSorts.map (·.inst ls)) ps1 [] s1 i).length + 1 := by
        simpa only [List.length_append, List.length_singleton] using h1
      have h2' : k < (mkStructProjs it.name c.fields c.fieldSorts ps2 decl.indLvls s2
        i).length + 1 := by
        simpa only [List.length_append, List.length_singleton] using h2
      have h0 : k - (mkStructProjs it.name (c.fields.map (·.instL ls))
          (c.fieldSorts.map (·.inst ls)) ps1 [] s1 i).length = 0 := by omega
      have h0' : k - (mkStructProjs it.name c.fields c.fieldSorts ps2 decl.indLvls s2
        i).length = 0 := by
        omega
      simp only [h0, h0', List.getElem_cons_zero]; exact hProj1

private theorem mono_shiftRec_rel {decl : VInductDecl} {us : List Nat} {u_m : Nat}
    (hLE : decl.largeElim = true) (hlen : us.length = decl.uvars) {e : VExpr}
    (hno : e.hasConst (fun n => decl.allDeclaredNames.contains n) = false) :
    v2MonoExprRel decl us (fun i => ([u_m] : List Nat).getD i 0)
      (fun i => (u_m :: us).getD i 0)
      ((v2DeclMono decl us).shiftRec (e.instL (us.map v2LevelOfNat))) (decl.shiftRec e) := by
  let ls := us.map v2LevelOfNat
  let v_m := fun i => ([u_m] : List Nat).getD i 0
  let v_r := fun i => (u_m :: us).getD i 0
  have hIL0 : (v2DeclMono decl us).indLvlsInRec = [] := by
    simp [VInductDecl.indLvlsInRec, v2DeclMono, hLE, VLevel.params]
  unfold VInductDecl.shiftRec
  have hLEm : (v2DeclMono decl us).largeElim = true := hLE
  simp only [hLEm, hLE, ↓reduceIte, hIL0, v2Expr_instL_nil_ofNat]
  have hEvL : ∀ l : VLevel, (l.inst ls).eval v_m = (l.inst decl.indLvlsInRec).eval v_r := fun l =>
    by
    rw [v2Level_inst_ofNat_eval, VLevel.eval_inst]
    congr 1; funext i; simp only [VInductDecl.indLvlsInRec, hLE, ↓reduceIte]
    by_cases hi : i < decl.uvars
    · simp only [List.getD, List.getElem?_map, VLevel.params, List.getElem?_range hi,
        Option.map_some, Option.getD_some, VLevel.shift, VLevel.eval, v_r, List.getElem?_cons_succ]
    · have h1 : (VLevel.params decl.uvars)[i]? = none :=
        List.getElem?_eq_none (by rw [VLevel.params_length]; omega)
      have h2 : us[i]? = none := List.getElem?_eq_none (by omega)
      simp only [List.getD, List.getElem?_map, h1, Option.map_none, Option.getD_none, VLevel.eval,
        h2]
  induction e with
  | bvar _ => rfl
  | sort l => exact hEvL l
  | const nm ul =>
    have hNotIn : nm ∉ decl.allDeclaredNames := fun hm => by
      have h1 : decl.allDeclaredNames.contains nm = true := List.contains_iff_mem.mpr hm
      rw [VExpr.hasConst, h1] at hno; cases hno
    refine ⟨rfl, Or.inl ⟨hNotIn, ?_⟩⟩
    simp only [List.map_map]; apply List.map_congr_left; intro l _; exact hEvL l
  | app _ _ iha ihb | lam _ _ iha ihb | forallE _ _ iha ihb =>
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hno
    exact ⟨iha hno.1, ihb hno.2⟩

private theorem mono_preTele_rel {env : Spec.VEnv} {decl : VInductDecl} {us : List Nat}
    {it : VInductType} {c : VInductCtor} (u_m : Nat)
    (huses : EnvUsesOnlyDeclared env) (hwfbSem : v2InductWFSem env decl)
    (hNR : decl.isRec = false) (hLE : decl.largeElim = true)
    (hts : decl.types = [it]) (hcs : it.ctors = [c]) (hlen : us.length = decl.uvars) :
    let dm := v2DeclMono decl us
    let t1 := dm.params.map dm.shiftRec ++ dm.motiveTele ++ dm.minorTele
    let t2 := decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele
    t1.length = t2.length ∧
    ∀ (k : Nat) (h1 : k < t1.length) (h2 : k < t2.length),
      v2MonoExprRel decl us (fun i => ([u_m] : List Nat).getD i 0)
        (fun i => (u_m :: us).getD i 0) (t1[k]'h1) (t2[k]'h2) := by
  intro dm t1 t2
  let ls := us.map v2LevelOfNat
  let cM : VInductCtor := ⟨c.name, c.fields.map (·.instL ls), c.fieldSorts.map (·.inst ls),
    c.indices.map (·.instL ls)⟩
  let itM : VInductType := ⟨it.name, it.indices.map (·.instL ls), [cM]⟩
  have htsM : dm.types = [itM] := by simp [dm, v2DeclMono, itM, cM, ls, hts, hcs]
  have hNRm := v2DeclMono_isRec_false us hNR
  obtain ⟨hNoP, hNoI, hNoF, hNoCI⟩ := v2Mono_noNew_parts huses hwfbSem hNR hts hcs
  have hIndLvlsR : decl.indLvlsInRec.map (VLevel.eval fun i => (u_m :: us).getD i 0) = us := by
    apply List.ext_getElem (by simp [VInductDecl.indLvlsInRec, hLE, VLevel.params_length, hlen])
    intro j _ hj2
    simp only [VInductDecl.indLvlsInRec, hLE, ↓reduceIte, List.getElem_map, VLevel.params,
      List.getElem_range, VLevel.shift, VLevel.eval, List.getD, List.getElem?_cons_succ,
      List.getElem?_eq_getElem hj2, Option.getD_some]
  have hMotiveRel : v2MonoExprRel decl us (fun i => ([u_m] : List Nat).getD i 0)
      (fun i => (u_m :: us).getD i 0) (dm.motiveBase itM) (decl.motiveBase it) := by
    unfold VInductDecl.motiveBase
    apply monoExprRel_foralls (by simp [itM])
    · intro k _ h2; simp only [itM, List.getElem_map]
      exact mono_shiftRec_rel hLE hlen (hNoI _ (List.getElem_mem (by simpa using h2)))
    · refine ⟨?_, ?_⟩
      · have hB : VExpr.bvars dm.numParams (itM.indices.map dm.shiftRec).length ++
            VExpr.bvars (itM.indices.map dm.shiftRec).length 0 =
            VExpr.bvars decl.numParams (it.indices.map decl.shiftRec).length ++
            VExpr.bvars (it.indices.map decl.shiftRec).length 0 := by
          simp [dm, v2DeclMono, itM, VInductDecl.numParams]
        exact monoExprRel_apps (f1 := .const itM.name dm.indLvlsInRec)
          (f2 := .const it.name decl.indLvlsInRec)
          ⟨rfl, Or.inr (Or.inl ⟨by simp [itM, VInductDecl.indNames, hts],
            by simp [VInductDecl.indLvlsInRec, dm, v2DeclMono, hLE, VLevel.params], hIndLvlsR⟩)⟩
          (congrArg List.length hB)
          (monoExprRel_bvars_eq hB fun e he => by
            rcases List.mem_append.mp he with h | h <;> exact bvar_mem_of_bvars_r _ _ e h)
      · show dm.elimLevel.eval (fun i => ([u_m] : List Nat).getD i 0) =
          decl.elimLevel.eval (fun i => (u_m :: us).getD i 0)
        simp [VInductDecl.elimLevel, dm, v2DeclMono, hLE, VLevel.eval]
  have hMinorRel : v2MonoExprRel decl us (fun i => ([u_m] : List Nat).getD i 0)
      (fun i => (u_m :: us).getD i 0) (dm.minorBase 0 cM) (decl.minorBase 0 c) := by
    unfold VInductDecl.minorBase
    have hrfM := (nonRec_fields_noOcc hNRm (by rw [htsM]; exact List.mem_cons_self)
      List.mem_cons_self).2
    have hrfD := (nonRec_fields_noOcc hNR (by rw [hts]; exact List.mem_cons_self)
      (by rw [hcs]; exact List.mem_cons_self)).2
    have hml : ∀ {α β : Type _} (f : Nat → α → β) (l : List α), l = [] → l.mapIdx f = [] := by
      rintro _ _ _ _ rfl; rfl
    have hR1 : (dm.recFieldsOf cM).length = 0 := by rw [hrfM]; rfl
    have hR2 : (decl.recFieldsOf c).length = 0 := by rw [hrfD]; rfl
    dsimp only; rw [hml _ _ hrfM, hml _ _ hrfD, hR1, hR2, List.append_nil, List.append_nil]
    have hT : dm.types.length = decl.types.length := by simp [htsM, hts]
    have hFL : cM.fields.length = c.fields.length := by simp [cM]
    apply monoExprRel_foralls (by simp [cM])
    · intro k _ h2; simp only [List.getElem_mapIdx, hT]
      have hF1 : cM.fields[k]'(by simpa [cM] using h2) = (c.fields[k]'(by simpa using
        h2)).instL ls := by
        simp [cM]
      rw [hF1]; exact monoExprRel_liftN (mono_shiftRec_rel hLE hlen
        (hNoF _ (List.getElem_mem (by simpa using h2))))
    · apply monoExprRel_apps (by rw [hT, hFL]; rfl) (by simp [cM])
      intro i _ h2
      by_cases hi : i < c.indices.length
      · rw [List.getElem_append_left (by simp [cM]; omega),
        List.getElem_append_left (by simp; omega)]
        simp only [List.getElem_map, VExpr.liftN_zero, hT, hFL]
        have hI1 : cM.indices[i]'(by simpa [cM] using hi) = (c.indices[i]'hi).instL ls :=
          by simp [cM]
        rw [hI1]; exact monoExprRel_liftN (mono_shiftRec_rel hLE hlen (hNoCI _ (List.getElem_mem
          hi)))
      · rw [List.getElem_append_right (by simp [cM]; omega),
        List.getElem_append_right (by simp; omega)]
        have hIL : cM.indices.length = c.indices.length := by simp [cM]
        have h0 : i - c.indices.length = 0 := by simp at h2; omega
        simp only [hIL, List.length_map, h0, List.getElem_cons_zero]
        have hB : VExpr.bvars dm.numParams (0 + cM.fields.length + dm.types.length) ++
            VExpr.bvars cM.fields.length 0 =
            VExpr.bvars decl.numParams (0 + c.fields.length + decl.types.length) ++
            VExpr.bvars c.fields.length 0 := by
          simp [dm, v2DeclMono, cM, VInductDecl.numParams]
        exact monoExprRel_apps (f1 := .const cM.name dm.indLvlsInRec)
          (f2 := .const c.name decl.indLvlsInRec)
          ⟨rfl, Or.inr (Or.inr (Or.inl ⟨by simp [cM, hts, hcs],
            by simp [VInductDecl.indLvlsInRec, dm, v2DeclMono, hLE, VLevel.params], hIndLvlsR⟩))⟩
          (congrArg List.length hB)
          (monoExprRel_bvars_eq hB fun e he => by
            rcases List.mem_append.mp he with h | h <;> exact bvar_mem_of_bvars_r _ _ e h)
  let P := decl.params.length
  have hL1 : (dm.params.map dm.shiftRec).length = P := by simp [P, dm, v2DeclMono]
  have hL1' : (decl.params.map decl.shiftRec).length = P := by simp [P]
  have hL2 : dm.motiveTele.length = 1 := by simp [htsM, VInductDecl.motiveTele]
  have hL2' : decl.motiveTele.length = 1 := by simp [hts, VInductDecl.motiveTele]
  have hL3 : dm.minorTele.length = 1 := by
    simp [htsM, itM, VInductDecl.minorTele, VInductDecl.allCtors, VInductDecl.allCtors.go]
  have hL3' : decl.minorTele.length = 1 := by
    simp [hts, hcs, VInductDecl.minorTele, VInductDecl.allCtors, VInductDecl.allCtors.go]
  refine ⟨by simp [t1, t2, hL1, hL1', hL2, hL2', hL3, hL3'], fun k _ h2 => ?_⟩
  dsimp only [t1, t2]
  by_cases h1k : k < P
  · rw [List.getElem_append_left (by simp [hL1, hL2]; omega),
      List.getElem_append_left (by simp [hL1]; omega),
      List.getElem_append_left (by simp [hL1', hL2']; omega),
      List.getElem_append_left (by simp [hL1']; omega)]
    simp only [List.getElem_map]
    have hkP : k < decl.params.length := h1k
    have hP1 : dm.params[k]'(by show k < (decl.params.map _).length; rw [List.length_map]; exact
      hkP) =
        (decl.params[k]'hkP).instL ls := List.getElem_map (f := fun x => VExpr.instL ls x)
    rw [hP1]; exact mono_shiftRec_rel hLE hlen (hNoP _ (List.getElem_mem hkP))
  · by_cases h2k : k = P
    · subst h2k
      rw [List.getElem_append_left (by simp [hL1, hL2]),
        List.getElem_append_right (by simp [hL1]),
        List.getElem_append_left (by simp [hL1', hL2']),
        List.getElem_append_right (by simp [hL1'])]
      simp only [hL1, hL1', Nat.sub_self, VInductDecl.motiveTele, htsM, hts,
        List.mapIdx_cons, List.getElem_cons_zero, VExpr.liftN_zero]
      exact hMotiveRel
    · rw [List.getElem_append_right (by simp [hL1, hL2]; omega),
        List.getElem_append_right (by simp [hL1', hL2']; omega)]
      have h0 : k - (P + 1) = 0 := by
        simp only [t2, List.length_append, hL1', hL2', hL3'] at h2; omega
      simp only [List.length_append, hL1, hL1', hL2, hL2', h0, VInductDecl.minorTele,
        VInductDecl.allCtors, VInductDecl.allCtors.go, htsM, hts, itM, hcs, List.map_cons,
        List.map_nil, List.append_nil, List.mapIdx_cons, List.getElem_cons_zero, VExpr.liftN_zero]
      exact hMinorRel

theorem v2Mono_types_rel {env : Spec.VEnv} {decl : VInductDecl} {us : List Nat}
    {it : VInductType} {c : VInductCtor}
    (huses : EnvUsesOnlyDeclared env) (hwfbSem : v2InductWFSem env decl)
    (hNR : decl.isRec = false) (hLE : decl.largeElim = true)
    (hts : decl.types = [it]) (hcs : it.ctors = [c]) (hlen : us.length = decl.uvars) :
    let ls := us.map v2LevelOfNat
    let dm := v2DeclMono decl us
    let cM : VInductCtor := ⟨c.name, c.fields.map (·.instL ls), c.fieldSorts.map (·.inst ls),
      c.indices.map (·.instL ls)⟩
    let itM : VInductType := ⟨it.name, it.indices.map (·.instL ls), [cM]⟩
    let v_ind := fun i => us.getD i 0
    v2MonoExprRel decl us (fun _ => 0) v_ind (dm.indTypeExpr itM) (decl.indTypeExpr it) ∧
    v2MonoExprRel decl us (fun _ => 0) v_ind (dm.ctorTypeExpr itM cM) (decl.ctorTypeExpr it c) ∧
    (∀ u_m, v2MonoExprRel decl us (fun i => ([u_m] : List Nat).getD i 0)
      (fun i => (u_m :: us).getD i 0) (dm.recTypeExpr 0 itM) (decl.recTypeExpr 0 it)) := by
  intro ls dm cM itM v_ind
  obtain ⟨hNoP, hNoI, hNoF, hNoCI⟩ := v2Mono_noNew_parts huses hwfbSem hNR hts hcs
  have htsM : dm.types = [itM] := by simp [dm, v2DeclMono, itM, cM, ls, hts, hcs]
  have hIndLvls0 : decl.indLvls.map (VLevel.eval v_ind) = us := by
    apply List.ext_getElem (by simp [VInductDecl.indLvls, VLevel.params_length, hlen])
    intro j _ hj2
    simp only [VInductDecl.indLvls, List.getElem_map, VLevel.params, List.getElem_range,
      VLevel.eval, v_ind, List.getD, List.getElem?_eq_getElem hj2, Option.getD_some]
  refine ⟨?_, ?_, fun u_m => ?_⟩
  · unfold VInductDecl.indTypeExpr
    apply monoExprRel_foralls (by simp [dm, v2DeclMono, itM])
    · intro k _ h2
      by_cases hk : k < decl.params.length
      · rw [List.getElem_append_left (by simp [dm, v2DeclMono]; omega), List.getElem_append_left hk]
        simp only [dm, v2DeclMono, List.getElem_map]
        exact monoExprRel_of_noNew (v2Level_inst_ofNat_eval us (fun _ => 0))
          (hNoP _ (List.getElem_mem hk))
      · rw [List.getElem_append_right (by simp [dm, v2DeclMono]; omega),
          List.getElem_append_right (Nat.le_of_not_lt hk)]
        simp only [dm, v2DeclMono, itM, List.length_map, List.getElem_map]
        exact monoExprRel_of_noNew (v2Level_inst_ofNat_eval us (fun _ => 0))
          (hNoI _ (List.getElem_mem (by simp at h2; omega)))
    · exact v2Level_inst_ofNat_eval us (fun _ => 0) decl.level
  · unfold VInductDecl.ctorTypeExpr
    apply monoExprRel_foralls (by simp [dm, v2DeclMono, cM])
    · intro k _ h2
      by_cases hk : k < decl.params.length
      · rw [List.getElem_append_left (by simp [dm, v2DeclMono]; omega), List.getElem_append_left hk]
        simp only [dm, v2DeclMono, List.getElem_map]
        exact monoExprRel_of_noNew (v2Level_inst_ofNat_eval us (fun _ => 0))
          (hNoP _ (List.getElem_mem hk))
      · rw [List.getElem_append_right (by simp [dm, v2DeclMono]; omega),
          List.getElem_append_right (Nat.le_of_not_lt hk)]
        simp only [dm, v2DeclMono, cM, List.length_map, List.getElem_map]
        exact monoExprRel_of_noNew (v2Level_inst_ofNat_eval us (fun _ => 0))
          (hNoF _ (List.getElem_mem (by simp at h2; omega)))
    · apply monoExprRel_apps (f1 := .const itM.name dm.indLvls) (f2 := .const it.name decl.indLvls)
        ⟨rfl, Or.inr (Or.inl ⟨by simp [itM, VInductDecl.indNames, hts],
          by simp [VInductDecl.indLvls, dm, v2DeclMono, VLevel.params], hIndLvls0⟩)⟩
        (by simp [dm, v2DeclMono, cM, VInductDecl.numParams])
      intro k _ h2
      by_cases hk : k < decl.params.length
      · rw [List.getElem_append_left (by
            simp [dm, v2DeclMono, VInductDecl.numParams, VExpr.bvars_length]; omega),
          List.getElem_append_left (by simp [VInductDecl.numParams, VExpr.bvars_length]; omega)]
        have hBeq : VExpr.bvars dm.numParams cM.fields.length =
            VExpr.bvars decl.numParams c.fields.length := by
          simp [dm, v2DeclMono, cM, VInductDecl.numParams]
        exact monoExprRel_bvars_eq hBeq (bvar_mem_of_bvars_r _ _) k
          (by simp [dm, v2DeclMono, VInductDecl.numParams, VExpr.bvars_length]; omega)
          (by simp [VInductDecl.numParams, VExpr.bvars_length]; omega)
      · rw [List.getElem_append_right (by
            simp [dm, v2DeclMono, VInductDecl.numParams, VExpr.bvars_length]; omega),
          List.getElem_append_right (by simp [VInductDecl.numParams, VExpr.bvars_length]; omega)]
        simp only [VExpr.bvars_length, dm, v2DeclMono, cM, VInductDecl.numParams, List.length_map,
          List.getElem_map]
        exact monoExprRel_of_noNew (v2Level_inst_ofNat_eval us (fun _ => 0))
          (hNoCI _ (List.getElem_mem (by
            simp [VInductDecl.numParams, VExpr.bvars_length] at h2; omega)))
  · obtain ⟨hPreL0, hPreR⟩ := mono_preTele_rel u_m huses hwfbSem hNR hLE hts hcs hlen
    have hPreL : (dm.params.map dm.shiftRec ++ dm.motiveTele ++ dm.minorTele).length =
        (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele).length := hPreL0
    have hIndLvlsR : decl.indLvlsInRec.map (VLevel.eval fun i => (u_m :: us).getD i 0) = us := by
      apply List.ext_getElem (by simp [VInductDecl.indLvlsInRec, hLE, VLevel.params_length, hlen])
      intro j _ hj2
      simp only [VInductDecl.indLvlsInRec, hLE, ↓reduceIte, List.getElem_map, VLevel.params,
        List.getElem_range, VLevel.shift, VLevel.eval, List.getD, List.getElem?_cons_succ,
        List.getElem?_eq_getElem hj2, Option.getD_some]
    dsimp only [VInductDecl.recTypeExpr]
    have hT : dm.types.length + dm.allCtors.length = decl.types.length + decl.allCtors.length := by
      simp [htsM, itM, hts, hcs, VInductDecl.allCtors, VInductDecl.allCtors.go]
    have hIL : (itM.indices.mapIdx fun j idx =>
        (dm.shiftRec idx).liftN (dm.types.length + dm.allCtors.length) j).length =
        (it.indices.mapIdx fun j idx =>
          (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j).length := by
      simp [itM]
    have hPreExp1 : (dm.params.map dm.shiftRec ++ dm.motiveTele ++ dm.minorTele).length =
        dm.params.length + dm.motiveTele.length + dm.minorTele.length := by
      simp [List.length_append, List.length_map]; omega
    have hPreExp2 : (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele).length =
        decl.params.length + decl.motiveTele.length + decl.minorTele.length := by
      simp [List.length_append, List.length_map]; omega
    have hLenEq : (dm.params.map dm.shiftRec ++ dm.motiveTele ++ dm.minorTele ++
        (itM.indices.mapIdx fun j idx =>
          (dm.shiftRec idx).liftN (dm.types.length + dm.allCtors.length) j) ++
        [VExpr.apps (.const itM.name dm.indLvlsInRec)
          (VExpr.bvars dm.numParams (itM.indices.length + dm.types.length + dm.allCtors.length) ++
            VExpr.bvars itM.indices.length 0)]).length =
        (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
        (it.indices.mapIdx fun j idx =>
          (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j) ++
        [VExpr.apps (.const it.name decl.indLvlsInRec)
          (VExpr.bvars decl.numParams (it.indices.length + decl.types.length +
            decl.allCtors.length) ++
            VExpr.bvars it.indices.length 0)]).length := by
      simp only [List.length_append, List.length_mapIdx, List.length_singleton, itM,
        List.length_map]; omega
    apply monoExprRel_foralls hLenEq
    · intro k h1 h2
      by_cases hk1 : k < (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele).length
      · have hE1 : (dm.params.map dm.shiftRec ++ dm.motiveTele ++ dm.minorTele ++
            (itM.indices.mapIdx fun j idx =>
              (dm.shiftRec idx).liftN (dm.types.length + dm.allCtors.length) j) ++
            [VExpr.apps (.const itM.name dm.indLvlsInRec)
              (VExpr.bvars dm.numParams (itM.indices.length + dm.types.length +
                dm.allCtors.length) ++
                VExpr.bvars itM.indices.length 0)])[k]'h1 =
            (dm.params.map dm.shiftRec ++ dm.motiveTele ++ dm.minorTele)[k]'(by omega) := by
          rw [List.getElem_append_left (by rw [List.length_append, hPreL]; omega),
            List.getElem_append_left (by omega)]
        have hE2 : (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
            (it.indices.mapIdx fun j idx =>
              (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j) ++
            [VExpr.apps (.const it.name decl.indLvlsInRec)
              (VExpr.bvars decl.numParams (it.indices.length + decl.types.length +
                decl.allCtors.length) ++
                VExpr.bvars it.indices.length 0)])[k]'h2 =
            (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele)[k]'hk1 := by
          rw [List.getElem_append_left (by rw [List.length_append]; omega),
            List.getElem_append_left hk1]
        rw [hE1, hE2]; exact hPreR k (by omega) hk1
      · by_cases hk2 : k < (decl.params.map decl.shiftRec ++ decl.motiveTele ++
        decl.minorTele).length +
            it.indices.length
        · rw [List.getElem_append_left (by
              simp only [List.length_append, List.length_mapIdx, itM, List.length_map]; omega),
            List.getElem_append_right (by omega),
            List.getElem_append_left (by
              simp only [List.length_append, List.length_mapIdx, List.length_map]; omega),
            List.getElem_append_right (by omega)]
          simp only [hPreL, List.getElem_mapIdx]
          have hI1 : itM.indices[k - (decl.params.map decl.shiftRec ++ decl.motiveTele ++
            decl.minorTele).length]'(by simp [itM]; omega) =
              (it.indices[k - (decl.params.map decl.shiftRec ++ decl.motiveTele ++
                decl.minorTele).length]'(by omega)).instL ls := by
            simp [itM]
          rw [hI1, hT]
          exact monoExprRel_liftN (mono_shiftRec_rel hLE hlen (hNoI _ (List.getElem_mem (by
            omega))))
        · rw [List.getElem_append_right (by
              simp only [List.length_append, List.length_mapIdx, itM, List.length_map]; omega),
            List.getElem_append_right (by
              simp only [List.length_append, List.length_mapIdx, List.length_map]; omega)]
          have h0 : k - ((decl.params.map decl.shiftRec ++ decl.motiveTele ++
            decl.minorTele).length +
              it.indices.length) = 0 := by
            simp only [List.length_append, List.length_mapIdx, List.length_singleton,
              List.length_map] at h2; omega
          have h0' : k - ((dm.params.map dm.shiftRec ++ dm.motiveTele ++ dm.minorTele ++
              itM.indices.mapIdx (fun j idx =>
                (dm.shiftRec idx).liftN (dm.types.length + dm.allCtors.length) j)).length) = 0 := by
            simp only [List.length_append, List.length_mapIdx, itM, List.length_map]; omega
          have h0'' : k - ((decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
              it.indices.mapIdx (fun j idx =>
                (decl.shiftRec idx).liftN (decl.types.length +
                  decl.allCtors.length) j)).length) = 0 := by
            simp only [List.length_append, List.length_mapIdx, List.length_map]; omega
          simp only [h0', h0'', itM, List.getElem_cons_zero]
          have hB : VExpr.bvars dm.numParams ((it.indices.map (·.instL ls)).length +
            dm.types.length +
              dm.allCtors.length) ++ VExpr.bvars (it.indices.map (·.instL ls)).length 0 =
              VExpr.bvars decl.numParams (it.indices.length + decl.types.length +
              decl.allCtors.length) ++ VExpr.bvars it.indices.length 0 := by
            simp [dm, v2DeclMono, VInductDecl.numParams, hts, hcs,
              VInductDecl.allCtors, VInductDecl.allCtors.go]
          exact monoExprRel_apps (f1 := .const it.name dm.indLvlsInRec)
            (f2 := .const it.name decl.indLvlsInRec)
            ⟨rfl, Or.inr (Or.inl ⟨by simp [VInductDecl.indNames, hts],
              by simp [VInductDecl.indLvlsInRec, dm, v2DeclMono, hLE, VLevel.params], hIndLvlsR⟩)⟩
            (congrArg List.length hB)
            (monoExprRel_bvars_eq hB fun e he => by
              rcases List.mem_append.mp he with h | h <;> exact bvar_mem_of_bvars_r _ _ e h)
    · have hB : VExpr.bvars itM.indices.length 1 ++ [VExpr.bvar 0] =
          VExpr.bvars it.indices.length 1 ++ [VExpr.bvar 0] := by simp [itM]
      have hIdx : v2MonoExprRel decl us (fun i => ([u_m] : List Nat).getD i 0)
          (fun i => (u_m :: us).getD i 0)
          (.bvar (1 + itM.indices.length + dm.allCtors.length + (dm.types.length - 1 - 0)))
          (.bvar (1 + it.indices.length + decl.allCtors.length + (decl.types.length - 1 - 0))) := by
        simp [v2MonoExprRel, htsM, itM, hts, hcs, VInductDecl.allCtors, VInductDecl.allCtors.go]
      exact monoExprRel_apps hIdx (congrArg List.length hB) (monoExprRel_bvars_eq hB fun e he => by
          rcases List.mem_append.mp he with h | h
          · exact bvar_mem_of_bvars_r _ _ e h
          · simp only [List.mem_singleton] at h; exact ⟨0, h⟩)

theorem v2Mono_iota_rel {env : Spec.VEnv} {decl : VInductDecl} {us : List Nat}
    {it : VInductType} {c : VInductCtor} (u_m : Nat)
    (huses : EnvUsesOnlyDeclared env) (hwfbSem : v2InductWFSem env decl)
    (hNR : decl.isRec = false) (hLE : decl.largeElim = true)
    (hts : decl.types = [it]) (hcs : it.ctors = [c]) (hlen : us.length = decl.uvars) :
    let ls := us.map v2LevelOfNat
    let dm := v2DeclMono decl us
    let cM : VInductCtor := ⟨c.name, c.fields.map (·.instL ls), c.fieldSorts.map (·.inst ls),
      c.indices.map (·.instL ls)⟩
    let itM : VInductType := ⟨it.name, it.indices.map (·.instL ls), [cM]⟩
    let v_m := fun i => ([u_m] : List Nat).getD i 0
    let v_r := fun i => (u_m :: us).getD i 0
    let d1 := dm.mkIotaDefEq 0 0 itM cM
    let d2 := decl.mkIotaDefEq 0 0 it c
    v2MonoExprRel decl us v_m v_r d1.lhs d2.lhs ∧
    v2MonoExprRel decl us v_m v_r d1.rhs d2.rhs ∧
    v2MonoExprRel decl us v_m v_r d1.type d2.type := by
  intro ls dm cM itM v_m v_r d1 d2
  obtain ⟨hNoP, _, hNoF, hNoCI⟩ := v2Mono_noNew_parts huses hwfbSem hNR hts hcs
  obtain ⟨hPreL0, hPreR⟩ := mono_preTele_rel u_m huses hwfbSem hNR hLE hts hcs hlen
  have hPreL : (dm.params.map dm.shiftRec ++ dm.motiveTele ++ dm.minorTele).length =
      (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele).length := hPreL0
  have htsM : dm.types = [itM] := by simp [dm, v2DeclMono, itM, cM, ls, hts, hcs]
  have hNRm := v2DeclMono_isRec_false us hNR
  have hT : dm.types.length + dm.allCtors.length = decl.types.length + decl.allCtors.length := by
    simp [htsM, itM, hts, hcs, VInductDecl.allCtors, VInductDecl.allCtors.go]
  have hFL : cM.fields.length = c.fields.length := by simp [cM]
  have hIndLvlsR : decl.indLvlsInRec.map (VLevel.eval v_r) = us := by
    apply List.ext_getElem (by simp [VInductDecl.indLvlsInRec, hLE, VLevel.params_length, hlen])
    intro j _ hj2
    simp only [VInductDecl.indLvlsInRec, hLE, ↓reduceIte, List.getElem_map, VLevel.params,
      List.getElem_range, VLevel.shift, VLevel.eval, v_r, List.getD, List.getElem?_cons_succ,
      List.getElem?_eq_getElem hj2, Option.getD_some]
  have hTeleRel :
      let t1 := (dm.params.map dm.shiftRec ++ dm.motiveTele ++ dm.minorTele) ++
        cM.fields.mapIdx (fun i fi =>
          (dm.shiftRec fi).liftN (dm.types.length + dm.allCtors.length) i)
      let t2 := (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele) ++
        c.fields.mapIdx (fun i fi =>
          (decl.shiftRec fi).liftN (decl.types.length + decl.allCtors.length) i)
      t1.length = t2.length ∧
      ∀ (k : Nat) (h1 : k < t1.length) (h2 : k < t2.length),
        v2MonoExprRel decl us v_m v_r (t1[k]'h1) (t2[k]'h2) := by
    have hPreExp1 : (dm.params.map dm.shiftRec ++ dm.motiveTele ++ dm.minorTele).length =
        dm.params.length + dm.motiveTele.length + dm.minorTele.length := by
      simp [List.length_append]; omega
    have hPreExp2 : (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele).length =
        decl.params.length + decl.motiveTele.length + decl.minorTele.length := by
      simp [List.length_append]; omega
    refine ⟨by simp only [List.length_append, List.length_mapIdx, List.length_map, hFL]; omega,
      fun k _ h2 => ?_⟩
    by_cases hk : k < (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele).length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hk]
      exact hPreR k (by omega) hk
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (Nat.le_of_not_lt hk)]
      simp only [hPreL, List.getElem_mapIdx]
      have hkSub : k - (decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele).length <
          c.fields.length := by
        rw [List.length_append, List.length_mapIdx] at h2; omega
      have hF1 : cM.fields[k - (decl.params.map decl.shiftRec ++ decl.motiveTele ++
        decl.minorTele).length]'(by
          simpa [cM] using hkSub) =
          (c.fields[k - (decl.params.map decl.shiftRec ++ decl.motiveTele ++
            decl.minorTele).length]'hkSub).instL ls := by
        simp [cM]
      rw [hF1, hT]
      exact monoExprRel_liftN (mono_shiftRec_rel hLE hlen (hNoF _ (List.getElem_mem hkSub)))
  have hCtorAppRel : v2MonoExprRel decl us v_m v_r
      (VExpr.apps (.const cM.name dm.indLvlsInRec)
        (VExpr.bvars dm.numParams (cM.fields.length + dm.allCtors.length + dm.types.length) ++
          VExpr.bvars cM.fields.length 0))
      (VExpr.apps (.const c.name decl.indLvlsInRec)
        (VExpr.bvars decl.numParams (c.fields.length + decl.allCtors.length + decl.types.length) ++
          VExpr.bvars c.fields.length 0)) := by
    have hB : VExpr.bvars dm.numParams (cM.fields.length + dm.allCtors.length + dm.types.length) ++
        VExpr.bvars cM.fields.length 0 =
        VExpr.bvars decl.numParams (c.fields.length + decl.allCtors.length + decl.types.length) ++
        VExpr.bvars c.fields.length 0 := by
      simp [dm, v2DeclMono, cM, VInductDecl.numParams, hts, hcs,
        VInductDecl.allCtors, VInductDecl.allCtors.go]
    exact monoExprRel_apps (f1 := .const cM.name dm.indLvlsInRec)
      (f2 := .const c.name decl.indLvlsInRec)
      ⟨rfl, Or.inr (Or.inr (Or.inl ⟨by simp [cM, hts, hcs],
        by simp [VInductDecl.indLvlsInRec, dm, v2DeclMono, hLE, VLevel.params], hIndLvlsR⟩))⟩
      (congrArg List.length hB)
      (monoExprRel_bvars_eq hB fun e he => by
        rcases List.mem_append.mp he with h | h <;> exact bvar_mem_of_bvars_r _ _ e h)
  have hIdxsRel : ∀ (i : Nat) (h1 : i < (cM.indices.map fun idx =>
      (dm.shiftRec idx).liftN (dm.types.length + dm.allCtors.length) cM.fields.length).length)
      (h2 : i < (c.indices.map fun idx =>
      (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) c.fields.length).length),
      v2MonoExprRel decl us v_m v_r
        ((cM.indices.map fun idx =>
          (dm.shiftRec idx).liftN (dm.types.length + dm.allCtors.length) cM.fields.length)[i]'h1)
        ((c.indices.map fun idx =>
          (decl.shiftRec idx).liftN (decl.types.length +
            decl.allCtors.length) c.fields.length)[i]'h2) := by
    intro i _ h2; simp only [List.getElem_map]
    have hI1 : cM.indices[i]'(by simpa [cM] using h2) = (c.indices[i]'(by simpa using
      h2)).instL ls := by
      simp [cM]
    rw [hI1, hT, hFL]
    exact monoExprRel_liftN (mono_shiftRec_rel hLE hlen
      (hNoCI _ (List.getElem_mem (by simpa using h2))))
  have hRecLvlsR : (VLevel.params decl.recUvars).map (VLevel.eval v_r) = u_m :: us := by
    apply List.ext_getElem (by simp [VInductDecl.recUvars, hLE, VLevel.params_length, hlen])
    intro j _ hj2
    simp only [List.getElem_map, VLevel.params, List.getElem_range, VLevel.eval, v_r, List.getD,
      List.getElem?_eq_getElem hj2, Option.getD_some]
  have hRecLvlsM : (VLevel.params dm.recUvars).map (VLevel.eval v_m) = [u_m] := by
    simp [VInductDecl.recUvars, dm, v2DeclMono, hLE, VLevel.params, VLevel.eval, v_m]
  have hrfM := (nonRec_fields_noOcc hNRm (by rw [htsM]; exact List.mem_cons_self)
    List.mem_cons_self).2
  have hrfD := (nonRec_fields_noOcc hNR (by rw [hts]; exact List.mem_cons_self)
    (by rw [hcs]; exact List.mem_cons_self)).2
  dsimp only [d1, d2, VInductDecl.mkIotaDefEq]
  refine ⟨monoExprRel_lams hTeleRel.1 hTeleRel.2 ?_,
    monoExprRel_lams hTeleRel.1 hTeleRel.2 ?_,
    monoExprRel_foralls hTeleRel.1 hTeleRel.2 ?_⟩
  · apply monoExprRel_apps (f1 := .const itM.name.mkRec (VLevel.params dm.recUvars))
      (f2 := .const it.name.mkRec (VLevel.params decl.recUvars))
      ⟨rfl, Or.inr (Or.inr (Or.inr ⟨by simp [itM, hts], u_m, hRecLvlsM, hRecLvlsR⟩))⟩
      (by simp [dm, v2DeclMono, cM, VInductDecl.numParams, hts, hcs,
        VInductDecl.allCtors, VInductDecl.allCtors.go])
    intro j hj1 hj2
    have hB1 : VExpr.bvars dm.numParams (cM.fields.length + dm.allCtors.length + dm.types.length) ++
        VExpr.bvars dm.types.length (cM.fields.length + dm.allCtors.length) ++
        VExpr.bvars dm.allCtors.length cM.fields.length =
        VExpr.bvars decl.numParams (c.fields.length + decl.allCtors.length + decl.types.length) ++
        VExpr.bvars decl.types.length (c.fields.length + decl.allCtors.length) ++
        VExpr.bvars decl.allCtors.length c.fields.length := by
      simp [dm, v2DeclMono, cM, VInductDecl.numParams, hts, hcs,
        VInductDecl.allCtors, VInductDecl.allCtors.go]
    have hB1L : (VExpr.bvars dm.numParams (cM.fields.length + dm.allCtors.length + dm.types.length)
      ++
        VExpr.bvars dm.types.length (cM.fields.length + dm.allCtors.length) ++
        VExpr.bvars dm.allCtors.length cM.fields.length).length =
        (VExpr.bvars decl.numParams (c.fields.length + decl.allCtors.length + decl.types.length) ++
        VExpr.bvars decl.types.length (c.fields.length + decl.allCtors.length) ++
        VExpr.bvars decl.allCtors.length c.fields.length).length := congrArg List.length hB1
    have hILc : (cM.indices.map fun idx =>
        (dm.shiftRec idx).liftN (dm.types.length + dm.allCtors.length) cM.fields.length).length =
        c.indices.length := by simp [cM]
    have hILd : (c.indices.map fun idx =>
        (decl.shiftRec idx).liftN (decl.types.length +
          decl.allCtors.length) c.fields.length).length =
        c.indices.length := by simp
    by_cases hj : j < (VExpr.bvars decl.numParams (c.fields.length + decl.allCtors.length +
        decl.types.length) ++
          VExpr.bvars decl.types.length (c.fields.length + decl.allCtors.length) ++
        VExpr.bvars decl.allCtors.length c.fields.length).length
    · have hE1 : (VExpr.bvars dm.numParams (cM.fields.length + dm.allCtors.length +
      dm.types.length) ++
          VExpr.bvars dm.types.length (cM.fields.length + dm.allCtors.length) ++
          VExpr.bvars dm.allCtors.length cM.fields.length ++
          cM.indices.map (fun idx =>
            (dm.shiftRec idx).liftN (dm.types.length + dm.allCtors.length) cM.fields.length) ++
          [VExpr.apps (.const cM.name dm.indLvlsInRec)
            (VExpr.bvars dm.numParams (cM.fields.length + dm.allCtors.length + dm.types.length) ++
              VExpr.bvars cM.fields.length 0)])[j]'hj1 =
          (VExpr.bvars dm.numParams (cM.fields.length + dm.allCtors.length + dm.types.length) ++
          VExpr.bvars dm.types.length (cM.fields.length + dm.allCtors.length) ++
          VExpr.bvars dm.allCtors.length cM.fields.length)[j]'(by rw [hB1L]; exact hj) := by
        rw [List.getElem_append_left (by rw [List.length_append, hB1L]; omega),
          List.getElem_append_left (by rw [hB1L]; exact hj)]
      have hE2 : (VExpr.bvars decl.numParams (c.fields.length + decl.allCtors.length +
        decl.types.length) ++
          VExpr.bvars decl.types.length (c.fields.length + decl.allCtors.length) ++
          VExpr.bvars decl.allCtors.length c.fields.length ++
          c.indices.map (fun idx =>
            (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) c.fields.length) ++
          [VExpr.apps (.const c.name decl.indLvlsInRec)
            (VExpr.bvars decl.numParams (c.fields.length + decl.allCtors.length +
              decl.types.length) ++
              VExpr.bvars c.fields.length 0)])[j]'hj2 =
          (VExpr.bvars decl.numParams (c.fields.length + decl.allCtors.length +
            decl.types.length) ++
          VExpr.bvars decl.types.length (c.fields.length + decl.allCtors.length) ++
          VExpr.bvars decl.allCtors.length c.fields.length)[j]'hj := by
        rw [List.getElem_append_left (by rw [List.length_append]; omega),
          List.getElem_append_left hj]
      rw [hE1, hE2]
      exact monoExprRel_bvars_eq hB1 (fun e he => by
        rcases List.mem_append.mp he with h1 | h2
        · rcases List.mem_append.mp h1 with h1a | h1b <;> exact bvar_mem_of_bvars_r _ _ e ‹_›
        · exact bvar_mem_of_bvars_r _ _ e h2) j (by rw [hB1L]; exact hj) hj
    · by_cases hjI : j < (VExpr.bvars decl.numParams (c.fields.length + decl.allCtors.length +
          decl.types.length) ++
            VExpr.bvars decl.types.length (c.fields.length + decl.allCtors.length) ++
          VExpr.bvars decl.allCtors.length c.fields.length).length + c.indices.length
      · rw [List.getElem_append_left (by rw [List.length_append, hB1L, hILc]; omega),
          List.getElem_append_right (by rw [hB1L]; exact Nat.le_of_not_lt hj),
          List.getElem_append_left (by rw [List.length_append, hILd]; omega),
          List.getElem_append_right (Nat.le_of_not_lt hj)]
        simp only [hB1L]
        exact hIdxsRel _ (by rw [hILc]; omega) (by rw [hILd]; omega)
      · rw [List.getElem_append_right (by rw [List.length_append, hB1L, hILc]; omega),
          List.getElem_append_right (by rw [List.length_append, hILd]; omega)]
        have h0' : j - (VExpr.bvars dm.numParams (cM.fields.length + dm.allCtors.length +
            dm.types.length) ++
              VExpr.bvars dm.types.length (cM.fields.length + dm.allCtors.length) ++
            VExpr.bvars dm.allCtors.length cM.fields.length ++
            cM.indices.map (fun idx =>
              (dm.shiftRec idx).liftN (dm.types.length +
                dm.allCtors.length) cM.fields.length)).length = 0 := by
          rw [List.length_append, List.length_append, hILd, List.length_singleton] at hj2
          rw [List.length_append, hB1L, hILc]; omega
        have h0'' : j - (VExpr.bvars decl.numParams (c.fields.length + decl.allCtors.length +
            decl.types.length) ++
              VExpr.bvars decl.types.length (c.fields.length + decl.allCtors.length) ++
            VExpr.bvars decl.allCtors.length c.fields.length ++
            c.indices.map (fun idx =>
              (decl.shiftRec idx).liftN (decl.types.length +
                decl.allCtors.length) c.fields.length)).length = 0 := by
          rw [List.length_append, List.length_append, hILd, List.length_singleton] at hj2
          rw [List.length_append, hILd]; omega
        simp only [h0', h0'', List.getElem_cons_zero]
        exact hCtorAppRel
  · rw [hrfM, hrfD]; simp only [List.map_nil, List.append_nil]
    have hAC : dm.allCtors.length = decl.allCtors.length := by
      simp [htsM, itM, hts, hcs, VInductDecl.allCtors, VInductDecl.allCtors.go]
    rw [hFL, hAC]
    exact monoExprRel_apps rfl rfl (monoExprRel_bvars_eq rfl (bvar_mem_of_bvars_r _ _))
  · have hTL : dm.types.length = decl.types.length := by simp [htsM, hts]
    have hAC : dm.allCtors.length = decl.allCtors.length := by
      simp [htsM, itM, hts, hcs, VInductDecl.allCtors, VInductDecl.allCtors.go]
    apply monoExprRel_apps (by rw [hFL, hAC, hTL]; rfl) (by simp [cM])
    intro j _ hj2
    by_cases hj : j < c.indices.length
    · rw [List.getElem_append_left (by simp [cM]; omega), List.getElem_append_left (by simp; omega)]
      exact hIdxsRel j (by simp [cM]; omega) (by simp; omega)
    · rw [List.getElem_append_right (by simp [cM]; omega),
      List.getElem_append_right (by simp; omega)]
      have h0' : j - (cM.indices.map fun idx =>
          (dm.shiftRec idx).liftN (dm.types.length +
            dm.allCtors.length) cM.fields.length).length = 0 := by
        simp [cM] at hj2 ⊢; omega
      have h0'' : j - (c.indices.map fun idx =>
          (decl.shiftRec idx).liftN (decl.types.length +
            decl.allCtors.length) c.fields.length).length = 0 := by
        simp at hj2 ⊢; omega
      simp only [h0', h0'', List.getElem_cons_zero]; exact hCtorAppRel

theorem v2Mono_struct_defeqs_rel {env : Spec.VEnv} {decl : VInductDecl} {us : List Nat}
    {it : VInductType} {c : VInductCtor}
    (huses : EnvUsesOnlyDeclared env) (hwfbSem : v2InductWFSem env decl)
    (hNR : decl.isRec = false) (hts : decl.types = [it]) (hcs : it.ctors = [c])
    (hlen : us.length = decl.uvars) :
    let dm := v2DeclMono decl us
    let v_ind := fun i => us.getD i 0
    (∀ df, decl.structEtaDefEq? = some df →
      ∃ dfm, dm.structEtaDefEq? = some dfm ∧
        v2MonoExprRel decl us (fun _ => 0) v_ind dfm.lhs df.lhs ∧
        v2MonoExprRel decl us (fun _ => 0) v_ind dfm.rhs df.rhs ∧
        v2MonoExprRel decl us (fun _ => 0) v_ind dfm.type df.type) ∧
    (∀ df ∈ decl.projRedDefEqs,
      ∃ dfm ∈ dm.projRedDefEqs,
        v2MonoExprRel decl us (fun _ => 0) v_ind dfm.lhs df.lhs ∧
        v2MonoExprRel decl us (fun _ => 0) v_ind dfm.rhs df.rhs ∧
        v2MonoExprRel decl us (fun _ => 0) v_ind dfm.type df.type) := by
  intro dm v_ind
  let ls := us.map v2LevelOfNat
  let cM : VInductCtor := ⟨c.name, c.fields.map (·.instL ls), c.fieldSorts.map (·.inst ls),
    c.indices.map (·.instL ls)⟩
  let itM : VInductType := ⟨it.name, it.indices.map (·.instL ls), [cM]⟩
  have htsM : dm.types = [itM] := by simp [dm, v2DeclMono, itM, cM, ls, hts, hcs]
  have hNRm := v2DeclMono_isRec_false us hNR
  obtain ⟨hNoP, _, hNoF, _⟩ := v2Mono_noNew_parts huses hwfbSem hNR hts hcs
  have hIndLvls0 : decl.indLvls.map (VLevel.eval v_ind) = us := by
    apply List.ext_getElem (by simp [VInductDecl.indLvls, VLevel.params_length, hlen])
    intro j _ hj2
    simp only [VInductDecl.indLvls, List.getElem_map, VLevel.params, List.getElem_range,
      VLevel.eval, v_ind, List.getD, List.getElem?_eq_getElem hj2, Option.getD_some]
  have hNS : dm.isNonRecStruct = decl.isNonRecStruct := by
    have hNRm' : dm.isRec = false := hNRm
    cases hIdx : it.indices <;>
      simp [VInductDecl.isNonRecStruct, hNRm', hNR, htsM, itM, hts, hcs, hIdx]
  have hLEm : dm.largeElim = decl.largeElim := rfl
  have hNP : dm.numParams = decl.numParams := by simp [dm, v2DeclMono, VInductDecl.numParams]
  have hIL0 : dm.indLvls = [] := by simp [VInductDecl.indLvls, dm, v2DeclMono, VLevel.params]
  have hFL : cM.fields.length = c.fields.length := by simp [cM]
  constructor
  · intro df hEta; unfold VInductDecl.structEtaDefEq? at hEta
    split at hEta
    · cases hEta
    · rename_i hCond
      simp only [hts, hcs] at hEta; injection hEta with hEq; subst hEq
      have hEtaM : dm.structEtaDefEq? = some ⟨0,
          VExpr.lams (dm.params ++
            [VExpr.apps (.const itM.name dm.indLvls) (VExpr.bvars dm.numParams 0)])
            (.bvar 0),
          VExpr.lams (dm.params ++
            [VExpr.apps (.const itM.name dm.indLvls) (VExpr.bvars dm.numParams 0)])
            (VExpr.apps (.const cM.name dm.indLvls) (VExpr.bvars dm.numParams 1 ++
              mkStructProjs itM.name cM.fields cM.fieldSorts (VExpr.bvars dm.numParams 1) dm.indLvls
                (.bvar 0) cM.fields.length)),
          VExpr.foralls (dm.params ++
            [VExpr.apps (.const itM.name dm.indLvls) (VExpr.bvars dm.numParams 0)])
            (VExpr.apps (.const itM.name dm.indLvls) (VExpr.bvars dm.numParams 1))⟩ := by
        unfold VInductDecl.structEtaDefEq?; rw [hNS, hLEm, htsM]
        simp only [hCond]; rfl
      have hTele : ∀ (k : Nat)
          (h1 : k < (dm.params ++
            [VExpr.apps (.const itM.name dm.indLvls) (VExpr.bvars dm.numParams 0)]).length)
          (h2 : k < (decl.params ++
            [VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 0)]).length),
          v2MonoExprRel decl us (fun _ => 0) v_ind
            ((dm.params ++
              [VExpr.apps (.const itM.name dm.indLvls) (VExpr.bvars dm.numParams 0)])[k]'h1)
            ((decl.params ++
              [VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars decl.numParams 0)])[k]'h2) :=
              by
        intro k _ h2
        by_cases hk : k < decl.params.length
        · rw [List.getElem_append_left (by simp [dm, v2DeclMono]; omega),
          List.getElem_append_left hk]
          simp only [dm, v2DeclMono, List.getElem_map]
          exact monoExprRel_of_noNew (v2Level_inst_ofNat_eval us (fun _ => 0))
            (hNoP _ (List.getElem_mem hk))
        · rw [List.getElem_append_right (by simp [dm, v2DeclMono]; omega),
            List.getElem_append_right (Nat.le_of_not_lt hk)]
          have h0 : k - decl.params.length = 0 := by simp at h2; omega
          simp only [dm, v2DeclMono, List.length_map, h0, List.getElem_cons_zero]
          have hB : VExpr.bvars (decl.params.map (·.instL ls)).length 0 =
              VExpr.bvars decl.numParams 0 := by simp [VInductDecl.numParams]
          exact monoExprRel_apps (f1 := .const itM.name _) (f2 := .const it.name decl.indLvls)
            ⟨rfl, Or.inr (Or.inl ⟨by simp [itM, VInductDecl.indNames, hts],
              by simp [VInductDecl.indLvls, VLevel.params], hIndLvls0⟩)⟩
            (by simp [VInductDecl.numParams])
            (monoExprRel_bvars_eq hB (bvar_mem_of_bvars_r _ _))
      refine ⟨_, hEtaM, monoExprRel_lams (by simp [dm, v2DeclMono]) hTele rfl, ?_, ?_⟩
      · apply monoExprRel_lams (by simp [dm, v2DeclMono]) hTele
        have hMP := monoExprRel_mkStructProjs hts hcs hNoF hlen c.fields.length (Nat.le_refl _)
          (VExpr.bvars decl.numParams 1) (VExpr.bvars decl.numParams 1) (.bvar 0) (.bvar 0) rfl
          (monoExprRel_bvars_eq rfl (bvar_mem_of_bvars_r _ _)) rfl
        rw [hNP, hIL0]; simp only [itM, cM, ls, List.length_map]
        apply monoExprRel_apps (f1 := .const c.name []) (f2 := .const c.name decl.indLvls)
          ⟨rfl, Or.inr (Or.inr (Or.inl ⟨by simp [hts, hcs], rfl, hIndLvls0⟩))⟩
          (by simp only [List.length_append,
            VExpr.bvars_length]; exact congrArg (decl.numParams + ·) hMP.1)
        intro j hj1 hj2
        by_cases hj : j < decl.numParams
        · rw [List.getElem_append_left (by rw [VExpr.bvars_length]; exact hj),
            List.getElem_append_left (by rw [VExpr.bvars_length]; exact hj)]
          exact monoExprRel_bvars_eq rfl (bvar_mem_of_bvars_r _ _) j
            (by rw [VExpr.bvars_length]; exact hj) (by rw [VExpr.bvars_length]; exact hj)
        · rw [List.getElem_append_right (by rw [VExpr.bvars_length]; exact Nat.le_of_not_lt hj),
            List.getElem_append_right (by rw [VExpr.bvars_length]; exact Nat.le_of_not_lt hj)]
          simp only [VExpr.bvars_length]
          have h1' : j - decl.numParams < (mkStructProjs it.name
              (c.fields.map (·.instL (us.map v2LevelOfNat)))
              (c.fieldSorts.map (·.inst (us.map v2LevelOfNat)))
              (VExpr.bvars decl.numParams 1) [] (.bvar 0) c.fields.length).length := by
            simp only [List.length_append, VExpr.bvars_length] at hj1; omega
          have h2' : j - decl.numParams < (mkStructProjs it.name c.fields c.fieldSorts
              (VExpr.bvars decl.numParams 1) decl.indLvls (.bvar 0) c.fields.length).length := by
            simp only [List.length_append, VExpr.bvars_length] at hj2; omega
          exact hMP.2 (j - decl.numParams) h1' h2'
      · apply monoExprRel_foralls (by simp [dm, v2DeclMono]) hTele
        rw [hNP]
        exact monoExprRel_apps (f1 := .const itM.name dm.indLvls) (f2 :=
          .const it.name decl.indLvls)
          ⟨rfl, Or.inr (Or.inl ⟨by simp [itM, VInductDecl.indNames, hts], hIL0, hIndLvls0⟩)⟩ rfl
          (monoExprRel_bvars_eq rfl (bvar_mem_of_bvars_r _ _))
  · intro df hProj; unfold VInductDecl.projRedDefEqs at hProj
    split at hProj
    · cases hProj
    · rename_i hCond
      simp only [hts, hcs] at hProj; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hProj
      have hiLt : i < c.fields.length := List.mem_range.mp hi
      have hProjM : ∀ k ∈ List.range cM.fields.length,
          ⟨0, VExpr.lams (dm.params ++ cM.fields)
              (mkStructProj itM.name cM.fields cM.fieldSorts (VExpr.bvars dm.numParams
                cM.fields.length)
                dm.indLvls (VExpr.apps (.const cM.name dm.indLvls)
                  (VExpr.bvars dm.numParams cM.fields.length ++ VExpr.bvars cM.fields.length 0)) k),
            VExpr.lams (dm.params ++ cM.fields) (.bvar (cM.fields.length - 1 - k)),
            VExpr.foralls (dm.params ++ cM.fields)
              ((cM.fields.getD k (.sort .zero)).liftN (cM.fields.length - k) 0)⟩ ∈
          dm.projRedDefEqs := fun k hk => by
        unfold VInductDecl.projRedDefEqs; rw [hNS, hLEm, ite_eq_right hCond, htsM]
        exact List.mem_map.mpr ⟨k, hk, rfl⟩
      have hTele : ∀ (k : Nat) (h1 : k < (dm.params ++ cM.fields).length)
          (h2 : k < (decl.params ++ c.fields).length),
          v2MonoExprRel decl us (fun _ => 0) v_ind
            ((dm.params ++ cM.fields)[k]'h1) ((decl.params ++ c.fields)[k]'h2) := fun k _ h2 => by
        by_cases hk : k < decl.params.length
        · rw [List.getElem_append_left (by simp [dm, v2DeclMono]; omega),
          List.getElem_append_left hk]
          simp only [dm, v2DeclMono, List.getElem_map]
          exact monoExprRel_of_noNew (v2Level_inst_ofNat_eval us (fun _ => 0))
            (hNoP _ (List.getElem_mem hk))
        · rw [List.getElem_append_right (by simp [dm, v2DeclMono]; omega),
            List.getElem_append_right (Nat.le_of_not_lt hk)]
          simp only [dm, v2DeclMono, cM, List.length_map, List.getElem_map]
          exact monoExprRel_of_noNew (v2Level_inst_ofNat_eval us (fun _ => 0))
            (hNoF _ (List.getElem_mem (by simp at h2; omega)))
      refine ⟨_, hProjM i (List.mem_range.mpr (by simp [cM]; exact hiLt)),
        monoExprRel_lams (by simp [dm, v2DeclMono, cM]) hTele ?_,
        monoExprRel_lams (by simp [dm, v2DeclMono, cM]) hTele (by simp [cM]; rfl),
        monoExprRel_foralls (by simp [dm, v2DeclMono, cM]) hTele ?_⟩
      · have hCApp : v2MonoExprRel decl us (fun _ => 0) v_ind
            (VExpr.apps (.const c.name []) (VExpr.bvars decl.numParams c.fields.length ++
              VExpr.bvars c.fields.length 0))
            (VExpr.apps (.const c.name decl.indLvls) (VExpr.bvars decl.numParams c.fields.length ++
              VExpr.bvars c.fields.length 0)) :=
          monoExprRel_apps (f1 := .const c.name []) (f2 := .const c.name decl.indLvls)
            ⟨rfl, Or.inr (Or.inr (Or.inl ⟨by simp [hts, hcs], rfl, hIndLvls0⟩))⟩ rfl
            (monoExprRel_bvars_eq rfl fun e he => by
              rcases List.mem_append.mp he with h | h <;> exact bvar_mem_of_bvars_r _ _ e h)
        have hMP := monoExprRel_mkStructProjs hts hcs hNoF hlen (i + 1) hiLt
          (VExpr.bvars decl.numParams c.fields.length) (VExpr.bvars decl.numParams c.fields.length)
          _ _ rfl (monoExprRel_bvars_eq rfl (bvar_mem_of_bvars_r _ _)) hCApp
        rw [hNP, hIL0, hFL]; simp only [itM, cM, ls]
        have hMkLen : ∀ (flds : List VExpr) (fs : List VLevel) (lvls : List VLevel) (s : VExpr)
            (n : Nat), (mkStructProjs it.name flds fs (VExpr.bvars decl.numParams c.fields.length)
              lvls s n).length = n := by
          intro flds fs lvls s n; induction n with
          | zero => rfl
          | succ m ihm => simp [mkStructProjs, ihm]
        have hL1 := hMkLen (c.fields.map (·.instL (us.map v2LevelOfNat)))
          (c.fieldSorts.map (·.inst (us.map v2LevelOfNat))) []
          (VExpr.apps (.const c.name []) (VExpr.bvars decl.numParams c.fields.length ++
            VExpr.bvars c.fields.length 0)) i
        have hL2 := hMkLen c.fields c.fieldSorts decl.indLvls
          (VExpr.apps (.const c.name decl.indLvls) (VExpr.bvars decl.numParams c.fields.length ++
            VExpr.bvars c.fields.length 0)) i
        have hAt := hMP.2 i (by simp [mkStructProjs, hL1]) (by simp [mkStructProjs, hL2])
        simp only [mkStructProjs, List.getElem_append_right (Nat.le_of_eq hL1), hL1,
          List.getElem_append_right (Nat.le_of_eq hL2), hL2, Nat.sub_self,
          List.getElem_cons_zero] at hAt
        exact hAt
      · simp only [cM, List.length_map]
        have hFi : (c.fields.map (·.instL ls)).getD i (.sort .zero) =
            (c.fields.getD i (.sort .zero)).instL ls := by
          rw [List.getD, List.getElem?_map, List.getElem?_eq_getElem hiLt, Option.map_some,
            Option.getD_some, List.getD, List.getElem?_eq_getElem hiLt, Option.getD_some]
        rw [hFi]
        exact monoExprRel_liftN (monoExprRel_of_noNew (v2Level_inst_ofNat_eval us (fun _ => 0)) (by
          rw [List.getD, List.getElem?_eq_getElem hiLt, Option.getD_some]
          exact hNoF _ (List.getElem_mem hiLt)))

end

#assert_std3 v2MonoExprRel
#assert_std3 v2MonoExprRel_eval_eq
#assert_std3 v2MonoExprRel_semHasType
#assert_std3 v2Decl_allInterp_mono_eq
#assert_std3 v2Mono_noNew_parts
#assert_std3 v2Mono_types_rel
#assert_std3 v2Mono_iota_rel
#assert_std3 v2Mono_struct_defeqs_rel

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractMonoRel
