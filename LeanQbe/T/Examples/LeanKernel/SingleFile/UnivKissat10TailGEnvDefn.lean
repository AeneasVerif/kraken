/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvProp
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `bs_kissat` Tail Steps 8–10 General `GEnvModel` Combinators
(`SingleFile/UnivKissat10TailGEnvDefn`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) general combinators extending any
`GEnvModel` across Steps 8–10 (`defn5`, `defn4`, `Eq`-typed `Prop` `thm`), shared by BOTH
`UnivKissat10TailGEnvTop` (`bs_kissat` / `envKissat10`) AND `UnivKissat10TailGEnvWitness`
(`0`-hypothesis concrete witness):

1. `gEval_congr_M`: semantic evaluation congruence when two models agree on constants occurring
   in an expression (used to lift Prefix 1–5 models across overrides on Decls 6–10),
2. `gDefn0_const_defeq_spec`: universal `const_ok` + 10-conjunct `defeq_ok` combinator for any
   closed `uvars = 0` definition `c := val : ty` (`df = ⟨0, .const c [], val, ty⟩`),
3. `gConstLam5_spec`: 5-argument constant lambda `λ (x0..x3) (h : I x0 x1 x2 x3), retExpr`
   covering Declaration 8 (`evalNativeBinRc`),
4. `gApplyLam4_spec`: 4-argument forwarding lambda `λ (x1..x3) (h : I e0 x1 x2 x3), f e0 x1 x2 x3 h`
   covering Declaration 9 (`bvSolveRc`),
5. `gEqPropThm0_const_spec`: `Eq.{1} T lhs rhs`-typed `uvars = 0` `Prop` theorem `const_ok`
   covering Declaration 10 (`kissat_unsat_ok`)!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvDefn

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvEqSep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWpRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvWpRecConst
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvProp

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10TailGEnvDefn leaked arch imports: {arch.toList}"

public section

section TailDefnSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound)
variable (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)

/-! ## 1. Model-Agreement Congruence (`gEval`, `GTypeSem`, `gSpineSyn`) -/

/-- `gEval` depends only on `M` at constants actually appearing in `e` (`e.hasConst p = false`). -/
theorem gEval_congr_hasConst {M1 M2 : VName → List VLevel → H.Val} {p : VName → Bool}
    (hag : ∀ c ls, p c = false → M1 c ls = M2 c ls) :
    ∀ {e : VExpr} {ρ : List H.Val}, e.hasConst p = false →
      gEval H bud env U v M1 ρ e = gEval H bud env U v M2 ρ e
  | .bvar _, _, _ => rfl
  | .sort _, _, _ => rfl
  | .const c ls, _, h => by
    simp only [VExpr.hasConst] at h
    exact hag c ls h
  | .app f a, ρ, h => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at h
    simp only [gEval, gEval_congr_hasConst hag h.1, gEval_congr_hasConst hag h.2]
  | .lam A b, ρ, h => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at h
    simp only [gEval, gEval_congr_hasConst hag h.1]
    exact gLam_congr H bud env U v fun x _ => gEval_congr_hasConst hag h.2
  | .forallE A B, ρ, h => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at h
    simp only [gEval, gEval_congr_hasConst hag h.1]
    exact gPi_congr H bud env U v fun x _ => gEval_congr_hasConst hag h.2

/-- `GTypeSem` congruence under `e.hasConst p = false`. -/
theorem gTypeSem_congr_hasConst {M1 M2 : VName → List VLevel → H.Val} {p : VName → Bool}
    (hag : ∀ c ls, p c = false → M1 c ls = M2 c ls) :
    ∀ {e : VExpr} {ρ : List H.Val}, e.hasConst p = false →
      (GTypeSem H bud env U v M1 ρ e ↔ GTypeSem H bud env U v M2 ρ e)
  | .bvar _, _, _ => Iff.rfl
  | .sort _, _, _ => Iff.rfl
  | .const c ls, ρ, h => by
    simp only [GTypeSem, gEval_congr_hasConst H bud env U v hag h]
  | .app f a, ρ, h => by
    simp only [GTypeSem, gEval_congr_hasConst H bud env U v hag h]
  | .lam A b, ρ, h => by
    simp only [GTypeSem, gEval_congr_hasConst H bud env U v hag h]
  | .forallE A B, ρ, h => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at h
    simp only [GTypeSem, gEval_congr_hasConst H bud env U v hag h.1]
    exact exists_congr fun u => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ =>
        gTypeSem_congr_hasConst hag h.2

/-- `gSpineSyn` congruence under `e.hasConst p = false`. -/
theorem gSpineSyn_congr_hasConst {M1 M2 : VName → List VLevel → H.Val} {p : VName → Bool}
    (hag : ∀ c ls, p c = false → M1 c ls = M2 c ls) :
    ∀ {e : VExpr} {ρ : List H.Val} {Δ σ : List VExpr}, e.hasConst p = false →
      (gSpineSyn H bud env U v M1 ρ e Δ σ ↔ gSpineSyn H bud env U v M2 ρ e Δ σ)
  | .bvar _, _, _, _, _ => Iff.rfl
  | .sort _, _, _, _, _ => Iff.rfl
  | .const c ls, ρ, Δ, σ, h => by
    simp only [gSpineSyn, gEval_congr_hasConst H bud env U v hag h]
  | .app f a, ρ, Δ, σ, h => by
    simp only [gSpineSyn, gEval_congr_hasConst H bud env U v hag h]
  | .lam A b, ρ, Δ, σ, h => by
    simp only [gSpineSyn, gEval_congr_hasConst H bud env U v hag h]
  | .forallE A B, ρ, Δ, σ, h => by
    have hEqAll := gEval_congr_hasConst H bud env U v hag (e := .forallE A B) (ρ := ρ) h
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at h
    simp only [gSpineSyn, hEqAll, gEval_congr_hasConst H bud env U v hag h.1]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun pre => forall_congr' fun Δ' => forall_congr' fun x =>
        forall_congr' fun ea => imp_congr_right fun _ => imp_congr_right fun _ =>
          imp_congr_right fun _ => gSpineSyn_congr_hasConst hag h.2

/-! ## 2. Universal Closed `uvars = 0` Definition Combinator (`const_ok` + `defeq_ok`) -/

/-- Universal `const_ok` + full 10-conjunct `defeq_ok` combinator for any closed `uvars = 0`
definition `c := val : ty` (`df = ⟨0, .const c [], val, ty⟩`)! -/
theorem gDefn0_const_defeq_spec {M : VName → List VLevel → H.Val}
    {c : VName} {val ty : VExpr}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hc : env.constants c = some ⟨0, ty⟩)
    (hd : env.defeqs ⟨0, .const c [], val, ty⟩)
    (hokD : bud.okDefEq ⟨0, .const c [], val, ty⟩ [])
    (hMc : M c [] = gEval H bud env U v M [] val)
    {uT : VLevel} (hwT : uT.WF U) (hBT : InBound (uT.eval v))
    (hTyMem : H.mem (gEval H bud env U v M [] ty) (gSortCar H bud env U v uT))
    (hTyGT : GTypeSem H bud env U v M [] ty)
    (hValMem : H.mem (gEval H bud env U v M [] val)
      (gEffCar H bud env U v (gEval H bud env U v M [] ty)))
    (hTySp : ∀ Δ, gSpineSyn H bud env U v M [] ty Δ [])
    (hValRel : ∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] ty)
      (gEval H bud env U v M [] val) Δ val)
    (hTyPi : ∃ A B, ty = .forallE A B)
    (hNotPiR : ∀ A B, val ≠ .forallE A B) :
    let df : VDefEq := ⟨0, .const c [], val, ty⟩
    -- 5-conjunct `const_ok` for `c`
    ((∃ l, l.WF U ∧ InBound (l.eval v) ∧
        H.mem (gEval H bud env U v M [] (ty.instL [])) (gSortCar H bud env U v l)) ∧
      GTypeSem H bud env U v M [] (ty.instL []) ∧
      H.mem (M c []) (gEffCar H bud env U v (gEval H bud env U v M [] (ty.instL []))) ∧
      (∀ Δ, gSpineSyn H bud env U v M [] (ty.instL []) Δ []) ∧
      (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (ty.instL [])) (M c []) Δ
        (.const c []))) ∧
    -- 10-conjunct `defeq_ok` for `df`
    (gEval H bud env U v M [] (df.lhs.instL []) = gEval H bud env U v M [] (df.rhs.instL []) ∧
      (∃ u', u'.WF U ∧ InBound (u'.eval v) ∧
        H.mem (gEval H bud env U v M [] (df.type.instL [])) (gSortCar H bud env U v u')) ∧
      GTypeSem H bud env U v M [] (df.type.instL []) ∧
      H.mem (gEval H bud env U v M [] (df.lhs.instL []))
        (gEffCar H bud env U v (gEval H bud env U v M [] (df.type.instL []))) ∧
      (∀ l, l.WF U → InBound (l.eval v) →
        H.mem (gEval H bud env U v M [] (df.lhs.instL [])) (gSortCar H bud env U v l) →
        GTypeSem H bud env U v M [] (df.lhs.instL []) ∧
        GTypeSem H bud env U v M [] (df.rhs.instL [])) ∧
      (∀ A B, df.lhs.instL [] = .forallE A B →
        ∀ Δ, gSpineSyn H bud env U v M [] (df.lhs.instL []) Δ []) ∧
      (∀ A B, df.rhs.instL [] = .forallE A B →
        ∀ Δ, gSpineSyn H bud env U v M [] (df.rhs.instL []) Δ []) ∧
      (∀ Δ, gSpineSyn H bud env U v M [] (df.type.instL []) Δ []) ∧
      (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (df.type.instL []))
        (gEval H bud env U v M [] (df.lhs.instL [])) Δ (df.lhs.instL [])) ∧
      (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (df.type.instL []))
        (gEval H bud env U v M [] (df.rhs.instL [])) Δ (df.rhs.instL []))) := by
  intro df
  have hclTy := (hcl.1 _ _ hc)
  have hclVal := (hcl.2 _ hd).2.1
  have hITy : ty.instL [] = ty := vExpr_instL_wf00 hclTy.1 []
  have hIVal : val.instL [] = val := vExpr_instL_wf00 hclVal.1 []
  have hILhs : df.lhs.instL [] = .const c [] := rfl
  have hIRhs : df.rhs.instL [] = val := hIVal
  have hIType : df.type.instL [] = ty := hITy
  obtain ⟨A0, B0, hEqTy⟩ := hTyPi
  have hDf10 := gDefEq_all10_of_pi_core H bud env U v hcl hvPos (df := df) (ls := [])
    hd rfl (by simp) (by simpa using hokD) hwT hBT
    (by rw [hIType, hEqTy]; rfl)
    (by rw [hIType]; exact hTyMem) (by rw [hIType]; exact hTyGT) (by rw [hIType]; exact hTySp)
    (by rw [hILhs, hIRhs]; exact hMc) (by rw [hIRhs, hIType]; exact hValMem)
    (by rw [hIRhs, hIType]; exact hValRel)
    (fun _ _ h => by rw [hILhs] at h; cases h)
    (fun A B h => by rw [hIRhs] at h; exact hNotPiR A B h)
  refine ⟨⟨⟨uT, hwT, hBT, by rw [hITy]; exact hTyMem⟩, by rw [hITy]; exact hTyGT,
    by rw [hITy, hMc]; exact hValMem, by rw [hITy]; exact hTySp, fun Δ => ?_⟩, hDf10⟩
  have hL := hDf10.2.2.2.2.2.2.2.2.1 Δ
  rw [hILhs, hIType] at hL; rw [hITy]; exact hL

/-! ## 3. Step 8 Combinator: 5-Argument Constant Lambda (`evalNativeBinRc`) -/

/-- Full 5-conjunct typing + `gSpineSyn` + `gEffRel` for a 5-argument constant lambda
`λ (x0:ty0) (x1:ty1) (x2:ty2) (x3:ty3) (h: I x0 x1 x2 x3), retExpr` of type
`∀ ty0 ty1 ty2 ty3 (I x0 x1 x2 x3), ty3`! -/
theorem gConstLam5_spec {cfg : PropK4Cfg} {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (S : PropK4Sem H bud env U v cfg M)
    (hMI : M cfg.indNm [] = gPropK4Val H bud env U v cfg.indNm
      (gEval H bud env U v M [] cfg.ty0) (gEval H bud env U v M [] cfg.ty1)
      (gEval H bud env U v M [] cfg.ty2) (gEval H bud env U v M [] cfg.ty3))
    {retExpr : VExpr} (hRetCl : retExpr.ClosedN 0)
    (hRetMem : H.mem (gEval H bud env U v M [] retExpr)
      (gEffCar H bud env U v (gEval H bud env U v M [] cfg.ty3)))
    (hRetRel : ∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] cfg.ty3)
      (gEval H bud env U v M [] retExpr) Δ retExpr)
    (hTy0 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.ty0 (.sort (.succ .zero)))
    (hTy1 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.ty1 (.sort (.succ .zero)))
    (hTy2 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.ty2 (.sort (.succ .zero)))
    (hTy3 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.ty3 (.sort (.succ .zero)))
    (hRetTy : ∀ Γ, HasTypeB InBound bud env U v Γ retExpr cfg.ty3)
    (hGT3 : ∀ ρ, GTypeSem H bud env U v M ρ cfg.ty3)
    (hSp3 : ∀ ρ Δ σ, gSpineSyn H bud env U v M ρ cfg.ty3 Δ σ) :
    let ty := VExpr.forallE cfg.ty0 (.forallE cfg.ty1 (.forallE cfg.ty2 (.forallE cfg.ty3
      (.forallE cfg.app4 cfg.ty3))))
    let val := VExpr.lam cfg.ty0 (.lam cfg.ty1 (.lam cfg.ty2 (.lam cfg.ty3
      (.lam cfg.app4 retExpr))))
    let u5 := VLevel.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
      (.imax (.succ .zero) (.imax .zero (.succ .zero)))))
    u5.WF U ∧ InBound (u5.eval v) ∧
    H.mem (gEval H bud env U v M [] ty) (gSortCar H bud env U v u5) ∧
    GTypeSem H bud env U v M [] ty ∧
    H.mem (gEval H bud env U v M [] val) (gEffCar H bud env U v (gEval H bud env U v M [] ty)) ∧
    (∀ Δ, gSpineSyn H bud env U v M [] ty Δ []) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] ty)
      (gEval H bud env U v M [] val) Δ val) := by
  intro ty val u5
  let T0 := gEval H bud env U v M [] cfg.ty0; let T1 := gEval H bud env U v M [] cfg.ty1
  let T2 := gEval H bud env U v M [] cfg.ty2; let T3 := gEval H bud env U v M [] cfg.ty3
  let rV := gEval H bud env U v M [] retExpr
  let u1 := VLevel.imax .zero (.succ .zero)
  let u2 := VLevel.imax (.succ .zero) u1; let u3 := VLevel.imax (.succ .zero) u2
  let u4 := VLevel.imax (.succ .zero) u3
  have hw1 : u1.WF U := ⟨trivial, trivial⟩; have hw2 : u2.WF U := ⟨trivial, hw1⟩
  have hw3 : u3.WF U := ⟨trivial, hw2⟩; have hw4 : u4.WF U := ⟨trivial, hw3⟩
  have hw5 : u5.WF U := ⟨trivial, hw4⟩
  have hB0 : InBound (VLevel.eval v .zero) := H.inBound_zero
  have hB1 : InBound ((VLevel.succ .zero).eval v) := H.inBound_one
  have hBu1 := inBound_imax H hB0 hB1; have hBu2 := inBound_imax H hB1 hBu1
  have hBu3 := inBound_imax H hB1 hBu2; have hBu4 := inBound_imax H hB1 hBu3
  have hBu5 := inBound_imax H hB1 hBu4
  have hEv0 : ∀ ρ, gEval H bud env U v M ρ cfg.ty0 = T0 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.ty0.2 ρ
  have hEv1 : ∀ ρ, gEval H bud env U v M ρ cfg.ty1 = T1 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.ty1.2 ρ
  have hEv2 : ∀ ρ, gEval H bud env U v M ρ cfg.ty2 = T2 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.ty2.2 ρ
  have hEv3 : ∀ ρ, gEval H bud env U v M ρ cfg.ty3 = T3 := fun ρ =>
    gEval_closed0 H bud env U v M S.wf.ty3.2 ρ
  have hEvR : ∀ ρ, gEval H bud env U v M ρ retExpr = rV := fun ρ =>
    gEval_closed0 H bud env U v M hRetCl ρ
  have hIn0 := vExpr_inst_wf00 S.wf.ty0.2; have hIn1 := vExpr_inst_wf00 S.wf.ty1.2
  have hIn2 := vExpr_inst_wf00 S.wf.ty2.2; have hIn3 := vExpr_inst_wf00 S.wf.ty3.2
  have hInR := vExpr_inst_wf00 hRetCl
  have hL0 := vExpr_liftN_wf00 S.wf.ty0.2; have hL1 := vExpr_liftN_wf00 S.wf.ty1.2
  have hL2 := vExpr_liftN_wf00 S.wf.ty2.2; have hL3 := vExpr_liftN_wf00 S.wf.ty3.2
  have hLR := vExpr_liftN_wf00 hRetCl
  have hI0 := vExpr_instL_wf00 S.wf.ty0.1 []; have hI1 := vExpr_instL_wf00 S.wf.ty1.1 []
  have hI2 := vExpr_instL_wf00 S.wf.ty2.1 []; have hI3 := vExpr_instL_wf00 S.wf.ty3.1 []
  have hSub0 := vExprInstSub_closed0 S.wf.ty0.2; have hSub1 := vExprInstSub_closed0 S.wf.ty1.2
  have hSub2 := vExprInstSub_closed0 S.wf.ty2.2; have hSub3 := vExprInstSub_closed0 S.wf.ty3.2
  have hLc : ∀ (x y : VExpr), (x.liftN 1 0).inst y 0 = x := fun x y => VExpr.inst_liftN x y 0
  have hLc2 : ∀ (x y : VExpr), (x.liftN 2 0).inst y 1 = x.liftN 1 0 := fun x y =>
    VExpr.inst_liftN_ge x y 1 0 1 (Nat.zero_le 1) (Nat.le_refl 1)
  have hLc3 : ∀ (x y : VExpr), (x.liftN 3 0).inst y 2 = x.liftN 2 0 := fun x y =>
    VExpr.inst_liftN_ge x y 2 0 2 (Nat.zero_le 2) (Nat.le_refl 2)
  have hEvApp : ∀ x0 x1 x2 x3,
      H.mem x0 (gEffCar H bud env U v T0) → H.mem x1 (gEffCar H bud env U v T1) →
      H.mem x2 (gEffCar H bud env U v T2) → H.mem x3 (gEffCar H bud env U v T3) →
      gEval H bud env U v M [x3, x2, x1, x0] cfg.app4 =
        gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 x0 x1 x2 x3 :=
          fun x0 x1 x2 x3 h0 h1 h2 h3 => by
    simp only [PropK4Cfg.app4, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hMI, gPropK4Val]
    dsimp only [T0, T1, T2, T3] at h0 h1 h2 h3
    rw [gApp_gLam H bud env U v h0, gApp_gLam H bud env U v h1, gApp_gLam H bud env U v h2,
      gApp_gLam H bud env U v h3]
  let eT5 : VExpr := .forallE cfg.app4 cfg.ty3
  let eT4 : VExpr := .forallE cfg.ty3 eT5; let eT3 : VExpr := .forallE cfg.ty2 eT4
  let eT2 : VExpr := .forallE cfg.ty1 eT3
  have hP5 : ∀ x0 x1 x2 x3, H.mem x0 (gEffCar H bud env U v T0) →
    H.mem x1 (gEffCar H bud env U v T1) →
      H.mem x2 (gEffCar H bud env U v T2) → H.mem x3 (gEffCar H bud env U v T3) →
      H.mem (gEval H bud env U v M [x3, x2, x1, x0] eT5) (gSortCar H bud env U v u1) ∧
      GTypeSem H bud env U v M [x3, x2, x1, x0] eT5 := fun x0 x1 x2 x3 h0 h1 h2 h3 => by
    have h := gPi_step_spec H bud env U v hcl hvPos (u := .zero) (w := .succ .zero)
      trivial trivial hB0 hB1 (M := M) (ρ := [x3, x2, x1, x0]) (A := cfg.app4) (B := cfg.ty3)
      (by rw [hEvApp x0 x1 x2 x3 h0 h1 h2 h3]
          exact (gPropK4App_mem_gSortCar H bud env U v hcl S h0 h1 h2 h3).2.2)
      (fun _ _ => by rw [hEv3]; exact S.hT3)
      (fun _ _ => hGT3 _)
    exact ⟨h.1, h.2.1⟩
  have hP4 : ∀ x0 x1 x2, H.mem x0 (gEffCar H bud env U v T0) → H.mem x1 (gEffCar H bud env U v T1) →
      H.mem x2 (gEffCar H bud env U v T2) →
      H.mem (gEval H bud env U v M [x2, x1, x0] eT4) (gSortCar H bud env U v u2) ∧
      GTypeSem H bud env U v M [x2, x1, x0] eT4 := fun x0 x1 x2 h0 h1 h2 => by
    have h := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero) (w := u1) trivial hw1
      hB1 hBu1 (M := M) (ρ := [x2, x1, x0]) (A := cfg.ty3) (B := eT5) (by rw [hEv3]; exact S.hT3)
      (fun x3 h3 => (hP5 x0 x1 x2 x3 h0 h1 h2 (by rw [hEv3] at h3; exact h3)).1)
      (fun x3 h3 => (hP5 x0 x1 x2 x3 h0 h1 h2 (by rw [hEv3] at h3; exact h3)).2)
    exact ⟨h.1, h.2.1⟩
  have hP3 : ∀ x0 x1, H.mem x0 (gEffCar H bud env U v T0) → H.mem x1 (gEffCar H bud env U v T1) →
      H.mem (gEval H bud env U v M [x1, x0] eT3) (gSortCar H bud env U v u3) ∧
      GTypeSem H bud env U v M [x1, x0] eT3 := fun x0 x1 h0 h1 => by
    have h := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero) (w := u2) trivial hw2
      hB1 hBu2 (M := M) (ρ := [x1, x0]) (A := cfg.ty2) (B := eT4) (by rw [hEv2]; exact S.hT2)
      (fun x2 h2 => (hP4 x0 x1 x2 h0 h1 (by rw [hEv2] at h2; exact h2)).1)
      (fun x2 h2 => (hP4 x0 x1 x2 h0 h1 (by rw [hEv2] at h2; exact h2)).2)
    exact ⟨h.1, h.2.1⟩
  have hP2 : ∀ x0, H.mem x0 (gEffCar H bud env U v T0) →
      H.mem (gEval H bud env U v M [x0] eT2) (gSortCar H bud env U v u4) ∧
      GTypeSem H bud env U v M [x0] eT2 := fun x0 h0 => by
    have h := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero) (w := u3) trivial hw3
      hB1 hBu3 (M := M) (ρ := [x0]) (A := cfg.ty1) (B := eT3) (by rw [hEv1]; exact S.hT1)
      (fun x1 h1 => (hP3 x0 x1 h0 (by rw [hEv1] at h1; exact h1)).1)
      (fun x1 h1 => (hP3 x0 x1 h0 (by rw [hEv1] at h1; exact h1)).2)
    exact ⟨h.1, h.2.1⟩
  have hP1 := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero) (w := u4) trivial hw4
    hB1 hBu4 (M := M) (ρ := []) (A := cfg.ty0) (B := eT2) S.hT0
    (fun x0 h0 => (hP2 x0 h0).1) (fun x0 h0 => (hP2 x0 h0).2)
  have hMem : H.mem (gEval H bud env U v M [] val)
      (gEffCar H bud env U v (gEval H bud env U v M [] ty)) := by
    rw [show gEval H bud env U v M [] ty = gPi H bud env U v T0
        (fun x0 => gEval H bud env U v M [x0] eT2) from rfl]
    simp only [val, gEval]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u4) trivial hw4
      hB1 hBu4 S.hT0 (fun x0 h0 => (hP2 x0 h0).1) fun x0 h0 => ?_
    rw [show gEval H bud env U v M [x0] eT2 = gPi H bud env U v T1
        (fun x1 => gEval H bud env U v M [x1, x0] eT3) from by simp [eT2, gEval, hEv1], hEv1]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u3) trivial hw3
      hB1 hBu3 S.hT1 (fun x1 h1 => (hP3 x0 x1 h0 h1).1) fun x1 h1 => ?_
    rw [show gEval H bud env U v M [x1, x0] eT3 = gPi H bud env U v T2
        (fun x2 => gEval H bud env U v M [x2, x1, x0] eT4) from by simp [eT3, gEval, hEv2], hEv2]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u2) trivial hw2
      hB1 hBu2 S.hT2 (fun x2 h2 => (hP4 x0 x1 x2 h0 h1 h2).1) fun x2 h2 => ?_
    rw [show gEval H bud env U v M [x2, x1, x0] eT4 = gPi H bud env U v T3
        (fun x3 => gEval H bud env U v M [x3, x2, x1, x0] eT5) from by
          simp [eT4, gEval, hEv3], hEv3]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u1) trivial hw1
      hB1 hBu1 S.hT3 (fun x3 h3 => (hP5 x0 x1 x2 x3 h0 h1 h2 h3).1) fun x3 h3 => ?_
    rw [show gEval H bud env U v M [x3, x2, x1, x0] eT5 = gPi H bud env U v
        (gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 x0 x1 x2 x3) (fun _ => T3) from by
      simp [eT5, gEval, hEvApp x0 x1 x2 x3 h0 h1 h2 h3, hEv3],
      hEvApp x0 x1 x2 x3 h0 h1 h2 h3]
    exact gLam_mem_gPi H bud env U v hcl hvPos (u := .zero) (w := .succ .zero) trivial trivial
      hB0 hB1 (gPropK4App_mem_gSortCar H bud env U v hcl S h0 h1 h2 h3).2.2
      (fun _ _ => S.hT3) (fun _ _ => by rw [hEvR]; exact hRetMem)
  have hCl2 : eT2.ClosedN 1 := by
    simp [eT2, eT3, eT4, eT5, PropK4Cfg.app4, VExpr.apps, VExpr.ClosedN,
      VExpr.closedN_mono (Nat.zero_le _) S.wf.ty1.2, VExpr.closedN_mono (Nat.zero_le _) S.wf.ty2.2,
      VExpr.closedN_mono (Nat.zero_le _) S.wf.ty3.2]
  have hSp : ∀ Δ, gSpineSyn H bud env U v M [] ty Δ [] := fun Δ => by
    refine hP1.2.2 Δ [] hCl2 (by rw [hSub0]; exact S.hSyn0 Δ) fun pre1 Δ1 x0 a0 _ h0 r0 => ?_
    have hS2 := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero) (w := u3) trivial hw3
      hB1 hBu3 (M := M) (ρ := [x0]) (A := cfg.ty1) (B := eT3) (by rw [hEv1]; exact S.hT1)
      (fun x1 h1 => (hP3 x0 x1 h0 (by rw [hEv1] at h1; exact h1)).1)
      (fun x1 h1 => (hP3 x0 x1 h0 (by rw [hEv1] at h1; exact h1)).2)
    refine hS2.2.2 Δ1 [a0] hCl2.2 (by rw [hEv1, hSub1]; exact S.hSyn1 Δ1)
      fun pre2 Δ2 x1 a1 hcc2 h1 r1 => ?_
    rw [hEv1] at h1 r1
    have r0_2 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT0 h0 hcc2 r0
    have hS3 := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero) (w := u2) trivial hw2
      hB1 hBu2 (M := M) (ρ := [x1, x0]) (A := cfg.ty2) (B := eT4) (by rw [hEv2]; exact S.hT2)
      (fun x2 h2 => (hP4 x0 x1 x2 h0 h1 (by rw [hEv2] at h2; exact h2)).1)
      (fun x2 h2 => (hP4 x0 x1 x2 h0 h1 (by rw [hEv2] at h2; exact h2)).2)
    refine hS3.2.2 Δ2 [a1, a0.liftN pre2.length 0] hCl2.2.2 (by rw [hEv2, hSub2]; exact S.hSyn2 Δ2)
      fun pre3 Δ3 x2 a2 hcc3 h2 r2 => ?_
    rw [hEv2] at h2 r2
    have r0_3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT0 h0 hcc3 r0_2
    have r1_3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT1 h1 hcc3 r1
    have hS4 := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero) (w := u1) trivial hw1
      hB1 hBu1 (M := M) (ρ := [x2, x1, x0]) (A := cfg.ty3) (B := eT5) (by rw [hEv3]; exact S.hT3)
      (fun x3 h3 => (hP5 x0 x1 x2 x3 h0 h1 h2 (by rw [hEv3] at h3; exact h3)).1)
      (fun x3 h3 => (hP5 x0 x1 x2 x3 h0 h1 h2 (by rw [hEv3] at h3; exact h3)).2)
    refine hS4.2.2 Δ3 [a2, a1.liftN pre3.length 0, (a0.liftN pre2.length 0).liftN pre3.length 0]
      hCl2.2.2.2 (by rw [hEv3, hSub3]; exact S.hSyn3 Δ3) fun pre4 Δ4 x3 a3 hcc4 h3 r3 => ?_
    rw [hEv3] at h3 r3
    have r0_4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT0 h0 hcc4 r0_3
    have r1_4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT1 h1 hcc4 r1_3
    have r2_4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT2 h2 hcc4 r2
    have hS5 := gPi_step_spec H bud env U v hcl hvPos (u := .zero) (w := .succ .zero)
      trivial trivial hB0 hB1 (M := M) (ρ := [x3, x2, x1, x0]) (A := cfg.app4) (B := cfg.ty3)
      (by rw [hEvApp x0 x1 x2 x3 h0 h1 h2 h3]
          exact (gPropK4App_mem_gSortCar H bud env U v hcl S h0 h1 h2 h3).2.2)
      (fun _ _ => by rw [hEv3]; exact S.hT3)
      (fun _ _ => hGT3 _)
    refine hS5.2.2 Δ4 [a3, a2.liftN pre4.length 0, (a1.liftN pre3.length 0).liftN pre4.length 0,
        ((a0.liftN pre2.length 0).liftN pre3.length 0).liftN pre4.length 0]
      (VExpr.closedN_mono (Nat.zero_le _) S.wf.ty3.2) ?_ fun _ Δ5 _ _ _ _ _ => hSp3 _ Δ5 _
    rw [hEvApp x0 x1 x2 x3 h0 h1 h2 h3]
    simpa [PropK4Cfg.app4, VExpr.apps, vExprInstSub, VExpr.liftN_zero] using
      (gPropK4Syn_self H bud env U v hcl S h0 h1 h2 h3 r0_4 r1_4 r2_4 r3).2
  refine ⟨hw5, hBu5, hP1.1, hP1.2.1, hMem, hSp, fun Δ => ?_⟩
  have hApp4Ty : ∀ Γ0, HasTypeB InBound bud env U v
      (cfg.ty3 :: cfg.ty2 :: cfg.ty1 :: cfg.ty0 :: Γ0) cfg.app4 (.sort .zero) := fun Γ0 => by
    let Γ4 := cfg.ty3 :: cfg.ty2 :: cfg.ty1 :: cfg.ty0 :: Γ0
    have hC : HasTypeB InBound bud env U v Γ4 (.const cfg.indNm []) cfg.indTy := by
      simpa [HasTypeB, PropK4Cfg.indTy, VExpr.instL, VLevel.inst, hI0, hI1, hI2, hI3] using
        IsDefEqB.constDF (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := Γ4) S.hcI rfl rfl (by simp) (by simp) .nil S.hokI
    have b3 : HasTypeB InBound bud env U v Γ4 (.bvar 3) cfg.ty0 := by
      simpa [HasTypeB, hL0] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env)
        (U := U) (v := v) (Γ := Γ4) (.succ (.succ (.succ .zero)))
    have b2 : HasTypeB InBound bud env U v Γ4 (.bvar 2) cfg.ty1 := by
      simpa [HasTypeB, hL1] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env)
        (U := U) (v := v) (Γ := Γ4) (.succ (.succ .zero))
    have b1 : HasTypeB InBound bud env U v Γ4 (.bvar 1) cfg.ty2 := by
      simpa [HasTypeB, hL2] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env)
        (U := U) (v := v) (Γ := Γ4) (.succ .zero)
    have b0 : HasTypeB InBound bud env U v Γ4 (.bvar 0) cfg.ty3 := by
      simpa [HasTypeB, hL3] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env)
        (U := U) (v := v) (Γ := Γ4) .zero
    have h1 := IsDefEqB.appDF hC b3; simp only [VExpr.inst, hIn1, hIn2, hIn3] at h1
    have h2 := IsDefEqB.appDF h1 b2; simp only [VExpr.inst, hIn2, hIn3] at h2
    have h3 := IsDefEqB.appDF h2 b1; simp only [VExpr.inst, hIn3] at h3
    simpa [HasTypeB, PropK4Cfg.app4, VExpr.apps, VExpr.inst] using IsDefEqB.appDF h3 b0
  have hValTy : ∀ Δ', HasTypeB InBound bud env U v Δ' val ty := fun Δ' =>
    .lamDF hB1 (hTy0 _) (.lamDF hB1 (hTy1 _) (.lamDF hB1 (hTy2 _) (.lamDF hB1 (hTy3 _)
      (.lamDF hB0 (hApp4Ty Δ') (hRetTy _)))))
  have hClVal : val.ClosedN 0 := by
    simp [val, PropK4Cfg.app4, VExpr.apps, VExpr.ClosedN, S.wf.ty0.2,
      VExpr.closedN_mono (Nat.zero_le _) S.wf.ty1.2, VExpr.closedN_mono (Nat.zero_le _) S.wf.ty2.2,
      VExpr.closedN_mono (Nat.zero_le _) S.wf.ty3.2, VExpr.closedN_mono (Nat.zero_le _) hRetCl]
  have hLiftVal : ∀ n, val.liftN n 0 = val := fun n => VExpr.liftN_closed hClVal
  have hAppLift : ∀ (f a : VExpr) (n : Nat), (VExpr.app f a).liftN n 0 =
      .app (f.liftN n 0) (a.liftN n 0) := fun _ _ _ => rfl
  have hClTy : ty.ClosedN 0 := ⟨S.wf.ty0.2, hCl2⟩
  have hSynTop : decKSet H (gSyn H (gEval H bud env U v M [] ty)) Δ ty := by
    have h1 := gSpineSyn_of_isGType H bud env U v M
      (isGType_of_mem_gSortCar H bud env U v hBu5 hP1.1) (hSp Δ)
    rwa [instSub_closed hClTy] at h1
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ .zero) (w := u4) trivial hw4
    hB1 hBu4 S.hT0 (fun x0 h0 => (hP2 x0 h0).1) hMem
    ⟨_, by simpa [ty, gEval, gSyn_gPi] using hSynTop, hValTy Δ⟩ fun pre1 Δ1 x0 a0 _ h0 r0 => ?_
  have hM2 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u4) trivial hw4
    hB1 hBu4 S.hT0 (fun x0' h0' => (hP2 x0' h0').1) hMem h0
  have hSp2 := (hSp Δ1).2.2 [] Δ1 x0 a0 (.refl _) h0 r0
  have hSyn2 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBu4 (hP2 x0 h0).1) hSp2
  have t0_1 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT0 h0 r0 (S.hSyn0 Δ1)
  have hApp1 := IsDefEqB.appDF (hValTy Δ1) t0_1
  simp [PropK4Cfg.app4, VExpr.apps, VExpr.inst, hIn1, hIn2, hIn3] at hApp1
  have hEv1' : gApp H (gEval H bud env U v M [] val) x0 =
      gLam H bud env U v T1 fun x1 => gLam H bud env U v T2 fun x2 =>
        gLam H bud env U v T3 fun x3 =>
          gLam H bud env U v (gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 x0 x1 x2 x3)
            fun _ => rV := by
    simp only [val, gEval]; rw [gApp_gLam H bud env U v h0, hEv1]
    exact gLam_congr H bud env U v fun x1 h1 => by
      rw [hEv2]; exact gLam_congr H bud env U v fun x2 h2 => by
        rw [hEv3]; exact gLam_congr H bud env U v fun x3 h3 => by
          rw [hEvApp x0 x1 x2 x3 h0 h1 h2 h3]; exact gLam_congr H bud env U v fun _ _ => hEvR _
  rw [hEv1'] at hM2 ⊢
  have hEq2 : gEval H bud env U v M [x0] eT2 = gPi H bud env U v T1
      (fun x1 => gEval H bud env U v M [x1, x0] eT3) := by simp [eT2, gEval, hEv1]
  rw [hEq2] at hM2 hSyn2 ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ .zero) (w := u3) trivial hw3
    hB1 hBu3 S.hT1 (fun x1 h1 => (hP3 x0 x1 h0 h1).1) hM2
    ⟨_, by simpa [gSyn_gPi, eT2, eT3, eT4, eT5, PropK4Cfg.app4, VExpr.apps, vExprInstSub,
          hSub1, hSub2, hSub3, VExpr.liftN_zero] using hSyn2,
      by rw [hLiftVal]; simpa [HasTypeB] using hApp1⟩ fun pre2 Δ2 x1 a1 hcc2 h1 r1 => ?_
  have hM3 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u3) trivial hw3
    hB1 hBu3 S.hT1 (fun x1' h1' => (hP3 x0 x1' h0 h1').1) hM2 h1
  rw [gApp_gLam H bud env U v h1] at hM3 ⊢
  have r0_2 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT0 h0 hcc2 r0
  have hSp3 := hSp2.2.2 pre2 Δ2 x1 a1 hcc2 (by rw [hEv1]; exact h1) (by rw [hEv1]; exact r1)
  have hSyn3 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBu3 (hP3 x0 x1 h0 h1).1) hSp3
  have t0_2 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT0 h0 r0_2 (S.hSyn0 Δ2)
  have t1_2 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT1 h1 r1 (S.hSyn1 Δ2)
  have hApp2a := IsDefEqB.appDF (hValTy Δ2) t0_2
  simp [PropK4Cfg.app4, VExpr.apps, VExpr.inst, hIn1, hIn2, hIn3] at hApp2a
  have hApp2 := IsDefEqB.appDF hApp2a t1_2
  simp [VExpr.inst, hIn2, hIn3, hLc3] at hApp2
  have hEq3 : gEval H bud env U v M [x1, x0] eT3 = gPi H bud env U v T2
      (fun x2 => gEval H bud env U v M [x2, x1, x0] eT4) := by simp [eT3, gEval, hEv2]
  rw [hEq3] at hM3 hSyn3 ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ .zero) (w := u2) trivial hw2
    hB1 hBu2 S.hT2 (fun x2 h2 => (hP4 x0 x1 x2 h0 h1 h2).1) hM3
    ⟨_, by simpa [gSyn_gPi, eT3, eT4, eT5, PropK4Cfg.app4, VExpr.apps, vExprInstSub,
          hSub2, hSub3, VExpr.liftN_zero] using hSyn3,
      by simp only [hAppLift, hLiftVal]; simpa [HasTypeB] using hApp2⟩
    fun pre3 Δ3 x2 a2 hcc3 h2 r2 => ?_
  have hM4 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u2) trivial hw2
    hB1 hBu2 S.hT2 (fun x2' h2' => (hP4 x0 x1 x2' h0 h1 h2').1) hM3 h2
  rw [gApp_gLam H bud env U v h2] at hM4 ⊢
  have r0_3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT0 h0 hcc3 r0_2
  have r1_3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT1 h1 hcc3 r1
  have hSp4 := hSp3.2.2 pre3 Δ3 x2 a2 hcc3 (by rw [hEv2]; exact h2) (by rw [hEv2]; exact r2)
  have hSyn4 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBu2 (hP4 x0 x1 x2 h0 h1 h2).1) hSp4
  have t0_3 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT0 h0 r0_3 (S.hSyn0 Δ3)
  have t1_3 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT1 h1 r1_3 (S.hSyn1 Δ3)
  have t2_3 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT2 h2 r2 (S.hSyn2 Δ3)
  have hApp3a := IsDefEqB.appDF (hValTy Δ3) t0_3
  simp [PropK4Cfg.app4, VExpr.apps, VExpr.inst, hIn1, hIn2, hIn3] at hApp3a
  have hApp3b := IsDefEqB.appDF hApp3a t1_3; simp [VExpr.inst, hIn2, hIn3, hLc3] at hApp3b
  have hApp3 := IsDefEqB.appDF hApp3b t2_3; simp [VExpr.inst, hIn3, hLc2] at hApp3
  have hEq4 : gEval H bud env U v M [x2, x1, x0] eT4 = gPi H bud env U v T3
      (fun x3 => gEval H bud env U v M [x3, x2, x1, x0] eT5) := by simp [eT4, gEval, hEv3]
  rw [hEq4] at hM4 hSyn4 ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ .zero) (w := u1) trivial hw1
    hB1 hBu1 S.hT3 (fun x3 h3 => (hP5 x0 x1 x2 x3 h0 h1 h2 h3).1) hM4
    ⟨_, by simpa [gSyn_gPi, eT4, eT5, PropK4Cfg.app4, VExpr.apps, vExprInstSub,
          hSub3, VExpr.liftN_zero] using hSyn4,
      by simp only [hAppLift, hLiftVal]; simpa [HasTypeB] using hApp3⟩
    fun pre4 Δ4 x3 a3 hcc4 h3 r3 => ?_
  have hM5 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u1) trivial hw1
    hB1 hBu1 S.hT3 (fun x3' h3' => (hP5 x0 x1 x2 x3' h0 h1 h2 h3').1) hM4 h3
  rw [gApp_gLam H bud env U v h3] at hM5 ⊢
  have r0_4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT0 h0 hcc4 r0_3
  have r1_4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT1 h1 hcc4 r1_3
  have r2_4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT2 h2 hcc4 r2
  have hSp5 := hSp4.2.2 pre4 Δ4 x3 a3 hcc4 (by rw [hEv3]; exact h3) (by rw [hEv3]; exact r3)
  have hSyn5 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBu1 (hP5 x0 x1 x2 x3 h0 h1 h2 h3).1) hSp5
  have t0_4 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT0 h0 r0_4 (S.hSyn0 Δ4)
  have t1_4 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT1 h1 r1_4 (S.hSyn1 Δ4)
  have t2_4 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT2 h2 r2_4 (S.hSyn2 Δ4)
  have t3_4 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT3 h3 r3 (S.hSyn3 Δ4)
  have hApp4a := IsDefEqB.appDF (hValTy Δ4) t0_4
  simp [PropK4Cfg.app4, VExpr.apps, VExpr.inst, hIn1, hIn2, hIn3] at hApp4a
  have hApp4b := IsDefEqB.appDF hApp4a t1_4; simp [VExpr.inst, hIn2, hIn3, hLc3] at hApp4b
  have hApp4c := IsDefEqB.appDF hApp4b t2_4; simp [VExpr.inst, hIn3, hLc2] at hApp4c
  have hApp4 := IsDefEqB.appDF hApp4c t3_4; simp [VExpr.inst, VExpr.liftN_zero, hIn3, hLc] at hApp4
  have hAppM := (gPropK4App_mem_gSortCar H bud env U v hcl S h0 h1 h2 h3).2.2
  have hAppC := gEffCar_gPropK4App H bud env U v hcl S h0 h1 h2 h3
  have hEq5 : gEval H bud env U v M [x3, x2, x1, x0] eT5 = gPi H bud env U v
      (gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 x0 x1 x2 x3) (fun _ => T3) := by
    simp [eT5, gEval, hEvApp x0 x1 x2 x3 h0 h1 h2 h3, hEv3]
  rw [hEq5] at hM5 hSyn5 ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .zero) (w := .succ .zero) trivial trivial
    hB0 hB1 hAppM (fun _ _ => S.hT3) hM5
    ⟨_, by simpa [gSyn_gPi, eT5, PropK4Cfg.app4, VExpr.apps, vExprInstSub, hSub3,
          VExpr.liftN_zero] using hSyn5,
      by simp only [hAppLift, hLiftVal]; simpa [HasTypeB, VExpr.apps] using hApp4⟩
    fun pre5 Δ5 q eqh hcc5 hq rq => ?_
  rw [gApp_gLam H bud env U v hq]
  rw [hAppC, H.mem_singleton] at hq; subst hq
  have r0_5 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT0 h0 hcc5 r0_4
  have r1_5 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT1 h1 hcc5 r1_4
  have r2_5 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT2 h2 hcc5 r2_4
  have r3_5 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT3 h3 hcc5 r3
  have t0_5 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT0 h0 r0_5 (S.hSyn0 Δ5)
  have t1_5 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT1 h1 r1_5 (S.hSyn1 Δ5)
  have t2_5 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT2 h2 r2_5 (S.hSyn2 Δ5)
  have t3_5 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT3 h3 r3_5 (S.hSyn3 Δ5)
  have tq_5 := gBool_hasType_of_rel_aux H bud env U v hB0 hAppM
    (by rw [hAppC, H.mem_singleton]) rq
    (gPropK4Syn_self H bud env U v hcl S h0 h1 h2 h3 r0_5 r1_5 r2_5 r3_5).2
  have hQ5' := hApp4Ty Δ5
  have hL4' := IsDefEqB.lamDF hB0 hQ5' (hRetTy _)
  have hL3' := IsDefEqB.lamDF hB1 (hTy3 _) hL4'
  have hL2' := IsDefEqB.lamDF hB1 (hTy2 _) hL3'
  have hL1' := IsDefEqB.lamDF hB1 (hTy1 _) hL2'
  have hB1' := IsDefEqB.beta hB1 (hTy0 Δ5) hL1' t0_5
  have hL2s1 := IsDefEqB.subst hcl (.succ (.zero t0_5)) hL2'
  have hL3s1 := IsDefEqB.subst hcl (.succ (.succ (.zero t0_5))) hL3'
  have hL4s1 := IsDefEqB.subst hcl (.succ (.succ (.succ (.zero t0_5)))) hL4'
  have hQ5s1 := IsDefEqB.subst hcl (.succ (.succ (.succ (.zero t0_5)))) hQ5'
  simp [PropK4Cfg.app4, VExpr.apps, VExpr.inst, hIn1, hIn2, hIn3, hInR]
    at hB1' hL2s1 hL3s1 hL4s1 hQ5s1
  have hB2 := IsDefEqB.beta hB1 (hTy1 Δ5) hL2s1 t1_5
  have hL3s2 := IsDefEqB.subst hcl (.succ (.zero t1_5)) hL3s1
  have hL4s2 := IsDefEqB.subst hcl (.succ (.succ (.zero t1_5))) hL4s1
  have hQ5s2 := IsDefEqB.subst hcl (.succ (.succ (.zero t1_5))) hQ5s1
  simp [VExpr.inst, hIn2, hIn3, hInR, hLc3] at hB2 hL3s2 hL4s2 hQ5s2
  have hB3 := IsDefEqB.beta hB1 (hTy2 Δ5) hL3s2 t2_5
  have hL4s3 := IsDefEqB.subst hcl (.succ (.zero t2_5)) hL4s2
  have hQ5s3 := IsDefEqB.subst hcl (.succ (.zero t2_5)) hQ5s2
  simp [VExpr.inst, hIn3, hInR, hLc2] at hB3 hL4s3 hQ5s3
  have hB4 := IsDefEqB.beta hB1 (hTy3 Δ5) hL4s3 t3_5
  have hQ5s4 := IsDefEqB.subst0 hcl t3_5 hQ5s3
  simp [VExpr.inst, VExpr.liftN_zero, hIn3, hInR, hLc] at hB4 hQ5s4
  have hB5 := IsDefEqB.beta hB0 hQ5s4 (hRetTy _) (by simpa [HasTypeB, VExpr.apps] using tq_5)
  simp [hIn3, hInR] at hB5
  have h12 := IsDefEqB.trans
    (by simpa [VExpr.inst, hIn2, hIn3, hLc3] using IsDefEqB.appDF hB1' t1_5) hB2
  have h123 := IsDefEqB.trans
    (by simpa [VExpr.inst, hIn3, hLc2] using IsDefEqB.appDF h12 t2_5) hB3
  have h1234 := IsDefEqB.trans
    (by simpa [VExpr.inst, VExpr.liftN_zero, hIn3, hLc] using IsDefEqB.appDF h123 t3_5) hB4
  have h12345 := IsDefEqB.trans
    (by simpa [VExpr.inst, hIn3] using
      IsDefEqB.appDF h1234 (by simpa [HasTypeB, VExpr.apps] using tq_5)) hB5
  have hRel := gBool_rel_closed_isDefEqB_aux H bud env U v hB1 S.hT3 hRetMem (hRetRel Δ5)
    (S.hSyn3 Δ5) (.symm h12345)
  simp only [hAppLift, hLiftVal]
  simpa only [val, PropK4Cfg.app4, VExpr.apps, List.foldl_cons, List.foldl_nil] using hRel

/-! ## 4. Step 9 Combinator: 4-Argument Forwarding Lambda (`bvSolveRc`) -/

/-- Full 5-conjunct typing + `gSpineSyn` + `gEffRel` for a 4-argument forwarding lambda
`λ (x1:ty1) (x2:ty2) (x3:ty3) (h: I e0 x1 x2 x3), f e0 x1 x2 x3 h` of type
`∀ ty1 ty2 ty3 (I e0 x1 x2 x3), ty3`! -/
theorem gApplyLam4_spec {cfg : PropK4Cfg} {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (S : PropK4Sem H bud env U v cfg M)
    (hMI : M cfg.indNm [] = gPropK4Val H bud env U v cfg.indNm
      (gEval H bud env U v M [] cfg.ty0) (gEval H bud env U v M [] cfg.ty1)
      (gEval H bud env U v M [] cfg.ty2) (gEval H bud env U v M [] cfg.ty3))
    {fNm : VName}
    (hcF : env.constants fNm = some ⟨0, VExpr.forallE cfg.ty0 (.forallE cfg.ty1 (.forallE cfg.ty2
      (.forallE cfg.ty3 (.forallE cfg.app4 cfg.ty3))))⟩)
    (hokF : bud.okConst fNm [])
    (hFMem : H.mem (M fNm []) (gEffCar H bud env U v (gEval H bud env U v M []
      (VExpr.forallE cfg.ty0 (.forallE cfg.ty1 (.forallE cfg.ty2
        (.forallE cfg.ty3 (.forallE cfg.app4 cfg.ty3))))))))
    (hFRel : ∀ Δ, gEffRel H bud env U v (gEval H bud env U v M []
      (VExpr.forallE cfg.ty0 (.forallE cfg.ty1 (.forallE cfg.ty2
        (.forallE cfg.ty3 (.forallE cfg.app4 cfg.ty3)))))) (M fNm []) Δ (.const fNm []))
    (hTy1 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.ty1 (.sort (.succ .zero)))
    (hTy2 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.ty2 (.sort (.succ .zero)))
    (hTy3 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.ty3 (.sort (.succ .zero)))
    (he0 : ∀ Γ, HasTypeB InBound bud env U v Γ cfg.e0 cfg.ty0)
    (hGT3 : ∀ ρ, GTypeSem H bud env U v M ρ cfg.ty3)
    (hSp3 : ∀ ρ Δ σ, gSpineSyn H bud env U v M ρ cfg.ty3 Δ σ) :
    let wp3 := VExpr.apps (.const cfg.indNm []) [cfg.e0, .bvar 2, .bvar 1, .bvar 0]
    let ty := VExpr.forallE cfg.ty1 (.forallE cfg.ty2 (.forallE cfg.ty3 (.forallE wp3 cfg.ty3)))
    let body := VExpr.apps (.const fNm []) [cfg.e0, .bvar 3, .bvar 2, .bvar 1, .bvar 0]
    let val := VExpr.lam cfg.ty1 (.lam cfg.ty2 (.lam cfg.ty3 (.lam wp3 body)))
    let u4 := VLevel.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
      (.imax .zero (.succ .zero))))
    u4.WF U ∧ InBound (u4.eval v) ∧
    H.mem (gEval H bud env U v M [] ty) (gSortCar H bud env U v u4) ∧
    GTypeSem H bud env U v M [] ty ∧
    H.mem (gEval H bud env U v M [] val) (gEffCar H bud env U v (gEval H bud env U v M [] ty)) ∧
    (∀ Δ, gSpineSyn H bud env U v M [] ty Δ []) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] ty)
      (gEval H bud env U v M [] val) Δ val) := by
  intro wp3 ty body val u4
  let T0 := gEval H bud env U v M [] cfg.ty0; let T1 := gEval H bud env U v M [] cfg.ty1
  let T2 := gEval H bud env U v M [] cfg.ty2; let T3 := gEval H bud env U v M [] cfg.ty3
  let v0 := gEval H bud env U v M [] cfg.e0; let u1 := VLevel.imax .zero (.succ .zero)
  let u2 := VLevel.imax (.succ .zero) u1; let u3 := VLevel.imax (.succ .zero) u2
  have hw1 : u1.WF U := ⟨trivial, trivial⟩; have hw2 : u2.WF U := ⟨trivial, hw1⟩
  have hw3 : u3.WF U := ⟨trivial, hw2⟩; have hw4 : u4.WF U := ⟨trivial, hw3⟩
  have hB0 : InBound (VLevel.eval v .zero) := H.inBound_zero
  have hB1 : InBound ((VLevel.succ .zero).eval v) := H.inBound_one
  have hBu1 := inBound_imax H hB0 hB1; have hBu2 := inBound_imax H hB1 hBu1
  have hBu3 := inBound_imax H hB1 hBu2; have hBu4 := inBound_imax H hB1 hBu3
  have hEv0 (ρ) : gEval H bud env U v M ρ cfg.ty0 = T0 := gEval_closed0 H bud env U v M S.wf.ty0.2 ρ
  have hEv1 (ρ) : gEval H bud env U v M ρ cfg.ty1 = T1 := gEval_closed0 H bud env U v M S.wf.ty1.2 ρ
  have hEv2 (ρ) : gEval H bud env U v M ρ cfg.ty2 = T2 := gEval_closed0 H bud env U v M S.wf.ty2.2 ρ
  have hEv3 (ρ) : gEval H bud env U v M ρ cfg.ty3 = T3 := gEval_closed0 H bud env U v M S.wf.ty3.2 ρ
  have hEve0 (ρ) : gEval H bud env U v M ρ cfg.e0 = v0 := gEval_closed0 H bud env U v M S.wf.e0.2 ρ
  have hIn1 := vExpr_inst_wf00 S.wf.ty1.2; have hIn2 := vExpr_inst_wf00 S.wf.ty2.2
  have hIn3 := vExpr_inst_wf00 S.wf.ty3.2; have hIne0 := vExpr_inst_wf00 S.wf.e0.2
  have hL1 := vExpr_liftN_wf00 S.wf.ty1.2; have hL2 := vExpr_liftN_wf00 S.wf.ty2.2
  have hL3 := vExpr_liftN_wf00 S.wf.ty3.2; have hLe0 := vExpr_liftN_wf00 S.wf.e0.2
  have hI0 := vExpr_instL_wf00 S.wf.ty0.1 []; have hI1 := vExpr_instL_wf00 S.wf.ty1.1 []
  have hI2 := vExpr_instL_wf00 S.wf.ty2.1 []; have hI3 := vExpr_instL_wf00 S.wf.ty3.1 []
  have hSub1 := vExprInstSub_closed0 S.wf.ty1.2; have hSub2 := vExprInstSub_closed0 S.wf.ty2.2
  have hSub3 := vExprInstSub_closed0 S.wf.ty3.2; have hSubE0 := vExprInstSub_closed0 S.wf.e0.2
  have hLc : ∀ (x y : VExpr), (x.liftN 1 0).inst y 0 = x := fun x y => VExpr.inst_liftN x y 0
  have hLc2 : ∀ (x y : VExpr), (x.liftN 2 0).inst y 1 = x.liftN 1 0 := fun x y =>
    VExpr.inst_liftN_ge x y 1 0 1 (Nat.zero_le 1) (Nat.le_refl 1)
  have hLc3 : ∀ (x y : VExpr), (x.liftN 3 0).inst y 2 = x.liftN 2 0 := fun x y =>
    VExpr.inst_liftN_ge x y 2 0 2 (Nat.zero_le 2) (Nat.le_refl 2)
  have hEvWp3 : ∀ x1 x2 x3,
      H.mem x1 (gEffCar H bud env U v T1) → H.mem x2 (gEffCar H bud env U v T2) →
      H.mem x3 (gEffCar H bud env U v T3) →
      gEval H bud env U v M [x3, x2, x1] wp3 =
        gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 v0 x1 x2 x3 := fun x1 x2 x3 h1 h2 h3 => by
    simp only [wp3, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hMI, gPropK4Val, hEve0]
    dsimp only [T0, T1, T2, T3, v0] at h1 h2 h3 ⊢
    rw [gApp_gLam H bud env U v S.hV0, gApp_gLam H bud env U v h1,
      gApp_gLam H bud env U v h2, gApp_gLam H bud env U v h3]
  have hEvApp4 : ∀ x0 x1 x2 x3, H.mem x0 (gEffCar H bud env U v T0) →
      H.mem x1 (gEffCar H bud env U v T1) → H.mem x2 (gEffCar H bud env U v T2) →
      H.mem x3 (gEffCar H bud env U v T3) →
      gEval H bud env U v M [x3, x2, x1, x0] cfg.app4 =
        gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 x0 x1 x2 x3 :=
          fun x0 x1 x2 x3 h0 h1 h2 h3 => by
    simp only [PropK4Cfg.app4, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hMI, gPropK4Val]
    dsimp only [T0, T1, T2, T3] at h0 h1 h2 h3
    rw [gApp_gLam H bud env U v h0, gApp_gLam H bud env U v h1, gApp_gLam H bud env U v h2,
      gApp_gLam H bud env U v h3]
  let eT4 : VExpr := .forallE wp3 cfg.ty3
  let eT3 : VExpr := .forallE cfg.ty3 eT4; let eT2 : VExpr := .forallE cfg.ty2 eT3
  have hFP5 : ∀ x0 x1 x2 x3, H.mem x0 (gEffCar H bud env U v T0) →
    H.mem x1 (gEffCar H bud env U v T1) →
      H.mem x2 (gEffCar H bud env U v T2) → H.mem x3 (gEffCar H bud env U v T3) →
      H.mem (gEval H bud env U v M [x3, x2, x1, x0] (.forallE cfg.app4 cfg.ty3))
        (gSortCar H bud env U v u1) := fun x0 x1 x2 x3 h0 h1 h2 h3 =>
    (gPi_step_spec H bud env U v hcl hvPos (u := .zero) (w := .succ .zero) trivial trivial hB0 hB1
      (M := M) (ρ := [x3, x2, x1, x0]) (A := cfg.app4) (B := cfg.ty3)
      (by rw [hEvApp4 x0 x1 x2 x3 h0 h1 h2 h3]
          exact (gPropK4App_mem_gSortCar H bud env U v hcl S h0 h1 h2 h3).2.2)
      (fun _ _ => by rw [hEv3]; exact S.hT3)
      (fun _ _ => hGT3 _)).1
  have hFP4 : ∀ x0 x1 x2, H.mem x0 (gEffCar H bud env U v T0) →
    H.mem x1 (gEffCar H bud env U v T1) →
      H.mem x2 (gEffCar H bud env U v T2) →
      H.mem (gEval H bud env U v M [x2, x1, x0] (.forallE cfg.ty3 (.forallE cfg.app4 cfg.ty3)))
        (gSortCar H bud env U v u2) := fun x0 x1 x2 h0 h1 h2 =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero) (w := u1) trivial hw1
      hB1 hBu1 (by rw [hEv3]; exact S.hT3)
      (fun x3 h3 => hFP5 x0 x1 x2 x3 h0 h1 h2 (by rw [hEv3] at h3; exact h3))).2
  have hFP3 : ∀ x0 x1, H.mem x0 (gEffCar H bud env U v T0) → H.mem x1 (gEffCar H bud env U v T1) →
      H.mem (gEval H bud env U v M [x1, x0]
        (.forallE cfg.ty2 (.forallE cfg.ty3 (.forallE cfg.app4 cfg.ty3))))
        (gSortCar H bud env U v u3) := fun x0 x1 h0 h1 =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero) (w := u2) trivial hw2
      hB1 hBu2 (by rw [hEv2]; exact S.hT2)
      (fun x2 h2 => hFP4 x0 x1 x2 h0 h1 (by rw [hEv2] at h2; exact h2))).2
  have hFP2 : ∀ x0, H.mem x0 (gEffCar H bud env U v T0) →
      H.mem (gEval H bud env U v M [x0]
        (.forallE cfg.ty1 (.forallE cfg.ty2 (.forallE cfg.ty3 (.forallE cfg.app4 cfg.ty3)))))
        (gSortCar H bud env U v u4) := fun x0 h0 =>
    (gPi_mem_gSortCar_imax H bud env U v hcl hvPos (u := .succ .zero) (w := u3) trivial hw3
      hB1 hBu3 (by rw [hEv1]; exact S.hT1)
      (fun x1 h1 => hFP3 x0 x1 h0 (by rw [hEv1] at h1; exact h1))).2
  have hFApp5 : ∀ {x1 x2 x3 q}, H.mem x1 (gEffCar H bud env U v T1) →
      H.mem x2 (gEffCar H bud env U v T2) → H.mem x3 (gEffCar H bud env U v T3) →
      H.mem q (gEffCar H bud env U v (gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 v0 x1 x2 x3)) →
      H.mem (gApp H (gApp H (gApp H (gApp H (gApp H (M fNm []) v0) x1) x2) x3) q)
        (gEffCar H bud env U v T3) ∧
      ∀ {Δ a1 a2 a3 eqh}, gEffRel H bud env U v T1 x1 Δ a1 → gEffRel H bud env U v T2 x2 Δ a2 →
        gEffRel H bud env U v T3 x3 Δ a3 →
        gEffRel H bud env U v (gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 v0 x1 x2 x3) q Δ eqh →
        gEffRel H bud env U v T3
          (gApp H (gApp H (gApp H (gApp H (gApp H (M fNm []) v0) x1) x2) x3) q) Δ
          (VExpr.apps (.const fNm []) [cfg.e0, a1, a2, a3, eqh]) :=
            fun {x1 x2 x3 q} h1 h2 h3 hq => by
    have m1 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u4) trivial hw4
      hB1 hBu4 S.hT0 hFP2 hFMem S.hV0
    have m2 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u3) trivial hw3
      hB1 hBu3 (by rw [hEv1]; exact S.hT1)
      (fun x1' h1' => hFP3 v0 x1' S.hV0 (by rw [hEv1] at h1'; exact h1')) m1
        (by rw [hEv1]; exact h1)
    have m3 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u2) trivial hw2
      hB1 hBu2 (by rw [hEv2]; exact S.hT2)
      (fun x2' h2' => hFP4 v0 x1 x2' S.hV0 h1 (by rw [hEv2] at h2'; exact h2')) m2
      (by rw [hEv2]; exact h2)
    have m4 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u1) trivial hw1
      hB1 hBu1 (by rw [hEv3]; exact S.hT3)
      (fun x3' h3' => hFP5 v0 x1 x2 x3' S.hV0 h1 h2 (by rw [hEv3] at h3'; exact h3')) m3
      (by rw [hEv3]; exact h3)
    have m5 := gApp_mem_gPi H bud env U v hcl hvPos (u := .zero) (w := .succ .zero) trivial trivial
      hB0 hB1 (by rw [hEvApp4 v0 x1 x2 x3 S.hV0 h1 h2 h3]
                  exact (gPropK4App_mem_gSortCar H bud env U v hcl S S.hV0 h1 h2 h3).2.2)
      (fun _ _ => by
          rw [hEv3]; exact S.hT3) m4 (by rw [hEvApp4 v0 x1 x2 x3 S.hV0 h1 h2 h3]; exact hq)
    rw [hEv3] at m5
    refine ⟨m5, fun {Δ a1 a2 a3 eqh} r1 r2 r3 rq => ?_⟩
    have e1 := gEffRel_gPi_elim H bud env U v hcl hvPos (u := .succ .zero) (w := u4) trivial hw4
      hB1 hBu4 S.hT0 hFP2 hFMem S.hV0 (hFRel Δ) (S.hR0 Δ)
    have e2 := gEffRel_gPi_elim H bud env U v hcl hvPos (u := .succ .zero) (w := u3) trivial hw3
      hB1 hBu3 (by rw [hEv1]; exact S.hT1)
      (fun x1' h1' => hFP3 v0 x1' S.hV0 (by rw [hEv1] at h1'; exact h1')) m1
      (by rw [hEv1]; exact h1) e1 (by rw [hEv1]; exact r1)
    have e3 := gEffRel_gPi_elim H bud env U v hcl hvPos (u := .succ .zero) (w := u2) trivial hw2
      hB1 hBu2 (by rw [hEv2]; exact S.hT2)
      (fun x2' h2' => hFP4 v0 x1 x2' S.hV0 h1 (by rw [hEv2] at h2'; exact h2')) m2
      (by rw [hEv2]; exact h2) e2 (by rw [hEv2]; exact r2)
    have e4 := gEffRel_gPi_elim H bud env U v hcl hvPos (u := .succ .zero) (w := u1) trivial hw1
      hB1 hBu1 (by rw [hEv3]; exact S.hT3)
      (fun x3' h3' => hFP5 v0 x1 x2 x3' S.hV0 h1 h2 (by rw [hEv3] at h3'; exact h3')) m3
      (by rw [hEv3]; exact h3) e3 (by rw [hEv3]; exact r3)
    have e5 := gEffRel_gPi_elim H bud env U v hcl hvPos (u := .zero) (w := .succ .zero)
      trivial trivial hB0 hB1
      (by rw [hEvApp4 v0 x1 x2 x3 S.hV0 h1 h2 h3]
          exact (gPropK4App_mem_gSortCar H bud env U v hcl S S.hV0 h1 h2 h3).2.2)
      (fun _ _ => by
          rw [hEv3]; exact S.hT3) m4 (by rw [hEvApp4 v0 x1 x2 x3 S.hV0 h1 h2 h3]; exact hq)
      e4 (by rw [hEvApp4 v0 x1 x2 x3 S.hV0 h1 h2 h3]; exact rq)
    simpa [VExpr.apps, hEv3] using e5
  have hP4 : ∀ x1 x2 x3, H.mem x1 (gEffCar H bud env U v T1) → H.mem x2 (gEffCar H bud env U v T2) →
      H.mem x3 (gEffCar H bud env U v T3) →
      H.mem (gEval H bud env U v M [x3, x2, x1] eT4) (gSortCar H bud env U v u1) ∧
      GTypeSem H bud env U v M [x3, x2, x1] eT4 := fun x1 x2 x3 h1 h2 h3 => by
    have h := gPi_step_spec H bud env U v hcl hvPos (u := .zero) (w := .succ .zero) trivial trivial
      hB0 hB1 (M := M) (ρ := [x3, x2, x1]) (A := wp3) (B := cfg.ty3)
      (by rw [hEvWp3 x1 x2 x3 h1 h2 h3]
          exact (gPropK4App_mem_gSortCar H bud env U v hcl S S.hV0 h1 h2 h3).2.2)
      (fun _ _ => by rw [hEv3]; exact S.hT3)
      (fun _ _ => hGT3 _)
    exact ⟨h.1, h.2.1⟩
  have hP3 : ∀ x1 x2, H.mem x1 (gEffCar H bud env U v T1) → H.mem x2 (gEffCar H bud env U v T2) →
      H.mem (gEval H bud env U v M [x2, x1] eT3) (gSortCar H bud env U v u2) ∧
      GTypeSem H bud env U v M [x2, x1] eT3 := fun x1 x2 h1 h2 => by
    have h := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero) (w := u1) trivial hw1
      hB1 hBu1 (M := M) (ρ := [x2, x1]) (A := cfg.ty3) (B := eT4) (by rw [hEv3]; exact S.hT3)
      (fun x3 h3 => (hP4 x1 x2 x3 h1 h2 (by rw [hEv3] at h3; exact h3)).1)
      (fun x3 h3 => (hP4 x1 x2 x3 h1 h2 (by rw [hEv3] at h3; exact h3)).2)
    exact ⟨h.1, h.2.1⟩
  have hP2 : ∀ x1, H.mem x1 (gEffCar H bud env U v T1) →
      H.mem (gEval H bud env U v M [x1] eT2) (gSortCar H bud env U v u3) ∧
      GTypeSem H bud env U v M [x1] eT2 := fun x1 h1 => by
    have h := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero) (w := u2) trivial hw2
      hB1 hBu2 (M := M) (ρ := [x1]) (A := cfg.ty2) (B := eT3) (by rw [hEv2]; exact S.hT2)
      (fun x2 h2 => (hP3 x1 x2 h1 (by rw [hEv2] at h2; exact h2)).1)
      (fun x2 h2 => (hP3 x1 x2 h1 (by rw [hEv2] at h2; exact h2)).2)
    exact ⟨h.1, h.2.1⟩
  have hP1 := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero) (w := u3) trivial hw3
    hB1 hBu3 (M := M) (ρ := []) (A := cfg.ty1) (B := eT2) S.hT1
    (fun x1 h1 => (hP2 x1 h1).1) (fun x1 h1 => (hP2 x1 h1).2)
  have hMem : H.mem (gEval H bud env U v M [] val)
      (gEffCar H bud env U v (gEval H bud env U v M [] ty)) := by
    rw [show gEval H bud env U v M [] ty = gPi H bud env U v T1
        (fun x1 => gEval H bud env U v M [x1] eT2) from rfl]
    simp only [val, gEval]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u3) trivial hw3
      hB1 hBu3 S.hT1 (fun x1 h1 => (hP2 x1 h1).1) fun x1 h1 => ?_
    rw [show gEval H bud env U v M [x1] eT2 = gPi H bud env U v T2
        (fun x2 => gEval H bud env U v M [x2, x1] eT3) from by simp [eT2, gEval, hEv2], hEv2]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u2) trivial hw2
      hB1 hBu2 S.hT2 (fun x2 h2 => (hP3 x1 x2 h1 h2).1) fun x2 h2 => ?_
    rw [show gEval H bud env U v M [x2, x1] eT3 = gPi H bud env U v T3
        (fun x3 => gEval H bud env U v M [x3, x2, x1] eT4) from by simp [eT3, gEval, hEv3], hEv3]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u1) trivial hw1
      hB1 hBu1 S.hT3 (fun x3 h3 => (hP4 x1 x2 x3 h1 h2 h3).1) fun x3 h3 => ?_
    rw [show gEval H bud env U v M [x3, x2, x1] eT4 = gPi H bud env U v
        (gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 v0 x1 x2 x3) (fun _ => T3) from by
      simp [eT4, gEval, hEvWp3 x1 x2 x3 h1 h2 h3, hEv3], hEvWp3 x1 x2 x3 h1 h2 h3]
    refine gLam_mem_gPi H bud env U v hcl hvPos (u := .zero) (w := .succ .zero) trivial trivial
      hB0 hB1 (gPropK4App_mem_gSortCar H bud env U v hcl S S.hV0 h1 h2 h3).2.2
      (fun _ _ => S.hT3) fun q hq => ?_
    simpa only [body, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hEve0] using
      (hFApp5 h1 h2 h3 hq).1
  have hCl2 : eT2.ClosedN 1 := by
    simp [eT2, eT3, eT4, wp3, VExpr.apps, VExpr.ClosedN,
      VExpr.closedN_mono (Nat.zero_le _) S.wf.ty2.2, VExpr.closedN_mono (Nat.zero_le _) S.wf.ty3.2,
      VExpr.closedN_mono (Nat.zero_le _) S.wf.e0.2]
  have hSp : ∀ Δ, gSpineSyn H bud env U v M [] ty Δ [] := fun Δ => by
    refine hP1.2.2 Δ [] hCl2 (by rw [hSub1]; exact S.hSyn1 Δ) fun pre1 Δ1 x1 a1 _ h1 r1 => ?_
    have hS2 := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero) (w := u2) trivial hw2
      hB1 hBu2 (M := M) (ρ := [x1]) (A := cfg.ty2) (B := eT3) (by rw [hEv2]; exact S.hT2)
      (fun x2 h2 => (hP3 x1 x2 h1 (by rw [hEv2] at h2; exact h2)).1)
      (fun x2 h2 => (hP3 x1 x2 h1 (by rw [hEv2] at h2; exact h2)).2)
    refine hS2.2.2 Δ1 [a1] hCl2.2 (by rw [hEv2, hSub2]; exact S.hSyn2 Δ1)
      fun pre2 Δ2 x2 a2 hcc2 h2 r2 => ?_
    rw [hEv2] at h2 r2
    have r1_2 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT1 h1 hcc2 r1
    have hS3 := gPi_step_spec H bud env U v hcl hvPos (u := .succ .zero) (w := u1) trivial hw1
      hB1 hBu1 (M := M) (ρ := [x2, x1]) (A := cfg.ty3) (B := eT4) (by rw [hEv3]; exact S.hT3)
      (fun x3 h3 => (hP4 x1 x2 x3 h1 h2 (by rw [hEv3] at h3; exact h3)).1)
      (fun x3 h3 => (hP4 x1 x2 x3 h1 h2 (by rw [hEv3] at h3; exact h3)).2)
    refine hS3.2.2 Δ2 [a2, a1.liftN pre2.length 0] hCl2.2.2 (by rw [hEv3, hSub3]; exact S.hSyn3 Δ2)
      fun pre3 Δ3 x3 a3 hcc3 h3 r3 => ?_
    rw [hEv3] at h3 r3
    have r1_3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT1 h1 hcc3 r1_2
    have r2_3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT2 h2 hcc3 r2
    have hS4 := gPi_step_spec H bud env U v hcl hvPos (u := .zero) (w := .succ .zero)
      trivial trivial hB0 hB1 (M := M) (ρ := [x3, x2, x1]) (A := wp3) (B := cfg.ty3)
      (by rw [hEvWp3 x1 x2 x3 h1 h2 h3]
          exact (gPropK4App_mem_gSortCar H bud env U v hcl S S.hV0 h1 h2 h3).2.2)
      (fun _ _ => by rw [hEv3]; exact S.hT3)
      (fun _ _ => hGT3 _)
    refine hS4.2.2 Δ3 [a3, a2.liftN pre3.length 0, (a1.liftN pre2.length 0).liftN pre3.length 0]
      (VExpr.closedN_mono (Nat.zero_le _) S.wf.ty3.2) ?_ fun _ Δ4 _ _ _ _ _ => hSp3 _ Δ4 _
    rw [hEvWp3 x1 x2 x3 h1 h2 h3]
    simpa [wp3, VExpr.apps, vExprInstSub, hSubE0, VExpr.liftN_zero] using
      (gPropK4Syn_self H bud env U v hcl S S.hV0 h1 h2 h3 (S.hR0 Δ3) r1_3 r2_3 r3).2
  refine ⟨hw4, hBu4, hP1.1, hP1.2.1, hMem, hSp, fun Δ => ?_⟩
  have hWp3Ty : ∀ Γ0, HasTypeB InBound bud env U v
      (cfg.ty3 :: cfg.ty2 :: cfg.ty1 :: Γ0) wp3 (.sort .zero) := fun Γ0 => by
    let Γ3 := cfg.ty3 :: cfg.ty2 :: cfg.ty1 :: Γ0
    have hC : HasTypeB InBound bud env U v Γ3 (.const cfg.indNm []) cfg.indTy := by
      simpa [HasTypeB, PropK4Cfg.indTy, VExpr.instL, VLevel.inst, hI0, hI1, hI2, hI3] using
        IsDefEqB.constDF (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := Γ3) S.hcI rfl rfl (by simp) (by simp) .nil S.hokI
    have b2 : HasTypeB InBound bud env U v Γ3 (.bvar 2) cfg.ty1 := by
      simpa [HasTypeB, hL1] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env)
        (U := U) (v := v) (Γ := Γ3) (.succ (.succ .zero))
    have b1 : HasTypeB InBound bud env U v Γ3 (.bvar 1) cfg.ty2 := by
      simpa [HasTypeB, hL2] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env)
        (U := U) (v := v) (Γ := Γ3) (.succ .zero)
    have b0 : HasTypeB InBound bud env U v Γ3 (.bvar 0) cfg.ty3 := by
      simpa [HasTypeB, hL3] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env)
        (U := U) (v := v) (Γ := Γ3) .zero
    have h1 := IsDefEqB.appDF hC (he0 _); simp only [VExpr.inst, hIn1, hIn2, hIn3] at h1
    have h2 := IsDefEqB.appDF h1 b2; simp only [VExpr.inst, hIn2, hIn3] at h2
    have h3 := IsDefEqB.appDF h2 b1; simp only [VExpr.inst, hIn3] at h3
    simpa [HasTypeB, wp3, VExpr.apps, VExpr.inst] using IsDefEqB.appDF h3 b0
  have hBodyTy : ∀ Γ0, HasTypeB InBound bud env U v
      (wp3 :: cfg.ty3 :: cfg.ty2 :: cfg.ty1 :: Γ0) body cfg.ty3 := fun Γ0 => by
    let Γ4 := wp3 :: cfg.ty3 :: cfg.ty2 :: cfg.ty1 :: Γ0
    have hFC : HasTypeB InBound bud env U v Γ4 (.const fNm [])
        (.forallE cfg.ty0 (.forallE cfg.ty1 (.forallE cfg.ty2 (.forallE cfg.ty3
          (.forallE cfg.app4 cfg.ty3))))) := by
      simpa [HasTypeB, PropK4Cfg.app4, VExpr.apps, VExpr.instL, VLevel.inst,
          hI0, hI1, hI2, hI3] using
        IsDefEqB.constDF (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := Γ4) hcF rfl rfl (by simp) (by simp) .nil hokF
    have b3 : HasTypeB InBound bud env U v Γ4 (.bvar 3) cfg.ty1 := by
      simpa [HasTypeB, hL1] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env)
        (U := U) (v := v) (Γ := Γ4) (.succ (.succ (.succ .zero)))
    have b2 : HasTypeB InBound bud env U v Γ4 (.bvar 2) cfg.ty2 := by
      simpa [HasTypeB, hL2] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env)
        (U := U) (v := v) (Γ := Γ4) (.succ (.succ .zero))
    have b1 : HasTypeB InBound bud env U v Γ4 (.bvar 1) cfg.ty3 := by
      simpa [HasTypeB, hL3] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env)
        (U := U) (v := v) (Γ := Γ4) (.succ .zero)
    have b0 : HasTypeB InBound bud env U v Γ4 (.bvar 0)
        (VExpr.apps (.const cfg.indNm []) [cfg.e0, .bvar 3, .bvar 2, .bvar 1]) := by
      simpa [HasTypeB, wp3, VExpr.apps, VExpr.liftN, hLe0] using
        IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := U) (v := v)
          (Γ := Γ4) .zero
    have h1 := IsDefEqB.appDF hFC (he0 _)
    simp [PropK4Cfg.app4, VExpr.apps, VExpr.inst, hIn1, hIn2, hIn3, hLe0] at h1
    have h2 := IsDefEqB.appDF h1 b3; simp [VExpr.inst, VExpr.liftN, hIn2, hIn3, hIne0] at h2
    have h3 := IsDefEqB.appDF h2 b2; simp [VExpr.inst, VExpr.liftN, hIn3, hIne0] at h3
    have h4 := IsDefEqB.appDF h3 b1; simp [VExpr.inst, VExpr.liftN, hIne0] at h4
    simpa [HasTypeB, body, VExpr.apps, VExpr.inst, hIn3] using
      IsDefEqB.appDF h4 (by simpa [HasTypeB, VExpr.apps] using b0)
  have hValTy : ∀ Δ', HasTypeB InBound bud env U v Δ' val ty := fun Δ' =>
    .lamDF hB1 (hTy1 _) (.lamDF hB1 (hTy2 _) (.lamDF hB1 (hTy3 _)
      (.lamDF hB0 (hWp3Ty Δ') (hBodyTy Δ'))))
  have hClVal : val.ClosedN 0 := by
    simp [val, body, wp3, VExpr.apps, VExpr.ClosedN, S.wf.ty1.2,
      VExpr.closedN_mono (Nat.zero_le _) S.wf.ty2.2, VExpr.closedN_mono (Nat.zero_le _) S.wf.ty3.2,
      VExpr.closedN_mono (Nat.zero_le _) S.wf.e0.2]
  have hLiftVal : ∀ n, val.liftN n 0 = val := fun n => VExpr.liftN_closed hClVal
  have hAppLift : ∀ (f a : VExpr) (n : Nat), (VExpr.app f a).liftN n 0 =
      .app (f.liftN n 0) (a.liftN n 0) := fun _ _ _ => rfl
  have hClTy : ty.ClosedN 0 := ⟨S.wf.ty1.2, hCl2⟩
  have hSynTop : decKSet H (gSyn H (gEval H bud env U v M [] ty)) Δ ty := by
    have h1 := gSpineSyn_of_isGType H bud env U v M
      (isGType_of_mem_gSortCar H bud env U v hBu4 hP1.1) (hSp Δ)
    rwa [instSub_closed hClTy] at h1
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ .zero) (w := u3) trivial hw3
    hB1 hBu3 S.hT1 (fun x1 h1 => (hP2 x1 h1).1) hMem
    ⟨_, by simpa [ty, gEval, gSyn_gPi] using hSynTop, hValTy Δ⟩ fun pre1 Δ1 x1 a1 _ h1 r1 => ?_
  have hM2 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u3) trivial hw3
    hB1 hBu3 S.hT1 (fun x1' h1' => (hP2 x1' h1').1) hMem h1
  have hSp2 := (hSp Δ1).2.2 [] Δ1 x1 a1 (.refl _) h1 r1
  have hSyn2 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBu3 (hP2 x1 h1).1) hSp2
  have t1_1 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT1 h1 r1 (S.hSyn1 Δ1)
  have hApp1 := IsDefEqB.appDF (hValTy Δ1) t1_1
  simp [wp3, VExpr.apps, VExpr.inst, hIn2, hIn3, hIne0] at hApp1
  have hEv1' : gApp H (gEval H bud env U v M [] val) x1 =
      gLam H bud env U v T2 fun x2 => gLam H bud env U v T3 fun x3 =>
        gLam H bud env U v (gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 v0 x1 x2 x3)
          fun q => gApp H (gApp H (gApp H (gApp H (gApp H (M fNm []) v0) x1) x2) x3) q := by
    simp only [val, gEval]; rw [gApp_gLam H bud env U v h1, hEv2]
    exact gLam_congr H bud env U v fun x2 h2 => by
      rw [hEv3]; exact gLam_congr H bud env U v fun x3 h3 => by
        rw [hEvWp3 x1 x2 x3 h1 h2 h3]
        exact gLam_congr H bud env U v fun q _ => by
          simp only [body, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hEve0]
  rw [hEv1'] at hM2 ⊢
  have hEq2 : gEval H bud env U v M [x1] eT2 = gPi H bud env U v T2
      (fun x2 => gEval H bud env U v M [x2, x1] eT3) := by simp [eT2, gEval, hEv2]
  rw [hEq2] at hM2 hSyn2 ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ .zero) (w := u2) trivial hw2
    hB1 hBu2 S.hT2 (fun x2 h2 => (hP3 x1 x2 h1 h2).1) hM2
    ⟨_, by simpa [gSyn_gPi, eT2, eT3, eT4, wp3, VExpr.apps, vExprInstSub,
          hSub2, hSub3, hSubE0, VExpr.liftN_zero] using hSyn2,
      by rw [hLiftVal]; simpa [HasTypeB] using hApp1⟩ fun pre2 Δ2 x2 a2 hcc2 h2 r2 => ?_
  have hM3 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u2) trivial hw2
    hB1 hBu2 S.hT2 (fun x2' h2' => (hP3 x1 x2' h1 h2').1) hM2 h2
  rw [gApp_gLam H bud env U v h2] at hM3 ⊢
  have r1_2 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT1 h1 hcc2 r1
  have hSp3 := hSp2.2.2 pre2 Δ2 x2 a2 hcc2 (by rw [hEv2]; exact h2) (by rw [hEv2]; exact r2)
  have hSyn3 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBu2 (hP3 x1 x2 h1 h2).1) hSp3
  have t1_2 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT1 h1 r1_2 (S.hSyn1 Δ2)
  have t2_2 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT2 h2 r2 (S.hSyn2 Δ2)
  have hApp2a := IsDefEqB.appDF (hValTy Δ2) t1_2
  simp [wp3, VExpr.apps, VExpr.inst, hIn2, hIn3, hIne0] at hApp2a
  have hApp2 := IsDefEqB.appDF hApp2a t2_2; simp [VExpr.inst, hIn3, hIne0, hLc2] at hApp2
  have hEq3 : gEval H bud env U v M [x2, x1] eT3 = gPi H bud env U v T3
      (fun x3 => gEval H bud env U v M [x3, x2, x1] eT4) := by simp [eT3, gEval, hEv3]
  rw [hEq3] at hM3 hSyn3 ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .succ .zero) (w := u1) trivial hw1
    hB1 hBu1 S.hT3 (fun x3 h3 => (hP4 x1 x2 x3 h1 h2 h3).1) hM3
    ⟨_, by simpa [gSyn_gPi, eT3, eT4, wp3, VExpr.apps, vExprInstSub, hSub3, hSubE0,
          VExpr.liftN_zero] using hSyn3,
      by simp only [hAppLift, hLiftVal]; simpa [HasTypeB] using hApp2⟩
    fun pre3 Δ3 x3 a3 hcc3 h3 r3 => ?_
  have hM4 := gApp_mem_gPi H bud env U v hcl hvPos (u := .succ .zero) (w := u1) trivial hw1
    hB1 hBu1 S.hT3 (fun x3' h3' => (hP4 x1 x2 x3' h1 h2 h3').1) hM3 h3
  rw [gApp_gLam H bud env U v h3] at hM4 ⊢
  have r1_3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT1 h1 hcc3 r1_2
  have r2_3 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT2 h2 hcc3 r2
  have hSp4 := hSp3.2.2 pre3 Δ3 x3 a3 hcc3 (by rw [hEv3]; exact h3) (by rw [hEv3]; exact r3)
  have hSyn4 := gSpineSyn_of_isGType H bud env U v M
    (isGType_of_mem_gSortCar H bud env U v hBu1 (hP4 x1 x2 x3 h1 h2 h3).1) hSp4
  have t1_3 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT1 h1 r1_3 (S.hSyn1 Δ3)
  have t2_3 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT2 h2 r2_3 (S.hSyn2 Δ3)
  have t3_3 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT3 h3 r3 (S.hSyn3 Δ3)
  have hApp3a := IsDefEqB.appDF (hValTy Δ3) t1_3
  simp [wp3, VExpr.apps, VExpr.inst, hIn2, hIn3, hIne0] at hApp3a
  have hApp3b := IsDefEqB.appDF hApp3a t2_3; simp [VExpr.inst, hIn3, hIne0, hLc2] at hApp3b
  have hApp3 := IsDefEqB.appDF hApp3b t3_3
  simp [VExpr.inst, VExpr.liftN_zero, hIn3, hIne0, hLc] at hApp3
  have hAppM := (gPropK4App_mem_gSortCar H bud env U v hcl S S.hV0 h1 h2 h3).2.2
  have hAppC := gEffCar_gPropK4App H bud env U v hcl S S.hV0 h1 h2 h3
  have hEq4 : gEval H bud env U v M [x3, x2, x1] eT4 = gPi H bud env U v
      (gPropK4App H bud env U v cfg.indNm T0 T1 T2 T3 v0 x1 x2 x3) (fun _ => T3) := by
    simp [eT4, gEval, hEvWp3 x1 x2 x3 h1 h2 h3, hEv3]
  rw [hEq4] at hM4 hSyn4 ⊢
  refine gEffRel_gPi_intro H bud env U v hcl hvPos (u := .zero) (w := .succ .zero) trivial trivial
    hB0 hB1 hAppM (fun _ _ => S.hT3) hM4
    ⟨_, by simpa [gSyn_gPi, eT4, wp3, VExpr.apps, vExprInstSub, hSub3, hSubE0,
          VExpr.liftN_zero] using hSyn4,
      by simp only [hAppLift, hLiftVal]; simpa [HasTypeB, VExpr.apps] using hApp3⟩
    fun pre4 Δ4 q eqh hcc4 hq rq => ?_
  rw [gApp_gLam H bud env U v hq]
  have r1_4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT1 h1 hcc4 r1_3
  have r2_4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT2 h2 hcc4 r2_3
  have r3_4 := gEffRel_weaken_ctxConv_aux H bud env U v hcl hB1 S.hT3 h3 hcc4 r3
  have t1_4 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT1 h1 r1_4 (S.hSyn1 Δ4)
  have t2_4 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT2 h2 r2_4 (S.hSyn2 Δ4)
  have t3_4 := gBool_hasType_of_rel_aux H bud env U v hB1 S.hT3 h3 r3_4 (S.hSyn3 Δ4)
  have tq_4 := gBool_hasType_of_rel_aux H bud env U v hB0 hAppM hq rq
    (gPropK4Syn_self H bud env U v hcl S S.hV0 h1 h2 h3 (S.hR0 Δ4) r1_4 r2_4 r3_4).2
  have hQ4' := hWp3Ty Δ4; have hBo4' := hBodyTy Δ4
  have hL3' := IsDefEqB.lamDF hB0 hQ4' hBo4'; have hL2' := IsDefEqB.lamDF hB1 (hTy3 _) hL3'
  have hL1' := IsDefEqB.lamDF hB1 (hTy2 _) hL2'; have hB1' := IsDefEqB.beta hB1 (hTy1 Δ4) hL1' t1_4
  have hL2s1 := IsDefEqB.subst hcl (.succ (.zero t1_4)) hL2'
  have hL3s1 := IsDefEqB.subst hcl (.succ (.succ (.zero t1_4))) hL3'
  have hQ4s1 := IsDefEqB.subst hcl (.succ (.succ (.zero t1_4))) hQ4'
  have hBos1 := IsDefEqB.subst hcl (.succ (.succ (.succ (.zero t1_4)))) hBo4'
  simp [wp3, body, VExpr.apps, VExpr.inst, hIn2, hIn3, hIne0] at hB1' hL2s1 hL3s1 hQ4s1 hBos1
  have hB2 := IsDefEqB.beta hB1 (hTy2 Δ4) hL2s1 t2_4
  have hL3s2 := IsDefEqB.subst hcl (.succ (.zero t2_4)) hL3s1
  have hQ4s2 := IsDefEqB.subst hcl (.succ (.zero t2_4)) hQ4s1
  have hBos2 := IsDefEqB.subst hcl (.succ (.succ (.zero t2_4))) hBos1
  simp [VExpr.inst, hIn3, hIne0, hLc2, hLc3] at hB2 hL3s2 hQ4s2 hBos2
  have hB3 := IsDefEqB.beta hB1 (hTy3 Δ4) hL3s2 t3_4; have hQ4s3 := IsDefEqB.subst0 hcl t3_4 hQ4s2
  have hBos3 := IsDefEqB.subst hcl (.succ (.zero t3_4)) hBos2
  simp [VExpr.inst, VExpr.liftN_zero, hIn3, hIne0, hLc, hLc2] at hB3 hQ4s3 hBos3
  have hB4 := IsDefEqB.beta hB0 hQ4s3 hBos3 (by simpa [HasTypeB, VExpr.apps] using tq_4)
  simp [VExpr.inst, VExpr.liftN_zero, hIn3, hIne0, hLc] at hB4
  have h12 := IsDefEqB.trans
    (by simpa [VExpr.inst, hIn3, hIne0, hLc2] using IsDefEqB.appDF hB1' t2_4) hB2
  have h123 := IsDefEqB.trans
    (by simpa [VExpr.inst, VExpr.liftN_zero, hIn3, hIne0, hLc] using IsDefEqB.appDF h12 t3_4) hB3
  have h1234 := IsDefEqB.trans
    (by simpa [VExpr.inst, hIn3] using
      IsDefEqB.appDF h123 (by simpa [HasTypeB, VExpr.apps] using tq_4)) hB4
  have hRelBody := (hFApp5 h1 h2 h3 hq).2 r1_4 r2_4 r3_4 rq
  have hRel := gBool_rel_closed_isDefEqB_aux H bud env U v hB1 S.hT3 (hFApp5 h1 h2 h3 hq).1
    (by simpa [VExpr.apps] using hRelBody) (S.hSyn3 Δ4) (.symm h1234)
  simp only [hAppLift, hLiftVal]
  simpa only [val, wp3, body, VExpr.apps, List.foldl_cons, List.foldl_nil] using hRel

/-! ## 5. Step 10 Combinator: `Eq.{1} T lhs rhs`-Typed `Prop` Theorem (`kissat_unsat_ok`) -/

/-- Full 5-conjunct `GEnvModel.const_ok` specification for any `uvars = 0` `Prop` theorem
`c : Eq.{1} tyT lhs rhs` (`M c [] = H.empty`)! -/
theorem gEqPropThm0_const_spec {M : VName → List VLevel → H.Val}
    {c : VName} {tyT lhs rhs : VExpr}
    (hcl : env.Closed)
    (hcEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    (hokEq1 : bud.okConst vNameEq [1])
    (hMEq1 : M vNameEq [.succ .zero] = gEqVal H bud env U v (.succ .zero))
    (hc : env.constants c = some ⟨0, VExpr.apps (.const vNameEq [.succ .zero]) [tyT, lhs, rhs]⟩)
    (hokC : bud.okConst c [])
    (hIB2 : InBound 2)
    (hTM : H.mem (gEval H bud env U v M [] tyT) (gSortCar H bud env U v (.succ .zero)))
    (hTSyn : ∀ Δ, decKSet H (gSyn H (gEval H bud env U v M [] tyT)) Δ tyT)
    (hLM : H.mem (gEval H bud env U v M [] lhs)
      (gEffCar H bud env U v (gEval H bud env U v M [] tyT)))
    (hRM : H.mem (gEval H bud env U v M [] rhs)
      (gEffCar H bud env U v (gEval H bud env U v M [] tyT)))
    (hLRel : ∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] tyT)
      (gEval H bud env U v M [] lhs) Δ lhs)
    (hRRel : ∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] tyT)
      (gEval H bud env U v M [] rhs) Δ rhs) :
    let ty := VExpr.apps (.const vNameEq [.succ .zero]) [tyT, lhs, rhs]
    (∃ l, l.WF U ∧ InBound (l.eval v) ∧
      H.mem (gEval H bud env U v M [] (ty.instL [])) (gSortCar H bud env U v l)) ∧
    GTypeSem H bud env U v M [] (ty.instL []) ∧
    H.mem H.empty (gEffCar H bud env U v (gEval H bud env U v M [] (ty.instL []))) ∧
    (∀ Δ, gSpineSyn H bud env U v M [] (ty.instL []) Δ []) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (ty.instL [])) H.empty Δ (.const c
      [])) := by
  intro ty
  have hclTy := (hcl.1 _ _ hc)
  have hITy : ty.instL [] = ty := vExpr_instL_wf00 hclTy.1 []
  have hB1 : InBound ((VLevel.succ .zero).eval v) := H.inBound_one
  have hB2 : InBound ((VLevel.succ .zero).eval v + 1) := hIB2
  have hSCar := gEffCar_gSort H bud env U v (l := .succ .zero) trivial hB1
  have hEv : gEval H bud env U v M [] ty = gEqApp H bud env U v (.succ .zero)
      (gEval H bud env U v M [] tyT) (gEval H bud env U v M [] lhs)
      (gEval H bud env U v M [] rhs) := by
    simp only [ty, VExpr.apps, List.foldl_cons, List.foldl_nil, gEval, hMEq1, gEqVal]
    rw [gApp_gLam H bud env U v (hSCar ▸ hTM), gApp_gLam H bud env U v hLM,
      gApp_gLam H bud env U v hRM]
  have hApp := gEqApp_mem_gSortCar H bud env U v hcl hcEq hB2 hTM hLM hRM
  have hCar := gEffCar_gEqApp H bud env U v hcl hcEq hB2 hTM hLM hRM
  rw [hITy]
  refine ⟨⟨.zero, trivial, H.inBound_zero, hEv ▸ hApp.2.2⟩,
    ⟨.zero, trivial, H.inBound_zero, hEv ▸ hApp.2.2⟩,
    by rw [hEv, hCar, H.mem_singleton],
    fun Δ => by
      change decKSet H (gSyn H (gEval H bud env U v M [] ty)) Δ (vExprInstSub [] 0 ty)
      rw [hEv, instSub_closed hclTy.2]
      exact (gEqSyn_self H bud env U v hcl hcEq (u := .succ .zero) trivial hB2 hokEq1
        hTM hLM hRM (hTSyn Δ) (hLRel Δ) (hRRel Δ)).2,
    fun Δ => by
      rw [hEv, gEffRel_gEqApp_iff H bud env U v hcl hcEq hB2 hTM hLM hRM]
      have hS := (gEqSyn_self H bud env U v hcl hcEq (u := .succ .zero) trivial hB2 hokEq1
        hTM hLM hRM (hTSyn Δ) (hLRel Δ) (hRRel Δ)).2
      rw [gEqApp, gSyn_gPropInd] at hS
      have hCT : HasTypeB InBound bud env U v Δ (.const c []) ty := by
        have h0 := IsDefEqB.constDF (InBound := InBound) (bud := bud) (env := env) (U := U)
          (v := v) (Γ := Δ) hc rfl rfl (by simp) (by simp) .nil hokC
        exact hITy ▸ h0
      exact ⟨ty, hS, hCT⟩⟩

end TailDefnSec

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 gEval_congr_hasConst
#assert_std3 gTypeSem_congr_hasConst
#assert_std3 gSpineSyn_congr_hasConst
#assert_std3 gDefn0_const_defeq_spec
#assert_std3 gConstLam5_spec
#assert_std3 gApplyLam4_spec
#assert_std3 gEqPropThm0_const_spec

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10TailGEnvDefn
