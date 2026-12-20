/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormDepth
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Inductive & Quotient Combinators for `TaggedDepthModel`
(`SingleFile/UnivMetaCrNormDepthInd`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) `TEnvModel` preservation combinators
for `vBoolDecl`, `vEqDecl` (iota + K), `Quot` (`Quot.lift` + `Quot.ind`), and `vNatDecl`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormDepthInd

open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormDepth

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaCrNormDepthInd leaked arch imports: {arch.toList}"

public section

section TaggedDepthIndSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound)

private def boolRecTyT : VExpr :=
  .forallE (.forallE (.const vNameBool []) (.sort (.param 0)))
    (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
      (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
        (.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0)))))

private def boolIotaFalseDfT : VDefEq :=
  ⟨1,
    .lam (.forallE (.const vNameBool []) (.sort (.param 0)))
      (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
        (.lam (.app (.bvar 1) (.const vNameBoolTrue []))
          (.app (.app (.app (.app (.const vNameBool.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
            (.bvar 0)) (.const vNameBoolFalse [])))),
    .lam (.forallE (.const vNameBool []) (.sort (.param 0)))
      (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
        (.lam (.app (.bvar 1) (.const vNameBoolTrue [])) (.bvar 1))),
    .forallE (.forallE (.const vNameBool []) (.sort (.param 0)))
      (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
        (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
          (.app (.bvar 2) (.const vNameBoolFalse []))))⟩

private def boolIotaTrueDfT : VDefEq :=
  ⟨1,
    .lam (.forallE (.const vNameBool []) (.sort (.param 0)))
      (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
        (.lam (.app (.bvar 1) (.const vNameBoolTrue []))
          (.app (.app (.app (.app (.const vNameBool.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
            (.bvar 0)) (.const vNameBoolTrue [])))),
    .lam (.forallE (.const vNameBool []) (.sort (.param 0)))
      (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
        (.lam (.app (.bvar 1) (.const vNameBoolTrue [])) (.bvar 0))),
    .forallE (.forallE (.const vNameBool []) (.sort (.param 0)))
      (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
        (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
          (.app (.bvar 2) (.const vNameBoolTrue []))))⟩

@[expose] def tBoolFalseVal : H.Val := tData H (H.natVal 0)
@[expose] def tBoolTrueVal : H.Val := tData H (H.natVal 1)
@[expose] def tBoolVal : H.Val :=
  tType H false 0 (H.insert (tBoolFalseVal H) (H.singleton (tBoolTrueVal H))) (tBoolFalseVal H)

/-- Add `vBoolDecl` to ANY `TEnvModel` (with tag-1 values `{tBoolFalseVal, tBoolTrueVal}`!). -/
theorem tEnvModel_addBool {bud : VBudget} {env : Spec.VEnv} {M : VName → List Nat → H.Val}
    (huses : EnvUsesOnlyDeclared env) (hM : TEnvModel H bud env M)
    (hfB : env.constants vNameBool = none) (hfF : env.constants vNameBoolFalse = none)
    (hfT : env.constants vNameBoolTrue = none) (hfR : env.constants vNameBool.mkRec = none)
    {okInd : List Nat → Prop} :
    ∃ M', TEnvModel H (addInductBudget (InBound := InBound) bud vBoolDecl okInd)
      (vBoolDecl.addInduct env) M' ∧
      (∀ c us, (env.constants c).isNone = false → M' c us = M c us) ∧
      M' vNameBool [] = tBoolVal H ∧
      M' vNameBoolFalse [] = tBoolFalseVal H ∧
      M' vNameBoolTrue [] = tBoolTrueVal H := by
  have hG1 := H.groth_U 1 (Nat.le_refl 1) H.inBound_one
  let bF := tBoolFalseVal H
  let bT := tBoolTrueVal H
  have hbFT : bF ≠ bT := fun h => absurd (H.natVal_inj (tData_inj H h)) (by decide)
  let carB : H.Val := H.insert bF (H.singleton bT)
  let tyB : H.Val := tType H false 0 carB bF
  have hdtB : IsTType H tyB :=
    ⟨false, 0, carB, bF, rfl, H.mem_insert.mpr (Or.inl rfl), fun h => Bool.noConfusion h,
     fun _ hm => (H.mem_insert.mp hm).elim (fun h => tData_ne_empty H _ h.symm)
       (fun h => tData_ne_empty H _ (H.mem_singleton.mp h).symm)⟩
  have hcarB_U1 : H.mem carB (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    hG1.2.2.1 _ _ (hG1.pair_mem hG1.2.1 (hG1.pair_mem (hG1.natVal_mem 1) (hG1.natVal_mem 0)))
      (hG1.singleton_mem
        (hG1.pair_mem hG1.2.1 (hG1.pair_mem (hG1.natVal_mem 1) (hG1.natVal_mem 1))))
  have htyB_U1 : H.mem tyB (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    hG1.pair_mem hG1.2.1 (hG1.pair_mem (hG1.natVal_mem 0)
      (hG1.pair_mem (hG1.pair_mem (hG1.natVal_mem 0) (hG1.natVal_mem 0))
        (hG1.pair_mem hcarB_U1
          (hG1.pair_mem hG1.2.1 (hG1.pair_mem (hG1.natVal_mem 1) (hG1.natVal_mem 0))))))
  let recVal (u : Nat) : H.Val :=
    @dite _ (InBound u) (Classical.propDecidable _)
      (fun hu =>
        tLam H (tPi H tyB (fun _ => tU H u hu)) fun mot =>
          tLam H (tApp H mot bF) fun cf =>
            tLam H (tApp H mot bT) fun ct =>
              tLam H tyB fun x => @ite _ (x = bF) (Classical.propDecidable _) cf ct)
      (fun _ => tDefault H)
  let M' : VName → List Nat → H.Val := fun c us =>
    if c = vNameBool then tyB
    else if c = vNameBoolFalse then bF
    else if c = vNameBoolTrue then bT
    else if c = vNameBool.mkRec then recVal (us.getD 0 0)
    else M c us
  have hneBF : vNameBool ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "false"
  have hneBT : vNameBool ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "true"
  have hneBR : vNameBool ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec"
  have hneFT : vNameBoolFalse ≠ vNameBoolTrue := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneFR : vNameBoolFalse ≠ vNameBool.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneTR : vNameBoolTrue ≠ vNameBool.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hag : ∀ c us, (env.constants c).isNone = false → M' c us = M c us := fun c us hc => by
    have h1 : c ≠ vNameBool := fun h => by rw [h, hfB] at hc; cases hc
    have h2 : c ≠ vNameBoolFalse := fun h => by rw [h, hfF] at hc; cases hc
    have h3 : c ≠ vNameBoolTrue := fun h => by rw [h, hfT] at hc; cases hc
    have h4 : c ≠ vNameBool.mkRec := fun h => by rw [h, hfR] at hc; cases hc
    simp [M', h1, h2, h3, h4]
  have hMB : ∀ us, M' vNameBool us = tyB := fun _ => by simp [M']
  have hMF : ∀ us, M' vNameBoolFalse us = bF := fun _ => by simp [M', hneBF.symm]
  have hMT : ∀ us, M' vNameBoolTrue us = bT := fun _ => by simp [M', hneBT.symm, hneFT.symm]
  have hMR : ∀ us, M' vNameBool.mkRec us = recVal (us.getD 0 0) := fun _ => by
    simp [M', hneBR.symm, hneFR.symm, hneTR.symm]
  have hRecTyMem : ∀ (u : Nat) (hu : InBound u),
      H.mem (recVal u)
        (tEffCar H (tPi H (tPi H tyB (fun _ => tU H u hu)) fun mot =>
          tPi H (tApp H mot bF) fun _ =>
            tPi H (tApp H mot bT) fun _ =>
              tPi H tyB fun x => tApp H mot x)) := fun u hu => by
    dsimp only [recVal]; rw [dite_eq_left hu]
    refine tLam_mem_tPi H fun mot _ => tLam_mem_tPi H fun cf hcf =>
      tLam_mem_tPi H fun ct hct => tLam_mem_tPi H fun x hx => ?_
    rw [tEffCar_tType H hdtB] at hx
    rcases H.mem_insert.mp hx with rfl | hxT
    · rw [ite_eq_left rfl]; exact hcf
    · rw [H.mem_singleton.mp hxT, ite_eq_right hbFT.symm]; exact hct
  have hRecEqF : ∀ (u : Nat) (hu : InBound u) (mot cf ct : H.Val),
      H.mem mot (tEffCar H (tPi H tyB (fun _ => tU H u hu))) →
      H.mem cf (tEffCar H (tApp H mot bF)) → H.mem ct (tEffCar H (tApp H mot bT)) →
      tApp H (tApp H (tApp H (tApp H (recVal u) mot) cf) ct) bF = cf :=
      fun u hu mot cf ct hm hf hc => by
    dsimp only [recVal]; rw [dite_eq_left hu]
    rw [tApp_tLam H hm, tApp_tLam H hf, tApp_tLam H hc,
      tApp_tLam H (by rw [tEffCar_tType H hdtB]; exact H.mem_insert.mpr (Or.inl rfl)),
      ite_eq_left rfl]
  have hRecEqT : ∀ (u : Nat) (hu : InBound u) (mot cf ct : H.Val),
      H.mem mot (tEffCar H (tPi H tyB (fun _ => tU H u hu))) →
      H.mem cf (tEffCar H (tApp H mot bF)) → H.mem ct (tEffCar H (tApp H mot bT)) →
      tApp H (tApp H (tApp H (tApp H (recVal u) mot) cf) ct) bT = ct :=
      fun u hu mot cf ct hm hf hc => by
    dsimp only [recVal]; rw [dite_eq_left hu]
    rw [tApp_tLam H hm, tApp_tLam H hf, tApp_tLam H hc,
      tApp_tLam H (by
        rw [tEffCar_tType H hdtB]; exact H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl))),
      ite_eq_right hbFT.symm]
  have hConstEq : ∀ c, (vBoolDecl.addInduct env).constants c =
      if c = vNameBool.mkRec then some ⟨1, boolRecTyT⟩
      else if c = vNameBoolTrue then some ⟨0, .const vNameBool []⟩
      else if c = vNameBoolFalse then some ⟨0, .const vNameBool []⟩
      else if c = vNameBool then some ⟨0, .sort (.succ .zero)⟩
      else env.constants c := fun _ => rfl
  have hAllEq : vBoolDecl.allDefEqs = [boolIotaFalseDfT, boolIotaTrueDfT] := rfl
  have hIotaEq : vBoolDecl.iotaDefEqs = [boolIotaFalseDfT, boolIotaTrueDfT] := rfl
  refine ⟨M', ⟨fun c ci us hc hl hok => ?_, fun df us hd hl hok => ?_⟩, hag,
    hMB [], hMF [], hMT []⟩
  · rw [hConstEq] at hc
    by_cases hR : c = vNameBool.mkRec
    · subst hR; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
      have hu : InBound (us.getD 0 0) := by
        have hok' : (addInductBudget (InBound := InBound) bud vBoolDecl okInd).okConst
            vNameBool.mkRec us := hok
        simp only [addInductBudget, VInductDecl.indNames, vBoolDecl, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.contains_eq_mem,
          List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq,
          hneBR.symm, hneFR.symm, hneTR.symm, or_self, ↓reduceIte, elimUnivOfRec] at hok'
        simpa [List.getD] using hok'.2
      rw [hMR]
      simpa only [boolRecTyT, tEval, VLevel.eval, tSort_pos H hu, hMB, hMF, hMT,
        List.map_nil, List.getD_cons_zero, List.getD_cons_succ] using
        hRecTyMem (us.getD 0 0) hu
    · simp only [hR, ↓reduceIte] at hc
      by_cases hT : c = vNameBoolTrue
      · subst hT; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
        rw [hMT]; simp only [tEval, hMB]; rw [tEffCar_tType H hdtB]
        exact H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl))
      · simp only [hT, ↓reduceIte] at hc
        by_cases hF : c = vNameBoolFalse
        · subst hF; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
          rw [hMF]; simp only [tEval, hMB]; rw [tEffCar_tType H hdtB]
          exact H.mem_insert.mpr (Or.inl rfl)
        · simp only [hF, ↓reduceIte] at hc
          by_cases hB : c = vNameBool
          · subst hB; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
            rw [hMB, tEval_sort_pos H M' _ [] (.succ .zero) H.inBound_one]
            dsimp only [VLevel.eval]; rw [tEffCar_tU H 1 H.inBound_one]
            change H.mem tyB (H.sep _ (H.U 1 (Nat.le_refl 1) H.inBound_one))
            exact H.mem_sep.mpr ⟨htyB_U1, hdtB,
              (fun h => Bool.noConfusion ((tIsProp_tType H false 0 _ _).mp h)),
              (by rw [tCar_tType]; exact hcarB_U1)⟩
          · simp only [hB, ↓reduceIte] at hc
            have hok0 : bud.okConst c us := by
              simpa [addInductBudget, VInductDecl.indNames, vBoolDecl, hB, hF, hT, hR] using hok
            rw [hag c us (by simp [hc]), tEval_hasConst_false H (huses.1 c ci hc) hag]
            exact hM.consts_ok c ci us hc hl hok0
  · rcases hd with hdOld | hmem
    · rw [addInduct_prefix_defeqs] at hdOld
      have hnotIota : df ∉ vBoolDecl.iotaDefEqs := fun hm => by
        rw [hIotaEq] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        have hu := (huses.2 df hdOld).1
        rcases hm with rfl | rfl <;>
          simp [boolIotaFalseDfT, boolIotaTrueDfT, VExpr.hasConst, hfB, hfF, hfT, hfR] at hu
      have hKNone : vBoolDecl.kDefEq? = none := rfl
      have hEtaNone : vBoolDecl.structEtaDefEq? = none := by
        simp [VInductDecl.structEtaDefEq?, vBoolDecl]
      have hProjNil : vBoolDecl.projRedDefEqs = [] := rfl
      have hUnitNone : vBoolDecl.unitEqDefEq? = none := rfl
      have hok0 : bud.okDefEq df us := by
        simpa [addInductBudget, hKNone, hEtaNone, hProjNil, hUnitNone, hnotIota] using hok
      have hu := huses.2 df hdOld
      dsimp only; rw [tEval_hasConst_false H hu.1 hag, tEval_hasConst_false H hu.2.1 hag,
        tEval_hasConst_false H hu.2.2 hag]
      exact hM.defeqs_ok df us hdOld hl hok0
    · rw [hAllEq] at hmem
      have hmemI : df ∈ vBoolDecl.iotaDefEqs := by rw [hIotaEq]; exact hmem
      have hu : InBound (us.getD 0 0) := by
        have hok' : (addInductBudget (InBound := InBound) bud vBoolDecl okInd).okDefEq df us := hok
        dsimp only [addInductBudget] at hok'
        rw [ite_eq_left (Or.inl hmemI)] at hok'
        simpa [elimUnivOfRec, vBoolDecl, List.getD] using hok'.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · dsimp only [boolIotaFalseDfT]
        have hEq :
            tLam H (tPi H tyB fun _ => tU H (us.getD 0 0) hu) (fun mot =>
              tLam H (tApp H mot bF) fun cf =>
                tLam H (tApp H mot bT) fun ct =>
                  tApp H (tApp H (tApp H (tApp H (recVal (us.getD 0 0)) mot) cf) ct) bF) =
            tLam H (tPi H tyB fun _ => tU H (us.getD 0 0) hu) (fun mot =>
              tLam H (tApp H mot bF) fun cf => tLam H (tApp H mot bT) fun _ => cf) :=
          tLam_congr H fun mot hm => tLam_congr H fun cf hf => tLam_congr H fun ct hc =>
            hRecEqF (us.getD 0 0) hu mot cf ct hm hf hc
        have hMem : H.mem
            (tLam H (tPi H tyB fun _ => tU H (us.getD 0 0) hu) fun mot =>
              tLam H (tApp H mot bF) fun cf => tLam H (tApp H mot bT) fun _ => cf)
            (tEffCar H (tPi H (tPi H tyB fun _ => tU H (us.getD 0 0) hu) fun mot =>
              tPi H (tApp H mot bF) fun _ => tPi H (tApp H mot bT) fun _ => tApp H mot bF)) :=
          tLam_mem_tPi H fun _ _ => tLam_mem_tPi H fun _ hf => tLam_mem_tPi H fun _ _ => hf
        simpa only [tEval, VLevel.eval, tSort_pos H hu, hMB, hMF, hMT, hMR, List.map_cons,
          List.map_nil, List.getD_cons_zero, List.getD_cons_succ] using ⟨hEq, hEq.symm ▸ hMem⟩
      · dsimp only [boolIotaTrueDfT]
        have hEq :
            tLam H (tPi H tyB fun _ => tU H (us.getD 0 0) hu) (fun mot =>
              tLam H (tApp H mot bF) fun cf =>
                tLam H (tApp H mot bT) fun ct =>
                  tApp H (tApp H (tApp H (tApp H (recVal (us.getD 0 0)) mot) cf) ct) bT) =
            tLam H (tPi H tyB fun _ => tU H (us.getD 0 0) hu) (fun mot =>
              tLam H (tApp H mot bF) fun _ => tLam H (tApp H mot bT) fun ct => ct) :=
          tLam_congr H fun mot hm => tLam_congr H fun cf hf => tLam_congr H fun ct hc =>
            hRecEqT (us.getD 0 0) hu mot cf ct hm hf hc
        have hMem : H.mem
            (tLam H (tPi H tyB fun _ => tU H (us.getD 0 0) hu) fun mot =>
              tLam H (tApp H mot bF) fun _ => tLam H (tApp H mot bT) fun ct => ct)
            (tEffCar H (tPi H (tPi H tyB fun _ => tU H (us.getD 0 0) hu) fun mot =>
              tPi H (tApp H mot bF) fun _ => tPi H (tApp H mot bT) fun _ => tApp H mot bT)) :=
          tLam_mem_tPi H fun _ _ => tLam_mem_tPi H fun _ _ => tLam_mem_tPi H fun _ hc => hc
        simpa only [tEval, VLevel.eval, tSort_pos H hu, hMB, hMF, hMT, hMR, List.map_cons,
          List.map_nil, List.getD_cons_zero, List.getD_cons_succ] using ⟨hEq, hEq.symm ▸ hMem⟩

/-! ### `Eq` & `Quot` Combinators for BOTH `TEnvModel` AND Existing `DEnvModel` -/

private def eqRecTyT : VExpr :=
  .forallE (.sort (.param 1))
    (.forallE (.bvar 0)
      (.forallE (.forallE (.bvar 1)
          (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 0])
            (.sort (.param 0))))
        (.forallE (.app (.app (.bvar 0) (.bvar 1))
            (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]))
          (.forallE (.bvar 3)
            (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 4, .bvar 3, .bvar 0])
              (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)))))))

private def eqIotaDfT : VDefEq :=
  ⟨2,
    .lam (.sort (.param 1))
      (.lam (.bvar 0)
        (.lam (.forallE (.bvar 1)
            (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 0])
              (.sort (.param 0))))
          (.lam (.app (.app (.bvar 0) (.bvar 1))
              (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]))
            (VExpr.apps (.const vNameEq.mkRec [.param 0, .param 1])
              [.bvar 3, .bvar 2, .bvar 1, .bvar 0, .bvar 2,
                VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 3, .bvar 2]])))),
    .lam (.sort (.param 1))
      (.lam (.bvar 0)
        (.lam (.forallE (.bvar 1)
            (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 0])
              (.sort (.param 0))))
          (.lam (.app (.app (.bvar 0) (.bvar 1))
              (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]))
            (.bvar 0)))),
    .forallE (.sort (.param 1))
      (.forallE (.bvar 0)
        (.forallE (.forallE (.bvar 1)
            (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 0])
              (.sort (.param 0))))
          (.forallE (.app (.app (.bvar 0) (.bvar 1))
              (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]))
            (.app (.app (.bvar 1) (.bvar 2))
              (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 3, .bvar 2])))))⟩

private def eqKDfT : VDefEq :=
  ⟨2,
    .lam (.sort (.param 1))
      (.lam (.bvar 0)
        (.lam (.forallE (.bvar 1)
            (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 0])
              (.sort (.param 0))))
          (.lam (.app (.app (.bvar 0) (.bvar 1))
              (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]))
            (.lam (VExpr.apps (.const vNameEq [.param 1]) [.bvar 3, .bvar 2, .bvar 2])
              (VExpr.apps (.const vNameEq.mkRec [.param 0, .param 1])
                [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 3, .bvar 0]))))),
    .lam (.sort (.param 1))
      (.lam (.bvar 0)
        (.lam (.forallE (.bvar 1)
            (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 0])
              (.sort (.param 0))))
          (.lam (.app (.app (.bvar 0) (.bvar 1))
              (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]))
            (.lam (VExpr.apps (.const vNameEq [.param 1]) [.bvar 3, .bvar 2, .bvar 2])
              (.bvar 1))))),
    .forallE (.sort (.param 1))
      (.forallE (.bvar 0)
        (.forallE (.forallE (.bvar 1)
            (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 0])
              (.sort (.param 0))))
          (.forallE (.app (.app (.bvar 0) (.bvar 1))
              (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]))
            (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 3, .bvar 2, .bvar 2])
              (.app (.app (.bvar 2) (.bvar 3)) (.bvar 0))))))⟩

private theorem vEqDecl_constants_td (env : Spec.VEnv) (c : VName) :
    (vEqDecl.addInduct env).constants c =
      if c = vNameEq.mkRec then some ⟨2, eqRecTyT⟩
      else if c = vNameEqRefl then some ⟨1, vEqReflType⟩
      else if c = vNameEq then some ⟨1, vEqType⟩
      else env.constants c := rfl

private theorem vEqDecl_allDefEqs_td : vEqDecl.allDefEqs = [eqIotaDfT, eqKDfT] := rfl
private theorem vEqDecl_iotaDefEqs_td : vEqDecl.iotaDefEqs = [eqIotaDfT] := rfl
private theorem vEqDecl_kDefEq_td : vEqDecl.kDefEq? = some eqKDfT := rfl

/-- Add `vEqDecl` (`Eq`, `Eq.refl`, `Eq.rec`, iota + K!) to ANY `TEnvModel`! -/
theorem tEnvModel_addEq {bud : VBudget} {env : Spec.VEnv} {M : VName → List Nat → H.Val}
    (huses : EnvUsesOnlyDeclared env) (hM : TEnvModel H bud env M)
    (hfE : env.constants vNameEq = none) (hfR : env.constants vNameEqRefl = none)
    (hfRec : env.constants vNameEq.mkRec = none)
    {okInd : List Nat → Prop} (hokIB : ∀ us, okInd us → InBound (us.getD 0 0)) :
    ∃ M', TEnvModel H (addInductBudget (InBound := InBound) bud vEqDecl okInd)
      (vEqDecl.addInduct env) M' ∧
      (∀ c us, (env.constants c).isNone = false → M' c us = M c us) := by
  let eqVal (u : Nat) : H.Val :=
    @dite _ (InBound u) (Classical.propDecidable _)
      (fun hu => tLam H (tU H u hu) fun α => tLam H α fun _ => tLam H α fun _ => tProp H 0)
      (fun _ => tDefault H)
  let reflVal : H.Val := H.empty
  let recVal (uElim u : Nat) : H.Val :=
    @dite _ (InBound uElim ∧ InBound u) (Classical.propDecidable _)
      (fun h =>
        tLam H (tU H u h.2) fun α =>
          tLam H α fun a =>
            tLam H (tPi H α fun _ => tPi H (tProp H 0) fun _ => tU H uElim h.1) fun mot =>
              tLam H (tApp H (tApp H mot a) H.empty) fun h0 =>
                tLam H α fun b =>
                  tLam H (tProp H 0) fun _ =>
                    @ite _ (a = b) (Classical.propDecidable _) h0
                      (tEffPt H (tApp H (tApp H mot b) H.empty)))
      (fun _ => tDefault H)
  let M' : VName → List Nat → H.Val := fun c us =>
    if c = vNameEq then eqVal (us.getD 0 0)
    else if c = vNameEqRefl then reflVal
    else if c = vNameEq.mkRec then recVal (us.getD 0 0) (us.getD 1 0)
    else M c us
  have hneER : vNameEq ≠ vNameEqRefl := VName.mkStr1_ne_mkStr2 "Eq" "Eq" "refl"
  have hneEC : vNameEq ≠ vNameEq.mkRec := VName.mkStr1_ne_mkStr2 "Eq" "Eq" "rec"
  have hneRC : vNameEqRefl ≠ vNameEq.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hag : ∀ c us, (env.constants c).isNone = false → M' c us = M c us := fun c us hc => by
    have h1 : c ≠ vNameEq := fun h => by rw [h, hfE] at hc; cases hc
    have h2 : c ≠ vNameEqRefl := fun h => by rw [h, hfR] at hc; cases hc
    have h3 : c ≠ vNameEq.mkRec := fun h => by rw [h, hfRec] at hc; cases hc
    simp [M', h1, h2, h3]
  have hME : ∀ us, M' vNameEq us = eqVal (us.getD 0 0) := fun _ => by simp [M']
  have hMR : ∀ us, M' vNameEqRefl us = H.empty := fun _ => by simp [M', hneER.symm, reflVal]
  have hMC : ∀ us, M' vNameEq.mkRec us = recVal (us.getD 0 0) (us.getD 1 0) := fun _ => by
    simp [M', hneEC.symm, hneRC.symm]
  have hEqApp : ∀ {u : Nat} (hu : InBound u) {α a b : H.Val},
      H.mem α (tEffCar H (tU H u hu)) → H.mem a (tEffCar H α) → H.mem b (tEffCar H α) →
      tApp H (tApp H (tApp H (eqVal u) α) a) b = tProp H 0 := by
    intro u hu α a b hα ha hb
    dsimp only [eqVal]; rw [dite_eq_left hu, tApp_tLam H hα, tApp_tLam H ha, tApp_tLam H hb]
  have hReflApp : ∀ x y, tApp H (tApp H H.empty x) y = H.empty := fun x y => by
    simp [tApp]
  have hRecTyMem : ∀ {uElim u : Nat} (he : InBound uElim) (hu : InBound u),
      H.mem (recVal uElim u)
        (tEffCar H (tPi H (tU H u hu) fun α =>
          tPi H α fun a =>
            tPi H (tPi H α fun b => tPi H (tApp H (tApp H (tApp H (eqVal u) α) a) b) fun _ =>
                tU H uElim he) fun mot =>
              tPi H (tApp H (tApp H mot a) (tApp H (tApp H H.empty α) a)) fun _ =>
                tPi H α fun b =>
                  tPi H (tApp H (tApp H (tApp H (eqVal u) α) a) b) fun e =>
                    tApp H (tApp H mot b) e)) := by
    intro uElim u he hu
    have hPiEq :
        (tPi H (tU H u hu) fun α =>
          tPi H α fun a =>
            tPi H (tPi H α fun b => tPi H (tApp H (tApp H (tApp H (eqVal u) α) a) b) fun _ =>
                tU H uElim he) fun mot =>
              tPi H (tApp H (tApp H mot a) (tApp H (tApp H H.empty α) a)) fun _ =>
                tPi H α fun b =>
                  tPi H (tApp H (tApp H (tApp H (eqVal u) α) a) b) fun e =>
                    tApp H (tApp H mot b) e) =
        (tPi H (tU H u hu) fun α =>
          tPi H α fun a =>
            tPi H (tPi H α fun _ => tPi H (tProp H 0) fun _ => tU H uElim he) fun mot =>
              tPi H (tApp H (tApp H mot a) H.empty) fun _ =>
                tPi H α fun b =>
                  tPi H (tProp H 0) fun e => tApp H (tApp H mot b) e) := by
      refine tPi_congr H fun α hα => tPi_congr H fun a ha => ?_
      have hM : (tPi H α fun b => tPi H (tApp H (tApp H (tApp H (eqVal u) α) a) b) fun _ =>
          tU H uElim he) = (tPi H α fun _ => tPi H (tProp H 0) fun _ => tU H uElim he) :=
        tPi_congr H fun b hb => by rw [hEqApp hu hα ha hb]
      rw [hM]; refine tPi_congr H fun mot _ => ?_
      rw [hReflApp α a]
      refine tPi_congr H fun _ _ => tPi_congr H fun b hb => ?_
      rw [hEqApp hu hα ha hb]
    rw [hPiEq]; dsimp only [recVal]; rw [dite_eq_left ⟨he, hu⟩]
    refine tLam_mem_tPi H fun α _ => tLam_mem_tPi H fun a _ => tLam_mem_tPi H fun mot _ =>
      tLam_mem_tPi H fun h0 hh0 => tLam_mem_tPi H fun b _ => tLam_mem_tPi H fun e he' => ?_
    rw [tEffCar_tProp H 0, H.mem_singleton] at he'; subst he'
    by_cases hab : a = b
    · subst hab; rw [ite_eq_left rfl]; exact hh0
    · rw [ite_eq_right hab]; exact tEffPt_mem H _
  have hRecEqSelf : ∀ {uElim u : Nat} (he : InBound uElim) (hu : InBound u)
      (α a mot h0 e : H.Val),
      H.mem α (tEffCar H (tU H u hu)) → H.mem a (tEffCar H α) →
      H.mem mot (tEffCar H (tPi H α fun _ => tPi H (tProp H 0) fun _ => tU H uElim he)) →
      H.mem h0 (tEffCar H (tApp H (tApp H mot a) H.empty)) →
      H.mem e (tEffCar H (tProp H 0)) →
      tApp H (tApp H (tApp H (tApp H (tApp H (tApp H (recVal uElim u) α) a) mot) h0) a) e =
        h0 := by
    intro uElim u he hu α a mot h0 e hα ha hm hh0 he'
    dsimp only [recVal]; rw [dite_eq_left ⟨he, hu⟩]
    rw [tApp_tLam H hα, tApp_tLam H ha, tApp_tLam H hm, tApp_tLam H hh0, tApp_tLam H ha,
      tApp_tLam H he', ite_eq_left rfl]
  refine ⟨M', ⟨fun c ci us hc hl hok => ?_, fun df us hd hl hok => ?_⟩, hag⟩
  · rw [vEqDecl_constants_td] at hc
    by_cases hC : c = vNameEq.mkRec
    · subst hC; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
      have hok' : (addInductBudget (InBound := InBound) bud vEqDecl okInd).okConst
          vNameEq.mkRec us := hok
      simp only [addInductBudget, VInductDecl.indNames, vEqDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.contains_eq_mem,
        List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq,
        hneEC.symm, hneRC.symm, ↓reduceIte, elimUnivOfRec, usIndOfRec] at hok'
      have he : InBound (us.getD 0 0) := by simpa [List.getD] using hok'.2
      have hu : InBound (us.getD 1 0) := by
        have h1 := hokIB (us.drop 1) hok'.1
        cases us with | nil => cases hl | cons a rs => simpa [List.getD] using h1
      rw [hMC]
      simpa only [eqRecTyT, VExpr.apps, List.foldl_cons, List.foldl_nil, tEval, VLevel.eval,
        tSort_pos H he, tSort_pos H hu, hME, hMR, List.map_cons, List.map_nil,
        List.getD_cons_zero, List.getD_cons_succ] using hRecTyMem he hu
    · simp only [hC, ↓reduceIte] at hc
      by_cases hR : c = vNameEqRefl
      · subst hR; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
        have hokInd : okInd us := by
          simpa [addInductBudget, VInductDecl.indNames, vEqDecl, hneER.symm] using hok
        have hu : InBound (us.getD 0 0) := hokIB us hokInd
        rw [hMR]
        simp only [vEqReflType, VExpr.apps, List.foldl_cons, List.foldl_nil, tEval, VLevel.eval,
          tSort_pos H hu, hME, List.map_cons, List.map_nil, List.getD_cons_zero,
          List.getD_cons_succ]
        have hPiP : (tPi H (tU H (us.getD 0 0) hu) fun α => tPi H α fun a =>
            tApp H (tApp H (tApp H (eqVal (us.getD 0 0)) α) a) a) =
            (tPi H (tU H (us.getD 0 0) hu) fun α => tPi H α fun _ => tProp H 0) :=
          tPi_congr H fun α hα => tPi_congr H fun a ha => hEqApp hu hα ha ha
        rw [hPiP]
        have hlam0 : tLam H (tU H (us.getD 0 0) hu) (fun α => tLam H α fun _ => H.empty) =
            H.empty := by
          have hin : ∀ α, tLam H α (fun _ => H.empty) = H.empty := fun α => by
            unfold tLam; rw [ite_eq_left (fun _ _ => rfl)]
          simp only [hin]
        rw [← hlam0]
        exact tLam_mem_tPi H fun _ _ => tLam_mem_tPi H fun _ _ => by
          rw [tEffCar_tProp H 0]; exact H.mem_singleton.mpr rfl
      · simp only [hR, ↓reduceIte] at hc
        by_cases hE : c = vNameEq
        · subst hE; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
          have hokInd : okInd us := by
            simpa [addInductBudget, VInductDecl.indNames, vEqDecl] using hok
          have hu : InBound (us.getD 0 0) := hokIB us hokInd
          rw [hME]
          simp only [vEqType, tEval, VLevel.eval, tSort_pos H hu, tSort_pos H H.inBound_zero,
            List.getD_cons_zero, List.getD_cons_succ]
          dsimp only [eqVal]; rw [dite_eq_left hu]
          exact tLam_mem_tPi H fun _ _ => tLam_mem_tPi H fun _ _ => tLam_mem_tPi H fun _ _ => by
            rw [tEffCar_tU H 0 H.inBound_zero]; exact (mem_tPropSet_iff H).mpr ⟨0, rfl⟩
        · simp only [hE, ↓reduceIte] at hc
          have hok0 : bud.okConst c us := by
            simpa [addInductBudget, VInductDecl.indNames, vEqDecl, hE, hR, hC] using hok
          rw [hag c us (by simp [hc]), tEval_hasConst_false H (huses.1 c ci hc) hag]
          exact hM.consts_ok c ci us hc hl hok0
  · rcases hd with hdOld | hmem
    · rw [addInduct_prefix_defeqs] at hdOld
      have hnotIota : df ∉ vEqDecl.iotaDefEqs := fun hm => by
        rw [vEqDecl_iotaDefEqs_td, List.mem_singleton] at hm; subst hm
        have hu := (huses.2 _ hdOld).1
        simp [eqIotaDfT, VExpr.apps, VExpr.hasConst, hfE, hfR, hfRec] at hu
      have hnotK : vEqDecl.kDefEq? ≠ some df := fun hm => by
        rw [vEqDecl_kDefEq_td] at hm; injection hm with heq; subst heq
        have hu := (huses.2 _ hdOld).1
        simp [eqKDfT, VExpr.apps, VExpr.hasConst, hfE, hfR, hfRec] at hu
      have hEtaNone : vEqDecl.structEtaDefEq? = none := by
        simp [VInductDecl.structEtaDefEq?, vEqDecl, VInductDecl.isNonRecStruct]
      have hProjNil : vEqDecl.projRedDefEqs = [] := by
        simp [VInductDecl.projRedDefEqs, vEqDecl, VInductDecl.isNonRecStruct]
      have hUnitNone : vEqDecl.unitEqDefEq? = none := by
        simp [VInductDecl.unitEqDefEq?, vEqDecl, VInductDecl.isUnitStruct]
      have hok0 : bud.okDefEq df us := by
        have hok' : (addInductBudget (InBound := InBound) bud vEqDecl okInd).okDefEq df us := hok
        simp only [addInductBudget, Option.mem_toList, hEtaNone, hProjNil, hUnitNone,
          List.not_mem_nil, hnotIota, hnotK, or_self, ↓reduceIte] at hok'
        exact hok'
      have hu := huses.2 df hdOld
      dsimp only; rw [tEval_hasConst_false H hu.1 hag, tEval_hasConst_false H hu.2.1 hag,
        tEval_hasConst_false H hu.2.2 hag]
      exact hM.defeqs_ok df us hdOld hl hok0
    · rw [vEqDecl_allDefEqs_td] at hmem
      have hmemIK : df ∈ vEqDecl.iotaDefEqs ∨ df ∈ vEqDecl.kDefEq?.toList := by
        rw [vEqDecl_iotaDefEqs_td, vEqDecl_kDefEq_td]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · exact Or.inl List.mem_cons_self
        · exact Or.inr (Option.mem_toList.mpr rfl)
      have hok' : (addInductBudget (InBound := InBound) bud vEqDecl okInd).okDefEq df us := hok
      dsimp only [addInductBudget] at hok'
      rw [ite_eq_left hmemIK] at hok'
      have he : InBound (us.getD 0 0) := by simpa [elimUnivOfRec, vEqDecl, List.getD] using hok'.2
      have hu : InBound (us.getD 1 0) := by
        have h1 := hokIB (us.drop 1) (by simpa [usIndOfRec, vEqDecl] using hok'.1)
        cases us with
        | nil => simp [eqIotaDfT, eqKDfT] at hmem hl; rcases hmem with rfl | rfl <;> cases hl
        | cons _ _ => simpa [List.getD] using h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · dsimp only [eqIotaDfT]
        have hMotEq : ∀ α a, H.mem α (tEffCar H (tU H (us.getD 1 0) hu)) → H.mem a (tEffCar H α) →
            (tPi H α fun b => tPi H (tApp H (tApp H (tApp H (eqVal (us.getD 1 0)) α) a) b) fun _ =>
              tU H (us.getD 0 0) he) =
            (tPi H α fun _ => tPi H (tProp H 0) fun _ => tU H (us.getD 0 0) he) :=
          fun α a hα ha => tPi_congr H fun b hb => by rw [hEqApp hu hα ha hb]
        have hEq :
            tLam H (tU H (us.getD 1 0) hu) (fun α => tLam H α fun a =>
              tLam H (tPi H α fun b =>
                  tPi H (tApp H (tApp H (tApp H (eqVal (us.getD 1 0)) α) a) b) fun _ =>
                    tU H (us.getD 0 0) he) fun mot =>
                tLam H (tApp H (tApp H mot a) (tApp H (tApp H H.empty α) a)) fun h0 =>
                  tApp H (tApp H (tApp H (tApp H (tApp H (tApp H
                    (recVal (us.getD 0 0) (us.getD 1 0)) α) a) mot) h0) a)
                    (tApp H (tApp H H.empty α) a)) =
            tLam H (tU H (us.getD 1 0) hu) (fun α => tLam H α fun a =>
              tLam H (tPi H α fun b =>
                  tPi H (tApp H (tApp H (tApp H (eqVal (us.getD 1 0)) α) a) b) fun _ =>
                    tU H (us.getD 0 0) he) fun mot =>
                tLam H (tApp H (tApp H mot a) (tApp H (tApp H H.empty α) a)) fun h0 => h0) :=
          tLam_congr H fun α hα => tLam_congr H fun a ha =>
            tLam_congr H fun mot hm => tLam_congr H fun h0 hh0 => by
              rw [hReflApp α a] at hh0 ⊢
              exact hRecEqSelf he hu α a mot h0 H.empty hα ha (hMotEq α a hα ha ▸ hm) hh0
                (by rw [tEffCar_tProp H 0]; exact H.mem_singleton.mpr rfl)
        have hMem : H.mem
            (tLam H (tU H (us.getD 1 0) hu) fun α => tLam H α fun a =>
              tLam H (tPi H α fun b =>
                  tPi H (tApp H (tApp H (tApp H (eqVal (us.getD 1 0)) α) a) b) fun _ =>
                    tU H (us.getD 0 0) he) fun mot =>
                tLam H (tApp H (tApp H mot a) (tApp H (tApp H H.empty α) a)) fun h0 => h0)
            (tEffCar H (tPi H (tU H (us.getD 1 0) hu) fun α => tPi H α fun a =>
              tPi H (tPi H α fun b =>
                  tPi H (tApp H (tApp H (tApp H (eqVal (us.getD 1 0)) α) a) b) fun _ =>
                    tU H (us.getD 0 0) he) fun mot =>
                tPi H (tApp H (tApp H mot a) (tApp H (tApp H H.empty α) a)) fun _ =>
                  tApp H (tApp H mot a) (tApp H (tApp H H.empty α) a))) :=
          tLam_mem_tPi H fun _ _ => tLam_mem_tPi H fun _ _ => tLam_mem_tPi H fun _ _ =>
            tLam_mem_tPi H fun _ hh0 => hh0
        simpa only [VExpr.apps, List.foldl_cons, List.foldl_nil, tEval, VLevel.eval,
          tSort_pos H he, tSort_pos H hu, hME, hMR, hMC, List.map_cons, List.map_nil,
          List.getD_cons_zero, List.getD_cons_succ] using ⟨hEq, hEq.symm ▸ hMem⟩
      · dsimp only [eqKDfT]
        have hMotEq : ∀ α a, H.mem α (tEffCar H (tU H (us.getD 1 0) hu)) → H.mem a (tEffCar H α) →
            (tPi H α fun b => tPi H (tApp H (tApp H (tApp H (eqVal (us.getD 1 0)) α) a) b) fun _ =>
              tU H (us.getD 0 0) he) =
            (tPi H α fun _ => tPi H (tProp H 0) fun _ => tU H (us.getD 0 0) he) :=
          fun α a hα ha => tPi_congr H fun b hb => by rw [hEqApp hu hα ha hb]
        have hEq :
            tLam H (tU H (us.getD 1 0) hu) (fun α => tLam H α fun a =>
              tLam H (tPi H α fun b =>
                  tPi H (tApp H (tApp H (tApp H (eqVal (us.getD 1 0)) α) a) b) fun _ =>
                    tU H (us.getD 0 0) he) fun mot =>
                tLam H (tApp H (tApp H mot a) (tApp H (tApp H H.empty α) a)) fun h0 =>
                  tLam H (tApp H (tApp H (tApp H (eqVal (us.getD 1 0)) α) a) a) fun e =>
                    tApp H (tApp H (tApp H (tApp H (tApp H (tApp H
                      (recVal (us.getD 0 0) (us.getD 1 0)) α) a) mot) h0) a) e) =
            tLam H (tU H (us.getD 1 0) hu) (fun α => tLam H α fun a =>
              tLam H (tPi H α fun b =>
                  tPi H (tApp H (tApp H (tApp H (eqVal (us.getD 1 0)) α) a) b) fun _ =>
                    tU H (us.getD 0 0) he) fun mot =>
                tLam H (tApp H (tApp H mot a) (tApp H (tApp H H.empty α) a)) fun h0 =>
                  tLam H (tApp H (tApp H (tApp H (eqVal (us.getD 1 0)) α) a) a) fun _ => h0) :=
          tLam_congr H fun α hα => tLam_congr H fun a ha =>
            tLam_congr H fun mot hm => tLam_congr H fun h0 hh0 => tLam_congr H fun e he' => by
              rw [hReflApp α a] at hh0
              rw [hEqApp hu hα ha ha] at he'
              exact hRecEqSelf he hu α a mot h0 e hα ha (hMotEq α a hα ha ▸ hm) hh0 he'
        have hMem : H.mem
            (tLam H (tU H (us.getD 1 0) hu) fun α => tLam H α fun a =>
              tLam H (tPi H α fun b =>
                  tPi H (tApp H (tApp H (tApp H (eqVal (us.getD 1 0)) α) a) b) fun _ =>
                    tU H (us.getD 0 0) he) fun mot =>
                tLam H (tApp H (tApp H mot a) (tApp H (tApp H H.empty α) a)) fun h0 =>
                  tLam H (tApp H (tApp H (tApp H (eqVal (us.getD 1 0)) α) a) a) fun _ => h0)
            (tEffCar H (tPi H (tU H (us.getD 1 0) hu) fun α => tPi H α fun a =>
              tPi H (tPi H α fun b =>
                  tPi H (tApp H (tApp H (tApp H (eqVal (us.getD 1 0)) α) a) b) fun _ =>
                    tU H (us.getD 0 0) he) fun mot =>
                tPi H (tApp H (tApp H mot a) (tApp H (tApp H H.empty α) a)) fun _ =>
                  tPi H (tApp H (tApp H (tApp H (eqVal (us.getD 1 0)) α) a) a) fun e =>
                    tApp H (tApp H mot a) e)) :=
          tLam_mem_tPi H fun α hα => tLam_mem_tPi H fun a ha => tLam_mem_tPi H fun mot _ =>
            tLam_mem_tPi H fun h0 hh0 => tLam_mem_tPi H fun e he' => by
              rw [hEqApp hu hα ha ha, tEffCar_tProp H 0, H.mem_singleton] at he'; subst he'
              rwa [hReflApp α a] at hh0
        simpa only [VExpr.apps, List.foldl_cons, List.foldl_nil, tEval, VLevel.eval,
          tSort_pos H he, tSort_pos H hu, hME, hMR, hMC, List.map_cons, List.map_nil,
          List.getD_cons_zero, List.getD_cons_succ] using ⟨hEq, hEq.symm ▸ hMem⟩

/-- Add `Quot` (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` + BOTH computation rules!) to ANY
`TEnvModel`! -/
theorem tEnvModel_addQuot {bud bud' : VBudget} {env : Spec.VEnv} {M : VName → List Nat → H.Val}
    (huses : EnvUsesOnlyDeclared env) (hM : TEnvModel H bud env M) (hp : QuotPrecond env)
    (hbudC : ∀ c us, c ≠ vNameQuot → c ≠ vNameQuotMk → c ≠ vNameQuotLift → c ≠ vNameQuotInd →
      bud'.okConst c us → bud.okConst c us)
    (hbudD : ∀ df us, df ≠ vQuotLiftDefEq → df ≠ vQuotIndDefEq →
      bud'.okDefEq df us → bud.okDefEq df us)
    (hbudQ : ∀ u, (bud'.okConst vNameQuot [u] ∨ bud'.okConst vNameQuotMk [u] ∨
      bud'.okConst vNameQuotInd [u] ∨ bud'.okDefEq vQuotIndDefEq [u]) → InBound u)
    (hbudL : ∀ u w, (bud'.okConst vNameQuotLift [u, w] ∨
      bud'.okDefEq vQuotLiftDefEq [u, w]) → InBound u ∧ InBound w) :
    ∃ M', TEnvModel H bud' env.addQuot M' ∧
      (∀ c us, (env.constants c).isNone = false → M' c us = M c us) := by
  let qTy (α : H.Val) : H.Val :=
    @ite _ (tEffIsProp H α) (Classical.propDecidable _) (tUnit H)
      (tType H false 0 (tEffCar H α) (tEffPt H α))
  let qMk (α a : H.Val) : H.Val :=
    @ite _ (tEffIsProp H α) (Classical.propDecidable _) (tDefault H) a
  let qVal (u : Nat) : H.Val :=
    @dite _ (InBound u) (Classical.propDecidable _)
      (fun hu =>
        tLam H (tU H u hu) fun α =>
          tLam H (tPi H α fun _ => tPi H α fun _ => tU H 0 H.inBound_zero) fun _ => qTy α)
      (fun _ => tDefault H)
  let mkVal (u : Nat) : H.Val :=
    @dite _ (InBound u) (Classical.propDecidable _)
      (fun hu =>
        tLam H (tU H u hu) fun α =>
          tLam H (tPi H α fun _ => tPi H α fun _ => tU H 0 H.inBound_zero) fun _ =>
            tLam H α fun a => qMk α a)
      (fun _ => tDefault H)
  let liftVal (u w : Nat) : H.Val :=
    @dite _ (InBound u ∧ InBound w) (Classical.propDecidable _)
      (fun h =>
        tLam H (tU H u h.1) fun α =>
          tLam H (tPi H α fun _ => tPi H α fun _ => tU H 0 H.inBound_zero) fun r =>
            tLam H (tU H w h.2) fun β =>
              tLam H (tPi H α fun _ => β) fun f =>
                tLam H (tPi H α fun a => tPi H α fun b =>
                    tPi H (tApp H (tApp H r a) b) fun _ =>
                      tApp H (tApp H (tApp H (M vNameEq [w]) β) (tApp H f a)) (tApp H f b))
                  fun _ =>
                    tLam H (qTy α) fun q =>
                      tApp H f (@ite _ (tEffIsProp H α) (Classical.propDecidable _) H.empty q))
      (fun _ => tDefault H)
  let M' : VName → List Nat → H.Val := fun c us =>
    if c = vNameQuot then qVal (us.getD 0 0)
    else if c = vNameQuotMk then mkVal (us.getD 0 0)
    else if c = vNameQuotLift then liftVal (us.getD 0 0) (us.getD 1 0)
    else if c = vNameQuotInd then H.empty
    else M c us
  have hne12 : vNameQuot ≠ vNameQuotMk := VName.mkStr1_ne_mkStr2 "Quot" "Quot" "mk"
  have hne13 : vNameQuot ≠ vNameQuotLift := VName.mkStr1_ne_mkStr2 "Quot" "Quot" "lift"
  have hne14 : vNameQuot ≠ vNameQuotInd := VName.mkStr1_ne_mkStr2 "Quot" "Quot" "ind"
  have hne23 : vNameQuotMk ≠ vNameQuotLift := VName.mkStr2_ne_of_snd_ne (by decide)
  have hne24 : vNameQuotMk ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
  have hne34 : vNameQuotLift ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
  have hag : ∀ c us, (env.constants c).isNone = false → M' c us = M c us := fun c us hc => by
    have h1 : c ≠ vNameQuot := fun h => by rw [h, hp.2.2.1] at hc; cases hc
    have h2 : c ≠ vNameQuotMk := fun h => by rw [h, hp.2.2.2.1] at hc; cases hc
    have h3 : c ≠ vNameQuotLift := fun h => by rw [h, hp.2.2.2.2.1] at hc; cases hc
    have h4 : c ≠ vNameQuotInd := fun h => by rw [h, hp.2.2.2.2.2] at hc; cases hc
    simp [M', h1, h2, h3, h4]
  have hMQ : ∀ us, M' vNameQuot us = qVal (us.getD 0 0) := fun _ => by simp [M']
  have hMM : ∀ us, M' vNameQuotMk us = mkVal (us.getD 0 0) := fun _ => by simp [M', hne12.symm]
  have hML : ∀ us, M' vNameQuotLift us = liftVal (us.getD 0 0) (us.getD 1 0) := fun _ => by
    simp [M', hne13.symm, hne23.symm]
  have hMI : ∀ us, M' vNameQuotInd us = H.empty := fun _ => by
    simp [M', hne14.symm, hne24.symm, hne34.symm]
  have hMEq : ∀ us, M' vNameEq us = M vNameEq us := fun us => hag vNameEq us (by simp [hp.1])
  have hQTyIs : ∀ α, IsTType H (qTy α) := fun α => by
    dsimp only [qTy]; split
    · exact isTType_tUnit H
    · exact ⟨false, 0, tEffCar H α, tEffPt H α, rfl, tEffPt_mem H α,
        fun h => Bool.noConfusion h, fun _ => not_mem_empty_tEffCar H ‹_›⟩
  have hQTyCar : ∀ α, tEffCar H (qTy α) =
      @ite _ (tEffIsProp H α) (Classical.propDecidable _)
        (H.singleton (tDefault H)) (tEffCar H α) :=
      fun α => by
    dsimp only [qTy]; by_cases h : tEffIsProp H α
    · rw [ite_eq_left h, ite_eq_left h, tEffCar_tUnit H]
    · rw [ite_eq_right h, ite_eq_right h, tEffCar_tType H]
      exact ⟨false, 0, tEffCar H α, tEffPt H α, rfl, tEffPt_mem H α,
        fun h0 => Bool.noConfusion h0, fun _ => not_mem_empty_tEffCar H h⟩
  have hQTyMem : ∀ {u : Nat} (hu : InBound u) (hm : InBound (max 1 u)) {α : H.Val},
      H.mem α (tEffCar H (tU H u hu)) → H.mem (qTy α) (tEffCar H (tU H (max 1 u) hm)) := by
    intro u hu hm α hα
    rw [tEffCar_tU H (max 1 u) hm]
    have hge1 : 1 ≤ max 1 u := Nat.le_max_left 1 u
    rw [tUCar_of_pos H hge1 hm]
    dsimp only [qTy]; by_cases hpα : tEffIsProp H α
    · rw [ite_eq_left hpα]; rw [← tUCar_of_pos H hge1 hm]; exact tUnit_mem_tUCar H hge1 hm
    · rw [ite_eq_right hpα]
      cases u with
      | zero =>
        rw [tEffCar_tU H 0 hu] at hα
        obtain ⟨d, rfl⟩ := (mem_tPropSet_iff H).mp hα
        exact False.elim (hpα ⟨isTType_tProp H d, (tIsProp_tType H true d _ _).mpr rfl⟩)
      | succ u' =>
        rw [tEffCar_tU H (u' + 1) hu] at hα
        obtain ⟨_, hdt, _, hcarU⟩ := H.mem_sep.mp hα
        have hcarM : H.mem (tEffCar H α) (H.U (max 1 (u' + 1)) hge1 hm) := by
          unfold tEffCar; rw [ite_eq_left hdt]
          exact H.U_mono (by omega) (Nat.le_max_right 1 _) hu hm hcarU
        have hGm := H.groth_U (max 1 (u' + 1)) hge1 hm
        have hptM : H.mem (tEffPt H α) (H.U (max 1 (u' + 1)) hge1 hm) :=
          hGm.1 _ _ (tEffPt_mem H α) hcarM
        have htMem : H.mem (tType H false 0 (tEffCar H α) (tEffPt H α))
            (H.U (max 1 (u' + 1)) hge1 hm) :=
          hGm.pair_mem hGm.2.1 (hGm.pair_mem (hGm.natVal_mem 0)
            (hGm.pair_mem (hGm.pair_mem (hGm.natVal_mem 0) (hGm.natVal_mem 0))
              (hGm.pair_mem hcarM hptM)))
        exact H.mem_sep.mpr ⟨htMem,
          ⟨false, 0, tEffCar H α, tEffPt H α, rfl, tEffPt_mem H α,
            fun h => Bool.noConfusion h, fun _ => not_mem_empty_tEffCar H hpα⟩,
          (fun h => Bool.noConfusion ((tIsProp_tType H false 0 _ _).mp h)),
          (by rw [tCar_tType]; exact hcarM)⟩
  have hQApp : ∀ {u : Nat} (hu : InBound u) {α r : H.Val},
      H.mem α (tEffCar H (tU H u hu)) →
      H.mem r (tEffCar H (tPi H α fun _ => tPi H α fun _ => tU H 0 H.inBound_zero)) →
      tApp H (tApp H (qVal u) α) r = qTy α := fun {u} hu {α r} hα hr => by
    dsimp only [qVal]; rw [dite_eq_left hu, tApp_tLam H hα, tApp_tLam H hr]
  have hMkApp : ∀ {u : Nat} (hu : InBound u) {α r a : H.Val},
      H.mem α (tEffCar H (tU H u hu)) →
      H.mem r (tEffCar H (tPi H α fun _ => tPi H α fun _ => tU H 0 H.inBound_zero)) →
      H.mem a (tEffCar H α) →
      tApp H (tApp H (tApp H (mkVal u) α) r) a = qMk α a := fun {u} hu {α r a} hα hr ha => by
    dsimp only [mkVal]; rw [dite_eq_left hu, tApp_tLam H hα, tApp_tLam H hr, tApp_tLam H ha]
  have hMkMem : ∀ {α a : H.Val}, H.mem a (tEffCar H α) → H.mem (qMk α a) (tEffCar H (qTy α)) := by
    intro α a ha; rw [hQTyCar α]; dsimp only [qMk]
    by_cases h : tEffIsProp H α
    · rw [ite_eq_left h, ite_eq_left h]; exact H.mem_singleton.mpr rfl
    · rw [ite_eq_right h, ite_eq_right h]; exact ha
  have hLiftMem : ∀ {u w : Nat} (hu : InBound u) (hw : InBound w),
      H.mem (liftVal u w)
        (tEffCar H (tPi H (tU H u hu) fun α =>
          tPi H (tPi H α fun _ => tPi H α fun _ => tU H 0 H.inBound_zero) fun r =>
            tPi H (tU H w hw) fun β =>
              tPi H (tPi H α fun _ => β) fun f =>
                tPi H (tPi H α fun a => tPi H α fun b =>
                    tPi H (tApp H (tApp H r a) b) fun _ =>
                      tApp H (tApp H (tApp H (M vNameEq [w]) β) (tApp H f a)) (tApp H f b))
                  fun _ =>
                    tPi H (tApp H (tApp H (qVal u) α) r) fun _ => β)) := by
    intro u w hu hw
    have hPiE :
        (tPi H (tU H u hu) fun α =>
          tPi H (tPi H α fun _ => tPi H α fun _ => tU H 0 H.inBound_zero) fun r =>
            tPi H (tU H w hw) fun β =>
              tPi H (tPi H α fun _ => β) fun f =>
                tPi H (tPi H α fun a => tPi H α fun b =>
                    tPi H (tApp H (tApp H r a) b) fun _ =>
                      tApp H (tApp H (tApp H (M vNameEq [w]) β) (tApp H f a)) (tApp H f b))
                  fun _ =>
                    tPi H (tApp H (tApp H (qVal u) α) r) fun _ => β) =
        (tPi H (tU H u hu) fun α =>
          tPi H (tPi H α fun _ => tPi H α fun _ => tU H 0 H.inBound_zero) fun r =>
            tPi H (tU H w hw) fun β =>
              tPi H (tPi H α fun _ => β) fun f =>
                tPi H (tPi H α fun a => tPi H α fun b =>
                    tPi H (tApp H (tApp H r a) b) fun _ =>
                      tApp H (tApp H (tApp H (M vNameEq [w]) β) (tApp H f a)) (tApp H f b))
                  fun _ =>
                    tPi H (qTy α) fun _ => β) :=
      tPi_congr H fun α hα => tPi_congr H fun r hr => tPi_congr H fun _ _ =>
        tPi_congr H fun _ _ => tPi_congr H fun _ _ => by rw [hQApp hu hα hr]
    rw [hPiE]; dsimp only [liftVal]; rw [dite_eq_left ⟨hu, hw⟩]
    refine tLam_mem_tPi H fun α _ => tLam_mem_tPi H fun r _ => tLam_mem_tPi H fun β _ =>
      tLam_mem_tPi H fun f hf => tLam_mem_tPi H fun _ _ => tLam_mem_tPi H fun q hq => ?_
    rw [hQTyCar α] at hq
    by_cases hpα : tEffIsProp H α
    · rw [ite_eq_left hpα]
      exact tApp_mem_tPi H hf
        (by rw [(tEffCar_of_tEffIsProp H hpα).1]; exact H.mem_singleton.mpr rfl)
    · rw [ite_eq_right hpα] at hq ⊢; exact tApp_mem_tPi H hf hq
  refine ⟨M', ⟨fun c ci us hc hl hok => ?_, fun df us hd hl hok => ?_⟩, hag⟩
  · simp only [Spec.VEnv.addQuot, Spec.VEnv.addDefEqList, Spec.VEnv.addConstRaw] at hc
    by_cases h4 : c = vNameQuotInd
    · subst h4; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
      cases us with
      | nil => cases hl
      | cons u rs =>
        have hr := List.eq_nil_of_length_eq_zero (Nat.succ.inj hl); subst hr
        have hu : InBound u := hbudQ u (Or.inr (Or.inr (Or.inl hok)))
        rw [hMI]
        simp only [vQuotIndType, vQuotRelTy, VExpr.apps, List.foldl_cons, List.foldl_nil,
          tEval, VLevel.eval, tSort_pos H hu, tSort_pos H H.inBound_zero, hMQ, hMM,
          List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
        have hlam0 : tLam H (tU H u hu) (fun α =>
            tLam H (tPi H α fun _ => tPi H α fun _ => tU H 0 H.inBound_zero) fun r =>
              tLam H (tPi H (tApp H (tApp H (qVal u) α) r) fun _ => tU H 0 H.inBound_zero) fun β =>
                tLam H (tPi H α fun a => tApp H β (tApp H (tApp H (tApp H (mkVal u) α) r) a))
                  fun _ => tLam H (tApp H (tApp H (qVal u) α) r) fun _ => H.empty) = H.empty := by
          have h0 : ∀ S, tLam H S (fun _ => H.empty) = H.empty := fun S => by
            unfold tLam; rw [ite_eq_left (fun _ _ => rfl)]
          simp only [h0]
        rw [← hlam0]
        refine tLam_mem_tPi H fun α _ => tLam_mem_tPi H fun r _ => tLam_mem_tPi H fun β hβ =>
          tLam_mem_tPi H fun _ _ => tLam_mem_tPi H fun q hq => ?_
        have hβq := tApp_mem_tPi H hβ hq
        rw [tEffCar_tU H 0 H.inBound_zero] at hβq
        obtain ⟨d, hd⟩ := (mem_tPropSet_iff H).mp hβq
        rw [hd, tEffCar_tProp H d]; exact H.mem_singleton.mpr rfl
    · simp only [h4, ↓reduceIte] at hc
      by_cases h3 : c = vNameQuotLift
      · subst h3; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
        cases us with
        | nil => cases hl
        | cons u rs1 =>
          cases rs1 with
          | nil => cases hl
          | cons w rs2 =>
            have hr := List.eq_nil_of_length_eq_zero (Nat.succ.inj (Nat.succ.inj hl)); subst hr
            obtain ⟨hu, hw⟩ := hbudL u w (Or.inl hok)
            rw [hML]
            simpa only [vQuotLiftType, vQuotRelTy, vQuotLiftSanity, VExpr.apps,
              List.foldl_cons, List.foldl_nil, tEval, VLevel.eval, tSort_pos H hu, tSort_pos H hw,
              tSort_pos H H.inBound_zero, hMQ, hMEq, List.map_cons, List.map_nil,
              List.getD_cons_zero, List.getD_cons_succ] using hLiftMem hu hw
      · simp only [h3, ↓reduceIte] at hc
        by_cases h2 : c = vNameQuotMk
        · subst h2; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
          cases us with
          | nil => cases hl
          | cons u rs =>
            have hr := List.eq_nil_of_length_eq_zero (Nat.succ.inj hl); subst hr
            have hu : InBound u := hbudQ u (Or.inr (Or.inl hok))
            rw [hMM]
            simp only [vQuotMkType, vQuotRelTy, VExpr.apps, List.foldl_cons, List.foldl_nil,
              tEval, VLevel.eval, tSort_pos H hu, tSort_pos H H.inBound_zero, hMQ,
              List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
            dsimp only [mkVal]; rw [dite_eq_left hu]
            exact tLam_mem_tPi H fun α hα => tLam_mem_tPi H fun r hr =>
              tLam_mem_tPi H fun a ha => by rw [hQApp hu hα hr]; exact hMkMem ha
        · simp only [h2, ↓reduceIte] at hc
          by_cases h1 : c = vNameQuot
          · subst h1; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
            cases us with
            | nil => cases hl
            | cons u rs =>
              have hr := List.eq_nil_of_length_eq_zero (Nat.succ.inj hl); subst hr
              have hu : InBound u := hbudQ u (Or.inl hok)
              have hm : InBound (max 1 u) := by
                by_cases hle : 1 ≤ u
                · rw [Nat.max_eq_right hle]; exact hu
                · rw [Nat.max_eq_left (by omega)]; exact H.inBound_one
              rw [hMQ]
              simp only [vQuotType, vQuotRelTy, tEval, VLevel.eval, tSort_pos H hu,
                tSort_pos H H.inBound_zero, List.getD_cons_zero, List.getD_cons_succ]
              rw [tSort_pos H hm]
              dsimp only [qVal]; rw [dite_eq_left hu]
              exact tLam_mem_tPi H fun α hα => tLam_mem_tPi H fun _ _ => hQTyMem hu hm hα
          · simp only [h1, ↓reduceIte] at hc
            rw [hag c us (by simp [hc]), tEval_hasConst_false H (huses.1 c ci hc) hag]
            exact hM.consts_ok c ci us hc hl (hbudC c us h1 h2 h3 h4 hok)
  · rcases hd with hdOld | hmem
    · have hne1 : df ≠ vQuotLiftDefEq := fun h => by
        subst h; have h1 := (huses.2 _ hdOld).1
        simp [vQuotLiftDefEq, VExpr.lams, VExpr.apps, VExpr.hasConst, hp.2.2.2.2.1] at h1
      have hne2 : df ≠ vQuotIndDefEq := fun h => by
        subst h; have h1 := (huses.2 _ hdOld).1
        simp [vQuotIndDefEq, VExpr.lams, VExpr.apps, VExpr.hasConst, hp.2.2.2.2.2] at h1
      have hu := huses.2 df hdOld
      dsimp only; rw [tEval_hasConst_false H hu.1 hag, tEval_hasConst_false H hu.2.1 hag,
        tEval_hasConst_false H hu.2.2 hag]
      exact hM.defeqs_ok df us hdOld hl (hbudD df us hne1 hne2 hok)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · cases us with
        | nil => cases hl
        | cons u rs1 =>
          cases rs1 with
          | nil => cases hl
          | cons w rs2 =>
            have hr := List.eq_nil_of_length_eq_zero (Nat.succ.inj (Nat.succ.inj hl)); subst hr
            obtain ⟨hu, hw⟩ := hbudL u w (Or.inr hok)
            have hEq :
                tLam H (tU H u hu) (fun α =>
                  tLam H (tPi H α fun _ => tPi H α fun _ => tU H 0 H.inBound_zero) fun r =>
                    tLam H (tU H w hw) fun β => tLam H (tPi H α fun _ => β) fun f =>
                      tLam H (tPi H α fun a => tPi H α fun b =>
                          tPi H (tApp H (tApp H r a) b) fun _ =>
                            tApp H (tApp H (tApp H (M vNameEq [w]) β) (tApp H f a)) (tApp H f b))
                        fun h0 => tLam H α fun a =>
                          tApp H (tApp H (tApp H (tApp H (tApp H (tApp H (liftVal u w) α) r) β) f)
                            h0) (tApp H (tApp H (tApp H (mkVal u) α) r) a)) =
                tLam H (tU H u hu) (fun α =>
                  tLam H (tPi H α fun _ => tPi H α fun _ => tU H 0 H.inBound_zero) fun r =>
                    tLam H (tU H w hw) fun β => tLam H (tPi H α fun _ => β) fun f =>
                      tLam H (tPi H α fun a => tPi H α fun b =>
                          tPi H (tApp H (tApp H r a) b) fun _ =>
                            tApp H (tApp H (tApp H (M vNameEq [w]) β) (tApp H f a)) (tApp H f b))
                        fun _ => tLam H α fun a => tApp H f a) := by
              refine tLam_congr H fun α hα => tLam_congr H fun r hr => tLam_congr H fun β hβ =>
                tLam_congr H fun f hf => tLam_congr H fun h0 hh0 => tLam_congr H fun a ha => ?_
              rw [hMkApp hu hα hr ha]
              dsimp only [liftVal]; rw [dite_eq_left ⟨hu, hw⟩,
                tApp_tLam H hα, tApp_tLam H hr, tApp_tLam H hβ, tApp_tLam H hf, tApp_tLam H hh0,
                tApp_tLam H (hMkMem ha)]
              dsimp only [qMk]
              by_cases hpα : tEffIsProp H α
              · rw [ite_eq_left hpα]
                have haE : a = H.empty := H.mem_singleton.mp ((tEffCar_of_tEffIsProp H hpα).1 ▸ ha)
                rw [haE]
              · rw [ite_eq_right hpα, ite_eq_right hpα]
            have hMem : H.mem
                (tLam H (tU H u hu) fun α =>
                  tLam H (tPi H α fun _ => tPi H α fun _ => tU H 0 H.inBound_zero) fun r =>
                    tLam H (tU H w hw) fun β => tLam H (tPi H α fun _ => β) fun f =>
                      tLam H (tPi H α fun a => tPi H α fun b =>
                          tPi H (tApp H (tApp H r a) b) fun _ =>
                            tApp H (tApp H (tApp H (M vNameEq [w]) β) (tApp H f a)) (tApp H f b))
                        fun _ => tLam H α fun a => tApp H f a)
                (tEffCar H (tPi H (tU H u hu) fun α =>
                  tPi H (tPi H α fun _ => tPi H α fun _ => tU H 0 H.inBound_zero) fun r =>
                    tPi H (tU H w hw) fun β => tPi H (tPi H α fun _ => β) fun f =>
                      tPi H (tPi H α fun a => tPi H α fun b =>
                          tPi H (tApp H (tApp H r a) b) fun _ =>
                            tApp H (tApp H (tApp H (M vNameEq [w]) β) (tApp H f a)) (tApp H f b))
                        fun _ => tPi H α fun _ => β)) :=
              tLam_mem_tPi H fun _ _ => tLam_mem_tPi H fun _ _ => tLam_mem_tPi H fun _ _ =>
                tLam_mem_tPi H fun _ hf => tLam_mem_tPi H fun _ _ => tLam_mem_tPi H fun _ ha =>
                  tApp_mem_tPi H hf ha
            simpa only [vQuotLiftDefEq, vQuotRelTy, vQuotLiftSanity, VExpr.lams, VExpr.foralls,
              VExpr.apps, List.foldr_cons, List.foldr_nil, List.foldl_cons, List.foldl_nil,
              tEval, VLevel.eval, tSort_pos H hu, tSort_pos H hw, tSort_pos H H.inBound_zero,
              hML, hMM, hMEq, List.map_cons, List.map_nil, List.getD_cons_zero,
              List.getD_cons_succ] using ⟨hEq, hEq.symm ▸ hMem⟩
      · cases us with
        | nil => cases hl
        | cons u rs =>
          have hr := List.eq_nil_of_length_eq_zero (Nat.succ.inj hl); subst hr
          have hu : InBound u := hbudQ u (Or.inr (Or.inr (Or.inr hok)))
          have hEq :
              tLam H (tU H u hu) (fun α =>
                tLam H (tPi H α fun _ => tPi H α fun _ => tU H 0 H.inBound_zero) fun r =>
                  tLam H (tPi H (tApp H (tApp H (qVal u) α) r) fun _ => tU H 0 H.inBound_zero)
                    fun β =>
                      tLam H (tPi H α fun a =>
                          tApp H β (tApp H (tApp H (tApp H (mkVal u) α) r) a)) fun h0 =>
                        tLam H α fun a =>
                          tApp H (tApp H (tApp H (tApp H (tApp H H.empty α) r) β) h0)
                            (tApp H (tApp H (tApp H (mkVal u) α) r) a)) =
              tLam H (tU H u hu) (fun α =>
                tLam H (tPi H α fun _ => tPi H α fun _ => tU H 0 H.inBound_zero) fun r =>
                  tLam H (tPi H (tApp H (tApp H (qVal u) α) r) fun _ => tU H 0 H.inBound_zero)
                    fun β =>
                      tLam H (tPi H α fun a =>
                          tApp H β (tApp H (tApp H (tApp H (mkVal u) α) r) a)) fun h0 =>
                        tLam H α fun a => tApp H h0 a) := by
            refine tLam_congr H fun α hα => tLam_congr H fun r hr => tLam_congr H fun β hβ =>
              tLam_congr H fun h0 hh0 => tLam_congr H fun a ha => ?_
            have hL0 : tApp H (tApp H (tApp H (tApp H (tApp H H.empty α) r) β) h0)
                (tApp H (tApp H (tApp H (mkVal u) α) r) a) = H.empty := by simp [tApp]
            have hR0 : tApp H h0 a = H.empty := by
              have hm := tApp_mem_tPi H hh0 ha
              have hqM : H.mem (tApp H (tApp H (tApp H (mkVal u) α) r) a)
                  (tEffCar H (tApp H (tApp H (qVal u) α) r)) := by
                rw [hQApp hu hα hr, hMkApp hu hα hr ha]; exact hMkMem ha
              have hβM := tApp_mem_tPi H hβ hqM
              rw [tEffCar_tU H 0 H.inBound_zero] at hβM
              obtain ⟨d, hd⟩ := (mem_tPropSet_iff H).mp hβM
              rw [hd, tEffCar_tProp H d, H.mem_singleton] at hm; exact hm
            exact hL0.trans hR0.symm
          have hMem : H.mem
              (tLam H (tU H u hu) fun α =>
                tLam H (tPi H α fun _ => tPi H α fun _ => tU H 0 H.inBound_zero) fun r =>
                  tLam H (tPi H (tApp H (tApp H (qVal u) α) r) fun _ => tU H 0 H.inBound_zero)
                    fun β =>
                      tLam H (tPi H α fun a =>
                          tApp H β (tApp H (tApp H (tApp H (mkVal u) α) r) a)) fun h0 =>
                        tLam H α fun a => tApp H h0 a)
              (tEffCar H (tPi H (tU H u hu) fun α =>
                tPi H (tPi H α fun _ => tPi H α fun _ => tU H 0 H.inBound_zero) fun r =>
                  tPi H (tPi H (tApp H (tApp H (qVal u) α) r) fun _ => tU H 0 H.inBound_zero)
                    fun β =>
                      tPi H (tPi H α fun a =>
                          tApp H β (tApp H (tApp H (tApp H (mkVal u) α) r) a)) fun _ =>
                        tPi H α fun a =>
                          tApp H β (tApp H (tApp H (tApp H (mkVal u) α) r) a))) :=
            tLam_mem_tPi H fun _ _ => tLam_mem_tPi H fun _ _ => tLam_mem_tPi H fun _ _ =>
              tLam_mem_tPi H fun _ hh0 => tLam_mem_tPi H fun _ ha => tApp_mem_tPi H hh0 ha
          simpa only [vQuotIndDefEq, vQuotRelTy, VExpr.lams, VExpr.foralls, VExpr.apps,
            List.foldr_cons, List.foldr_nil, List.foldl_cons, List.foldl_nil,
            tEval, VLevel.eval, tSort_pos H hu, tSort_pos H H.inBound_zero,
            hMI, hMQ, hMM, List.map_cons, List.map_nil, List.getD_cons_zero,
            List.getD_cons_succ] using ⟨hEq, hEq.symm ▸ hMem⟩

private noncomputable def tNatRecStep (cz cs : H.Val) : Nat → H.Val
  | 0 => cz
  | k + 1 => tApp H (tApp H cs (tData H (H.natVal k))) (tNatRecStep cz cs k)

private def natSuccMinorTyT : VExpr :=
  .forallE (.const vNameNat [])
    (.forallE (.app (.bvar 2) (.bvar 0))
      (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))))

private def natRecTyT : VExpr :=
  .forallE (.forallE (.const vNameNat []) (.sort (.param 0)))
    (.forallE (.app (.bvar 0) (.const vNameNatZero []))
      (.forallE natSuccMinorTyT
        (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0)))))

private def natIotaZeroDfT : VDefEq :=
  ⟨1,
    .lam (.forallE (.const vNameNat []) (.sort (.param 0)))
      (.lam (.app (.bvar 0) (.const vNameNatZero []))
        (.lam natSuccMinorTyT
          (.app (.app (.app (.app (.const vNameNat.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
            (.bvar 0)) (.const vNameNatZero [])))),
    .lam (.forallE (.const vNameNat []) (.sort (.param 0)))
      (.lam (.app (.bvar 0) (.const vNameNatZero []))
        (.lam natSuccMinorTyT (.bvar 1))),
    .forallE (.forallE (.const vNameNat []) (.sort (.param 0)))
      (.forallE (.app (.bvar 0) (.const vNameNatZero []))
        (.forallE natSuccMinorTyT (.app (.bvar 2) (.const vNameNatZero []))))⟩

private def natIotaSuccDfT : VDefEq :=
  ⟨1,
    .lam (.forallE (.const vNameNat []) (.sort (.param 0)))
      (.lam (.app (.bvar 0) (.const vNameNatZero []))
        (.lam natSuccMinorTyT
          (.lam (.const vNameNat [])
            (.app (.app (.app (.app (.const vNameNat.mkRec [.param 0]) (.bvar 3)) (.bvar 2))
              (.bvar 1)) (.app (.const vNameNatSucc []) (.bvar 0)))))),
    .lam (.forallE (.const vNameNat []) (.sort (.param 0)))
      (.lam (.app (.bvar 0) (.const vNameNatZero []))
        (.lam natSuccMinorTyT
          (.lam (.const vNameNat [])
            (.app (.app (.bvar 1) (.bvar 0))
              (.app (.app (.app (.app (.const vNameNat.mkRec [.param 0]) (.bvar 3)) (.bvar 2))
                (.bvar 1)) (.bvar 0)))))),
    .forallE (.forallE (.const vNameNat []) (.sort (.param 0)))
      (.forallE (.app (.bvar 0) (.const vNameNatZero []))
        (.forallE natSuccMinorTyT
          (.forallE (.const vNameNat [])
            (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0))))))⟩

private def natZeroCtorT : VInductCtor :=
  { name := vNameNatZero, fields := [], fieldSorts := [], indices := [] }

private def natSuccCtorT : VInductCtor :=
  { name := vNameNatSucc, fields := [.const vNameNat []],
    fieldSorts := [.succ .zero], indices := [] }

private def natItT : VInductType :=
  { name := vNameNat, indices := [], ctors := [natZeroCtorT, natSuccCtorT] }

private theorem vNatDecl_recFields_succ_td :
    vNatDecl.recFieldsOf natSuccCtorT = [(0, [], 0, [])] := by
  simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc,
    VInductDecl.indNames, VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
    VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
    VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.hasConst,
    VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vNatDecl, natSuccCtorT]

private theorem vNatDecl_isRec_td : vNatDecl.isRec = true := by
  simp [VInductDecl.isRec, VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst, vNatDecl]

private theorem vNatDecl_minorBase_succ_td :
    vNatDecl.minorBase 0 natSuccCtorT =
      .forallE (.const vNameNat [])
        (.forallE (.app (.bvar 1) (.bvar 0))
          (.app (.bvar 2) (.app (.const vNameNatSucc []) (.bvar 1)))) := by
  unfold VInductDecl.minorBase; rw [vNatDecl_recFields_succ_td]; rfl

private theorem vNatDecl_minorTele_td :
    vNatDecl.minorTele =
      [vNatDecl.minorBase 0 natZeroCtorT, (vNatDecl.minorBase 0 natSuccCtorT).liftN 1 0] := rfl

private theorem vNatDecl_recTypeExpr_td : vNatDecl.recTypeExpr 0 natItT = natRecTyT := by
  unfold VInductDecl.recTypeExpr; rw [vNatDecl_minorTele_td, vNatDecl_minorBase_succ_td]; rfl

private theorem vNatDecl_constants_td (env : Spec.VEnv) (c : VName) :
    (vNatDecl.addInduct env).constants c =
      if c = vNameNat.mkRec then some ⟨1, natRecTyT⟩
      else if c = vNameNatSucc then some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩
      else if c = vNameNatZero then some ⟨0, .const vNameNat []⟩
      else if c = vNameNat then some ⟨0, .sort (.succ .zero)⟩
      else env.constants c := by
  change (if c = vNameNat.mkRec then some ⟨1, vNatDecl.recTypeExpr 0 natItT⟩
      else if c = vNameNatSucc then some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩
      else if c = vNameNatZero then some ⟨0, .const vNameNat []⟩
      else if c = vNameNat then some ⟨0, .sort (.succ .zero)⟩
      else env.constants c) = _
  rw [vNatDecl_recTypeExpr_td]

private theorem vNatDecl_iotaDefEqs_td :
    vNatDecl.iotaDefEqs = [natIotaZeroDfT, natIotaSuccDfT] := by
  have hIota : vNatDecl.iotaDefEqs =
      [vNatDecl.mkIotaDefEq 0 0 natItT natZeroCtorT,
       vNatDecl.mkIotaDefEq 0 1 natItT natSuccCtorT] := rfl
  rw [hIota]; unfold VInductDecl.mkIotaDefEq
  rw [vNatDecl_minorTele_td, vNatDecl_minorBase_succ_td, vNatDecl_recFields_succ_td]; rfl

private theorem vNatDecl_allDefEqs_td :
    vNatDecl.allDefEqs = [natIotaZeroDfT, natIotaSuccDfT] := by
  have hNonRec : vNatDecl.isNonRecStruct = false := by
    simp [VInductDecl.isNonRecStruct, vNatDecl_isRec_td]
  have hUnit : vNatDecl.isUnitStruct = false := by
    simp [VInductDecl.isUnitStruct, vNatDecl_isRec_td]
  have hK : vNatDecl.kDefEq? = none := rfl
  rw [VInductDecl.allDefEqs, vNatDecl_iotaDefEqs_td, hK]
  simp [VInductDecl.structEtaDefEq?, VInductDecl.projRedDefEqs,
    VInductDecl.unitEqDefEq?, hNonRec, hUnit]

/-- Add `vNatDecl` (`Nat`, `Nat.zero`, `Nat.succ`, `Nat.rec` + both iota rules!) to ANY `TEnvModel`
with tag-1 values `{tData (H.natVal n) | n : Nat}`! -/
theorem tEnvModel_addNat {bud : VBudget} {env : Spec.VEnv} {M : VName → List Nat → H.Val}
    (huses : EnvUsesOnlyDeclared env) (hM : TEnvModel H bud env M)
    (hfN : env.constants vNameNat = none) (hfZ : env.constants vNameNatZero = none)
    (hfS : env.constants vNameNatSucc = none) (hfR : env.constants vNameNat.mkRec = none)
    {okInd : List Nat → Prop} :
    ∃ M', TEnvModel H (addInductBudget (InBound := InBound) bud vNatDecl okInd)
      (vNatDecl.addInduct env) M' ∧
      (∀ c us, (env.constants c).isNone = false → M' c us = M c us) ∧
      (∀ x, H.mem x (tEffCar H (M' vNameNat [])) → ∃ n : Nat, x = tData H (H.natVal n)) := by
  have hG1 := H.groth_U 1 (Nat.le_refl 1) H.inBound_one
  let nVal (n : Nat) : H.Val := tData H (H.natVal n)
  have hnVal_inj : ∀ {m n}, nVal m = nVal n → m = n := fun h =>
    H.natVal_inj (tData_inj H h)
  let carN : H.Val := H.image (fun w => nVal (dWNatOf H w)) (Classical.choose (dW_exists H))
  have hcarN_U1 : H.mem carN (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    hG1.2.2.2.2.2.2 _ _ (Classical.choose_spec (dW_exists H)).1 fun w _ =>
      hG1.pair_mem hG1.2.1 (hG1.pair_mem (hG1.natVal_mem 1) (hG1.natVal_mem _))
  have hmem_carN : ∀ x, H.mem x carN ↔ ∃ n : Nat, x = nVal n := fun x => by
    unfold carN; rw [H.mem_image]
    constructor
    · rintro ⟨w, _, rfl⟩; exact ⟨dWNatOf H w, rfl⟩
    · rintro ⟨n, rfl⟩
      obtain ⟨w, hwW, hweq⟩ := (Classical.choose_spec (dW_exists H)).2 n
      have hwd : w = dWOfNat H n := by
        have : ∀ k, (Nat.rec (H.pair (H.natVal 0) H.empty)
            (fun _ prev => H.pair (H.natVal 1)
              (H.rawLam (H.singleton (H.natVal 0)) (fun _ => prev))) k) =
            dWOfNat H k := fun k => by
          induction k with | zero => rfl | succ _ ih => simp [dWOfNat, ih]
        rwa [this] at hweq
      exact ⟨w, hwW, by rw [hwd, dWNatOf_dWOfNat]⟩
  let tyN : H.Val := tType H false 0 carN (nVal 0)
  have hdtN : IsTType H tyN :=
    ⟨false, 0, carN, nVal 0, rfl, (hmem_carN _).mpr ⟨0, rfl⟩, fun h => Bool.noConfusion h,
     fun _ hm => let ⟨n, hn⟩ := (hmem_carN _).mp hm; tData_ne_empty H _ hn.symm⟩
  have htyN_U1 : H.mem tyN (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    hG1.pair_mem hG1.2.1 (hG1.pair_mem (hG1.natVal_mem 0)
      (hG1.pair_mem (hG1.pair_mem (hG1.natVal_mem 0) (hG1.natVal_mem 0))
        (hG1.pair_mem hcarN_U1
          (hG1.pair_mem hG1.2.1 (hG1.pair_mem (hG1.natVal_mem 1) (hG1.natVal_mem 0))))))
  let tNatOf (x : H.Val) : Nat :=
    @dite _ (∃ n : Nat, x = nVal n) (Classical.propDecidable _)
      (fun h => Classical.choose h) (fun _ => 0)
  have htNatOf : ∀ n, tNatOf (nVal n) = n := fun n => by
    dsimp only [tNatOf]; have hex : ∃ m, nVal n = nVal m := ⟨n, rfl⟩
    rw [dite_eq_left hex]; exact (hnVal_inj (Classical.choose_spec hex)).symm
  let succVal : H.Val := tLam H tyN fun x => nVal (tNatOf x + 1)
  have hSuccApp : ∀ n, tApp H succVal (nVal n) = nVal (n + 1) := fun n => by
    dsimp only [succVal]
    rw [tApp_tLam H (by rw [tEffCar_tType H hdtN]; exact (hmem_carN _).mpr ⟨n, rfl⟩), htNatOf]
  let recVal (u : Nat) : H.Val :=
    @dite _ (InBound u) (Classical.propDecidable _)
      (fun hu =>
        tLam H (tPi H tyN fun _ => tU H u hu) fun mot =>
          tLam H (tApp H mot (nVal 0)) fun cz =>
            tLam H (tPi H tyN fun n => tPi H (tApp H mot n) fun _ =>
                tApp H mot (tApp H succVal n)) fun cs =>
              tLam H tyN fun x => tNatRecStep H cz cs (tNatOf x))
      (fun _ => tDefault H)
  let M' : VName → List Nat → H.Val := fun c us =>
    if c = vNameNat then tyN
    else if c = vNameNatZero then nVal 0
    else if c = vNameNatSucc then succVal
    else if c = vNameNat.mkRec then recVal (us.getD 0 0)
    else M c us
  have hneNZ : vNameNat ≠ vNameNatZero := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "zero"
  have hneNS : vNameNat ≠ vNameNatSucc := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "succ"
  have hneNR : vNameNat ≠ vNameNat.mkRec := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "rec"
  have hneZS : vNameNatZero ≠ vNameNatSucc := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneZR : vNameNatZero ≠ vNameNat.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneSR : vNameNatSucc ≠ vNameNat.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hag : ∀ c us, (env.constants c).isNone = false → M' c us = M c us := fun c us hc => by
    have h1 : c ≠ vNameNat := fun h => by rw [h, hfN] at hc; cases hc
    have h2 : c ≠ vNameNatZero := fun h => by rw [h, hfZ] at hc; cases hc
    have h3 : c ≠ vNameNatSucc := fun h => by rw [h, hfS] at hc; cases hc
    have h4 : c ≠ vNameNat.mkRec := fun h => by rw [h, hfR] at hc; cases hc
    simp [M', h1, h2, h3, h4]
  have hMN : ∀ us, M' vNameNat us = tyN := fun _ => by simp [M']
  have hMZ : ∀ us, M' vNameNatZero us = nVal 0 := fun _ => by simp [M', hneNZ.symm]
  have hMS : ∀ us, M' vNameNatSucc us = succVal := fun _ => by simp [M', hneNS.symm, hneZS.symm]
  have hMR : ∀ us, M' vNameNat.mkRec us = recVal (us.getD 0 0) := fun _ => by
    simp [M', hneNR.symm, hneZR.symm, hneSR.symm]
  have hRecStepMem : ∀ (mot cz cs : H.Val),
      H.mem cz (tEffCar H (tApp H mot (nVal 0))) →
      H.mem cs (tEffCar H (tPi H tyN fun n => tPi H (tApp H mot n) fun _ =>
        tApp H mot (tApp H succVal n))) →
      ∀ k : Nat, H.mem (tNatRecStep H cz cs k) (tEffCar H (tApp H mot (nVal k))) :=
      fun mot cz cs hz hs => by
    intro k; induction k with
    | zero => exact hz
    | succ m ih =>
      have hmN : H.mem (nVal m) (tEffCar H tyN) := by
        rw [tEffCar_tType H hdtN]; exact (hmem_carN _).mpr ⟨m, rfl⟩
      have h1 := tApp_mem_tPi H hs hmN
      have h2 := tApp_mem_tPi H h1 ih
      rwa [hSuccApp m] at h2
  have hRecTyMem : ∀ (u : Nat) (hu : InBound u),
      H.mem (recVal u)
        (tEffCar H (tPi H (tPi H tyN fun _ => tU H u hu) fun mot =>
          tPi H (tApp H mot (nVal 0)) fun _ =>
            tPi H (tPi H tyN fun n => tPi H (tApp H mot n) fun _ =>
              tApp H mot (tApp H succVal n)) fun _ =>
              tPi H tyN fun x => tApp H mot x)) := fun u hu => by
    dsimp only [recVal]; rw [dite_eq_left hu]
    refine tLam_mem_tPi H fun mot _ => tLam_mem_tPi H fun cz hz =>
      tLam_mem_tPi H fun cs hs => tLam_mem_tPi H fun x hx => ?_
    rw [tEffCar_tType H hdtN] at hx
    obtain ⟨k, rfl⟩ := (hmem_carN _).mp hx
    rw [htNatOf k]; exact hRecStepMem mot cz cs hz hs k
  have hRecEqZ : ∀ (u : Nat) (hu : InBound u) (mot cz cs : H.Val),
      H.mem mot (tEffCar H (tPi H tyN fun _ => tU H u hu)) →
      H.mem cz (tEffCar H (tApp H mot (nVal 0))) →
      H.mem cs (tEffCar H (tPi H tyN fun n => tPi H (tApp H mot n) fun _ =>
        tApp H mot (tApp H succVal n))) →
      tApp H (tApp H (tApp H (tApp H (recVal u) mot) cz) cs) (nVal 0) = cz :=
      fun u hu mot cz cs hm hz hs => by
    dsimp only [recVal]; rw [dite_eq_left hu]
    rw [tApp_tLam H hm, tApp_tLam H hz, tApp_tLam H hs,
      tApp_tLam H (by rw [tEffCar_tType H hdtN]; exact (hmem_carN _).mpr ⟨0, rfl⟩), htNatOf 0]
    rfl
  have hRecEqS : ∀ (u : Nat) (hu : InBound u) (mot cz cs x : H.Val),
      H.mem mot (tEffCar H (tPi H tyN fun _ => tU H u hu)) →
      H.mem cz (tEffCar H (tApp H mot (nVal 0))) →
      H.mem cs (tEffCar H (tPi H tyN fun n => tPi H (tApp H mot n) fun _ =>
        tApp H mot (tApp H succVal n))) →
      H.mem x (tEffCar H tyN) →
      tApp H (tApp H (tApp H (tApp H (recVal u) mot) cz) cs) (tApp H succVal x) =
        tApp H (tApp H cs x) (tApp H (tApp H (tApp H (tApp H (recVal u) mot) cz) cs) x) :=
      fun u hu mot cz cs x hm hz hs hx => by
    have hx' := hx; rw [tEffCar_tType H hdtN] at hx'
    obtain ⟨k, rfl⟩ := (hmem_carN _).mp hx'
    dsimp only [recVal]; rw [dite_eq_left hu]
    rw [hSuccApp k, tApp_tLam H hm, tApp_tLam H hz, tApp_tLam H hs,
      tApp_tLam H (by rw [tEffCar_tType H hdtN]; exact (hmem_carN _).mpr ⟨k + 1, rfl⟩),
      tApp_tLam H hx, htNatOf (k + 1), htNatOf k]
    rfl
  refine ⟨M', ⟨fun c ci us hc hl hok => ?_, fun df us hd hl hok => ?_⟩, hag, fun x hx => ?_⟩
  · rw [vNatDecl_constants_td] at hc
    by_cases hR : c = vNameNat.mkRec
    · subst hR; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
      have hu : InBound (us.getD 0 0) := by
        have hok' : (addInductBudget (InBound := InBound) bud vNatDecl okInd).okConst
            vNameNat.mkRec us := hok
        simp only [addInductBudget, VInductDecl.indNames, vNatDecl, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.contains_eq_mem,
          List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq,
          hneNR.symm, hneZR.symm, hneSR.symm, or_self, ↓reduceIte, elimUnivOfRec] at hok'
        simpa [List.getD] using hok'.2
      rw [hMR]
      simpa only [natRecTyT, natSuccMinorTyT, tEval, VLevel.eval, tSort_pos H hu, hMN, hMZ, hMS,
        List.map_nil, List.getD_cons_zero, List.getD_cons_succ] using
        hRecTyMem (us.getD 0 0) hu
    · simp only [hR, ↓reduceIte] at hc
      by_cases hS : c = vNameNatSucc
      · subst hS; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
        rw [hMS]; simp only [tEval, hMN]
        exact tLam_mem_tPi H fun _ _ => by
          rw [tEffCar_tType H hdtN]; exact (hmem_carN _).mpr ⟨_, rfl⟩
      · simp only [hS, ↓reduceIte] at hc
        by_cases hZ : c = vNameNatZero
        · subst hZ; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
          rw [hMZ]; simp only [tEval, hMN]; rw [tEffCar_tType H hdtN]
          exact (hmem_carN _).mpr ⟨0, rfl⟩
        · simp only [hZ, ↓reduceIte] at hc
          by_cases hN : c = vNameNat
          · subst hN; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
            rw [hMN, tEval_sort_pos H M' _ [] (.succ .zero) H.inBound_one]
            dsimp only [VLevel.eval]; rw [tEffCar_tU H 1 H.inBound_one]
            change H.mem tyN (H.sep _ (H.U 1 (Nat.le_refl 1) H.inBound_one))
            exact H.mem_sep.mpr ⟨htyN_U1, hdtN,
              (fun h => Bool.noConfusion ((tIsProp_tType H false 0 _ _).mp h)),
              (by rw [tCar_tType]; exact hcarN_U1)⟩
          · simp only [hN, ↓reduceIte] at hc
            have hok0 : bud.okConst c us := by
              simpa [addInductBudget, VInductDecl.indNames, vNatDecl, hN, hZ, hS, hR] using hok
            rw [hag c us (by simp [hc]), tEval_hasConst_false H (huses.1 c ci hc) hag]
            exact hM.consts_ok c ci us hc hl hok0
  · rcases hd with hdOld | hmem
    · rw [addInduct_prefix_defeqs] at hdOld
      have hnotIota : df ∉ vNatDecl.iotaDefEqs := fun hm => by
        rw [vNatDecl_iotaDefEqs_td] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        have hu := (huses.2 df hdOld).1
        rcases hm with rfl | rfl <;>
          simp [natIotaZeroDfT, natIotaSuccDfT, natSuccMinorTyT, VExpr.hasConst, hfN, hfZ, hfS,
            hfR] at hu
      have hNonRec : vNatDecl.isNonRecStruct = false := by
        simp [VInductDecl.isNonRecStruct, vNatDecl_isRec_td]
      have hUnit : vNatDecl.isUnitStruct = false := by
        simp [VInductDecl.isUnitStruct, vNatDecl_isRec_td]
      have hKNone : vNatDecl.kDefEq? = none := rfl
      have hEtaNone : vNatDecl.structEtaDefEq? = none := by
        simp [VInductDecl.structEtaDefEq?, hNonRec]
      have hProjNil : vNatDecl.projRedDefEqs = [] := by
        simp [VInductDecl.projRedDefEqs, hNonRec]
      have hUnitNone : vNatDecl.unitEqDefEq? = none := by
        simp [VInductDecl.unitEqDefEq?, hUnit]
      have hok0 : bud.okDefEq df us := by
        simpa [addInductBudget, hKNone, hEtaNone, hProjNil, hUnitNone, hnotIota] using hok
      have hu := huses.2 df hdOld
      dsimp only; rw [tEval_hasConst_false H hu.1 hag, tEval_hasConst_false H hu.2.1 hag,
        tEval_hasConst_false H hu.2.2 hag]
      exact hM.defeqs_ok df us hdOld hl hok0
    · rw [vNatDecl_allDefEqs_td] at hmem
      have hmemI : df ∈ vNatDecl.iotaDefEqs := by rw [vNatDecl_iotaDefEqs_td]; exact hmem
      have hu : InBound (us.getD 0 0) := by
        have hok' : (addInductBudget (InBound := InBound) bud vNatDecl okInd).okDefEq df us := hok
        dsimp only [addInductBudget] at hok'
        rw [ite_eq_left (Or.inl hmemI)] at hok'
        simpa [elimUnivOfRec, vNatDecl, List.getD] using hok'.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · dsimp only [natIotaZeroDfT]
        have hEq :
            tLam H (tPi H tyN fun _ => tU H (us.getD 0 0) hu) (fun mot =>
              tLam H (tApp H mot (nVal 0)) fun cz =>
                tLam H (tPi H tyN fun n => tPi H (tApp H mot n) fun _ =>
                    tApp H mot (tApp H succVal n)) fun cs =>
                  tApp H (tApp H (tApp H (tApp H (recVal (us.getD 0 0)) mot) cz) cs) (nVal 0)) =
            tLam H (tPi H tyN fun _ => tU H (us.getD 0 0) hu) (fun mot =>
              tLam H (tApp H mot (nVal 0)) fun cz =>
                tLam H (tPi H tyN fun n => tPi H (tApp H mot n) fun _ =>
                    tApp H mot (tApp H succVal n)) fun _ => cz) :=
          tLam_congr H fun mot hm => tLam_congr H fun cz hz => tLam_congr H fun cs hs =>
            hRecEqZ (us.getD 0 0) hu mot cz cs hm hz hs
        have hMem : H.mem
            (tLam H (tPi H tyN fun _ => tU H (us.getD 0 0) hu) fun mot =>
              tLam H (tApp H mot (nVal 0)) fun cz =>
                tLam H (tPi H tyN fun n => tPi H (tApp H mot n) fun _ =>
                    tApp H mot (tApp H succVal n)) fun _ => cz)
            (tEffCar H (tPi H (tPi H tyN fun _ => tU H (us.getD 0 0) hu) fun mot =>
              tPi H (tApp H mot (nVal 0)) fun _ =>
                tPi H (tPi H tyN fun n => tPi H (tApp H mot n) fun _ =>
                    tApp H mot (tApp H succVal n)) fun _ => tApp H mot (nVal 0))) :=
          tLam_mem_tPi H fun _ _ => tLam_mem_tPi H fun _ hz => tLam_mem_tPi H fun _ _ => hz
        simpa only [natSuccMinorTyT, tEval, VLevel.eval, tSort_pos H hu, hMN, hMZ, hMS, hMR,
          List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] using
          ⟨hEq, hEq.symm ▸ hMem⟩
      · dsimp only [natIotaSuccDfT]
        have hEq :
            tLam H (tPi H tyN fun _ => tU H (us.getD 0 0) hu) (fun mot =>
              tLam H (tApp H mot (nVal 0)) fun cz =>
                tLam H (tPi H tyN fun n => tPi H (tApp H mot n) fun _ =>
                    tApp H mot (tApp H succVal n)) fun cs =>
                  tLam H tyN fun x =>
                    tApp H (tApp H (tApp H (tApp H (recVal (us.getD 0 0)) mot) cz) cs)
                      (tApp H succVal x)) =
            tLam H (tPi H tyN fun _ => tU H (us.getD 0 0) hu) (fun mot =>
              tLam H (tApp H mot (nVal 0)) fun cz =>
                tLam H (tPi H tyN fun n => tPi H (tApp H mot n) fun _ =>
                    tApp H mot (tApp H succVal n)) fun cs =>
                  tLam H tyN fun x =>
                    tApp H (tApp H cs x)
                      (tApp H (tApp H (tApp H (tApp H (recVal (us.getD 0 0)) mot) cz) cs) x)) :=
          tLam_congr H fun mot hm => tLam_congr H fun cz hz => tLam_congr H fun cs hs =>
            tLam_congr H fun x hx => hRecEqS (us.getD 0 0) hu mot cz cs x hm hz hs hx
        have hMem : H.mem
            (tLam H (tPi H tyN fun _ => tU H (us.getD 0 0) hu) fun mot =>
              tLam H (tApp H mot (nVal 0)) fun cz =>
                tLam H (tPi H tyN fun n => tPi H (tApp H mot n) fun _ =>
                    tApp H mot (tApp H succVal n)) fun cs =>
                  tLam H tyN fun x =>
                    tApp H (tApp H cs x)
                      (tApp H (tApp H (tApp H (tApp H (recVal (us.getD 0 0)) mot) cz) cs) x))
            (tEffCar H (tPi H (tPi H tyN fun _ => tU H (us.getD 0 0) hu) fun mot =>
              tPi H (tApp H mot (nVal 0)) fun _ =>
                tPi H (tPi H tyN fun n => tPi H (tApp H mot n) fun _ =>
                    tApp H mot (tApp H succVal n)) fun _ =>
                  tPi H tyN fun x => tApp H mot (tApp H succVal x))) :=
          tLam_mem_tPi H fun mot hm => tLam_mem_tPi H fun cz hz => tLam_mem_tPi H fun cs hs =>
            tLam_mem_tPi H fun x hx => by
              have h1 := tApp_mem_tPi H hs hx
              have hrM := hRecTyMem (us.getD 0 0) hu
              have hA1 := tApp_mem_tPi H hrM hm
              have hA2 := tApp_mem_tPi H hA1 hz
              have hA3 := tApp_mem_tPi H hA2 hs
              have hrecX := tApp_mem_tPi H hA3 hx
              exact tApp_mem_tPi H h1 hrecX
        simpa only [natSuccMinorTyT, tEval, VLevel.eval, tSort_pos H hu, hMN, hMZ, hMS, hMR,
          List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] using
          ⟨hEq, hEq.symm ▸ hMem⟩
  · rw [hMN [], tEffCar_tType H hdtN] at hx; exact (hmem_carN x).mp hx

end TaggedDepthIndSec

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 tBoolFalseVal
#assert_std3 tBoolTrueVal
#assert_std3 tBoolVal
#assert_std3 tEnvModel_addBool
#assert_std3 tEnvModel_addEq
#assert_std3 tEnvModel_addQuot
#assert_std3 tEnvModel_addNat

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormDepthInd
