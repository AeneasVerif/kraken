/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypDom
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeClean
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargeL1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage13SemProps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage3Base
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 All-5 Zero-Hyp Inductive Fusion — Shard 2a: Pure Spec Witnesses for All 10+ Shapes
  (`SingleFile/UnivV2All5ZeroHypIndSpec`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev
.*Hyp`**):

1. Soundness of exposed boolean structural equalities (`v2All5ZeroHypNameEq_eq`,
   `v2All5ZeroHypVNameEq_eq`, `v2All5ZeroHypLevelEq_eq`, `v2All5ZeroHypExprEq_eq`,
   `v2All5ZeroHypIndDeclEq_eq`).
2. **`v2All5ZeroHyp_indDecl_pre`**: syntactic preconditions (`lps.length ≤ 16`, `np ≤ 16`,
   `ctors.length ≤ 64`, `v2ObsIsPiSort`, non-lit names, all 5 wire flags `false`, ctor arities).
3. **`v2All5ZeroHyp_indDecl_specs`**: for EVERY `v2All5ZeroHypIndDecl (.inductDecl lps np [lkIt]
   false) = true` (BOTH the entire infinite zero-param `.sort u` family `MyNat`, `False`, `True`,
   `PUnit.{u}`, `MyBool`, `MyEmpty`, finite enums, unary recursive types AND all 6 parameterized
   MR 217 shapes `And`, `Or`, `MyList.{u}`, `Option.{u}`, `MyProd.{u, v}`, `MyEq.{u}`) over ANY
   Phase-1 `(budSub, env, lkenv)` with `lps.Nodup` and `lkenv.find? ind = none`,
   `lkenv.find? rec = none`, constructively produces `(params, indices, resLvl, vCtors)` with
   `V2IndObsHookGuard`, `v2ObsCtorFieldsClean`, `TrExprS`, `v2Stage1CheckOk` (at `budSub`!),
   `IsPosField`, AND `v2Stage3CheckOk` (at `budSub`!) — ZERO `okDefEq` required!
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2All5ZeroHypIndSpec leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypIndSpec

open Core.Spec Core.Expr Core.Name Core.Level
open Env.Decl Env.Spec Env.InductiveCicBridge Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Model
open UnivAddDeclIndWpBase (lkStdHookNames lkInductDeclaredNames LkInductNoHookShadow
  LkInductHookSafe)
open UnivV2SimpleIndSafeChecksBase (v2ForallArity)
open UnivV2SimpleIndExtractTop (v2Stage1CheckOk v2Stage3CheckOk)
open UnivV2IndObsBase (V2IndObsHookGuard v2ObsIsPiSort v2Obs_inForallDom v2Obs_lkExprHasOcc)
open UnivV2IndObsDischargeL1 (v2Obs_singleVd)
open UnivV2IndObsStage13SemProps (v2Obs_okInd1)
open UnivV2IndObsStage3Base (v2Obs_lkLevelsToVLevels_params)
open UnivV2IndObsFieldBridgeBase (v2ObsPiSpineInert v2ObsWhnfInertOpenOn)
open UnivV2IndObsFieldBridgeClean (v2ObsCtorFieldsClean v2ObsCtorTypeClean v2ObsExprClean)
open UnivV2TcTriadCloseInv (tcEvalLevel3)
open UnivV2IndObsPolyPropTop (v2PolyPropAndLkIt v2PolyPropOptionLkIt v2PolyPropMyEqLkIt)
open UnivV2IndObsTcEngTop (v2IndTcEngMyListLkIt v2IndTcEngOrLkIt v2IndTcEngMyProdLkIt)
open UnivV2All5ZeroHypDom

/-! ## 1. Soundness of Exposed Structural Equalities -/

public section

theorem v2All5ZeroHypNameEq_eq :
    ∀ {a b : LkName}, v2All5ZeroHypNameEq a b = true → a = b
  | .anonymous, .anonymous, _ => rfl
  | .str p1 s1, .str p2 s2, h => by
    simp only [v2All5ZeroHypNameEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [v2All5ZeroHypNameEq_eq h.1, h.2]
  | .num p1 n1, .num p2 n2, h => by
    simp only [v2All5ZeroHypNameEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [v2All5ZeroHypNameEq_eq h.1, h.2]
  | .anonymous, .str _ _, h | .anonymous, .num _ _, h
  | .str _ _, .anonymous, h | .str _ _, .num _ _, h
  | .num _ _, .anonymous, h | .num _ _, .str _ _, h => by cases h

theorem v2All5ZeroHypVNameEq_refl : ∀ (a : VName), v2All5ZeroHypVNameEq a a = true
  | .anonymous => rfl
  | .str p s => by
    simp only [v2All5ZeroHypVNameEq, Bool.and_eq_true, beq_iff_eq]
    exact ⟨v2All5ZeroHypVNameEq_refl p, trivial⟩
  | .num p n => by
    simp only [v2All5ZeroHypVNameEq, Bool.and_eq_true, beq_iff_eq]
    exact ⟨v2All5ZeroHypVNameEq_refl p, trivial⟩

theorem v2All5ZeroHypVNameEq_eq :
    ∀ {a b : VName}, v2All5ZeroHypVNameEq a b = true → a = b
  | .anonymous, .anonymous, _ => rfl
  | .str p1 s1, .str p2 s2, h => by
    simp only [v2All5ZeroHypVNameEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [v2All5ZeroHypVNameEq_eq h.1, h.2]
  | .num p1 n1, .num p2 n2, h => by
    simp only [v2All5ZeroHypVNameEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [v2All5ZeroHypVNameEq_eq h.1, h.2]
  | .anonymous, .str _ _, h | .anonymous, .num _ _, h
  | .str _ _, .anonymous, h | .str _ _, .num _ _, h
  | .num _ _, .anonymous, h | .num _ _, .str _ _, h => by cases h

theorem v2All5ZeroHypVNameEq_ne {a b : VName} (h : v2All5ZeroHypVNameEq a b = false) : a ≠ b :=
  fun hEq => by subst hEq; rw [v2All5ZeroHypVNameEq_refl] at h; cases h

theorem v2All5ZeroHypLevelEq_eq :
    ∀ {a b : LkLevel}, v2All5ZeroHypLevelEq a b = true → a = b
  | .zero, .zero, _ => rfl
  | .succ a, .succ b, h => congrArg LkLevel.succ (v2All5ZeroHypLevelEq_eq h)
  | .max a1 b1, .max a2 b2, h => by
    simp only [v2All5ZeroHypLevelEq, Bool.and_eq_true] at h
    rw [v2All5ZeroHypLevelEq_eq h.1, v2All5ZeroHypLevelEq_eq h.2]
  | .imax a1 b1, .imax a2 b2, h => by
    simp only [v2All5ZeroHypLevelEq, Bool.and_eq_true] at h
    rw [v2All5ZeroHypLevelEq_eq h.1, v2All5ZeroHypLevelEq_eq h.2]
  | .param n1, .param n2, h => congrArg LkLevel.param (v2All5ZeroHypNameEq_eq h)
  | .mvar n1, .mvar n2, h => congrArg LkLevel.mvar (v2All5ZeroHypNameEq_eq h)
  | .zero, .succ _, h | .zero, .max _ _, h | .zero, .imax _ _, h | .zero, .param _, h
  | .zero, .mvar _, h | .succ _, .zero, h | .succ _, .max _ _, h | .succ _, .imax _ _, h
  | .succ _, .param _, h | .succ _, .mvar _, h | .max _ _, .zero, h | .max _ _, .succ _, h
  | .max _ _, .imax _ _, h | .max _ _, .param _, h | .max _ _, .mvar _, h | .imax _ _, .zero, h
  | .imax _ _, .succ _, h | .imax _ _, .max _ _, h | .imax _ _, .param _, h | .imax _ _, .mvar _, h
  | .param _, .zero, h | .param _, .succ _, h | .param _, .max _ _, h | .param _, .imax _ _, h
  | .param _, .mvar _, h | .mvar _, .zero, h | .mvar _, .succ _, h | .mvar _, .max _ _, h
  | .mvar _, .imax _ _, h | .mvar _, .param _, h => by cases h

theorem v2All5ZeroHypLevelsEq_eq :
    ∀ {a b : List LkLevel}, v2All5ZeroHypLevelsEq a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [v2All5ZeroHypLevelsEq, Bool.and_eq_true] at h
    rw [v2All5ZeroHypLevelEq_eq h.1, v2All5ZeroHypLevelsEq_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h

theorem v2All5ZeroHypNamesEq_eq :
    ∀ {a b : List LkName}, v2All5ZeroHypNamesEq a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [v2All5ZeroHypNamesEq, Bool.and_eq_true] at h
    rw [v2All5ZeroHypNameEq_eq h.1, v2All5ZeroHypNamesEq_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h

theorem v2All5ZeroHypBiEq_eq :
    ∀ {a b : LkBinderInfo}, v2All5ZeroHypBiEq a b = true → a = b
  | .default, .default, _ | .implicit, .implicit, _
  | .strictImplicit, .strictImplicit, _ | .instImplicit, .instImplicit, _ => rfl
  | .default, .implicit, h | .default, .strictImplicit, h | .default, .instImplicit, h
  | .implicit, .default, h | .implicit, .strictImplicit, h | .implicit, .instImplicit, h
  | .strictImplicit, .default, h | .strictImplicit, .implicit, h
  | .strictImplicit, .instImplicit, h | .instImplicit, .default, h
  | .instImplicit, .implicit, h | .instImplicit, .strictImplicit, h => by cases h

theorem v2All5ZeroHypExprEq_eq :
    ∀ {a b : LkExpr}, v2All5ZeroHypExprEq a b = true → a = b
  | .bvar _, .bvar _, h => by simp only [v2All5ZeroHypExprEq, beq_iff_eq] at h; rw [h]
  | .fvar _, .fvar _, h => congrArg LkExpr.fvar (v2All5ZeroHypNameEq_eq h)
  | .mvar _, .mvar _, h => congrArg LkExpr.mvar (v2All5ZeroHypNameEq_eq h)
  | .sort _, .sort _, h => congrArg LkExpr.sort (v2All5ZeroHypLevelEq_eq h)
  | .const _ _, .const _ _, h => by
    simp only [v2All5ZeroHypExprEq, Bool.and_eq_true] at h
    rw [v2All5ZeroHypNameEq_eq h.1, v2All5ZeroHypLevelsEq_eq h.2]
  | .app _ _, .app _ _, h => by
    simp only [v2All5ZeroHypExprEq, Bool.and_eq_true] at h
    rw [v2All5ZeroHypExprEq_eq h.1, v2All5ZeroHypExprEq_eq h.2]
  | .lam _ _ _ _, .lam _ _ _ _, h => by
    simp only [v2All5ZeroHypExprEq, Bool.and_eq_true] at h
    rw [v2All5ZeroHypNameEq_eq h.1.1.1, v2All5ZeroHypExprEq_eq h.1.1.2,
      v2All5ZeroHypExprEq_eq h.1.2, v2All5ZeroHypBiEq_eq h.2]
  | .forallE _ _ _ _, .forallE _ _ _ _, h => by
    simp only [v2All5ZeroHypExprEq, Bool.and_eq_true] at h
    rw [v2All5ZeroHypNameEq_eq h.1.1.1, v2All5ZeroHypExprEq_eq h.1.1.2,
      v2All5ZeroHypExprEq_eq h.1.2, v2All5ZeroHypBiEq_eq h.2]
  | .bvar _, .fvar _, h | .bvar _, .mvar _, h | .bvar _, .sort _, h | .bvar _, .const _ _, h
  | .bvar _, .app _ _, h | .bvar _, .lam _ _ _ _, h | .bvar _, .forallE _ _ _ _, h
  | .bvar _, .letE _ _ _ _ _, h | .bvar _, .lit _, h | .bvar _, .mdata _ _, h
  | .bvar _, .proj _ _ _, h
  | .fvar _, .bvar _, h | .fvar _, .mvar _, h | .fvar _, .sort _, h | .fvar _, .const _ _, h
  | .fvar _, .app _ _, h | .fvar _, .lam _ _ _ _, h | .fvar _, .forallE _ _ _ _, h
  | .fvar _, .letE _ _ _ _ _, h | .fvar _, .lit _, h | .fvar _, .mdata _ _, h
  | .fvar _, .proj _ _ _, h
  | .mvar _, .bvar _, h | .mvar _, .fvar _, h | .mvar _, .sort _, h | .mvar _, .const _ _, h
  | .mvar _, .app _ _, h | .mvar _, .lam _ _ _ _, h | .mvar _, .forallE _ _ _ _, h
  | .mvar _, .letE _ _ _ _ _, h | .mvar _, .lit _, h | .mvar _, .mdata _ _, h
  | .mvar _, .proj _ _ _, h
  | .sort _, .bvar _, h | .sort _, .fvar _, h | .sort _, .mvar _, h | .sort _, .const _ _, h
  | .sort _, .app _ _, h | .sort _, .lam _ _ _ _, h | .sort _, .forallE _ _ _ _, h
  | .sort _, .letE _ _ _ _ _, h | .sort _, .lit _, h | .sort _, .mdata _ _, h
  | .sort _, .proj _ _ _, h
  | .const _ _, .bvar _, h | .const _ _, .fvar _, h | .const _ _, .mvar _, h
  | .const _ _, .sort _, h | .const _ _, .app _ _, h | .const _ _, .lam _ _ _ _, h
  | .const _ _, .forallE _ _ _ _, h | .const _ _, .letE _ _ _ _ _, h | .const _ _, .lit _, h
  | .const _ _, .mdata _ _, h | .const _ _, .proj _ _ _, h
  | .app _ _, .bvar _, h | .app _ _, .fvar _, h | .app _ _, .mvar _, h | .app _ _, .sort _, h
  | .app _ _, .const _ _, h | .app _ _, .lam _ _ _ _, h | .app _ _, .forallE _ _ _ _, h
  | .app _ _, .letE _ _ _ _ _, h | .app _ _, .lit _, h | .app _ _, .mdata _ _, h
  | .app _ _, .proj _ _ _, h
  | .lam _ _ _ _, .bvar _, h | .lam _ _ _ _, .fvar _, h | .lam _ _ _ _, .mvar _, h
  | .lam _ _ _ _, .sort _, h | .lam _ _ _ _, .const _ _, h | .lam _ _ _ _, .app _ _, h
  | .lam _ _ _ _, .forallE _ _ _ _, h | .lam _ _ _ _, .letE _ _ _ _ _, h | .lam _ _ _ _, .lit _, h
  | .lam _ _ _ _, .mdata _ _, h | .lam _ _ _ _, .proj _ _ _, h
  | .forallE _ _ _ _, .bvar _, h | .forallE _ _ _ _, .fvar _, h | .forallE _ _ _ _, .mvar _, h
  | .forallE _ _ _ _, .sort _, h | .forallE _ _ _ _, .const _ _, h | .forallE _ _ _ _, .app _ _, h
  | .forallE _ _ _ _, .lam _ _ _ _, h | .forallE _ _ _ _, .letE _ _ _ _ _, h
  | .forallE _ _ _ _, .lit _, h | .forallE _ _ _ _, .mdata _ _, h | .forallE _ _ _ _, .proj _ _ _, h
  | .letE _ _ _ _ _, _, h | .lit _, _, h | .mdata _ _, _, h | .proj _ _ _, _, h => by cases h

theorem v2All5ZeroHypCtorsEq_eq :
    ∀ {a b : List LkConstructor}, v2All5ZeroHypCtorsEq a b = true → a = b
  | [], [], _ => rfl
  | ⟨_, _⟩ :: _, ⟨_, _⟩ :: _, h => by
    simp only [v2All5ZeroHypCtorsEq, Bool.and_eq_true] at h
    rw [v2All5ZeroHypNameEq_eq h.1.1, v2All5ZeroHypExprEq_eq h.1.2,
      v2All5ZeroHypCtorsEq_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h

theorem v2All5ZeroHypIndDeclEq_eq {a b : LkDecl} (h : v2All5ZeroHypIndDeclEq a b = true) :
    a = b := by
  cases a with
  | inductDecl lps1 np1 tys1 isU1 =>
    cases tys1 with
    | nil => cases h
    | cons it1 tl1 =>
      cases tl1 with
      | cons _ _ => cases h
      | nil =>
        cases b with
        | inductDecl lps2 np2 tys2 isU2 =>
          cases tys2 with
          | nil => cases h
          | cons it2 tl2 =>
            cases tl2 with
            | cons _ _ => cases h
            | nil =>
              rcases it1 with ⟨_, _, _, _, _, _, _, _⟩
              rcases it2 with ⟨_, _, _, _, _, _, _, _⟩
              simp only [v2All5ZeroHypIndDeclEq, Bool.and_eq_true, beq_iff_eq] at h
              rw [v2All5ZeroHypNamesEq_eq h.1.1.1.1.1.1.1.1.1.1,
                h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2,
                v2All5ZeroHypNameEq_eq h.1.1.1.1.1.1.1.2,
                v2All5ZeroHypExprEq_eq h.1.1.1.1.1.1.2,
                v2All5ZeroHypCtorsEq_eq h.1.1.1.1.1.2,
                h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2]
        | _ => cases h
  | _ => cases h

end

/-! ## 2. Private Helpers for Level Evaluation, `False` Hook Safety, & Param-6 Specs -/

private theorem zs_noStdHook_of_bool {lkIt : LkInductiveType}
    (h : v2All5ZeroHypNoStdHook lkIt = true) : LkInductNoHookShadow [lkIt] := by
  intro nm hnm hmem
  have h1 := List.all_eq_true.mp h nm hnm
  simp only [Bool.not_eq_true'] at h1
  have h2 : (lkInductDeclaredNames [lkIt]).any (fun x => v2All5ZeroHypVNameEq x nm) = true :=
    List.any_eq_true.mpr ⟨nm, hmem, v2All5ZeroHypVNameEq_refl nm⟩
  rw [h2] at h1; cases h1

private theorem zs_levelInParams_to_vLevel {lps : List LkName} :
    ∀ {u : LkLevel}, v2All5ZeroHypLevelInParams lps u = true →
      ∃ uV, lkLevelToVLevel lps u = some uV
  | .zero, _ => ⟨.zero, rfl⟩
  | .succ l, h => by
    simp only [v2All5ZeroHypLevelInParams] at h
    obtain ⟨w, hw⟩ := zs_levelInParams_to_vLevel h
    exact ⟨.succ w, by simp [lkLevelToVLevel, hw]⟩
  | .max a b, h => by
    simp only [v2All5ZeroHypLevelInParams, Bool.and_eq_true] at h
    obtain ⟨wa, hwa⟩ := zs_levelInParams_to_vLevel h.1
    obtain ⟨wb, hwb⟩ := zs_levelInParams_to_vLevel h.2
    exact ⟨.max wa wb, by simp [lkLevelToVLevel, hwa, hwb]⟩
  | .imax a b, h => by
    simp only [v2All5ZeroHypLevelInParams, Bool.and_eq_true] at h
    obtain ⟨wa, hwa⟩ := zs_levelInParams_to_vLevel h.1
    obtain ⟨wb, hwb⟩ := zs_levelInParams_to_vLevel h.2
    exact ⟨.imax wa wb, by simp [lkLevelToVLevel, hwa, hwb]⟩
  | .param nm, h => by
    obtain ⟨p, hp, heq⟩ := List.any_eq_true.mp h
    have hEq := v2All5ZeroHypNameEq_eq heq; subst hEq
    have hIdx : ∀ {xs : List LkName}, p ∈ xs → ∃ idx, lkLookupParamIdx xs p = some idx := by
      intro xs; induction xs with
      | nil => intro hm; cases hm
      | cons a rest ih =>
        intro hm; simp only [lkLookupParamIdx]
        by_cases ha : (a == p)
        · rw [ite_eq_left ha]; exact ⟨0, rfl⟩
        · rw [ite_eq_right ha]
          rcases List.mem_cons.mp hm with rfl | htl
          · simp at ha
          · obtain ⟨j, hj⟩ := ih htl; exact ⟨j + 1, by simp [hj]⟩
    obtain ⟨idx, hidx⟩ := hIdx hp
    exact ⟨.param idx, by simp [lkLevelToVLevel, hidx]⟩
  | .mvar _, h => by cases h

private theorem zs_eval_le_tcEvalLevel3 {lps : List LkName} :
    ∀ {u : LkLevel} {uV : VLevel}, lkLevelToVLevel lps u = some uV →
      ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
        uV.eval (fun i => us.getD i 0) ≤ tcEvalLevel3 u
  | .zero, _, hu, _, _, _ => by cases hu; exact Nat.le_refl 0
  | .succ l, uV, hu, us, hl, hok => by
    simp only [lkLevelToVLevel, Option.map_eq_some_iff] at hu
    obtain ⟨w, hw, rfl⟩ := hu
    exact Nat.succ_le_succ (zs_eval_le_tcEvalLevel3 hw us hl hok)
  | .max a b, uV, hu, us, hl, hok => by
    cases hwa : lkLevelToVLevel lps a <;> cases hwb : lkLevelToVLevel lps b <;>
      simp [lkLevelToVLevel, hwa, hwb] at hu
    subst hu
    exact Nat.max_le.mpr
      ⟨Nat.le_trans (zs_eval_le_tcEvalLevel3 hwa us hl hok) (Nat.le_max_left _ _),
       Nat.le_trans (zs_eval_le_tcEvalLevel3 hwb us hl hok) (Nat.le_max_right _ _)⟩
  | .imax a b, uV, hu, us, hl, hok => by
    cases hwa : lkLevelToVLevel lps a <;> cases hwb : lkLevelToVLevel lps b <;>
      simp [lkLevelToVLevel, hwa, hwb] at hu
    subst hu
    dsimp only [VLevel.eval, tcEvalLevel3]
    split
    · exact Nat.zero_le _
    · exact Nat.max_le.mpr
        ⟨Nat.le_trans (zs_eval_le_tcEvalLevel3 hwa us hl hok) (Nat.le_max_left _ _),
         Nat.le_trans (zs_eval_le_tcEvalLevel3 hwb us hl hok) (Nat.le_max_right _ _)⟩
  | .param nm, uV, hu, us, hl, hok => by
    simp only [lkLevelToVLevel, Option.map_eq_some_iff] at hu
    obtain ⟨idx, hidx, rfl⟩ := hu
    have hEq : us = List.replicate lps.length 1 := hok; subst hEq
    have hlt : idx < lps.length := by
      clear hl hok
      induction lps generalizing idx with
      | nil => simp [lkLookupParamIdx] at hidx
      | cons a rest ih =>
        simp only [lkLookupParamIdx] at hidx
        split at hidx
        · injection hidx with h0; subst h0; simp
        · simp only [Option.map_eq_some_iff] at hidx
          obtain ⟨j, hj, rfl⟩ := hidx; exact Nat.succ_lt_succ (ih (idx := j) hj)
    simp only [VLevel.eval, tcEvalLevel3, List.getD, List.getElem?_replicate, hlt, ↓reduceIte,
      Option.getD_some]
    decide
  | .mvar _, _, hu, _, _, _ => by simp [lkLevelToVLevel] at hu

private theorem zs_lkLevelToVLevel_wf {lps : List LkName} :
    ∀ {u : LkLevel} {uV : VLevel}, lkLevelToVLevel lps u = some uV → uV.WF lps.length
  | .zero, _, hu => by cases hu; trivial
  | .succ l, _, hu => by
    simp only [lkLevelToVLevel, Option.map_eq_some_iff] at hu
    obtain ⟨w, hw, rfl⟩ := hu; exact zs_lkLevelToVLevel_wf (u := l) (uV := w) hw
  | .max a b, _, hu => by
    cases hwa : lkLevelToVLevel lps a <;> cases hwb : lkLevelToVLevel lps b <;>
      simp [lkLevelToVLevel, hwa, hwb] at hu
    subst hu; exact ⟨zs_lkLevelToVLevel_wf hwa, zs_lkLevelToVLevel_wf hwb⟩
  | .imax a b, _, hu => by
    cases hwa : lkLevelToVLevel lps a <;> cases hwb : lkLevelToVLevel lps b <;>
      simp [lkLevelToVLevel, hwa, hwb] at hu
    subst hu; exact ⟨zs_lkLevelToVLevel_wf hwa, zs_lkLevelToVLevel_wf hwb⟩
  | .param nm, _, hu => by
    simp only [lkLevelToVLevel, Option.map_eq_some_iff] at hu
    obtain ⟨idx, hidx, rfl⟩ := hu
    change idx < lps.length
    induction lps generalizing idx with
    | nil => simp [lkLookupParamIdx] at hidx
    | cons a rest ih =>
      simp only [lkLookupParamIdx] at hidx; split at hidx
      · injection hidx with h0; subst h0; simp
      · simp only [Option.map_eq_some_iff] at hidx
        obtain ⟨j, hj, rfl⟩ := hidx; exact Nat.succ_lt_succ (ih (idx := j) hj)
  | .mvar _, _, hu => by simp [lkLevelToVLevel] at hu

private theorem zs_lkenv_setConst_self {lkenv : LkEnv} {ci : LkConstInfo} :
    (lkenv.setConst ci).find? ci.name = some ci := by
  unfold LkEnv.find? LkEnv.setConst; simp

private theorem zs_lkenv_setConst_ne {lkenv : LkEnv} {ci : LkConstInfo} {nm : LkName}
    (hne : nm ≠ ci.name) : (lkenv.setConst ci).find? nm = lkenv.find? nm := by
  unfold LkEnv.find? LkEnv.setConst; simp only [List.find?_cons]
  have hbeq : (ci.name == nm) = false := beq_eq_false_iff_ne.mpr hne.symm
  simp only [hbeq]; congr 1; generalize lkenv.constants = xs
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    by_cases hp : p.1 == ci.name
    · have hpeq : p.1 = ci.name := eq_of_beq hp
      have hne' : (p.1 == nm) = false := by rw [beq_eq_false_iff_ne, hpeq]; exact hne.symm
      simp only [List.filter_cons, List.find?_cons, bne, hp, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hne']; exact ih
    · have hne' : (p.1 != ci.name) = true := by simp [bne, hp]
      simp only [List.filter_cons, hne', ↓reduceIte, List.find?_cons]
      by_cases hpm : p.1 == nm <;> simp [hpm, ih]

private theorem zs_false_hookSafe {env : Spec.VEnv} {lkenv : LkEnv}
    (hFresh : EnvFreshAligned lkenv env) (_hCl : env.Closed)
    (hFAbs : lkenv.find? (lkStrName1 "False") = none)
    (hRAbs : lkenv.find? (vNameToLkName (lkNameToVName (lkStrName1 "False")).mkRec) = none) :
    LkInductHookSafe lkenv env [] 0 [v2All5ZeroHypFalseIt] := by
  right
  refine ⟨canonFalseDecl, by simp, rfl, rfl, rfl, ?_⟩
  have hFNm : lkNameToVName (lkStrName1 "False") = stdFalseName := rfl
  have hRecNm : vNameToLkName stdFalseName.mkRec =
      LkName.str (lkStrName1 "False") "rec".toUTF8.toList := rfl
  have hFNeR : lkStrName1 "False" ≠ vNameToLkName stdFalseName.mkRec := fun h => by
    rw [hRecNm] at h; unfold lkStrName1 at h; injection h with h1 _; cases h1
  have hWf : canonFalseDecl.WF env :=
    { nonempty := by decide
    , level_wf := trivial
    , names_nodup := (by
        simp only [VInductDecl.allDeclaredNames, canonFalseDecl, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
          List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true]
        exact ⟨(fun h => by cases h), (fun h => by cases h)⟩)
    , names_fresh := fun nm hnm => (by
        simp only [VInductDecl.allDeclaredNames, canonFalseDecl, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hnm
        rcases hnm with rfl | rfl
        · have h := hFresh _ hFAbs; rwa [hFNm] at h
        · have h := hFresh _ hRAbs; rwa [lkNameToVName_vNameToLkName] at h)
    , params_wf := .nil
    , indices_wf := fun it hit => (by
        simp only [canonFalseDecl, List.mem_singleton] at hit; subst hit; exact .nil)
    , ctors_wf := fun it hit c hc => (by
        simp only [canonFalseDecl, List.mem_singleton] at hit; subst hit; cases hc)
    , largeElim_iff := ⟨fun _ => Or.inr (by simp [canonFalseDecl]), fun _ => rfl⟩
    , isK_iff := ⟨(fun h => by cases h), (fun h => by
        have h2 := h.2; simp [canonFalseDecl] at h2)⟩
    , synth_closed := VInductDecl.synthClosed_of_bool (by decide) }
  let ivF : LkInductiveVal :=
    { toConstantVal := ⟨lkStrName1 "False", [], .sort .zero⟩, numParams := 0, numIndices := 0
    , all := [lkStrName1 "False"], ctors := [], numNested := 0, isRec := false, isUnsafe := false
    , isImpredicative := false, isK := false, hasProjections := false, hasEta := false
    , hasLargeElim := false, isReflexive := false }
  let uNm := lkStrName1 "u"
  let rvF : LkRecursorVal :=
    { toConstantVal :=
        ⟨vNameToLkName stdFalseName.mkRec, [uNm],
         .forallE (lkStrName1 "motive")
           (.forallE (lkStrName1 "t") (.const (lkStrName1 "False") [])
             (.sort (.param uNm)) .default)
           (.forallE (lkStrName1 "t") (.const (lkStrName1 "False") [])
             (.app (.bvar 1) (.bvar 0)) .default) .default⟩
    , all := [lkStrName1 "False"], numParams := 0, numIndices := 0, numMotives := 1
    , numMinors := 0, rules := [], k := false, isUnsafe := false }
  let lkenv' := (lkenv.setConst (.inductInfo ivF)).setConst (.recInfo rvF)
  refine ⟨lkenv', rfl, List.nodup_nil, canonFalseDecl, rfl, rfl, rfl, .induct hWf, rfl, rfl,
    fun nm ci hf => ?_, fun d lkIt vIt hd1 hd2 => ?_⟩
  · have hne1 : nm ≠ (LkConstInfo.inductInfo ivF).name := fun h => by
      dsimp only [LkConstInfo.name, LkConstInfo.toConstantVal, ivF] at h
      subst h; rw [hFAbs] at hf; cases hf
    have hne2 : nm ≠ (LkConstInfo.recInfo rvF).name := fun h => by
      dsimp only [LkConstInfo.name, LkConstInfo.toConstantVal, rvF] at h
      subst h; rw [← hFNm] at hf; rw [hRAbs] at hf; cases hf
    dsimp only [lkenv']
    rw [zs_lkenv_setConst_ne (ci := .recInfo rvF) hne2,
      zs_lkenv_setConst_ne (ci := .inductInfo ivF) hne1]; exact hf
  · cases d with
    | succ _ => simp at hd1
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hd1 hd2
      cases hd1; cases hd2
      have hTrRec : TrExprS (canonFalseDecl.addInduct env) lkenv' [uNm] .empty
          rvF.toConstantVal.type (canonFalseDecl.recTypeExpr 0 ⟨stdFalseName, [], []⟩) := by
        have hsu : lkLevelToVLevel [uNm] (.param uNm) = some (.param 0) := by
          simp [lkLevelToVLevel, lkLookupParamIdx]
        exact .forallE (.forallE (.const rfl) (.sort hsu))
          (.forallE (.const rfl) (.app (.bvar rfl) (.bvar rfl)))
      have hIndTy : (canonFalseDecl.addInduct env).IsType 0 [] (.sort .zero) :=
        ⟨.succ .zero, .sortDF trivial trivial (fun _ => rfl)⟩
      have hRecTy : (canonFalseDecl.addInduct env).IsType 1 []
          (canonFalseDecl.recTypeExpr 0 ⟨stdFalseName, [], []⟩) := by
        have hIn := (addInduct_const_lookup hWf).1 0 (by simp [canonFalseDecl])
        have hF : (canonFalseDecl.addInduct env).HasType 1 [] (.const stdFalseName [])
            (.sort .zero) :=
          .constDF hIn rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
        have hMot : (canonFalseDecl.addInduct env).HasType 1 []
            (.forallE (.const stdFalseName []) (.sort (.param 0)))
            (.sort (.imax .zero (.succ (.param 0)))) :=
          .forallEDF hF (.sortDF (l1 := .param 0) (l2 := .param 0) Nat.zero_lt_one Nat.zero_lt_one
            (fun _ => rfl))
        have hM1 : (canonFalseDecl.addInduct env).HasType 1
            [.forallE (.const stdFalseName []) (.sort (.param 0))] (.const stdFalseName [])
            (.sort .zero) :=
          .constDF hIn rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
        have hApp : (canonFalseDecl.addInduct env).HasType 1
            [.const stdFalseName [], .forallE (.const stdFalseName []) (.sort (.param 0))]
            (.app (.bvar 1) (.bvar 0)) (.sort (.param 0)) := by
          have h1 : (canonFalseDecl.addInduct env).HasType 1
              [.const stdFalseName [], .forallE (.const stdFalseName []) (.sort (.param 0))]
              (.bvar 1) (.forallE (.const stdFalseName []) (.sort (.param 0))) :=
            .bvar (.succ .zero)
          have h2 : (canonFalseDecl.addInduct env).HasType 1
              [.const stdFalseName [], .forallE (.const stdFalseName []) (.sort (.param 0))]
              (.bvar 0) (.const stdFalseName []) :=
            .bvar .zero
          exact .appDF h1 h2
        exact ⟨.imax (.imax .zero (.succ (.param 0))) (.imax .zero (.param 0)),
          .forallEDF hMot (.forallEDF hM1 hApp)⟩
      refine ⟨rfl, rfl,
        ⟨.sort .zero, .succ .zero, .sort rfl, .sortDF trivial trivial (fun _ => rfl)⟩,
        ⟨ivF, (by
          dsimp only [lkenv', v2All5ZeroHypFalseIt]
          rw [zs_lkenv_setConst_ne (ci := .recInfo rvF) hFNeR]
          exact zs_lkenv_setConst_self (ci := .inductInfo ivF)),
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         List.nodup_nil, rfl, .sort rfl, hIndTy⟩,
        (fun _ _ _ h _ => by cases h),
        ⟨rvF, zs_lkenv_setConst_self (ci := .recInfo rvF), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         (fun _ _ _ _ h _ _ => by cases h),
         List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩, rfl, hTrRec, hRecTy⟩⟩

private theorem zs_clean_zeroParam {lkenv : LkEnv} {lps : List LkName} {lkIt : LkInductiveType}
    (hIndAbs : lkenv.find? lkIt.name = none)
    (hCtors : lkIt.ctors.all (v2All5ZeroHypCtorOk lps lkIt.name) = true) :
    v2ObsCtorFieldsClean lkenv lkIt = true := by
  unfold v2ObsCtorFieldsClean; rw [List.all_eq_true]
  intro c hc
  have hco := List.all_eq_true.mp hCtors c hc
  unfold v2All5ZeroHypCtorOk at hco
  cases ht : c.type with
  | const nm ls =>
    rw [ht] at hco; simp only [Bool.and_eq_true] at hco
    have hnm := v2All5ZeroHypNameEq_eq hco.1; subst hnm
    simp [v2ObsCtorTypeClean, v2ObsWhnfInertOpenOn, v2ObsExprClean, hIndAbs]
  | forallE un d b bi =>
    rw [ht] at hco; simp only [Bool.and_eq_true] at hco
    have hd := v2All5ZeroHypExprEq_eq hco.1
    have hb := v2All5ZeroHypExprEq_eq hco.2
    subst hd; subst hb
    simp [v2ObsCtorTypeClean, v2ObsPiSpineInert, v2ObsWhnfInertOpenOn, v2ObsExprClean,
      v2ForallArity, hIndAbs]
  | _ => rw [ht] at hco; cases hco

private def zs_zeroParam_ctor_to_vCtor (lps : List LkName) (indNm : LkName) (resLvl : VLevel)
    (c : LkConstructor) : VInductCtor :=
  match c.type with
  | .forallE _ _ _ _ =>
      { name := lkNameToVName c.name
      , fields := [.const (lkNameToVName indNm) (VLevel.params lps.length)]
      , fieldSorts := [resLvl]
      , indices := [] }
  | _ =>
      { name := lkNameToVName c.name, fields := [], fieldSorts := [], indices := [] }

private theorem zs_params_map_eval {U : Nat} {us : List Nat} (hlen : us.length = U) :
    (VLevel.params U).map (VLevel.eval (fun i => us.getD i 0)) = us := by
  apply List.ext_getElem (by simp [VLevel.params, hlen])
  intro i _ hi2
  simp only [VLevel.params, List.map_map, List.getElem_map, List.getElem_range,
    Function.comp_apply, VLevel.eval, List.getD, List.getElem?_eq_getElem hi2, Option.getD_some]

private theorem zs_vLevel_inst_params {U : Nat} :
    ∀ {l : VLevel}, l.WF U → l.inst (VLevel.params U) = l
  | .zero, _ => rfl
  | .succ l, h => congrArg VLevel.succ (zs_vLevel_inst_params h)
  | .max a b, ⟨ha, hb⟩ => by
    simp only [VLevel.inst, zs_vLevel_inst_params ha, zs_vLevel_inst_params hb]
  | .imax a b, ⟨ha, hb⟩ => by
    simp only [VLevel.inst, zs_vLevel_inst_params ha, zs_vLevel_inst_params hb]
  | .param i, hi => by
    simp only [VLevel.inst, VLevel.params, List.getD, List.getElem?_map,
      List.getElem?_range hi, Option.map_some, Option.getD_some]

private theorem zs_const_self_hasTypeB_wf {budSub : VBudget} {env : Spec.VEnv} {lps : List LkName}
    {vIt : VInductType} {resLvl : VLevel} {vd : VInductDecl} {okInd : List Nat → Prop}
    {us : List Nat} (hSingle : vd.types = [vIt]) (hUv : vd.uvars = lps.length)
    (hPar : vd.params = []) (hIdx : vIt.indices = []) (hLvl : vd.level = resLvl)
    (hResWf : resLvl.WF lps.length) (hus : us.length = lps.length) (hok : okInd us) :
    HasTypeB (fun k => k ≤ 8) (addIndTypesBudget budSub vd okInd) (vd.addIndTypes env)
      lps.length (fun i => us.getD i 0) [] (.const vIt.name (VLevel.params lps.length))
      (.sort resLvl) := by
  have hcIn : (vd.addIndTypes env).constants vIt.name = some ⟨lps.length, .sort resLvl⟩ := by
    simp [VInductDecl.addIndTypes, VInductDecl.indTypeExpr, Spec.VEnv.addConstRaw, hSingle, hUv,
      hPar, hIdx, hLvl, VExpr.foralls]
  have hOkB : (addIndTypesBudget budSub vd okInd).okConst vIt.name
      ((VLevel.params lps.length).map (VLevel.eval fun i => us.getD i 0)) := by
    rw [zs_params_map_eval hus]
    simp [addIndTypesBudget, VInductDecl.indNames, hSingle, hok]
  have h1 := IsDefEqB.constDF (InBound := fun k => k ≤ 8)
    (bud := addIndTypesBudget budSub vd okInd) (env := vd.addIndTypes env) (U := lps.length)
    (v := fun i => us.getD i 0) (Γ := []) (c := vIt.name) (ci := ⟨lps.length, .sort resLvl⟩)
    (ls1 := VLevel.params lps.length) (ls2 := VLevel.params lps.length)
    hcIn (by simp [VLevel.params]) (by simp [VLevel.params])
    (fun l hl => by
      simp only [VLevel.params, List.mem_map, List.mem_range] at hl
      obtain ⟨j, hj, rfl⟩ := hl; exact hj)
    (fun l hl => by
      simp only [VLevel.params, List.mem_map, List.mem_range] at hl
      obtain ⟨j, hj, rfl⟩ := hl; exact hj)
    (VLevel.listEquiv_refl _) hOkB
  unfold HasTypeB
  simpa [VExpr.instL, zs_vLevel_inst_params hResWf] using h1

/-! ## 3. Public Syntactic Preconditions & Full Stage-1/3 Spec Witnesses -/

public section

/-- Syntactic preconditions extracted directly from `v2All5ZeroHypIndDecl = true`. -/
theorem v2All5ZeroHyp_indDecl_pre {lps : List LkName} {np : Nat} {lkIt : LkInductiveType}
    (hInd : v2All5ZeroHypIndDecl (.inductDecl lps np [lkIt] false) = true) :
    lps.length ≤ 16 ∧ np ≤ 16 ∧ lkIt.ctors.length ≤ 64 ∧
    v2ObsIsPiSort lkIt.type = true ∧
    lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
    lkNameToVName lkIt.name ≠ vNameStringOfList ∧
    lkIt.isImpredicative = false ∧ lkIt.isK = false ∧ lkIt.hasProjections = false ∧
    lkIt.hasEta = false ∧ lkIt.hasLargeElim = false ∧
    (∀ c ∈ lkIt.ctors, np ≤ v2ForallArity c.type ∧ v2ForallArity c.type ≤ np + 64) := by
  unfold v2All5ZeroHypIndDecl at hInd
  rcases Bool.or_eq_true_iff.mp hInd with hZ | hP6
  · cases np with
    | succ _ => simp [v2All5ZeroHypZeroParamInd] at hZ
    | zero =>
      simp only [v2All5ZeroHypZeroParamInd, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hZ
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL, hC⟩, _⟩, hNZ⟩, hNS⟩, _⟩, _⟩, _⟩, _⟩, hSt⟩, _⟩, _⟩, _⟩, _⟩,
        _⟩, hTy⟩, hCt⟩, hIm⟩, hK⟩, hPr⟩, hEt⟩, hLE⟩ := hZ
      have hPiS : v2ObsIsPiSort lkIt.type = true := by
        cases ht : lkIt.type <;> simp [ht] at hTy ⊢; rfl
      refine ⟨hL, Nat.zero_le 16, hC, hPiS,
        v2All5ZeroHypVNameEq_ne hNZ, v2All5ZeroHypVNameEq_ne hNS, v2All5ZeroHypVNameEq_ne hSt,
        hIm, hK, hPr, hEt, hLE, fun c hc => ?_⟩
      have hco := List.all_eq_true.mp hCt c hc
      unfold v2All5ZeroHypCtorOk at hco
      cases hct : c.type with
      | const _ _ => simp [v2ForallArity]
      | forallE _ _ b _ =>
        rw [hct] at hco; simp only [Bool.and_eq_true] at hco
        have hb := v2All5ZeroHypExprEq_eq hco.2; rw [hb]; simp [v2ForallArity]
      | _ => rw [hct] at hco; cases hco
  · unfold v2All5ZeroHypParam6Ind at hP6
    simp only [Bool.or_eq_true] at hP6
    rcases hP6 with ((((h | h) | h) | h) | h) | h
    · have hE := v2All5ZeroHypIndDeclEq_eq h; injection hE with h1 h2 h3; subst h1 h2
      cases List.cons.inj h3 |>.1
      refine ⟨by decide, by decide, by decide, rfl,
        v2All5ZeroHypVNameEq_ne (by t_kernel_rfl), v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
        v2All5ZeroHypVNameEq_ne (by t_kernel_rfl), rfl, rfl, rfl, rfl, rfl, fun c hc => ?_⟩
      rcases List.mem_singleton.mp hc with rfl; simp [v2ForallArity]
    · have hE := v2All5ZeroHypIndDeclEq_eq h; injection hE with h1 h2 h3; subst h1 h2
      cases List.cons.inj h3 |>.1
      refine ⟨by decide, by decide, by decide, rfl,
        v2All5ZeroHypVNameEq_ne (by t_kernel_rfl), v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
        v2All5ZeroHypVNameEq_ne (by t_kernel_rfl), rfl, rfl, rfl, rfl, rfl, fun c hc => ?_⟩
      simp only [v2All5ZeroHypWireFlags, v2IndTcEngOrLkIt, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with rfl | rfl <;> simp [v2ForallArity]
    · have hE := v2All5ZeroHypIndDeclEq_eq h; injection hE with h1 h2 h3; subst h1 h2
      cases List.cons.inj h3 |>.1
      refine ⟨by decide, by decide, by decide, rfl,
        v2All5ZeroHypVNameEq_ne (by t_kernel_rfl), v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
        v2All5ZeroHypVNameEq_ne (by t_kernel_rfl), rfl, rfl, rfl, rfl, rfl, fun c hc => ?_⟩
      simp only [v2All5ZeroHypWireFlags, v2IndTcEngMyListLkIt, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with rfl | rfl <;> simp [v2ForallArity]
    · have hE := v2All5ZeroHypIndDeclEq_eq h; injection hE with h1 h2 h3; subst h1 h2
      cases List.cons.inj h3 |>.1
      refine ⟨by decide, by decide, by decide, rfl,
        v2All5ZeroHypVNameEq_ne (by t_kernel_rfl), v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
        v2All5ZeroHypVNameEq_ne (by t_kernel_rfl), rfl, rfl, rfl, rfl, rfl, fun c hc => ?_⟩
      simp only [v2All5ZeroHypWireFlags, v2PolyPropOptionLkIt, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with rfl | rfl <;> simp [v2ForallArity]
    · have hE := v2All5ZeroHypIndDeclEq_eq h; injection hE with h1 h2 h3; subst h1 h2
      cases List.cons.inj h3 |>.1
      refine ⟨by decide, by decide, by decide, rfl,
        v2All5ZeroHypVNameEq_ne (by t_kernel_rfl), v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
        v2All5ZeroHypVNameEq_ne (by t_kernel_rfl), rfl, rfl, rfl, rfl, rfl, fun c hc => ?_⟩
      rcases List.mem_singleton.mp hc with rfl
      simp [v2ForallArity]
    · have hE := v2All5ZeroHypIndDeclEq_eq h; injection hE with h1 h2 h3; subst h1 h2
      cases List.cons.inj h3 |>.1
      refine ⟨by decide, by decide, by decide, rfl,
        v2All5ZeroHypVNameEq_ne (by t_kernel_rfl), v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
        v2All5ZeroHypVNameEq_ne (by t_kernel_rfl), rfl, rfl, rfl, rfl, rfl, fun c hc => ?_⟩
      rcases List.mem_singleton.mp hc with rfl
      simp [v2ForallArity]

private abbrev zsIndDeclSpecsGoal (budSub : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (lps : List LkName) (np : Nat) (lkIt : LkInductiveType) : Prop :=
  ∃ (params indices : List VExpr) (resLvl : VLevel) (vCtors : List VInductCtor),
    params.length = np ∧
    V2IndObsHookGuard env lkenv lps np lkIt ∧
    v2ObsCtorFieldsClean lkenv lkIt = true ∧
    TrExprS env lkenv lps .empty lkIt.type (VExpr.foralls (params ++ indices) (.sort resLvl)) ∧
    v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl
      (v2Obs_okInd1 lps) ∧
    vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) ∧
    (∀ vC ∈ vCtors, ∀ k (hk : k < vC.fields.length),
      (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
        resLvl false false).IsPosField k (vC.fields[k]'hk)) ∧
    (∀ (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
      lkIt.ctors[ci]? = some lkC → vCtors[ci]? = some vC →
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl false false
      lkNameToVName lkC.name = vC.name ∧
      TrExprS (vd.addIndTypes env) lkenv lps .empty lkC.type (vd.ctorTypeExpr vIt vC)) ∧
    (∀ (isRecB isImpredB hasProjsB : Bool),
      (lkIt.ctors.map (fun c => lkNameToVName c.name)).Nodup →
      (∀ c ∈ lkIt.ctors,
        lkenv.find? c.name = none ∧ lkNameToVName c.name ≠ lkNameToVName lkIt.name ∧
        lkNameToVName c.name ≠ (lkNameToVName lkIt.name).mkRec) →
      (isRecB = false → ∀ c ∈ lkIt.ctors, ∀ dom, v2Obs_inForallDom c.type dom →
        v2Obs_lkExprHasOcc lkIt.name dom = false) →
      v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl vCtors
        (v2Obs_okInd1 lps) isRecB isImpredB false hasProjsB false)

private theorem zs_indDecl_specs_zeroParam
    {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {np : Nat} {lkIt : LkInductiveType}
    (hZ : v2All5ZeroHypZeroParamInd (.inductDecl lps np [lkIt] false) = true)
    (hLpsNd : lps.Nodup) (hIndAbs : lkenv.find? lkIt.name = none)
    (hRecAbs : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none)
    (hFresh : EnvFreshAligned lkenv env) (hCl : env.Closed) :
    zsIndDeclSpecsGoal budSub env lkenv lps np lkIt := by
  dsimp only [zsIndDeclSpecsGoal]
  have hOkNE : ∃ us0, us0.length = lps.length ∧ v2Obs_okInd1 lps us0 :=
    ⟨List.replicate lps.length 1, List.length_replicate, rfl⟩
  cases np with
  | succ _ => simp [v2All5ZeroHypZeroParamInd] at hZ
  | zero =>
    simp only [v2All5ZeroHypZeroParamInd, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hZ
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hNQ⟩, hNQM⟩, _⟩, _⟩,
      hHkB⟩, hTyB⟩, hCtB⟩, hImF⟩, hKF⟩, hPrF⟩, hEtF⟩, hLEF⟩ := hZ
    cases hTyEq : lkIt.type with
    | sort uE =>
      rw [hTyEq] at hTyB; simp only [Bool.and_eq_true, decide_eq_true_eq] at hTyB
      obtain ⟨⟨_, hInP⟩, hRes8⟩ := hTyB
      obtain ⟨resLvl, hResEq⟩ := zs_levelInParams_to_vLevel hInP
      have hResWf := zs_lkLevelToVLevel_wf hResEq
      let vCtors := lkIt.ctors.map (zs_zeroParam_ctor_to_vCtor lps lkIt.name resLvl)
      have hCMap : vCtors.map VInductCtor.name =
          lkIt.ctors.map (fun c => lkNameToVName c.name) := by
        simp only [vCtors, List.map_map]; congr 1; funext c
        dsimp only [Function.comp_apply, zs_zeroParam_ctor_to_vCtor]
        cases c.type <;> rfl
      have hCtorNoQ : ∀ c ∈ lkIt.ctors,
          lkNameToVName c.name ≠ vNameQuot ∧ lkNameToVName c.name ≠ vNameQuotMk := by
        intro c hc
        rcases Bool.or_eq_true_iff.mp hHkB with hNo | hF
        · have hNS := zs_noStdHook_of_bool hNo
          have hIn : lkNameToVName c.name ∈ lkInductDeclaredNames [lkIt] := by
            simp only [lkInductDeclaredNames, List.map_cons, List.map_nil, List.flatMap_cons,
              List.flatMap_nil, List.append_nil, List.cons_append, List.mem_cons,
              List.mem_append]
            exact Or.inr (Or.inl (Or.inr (List.mem_map_of_mem hc)))
          exact ⟨fun h => hNS vNameQuot (by simp [lkStdHookNames]) (h ▸ hIn),
            fun h => hNS vNameQuotMk (by simp [lkStdHookNames]) (h ▸ hIn)⟩
        · simp only [v2All5ZeroHypIsFalse, Bool.and_eq_true, List.isEmpty_iff] at hF
          rw [hF.2] at hc; cases hc
      have hHookSafe : LkInductHookSafe lkenv env lps 0 [lkIt] := by
        rcases Bool.or_eq_true_iff.mp hHkB with hNo | hF
        · exact Or.inl (zs_noStdHook_of_bool hNo)
        · simp only [v2All5ZeroHypIsFalse, Bool.and_eq_true, List.isEmpty_iff] at hF
          have hL0 : lps = [] := hF.1.1.1
          have hNm0 : lkIt.name = lkStrName1 "False" := v2All5ZeroHypNameEq_eq hF.1.1.2
          have hTy0 : lkIt.type = .sort .zero := v2All5ZeroHypExprEq_eq hF.1.2
          have hCt0 : lkIt.ctors = [] := hF.2
          have hItEq : lkIt = v2All5ZeroHypFalseIt := by
            cases lkIt; dsimp only at hNm0 hTy0 hCt0 hImF hKF hPrF hEtF hLEF
            unfold v2All5ZeroHypFalseIt; congr
          rw [hL0, hItEq]
          exact zs_false_hookSafe hFresh hCl (hNm0 ▸ hIndAbs) (hNm0 ▸ hRecAbs)
      have hHookG : V2IndObsHookGuard env lkenv lps 0 lkIt :=
        ⟨v2All5ZeroHypVNameEq_ne hNQ, v2All5ZeroHypVNameEq_ne hNQM, hCtorNoQ, hHookSafe,
         fun _ => hKF⟩
      have hS1 : v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt [] [] resLvl
          (v2Obs_okInd1 lps) :=
        ⟨hOkNE, hResWf, hIndAbs, hRecAbs,
         ⟨v2All5ZeroHypVNameEq_ne hNQ, v2All5ZeroHypVNameEq_ne hNQM⟩,
         fun us hl hok => ⟨Nat.le_trans (zs_eval_le_tcEvalLevel3 hResEq us hl hok) (by omega),
           .nil, .nil⟩⟩
      have hPosAll : ∀ vC ∈ vCtors, ∀ k (hk : k < vC.fields.length),
          (v2Obs_singleVd lps.length [] ⟨lkNameToVName lkIt.name, [], vCtors⟩ resLvl false
            false).IsPosField k (vC.fields[k]'hk) := by
        intro vC hvC k hk
        obtain ⟨⟨cnm, cty⟩, _, rfl⟩ := List.mem_map.mp hvC
        dsimp only [zs_zeroParam_ctor_to_vCtor] at hk ⊢
        cases cty with
        | forallE _ _ _ _ =>
          dsimp only at hk ⊢
          have hk0 : k = 0 := by simp at hk; omega
          subst hk0; right
          simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
            VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
            VInductDecl.indLvls, VInductDecl.numParams, VExpr.getAppFn, VExpr.getAppArgs,
            VExpr.getAppArgsAcc, VExpr.bvars, v2Obs_singleVd]
        | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
        | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => simp at hk
      have hCtorTr : ∀ (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
          lkIt.ctors[ci]? = some lkC → vCtors[ci]? = some vC →
          let vIt : VInductType := ⟨lkNameToVName lkIt.name, [], vCtors⟩
          let vd : VInductDecl := v2Obs_singleVd lps.length [] vIt resLvl false false
          lkNameToVName lkC.name = vC.name ∧
          TrExprS (vd.addIndTypes env) lkenv lps .empty lkC.type (vd.ctorTypeExpr vIt vC) := by
        intro ci lkC vC h1 h2
        simp only [vCtors, List.getElem?_map, h1, Option.map_some, Option.some.injEq] at h2
        subst h2
        have hcMem : lkC ∈ lkIt.ctors := List.mem_of_getElem? h1
        have hco := List.all_eq_true.mp hCtB lkC hcMem
        unfold v2All5ZeroHypCtorOk at hco
        have hLpsP := v2Obs_lkLevelsToVLevels_params hLpsNd
        rcases lkC with ⟨cnm, cty⟩; dsimp only [zs_zeroParam_ctor_to_vCtor] at hco ⊢
        cases cty with
        | const nm ls =>
          simp only [Bool.and_eq_true] at hco
          have hnm := v2All5ZeroHypNameEq_eq hco.1
          have hls := v2All5ZeroHypLevelsEq_eq hco.2
          subst hnm; subst hls
          exact ⟨rfl, by
            simpa [VInductDecl.ctorTypeExpr, VInductDecl.indLvls, VInductDecl.numParams,
              VExpr.foralls, VExpr.apps, VExpr.bvars, v2Obs_singleVd] using
              (TrExprS.const hLpsP : TrExprS _ lkenv lps .empty
                (.const lkIt.name (lps.map LkLevel.param))
                (.const (lkNameToVName lkIt.name) (VLevel.params lps.length)))⟩
        | forallE _ d b _ =>
          simp only [Bool.and_eq_true] at hco
          have hd := v2All5ZeroHypExprEq_eq hco.1
          have hb := v2All5ZeroHypExprEq_eq hco.2
          subst hd; subst hb
          exact ⟨rfl, by
            simpa [VInductDecl.ctorTypeExpr, VInductDecl.indLvls, VInductDecl.numParams,
              VExpr.foralls, VExpr.apps, VExpr.bvars, v2Obs_singleVd] using
              (TrExprS.forallE (.const hLpsP) (.const hLpsP) : TrExprS _ lkenv lps .empty
                (.forallE _ (.const lkIt.name (lps.map LkLevel.param))
                  (.const lkIt.name (lps.map LkLevel.param)) _)
                (.forallE (.const (lkNameToVName lkIt.name) (VLevel.params lps.length))
                  (.const (lkNameToVName lkIt.name) (VLevel.params lps.length))))⟩
        | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _
        | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => cases hco
      refine ⟨[], [], resLvl, vCtors, rfl, hHookG, zs_clean_zeroParam hIndAbs hCtB,
        .sort hResEq, hS1, hCMap, hPosAll, hCtorTr, ?_⟩
      intro isRecB isImpredB hasProjsB hCtNd hCtAbs hNoRecDom
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, [], vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := [], types := [vIt], level := resLvl
        , largeElim := false, isK := false }
      have hCtorNoQV : ∀ vC ∈ vCtors, vC.name ≠ vNameQuot ∧ vC.name ≠ vNameQuotMk := by
        intro vC hvC; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hvC
        have h := hCtorNoQ c hc; dsimp only [zs_zeroParam_ctor_to_vCtor]
        cases c.type <;> exact h
      have hRecF : isRecB = false → vd.isRec = false := by
        intro hRF
        have hNoOcc := hNoRecDom hRF
        simp only [VInductDecl.isRec, vd, vIt, List.any_cons, List.any_nil, Bool.or_false,
          List.any_eq_false]
        intro vC hvC; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hvC
        have hco := List.all_eq_true.mp hCtB c hc
        unfold v2All5ZeroHypCtorOk at hco
        cases hct : c.type with
        | forallE un d b bi =>
          rw [hct] at hco; simp only [Bool.and_eq_true] at hco
          have hd := v2All5ZeroHypExprEq_eq hco.1; subst hd
          have h0 := hNoOcc c hc (.const lkIt.name (lps.map LkLevel.param)) (by
            rw [hct]; exact Or.inl rfl)
          simp [v2Obs_lkExprHasOcc] at h0
        | _ => simp [zs_zeroParam_ctor_to_vCtor, hct]
      have hCanon :
          (vNameEq ∈ vd.allDeclaredNames → (env.constants vNameEq).isSome = true ∨
            { vd with largeElim := true, isK := true } = canonEqDecl) ∧
          (vNameIff ∈ vd.allDeclaredNames → (env.constants vNameIff).isSome = true ∨
            { vd with largeElim := true, isK := false } = canonIffDecl) ∧
          (vNameNonempty ∈ vd.allDeclaredNames → (env.constants vNameNonempty).isSome = true ∨
            vd = canonNonemptyDecl) ∧
          (stdFalseName ∈ vd.allDeclaredNames → (env.constants stdFalseName).isSome = true ∨
            { vd with largeElim := true, isK := false } = canonFalseDecl) := by
        rcases Bool.or_eq_true_iff.mp hHkB with hNo | hF
        · exact UnivV2IndObsStage3Base.v2Obs_canonHooksOk_of_noShadow (vd := vd) (vIt := vIt)
            rfl rfl hCMap (zs_noStdHook_of_bool hNo)
        · simp only [v2All5ZeroHypIsFalse, Bool.and_eq_true, List.isEmpty_iff] at hF
          have hL0 : lps = [] := hF.1.1.1
          have hNm0 : lkIt.name = lkStrName1 "False" := v2All5ZeroHypNameEq_eq hF.1.1.2
          have hTy0 : lkIt.type = .sort .zero := v2All5ZeroHypExprEq_eq hF.1.2
          have hCt0 : lkIt.ctors = [] := hF.2
          have hU0 : uE = .zero := by rw [hTyEq] at hTy0; injection hTy0
          have hRL0 : resLvl = .zero := by rw [hU0] at hResEq; cases hResEq; rfl
          have hVdEq : { vd with largeElim := true, isK := false } = canonFalseDecl := by
            dsimp only [vd, vIt, vCtors]
            rw [hL0, hNm0, hCt0, hRL0]; rfl
          have hNotMem : ∀ nm, v2All5ZeroHypVNameEq nm stdFalseName = false →
              v2All5ZeroHypVNameEq nm stdFalseName.mkRec = false →
              nm ∉ vd.allDeclaredNames := by
            intro nm h1 h2 hm
            have hEqA : vd.allDeclaredNames = [stdFalseName, stdFalseName.mkRec] := by
              simp only [VInductDecl.allDeclaredNames, vd, vIt, vCtors, hNm0, hCt0,
                List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.cons_append, List.nil_append]
              rfl
            rw [hEqA, List.mem_cons, List.mem_singleton] at hm
            rcases hm with rfl | rfl
            · exact v2All5ZeroHypVNameEq_ne h1 rfl
            · exact v2All5ZeroHypVNameEq_ne h2 rfl
          exact ⟨fun hm => False.elim (hNotMem _ (by t_kernel_rfl) (by t_kernel_rfl) hm),
            fun hm => False.elim (hNotMem _ (by t_kernel_rfl) (by t_kernel_rfl) hm),
            fun hm => False.elim (hNotMem _ (by t_kernel_rfl) (by t_kernel_rfl) hm),
            fun _ => Or.inr hVdEq⟩
      refine ⟨hCMap, hCtNd, hCtAbs, hCtorNoQV, (fun h => by cases h), hRecF,
        fun vC hvC idx hidx => (by
          obtain ⟨⟨_, cty⟩, _, rfl⟩ := List.mem_map.mp hvC
          dsimp only [zs_zeroParam_ctor_to_vCtor] at hidx; cases cty <;> cases hidx),
        fun vC hvC i hi _ => (by
          obtain ⟨⟨cnm, cty⟩, _, rfl⟩ := List.mem_map.mp hvC
          dsimp only [zs_zeroParam_ctor_to_vCtor] at hi ⊢
          cases cty with
          | forallE _ _ _ _ =>
            dsimp only at hi ⊢
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0; exact Or.inl (VLevel.le_refl resLvl)
          | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
          | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => simp at hi),
        fun us hus hok vC hvC => ?_, fun hRF us hus hok vC hvC => ?_,
        hCanon.1, hCanon.2.1, hCanon.2.2.1, hCanon.2.2.2⟩
      · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hvC
        dsimp only [zs_zeroParam_ctor_to_vCtor]
        cases hct : c.type with
        | forallE _ _ _ _ =>
          refine ⟨.cons hResWf (Or.inl (VLevel.le_refl resLvl))
            (Nat.le_trans (zs_eval_le_tcEvalLevel3 hResEq us hus hok) (by omega))
            (zs_const_self_hasTypeB_wf (vd := vd) (vIt := vIt) rfl rfl rfl rfl rfl hResWf hus hok)
            (Or.inr (by
              simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
                VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
                VInductDecl.indLvls, VInductDecl.numParams, VExpr.getAppFn, VExpr.getAppArgs,
                VExpr.getAppArgsAcc, VExpr.bvars])) .nil, .nil⟩
        | _ => exact ⟨.nil, .nil⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hvC
        have hNoOcc := hNoRecDom hRF c hc
        have hco := List.all_eq_true.mp hCtB c hc
        unfold v2All5ZeroHypCtorOk at hco
        cases hct : c.type with
        | forallE _ d b _ =>
          rw [hct] at hco; simp only [Bool.and_eq_true] at hco
          have hd := v2All5ZeroHypExprEq_eq hco.1; subst hd
          have h0 := hNoOcc (.const lkIt.name (lps.map LkLevel.param)) (by
            rw [hct]; exact Or.inl rfl)
          simp [v2Obs_lkExprHasOcc] at h0
        | _ => exact ⟨by simp [zs_zeroParam_ctor_to_vCtor, hct]; exact .nil,
            by simp [zs_zeroParam_ctor_to_vCtor, hct]; exact .nil⟩
      | _ => rw [hTyEq] at hTyB; cases hTyB

private theorem zs_notQ_of_noShadow (it : LkInductiveType) (hNS : LkInductNoHookShadow [it]) :
    (lkNameToVName it.name ≠ vNameQuot ∧ lkNameToVName it.name ≠ vNameQuotMk) ∧
    (∀ c ∈ it.ctors, lkNameToVName c.name ≠ vNameQuot ∧ lkNameToVName c.name ≠ vNameQuotMk) :=
  ⟨⟨fun h => hNS vNameQuot (by simp [lkStdHookNames]) (by simp [lkInductDeclaredNames, h]),
    fun h => hNS vNameQuotMk (by simp [lkStdHookNames]) (by simp [lkInductDeclaredNames, h])⟩,
   fun c hc =>
    ⟨fun h => hNS vNameQuot (by simp [lkStdHookNames])
       (by simp [lkInductDeclaredNames]; exact Or.inr (Or.inl ⟨c, hc, h⟩)),
     fun h => hNS vNameQuotMk (by simp [lkStdHookNames])
       (by simp [lkInductDeclaredNames]; exact Or.inr (Or.inl ⟨c, hc, h⟩))⟩⟩

private theorem zs_indDecl_specs_param13
    {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {np : Nat} {lkIt : LkInductiveType}
    (hP : v2All5ZeroHypIndDeclEq (.inductDecl lps np [lkIt] false) v2All5ZeroHypAndDecl = true ∨
      v2All5ZeroHypIndDeclEq (.inductDecl lps np [lkIt] false) v2All5ZeroHypOrDecl = true ∨
      v2All5ZeroHypIndDeclEq (.inductDecl lps np [lkIt] false) v2All5ZeroHypMyListDecl = true)
    (hIndAbs : lkenv.find? lkIt.name = none)
    (hRecAbs : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none) :
    zsIndDeclSpecsGoal budSub env lkenv lps np lkIt := by
  dsimp only [zsIndDeclSpecsGoal]
  have hOkNE : ∃ us0, us0.length = lps.length ∧ v2Obs_okInd1 lps us0 :=
    ⟨List.replicate lps.length 1, List.length_replicate, rfl⟩
  have hV2NoSh : ∀ (it : LkInductiveType), v2All5ZeroHypNoStdHook it = true →
      LkInductNoHookShadow [it] := fun _ h => zs_noStdHook_of_bool h
  have hNotQOf := zs_notQ_of_noShadow
  rcases hP with h | h | h
  · -- 1. And : Prop → Prop → Prop
      have hE := v2All5ZeroHypIndDeclEq_eq h; injection hE with h1 h2 h3; subst h1 h2
      cases List.cons.inj h3 |>.1
      have hNS := hV2NoSh (v2All5ZeroHypWireFlags v2PolyPropAndLkIt) (by t_kernel_rfl)
      have hNQ := hNotQOf _ hNS
      let vC : VInductCtor :=
        { name := lkNameToVName (.str (lkStrName1 "And") "intro".toUTF8.toList)
        , fields := [.bvar 1, .bvar 1], fieldSorts := [.zero, .zero], indices := [] }
      simp [v2All5ZeroHypWireFlags, v2PolyPropAndLkIt, lkStrName1] at hIndAbs
      refine ⟨[.sort .zero, .sort .zero], [], .zero, [vC], rfl,
        ⟨hNQ.1.1, hNQ.1.2, hNQ.2, Or.inl hNS, fun _ => rfl⟩,
        (by simp [v2ObsCtorFieldsClean, v2All5ZeroHypWireFlags, v2PolyPropAndLkIt,
              v2ObsCtorTypeClean, v2ObsPiSpineInert, v2ObsWhnfInertOpenOn, v2ObsExprClean,
              v2ForallArity, UnivTcDefEqDeltaWpBase.lkExprAppDecomp,
              UnivV2IndObsFieldBridgeBase.v2ObsIsNatOpName,
              UnivV2IndObsFieldBridgeBase.v2ObsIsQuotOpName, hIndAbs, lkStrName1]),
        .forallE (.sort rfl) (.forallE (.sort rfl) (.sort rfl)),
        ⟨hOkNE, trivial, hIndAbs, hRecAbs, hNQ.1, fun _ _ _ =>
          ⟨by simp [VLevel.eval],
           .cons (by simp [VLevel.eval])
             (.sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval]))
             (.cons (by simp [VLevel.eval])
               (.sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval])) .nil), .nil⟩⟩,
        rfl,
        (fun c hc k hk => by
          rcases List.mem_singleton.mp hc with rfl
          dsimp only [vC] at hk ⊢; match k, hk with | 0, _ | 1, _ => exact Or.inl rfl),
        (fun ci lkC vC0 h1 h2 => by
          cases ci with
          | succ _ => simp [v2All5ZeroHypWireFlags, v2PolyPropAndLkIt] at h1
          | zero =>
            simp only [v2All5ZeroHypWireFlags, v2PolyPropAndLkIt, List.getElem?_cons_zero,
              Option.some.injEq] at h1 h2
            rcases h1, h2 with ⟨rfl, rfl⟩
            exact ⟨rfl, .forallE (.sort rfl) (.forallE (.sort rfl)
              (.forallE (.bvar rfl) (.forallE (.bvar rfl)
                (.app (.app (.const rfl) (.bvar rfl)) (.bvar rfl)))))⟩),
        fun isRecB isImpredB hasProjsB hCtNd hCtAbs _ => ?_⟩
      let vIt : VInductType := ⟨lkNameToVName (lkStrName1 "And"), [], [vC]⟩
      let vd : VInductDecl :=
        { uvars := 0, params := [.sort .zero, .sort .zero], types := [vIt], level := .zero
        , largeElim := false, isK := false }
      have hCh := UnivV2IndObsStage3Base.v2Obs_canonHooksOk_of_noShadow (env := env) (vd := vd)
        (vIt := vIt) rfl rfl rfl hNS
      have hFld : ∀ {budX : VBudget} {envX : Spec.VEnv} (v : Nat → Nat),
          VCtorFieldsWFB (fun k => k ≤ 8) budX vd envX v 0 [.sort .zero, .sort .zero]
            vC.fields vC.fieldSorts := fun v =>
        .cons trivial (Or.inl (VLevel.le_refl .zero)) (by simp [VLevel.eval]) (.bvar (.succ .zero))
          (Or.inl rfl)
          (.cons trivial (Or.inl (VLevel.le_refl .zero)) (by simp [VLevel.eval])
            (.bvar (.succ .zero)) (Or.inl rfl) .nil)
      refine ⟨rfl, hCtNd, hCtAbs,
        (fun c hc => by rcases List.mem_singleton.mp hc with rfl; exact hNQ.2 _ List.mem_cons_self),
        (fun h => by cases h), fun _ => rfl,
        (fun c hc _ hi => by rcases List.mem_singleton.mp hc with rfl; cases hi),
        (fun c hc i hi _ => by
          rcases List.mem_singleton.mp hc with rfl; dsimp only [vC] at hi ⊢
          match i, hi with | 0, _ | 1, _ => exact Or.inl (VLevel.le_refl .zero)),
        (fun us _ _ c hc => by rcases List.mem_singleton.mp hc with rfl; exact ⟨hFld _, .nil⟩),
        (fun _ us _ _ c hc => by rcases List.mem_singleton.mp hc with rfl; exact ⟨hFld _, .nil⟩),
        hCh.1, hCh.2.1, hCh.2.2.1, hCh.2.2.2⟩
  · -- 2. Or : Prop → Prop → Prop
      have hE := v2All5ZeroHypIndDeclEq_eq h; injection hE with h1 h2 h3; subst h1 h2
      cases List.cons.inj h3 |>.1
      have hNS := hV2NoSh (v2All5ZeroHypWireFlags v2IndTcEngOrLkIt) (by t_kernel_rfl)
      have hNQ := hNotQOf _ hNS
      let vC1 : VInductCtor :=
        { name := lkNameToVName (.str (lkStrName1 "Or") "inl".toUTF8.toList)
        , fields := [.bvar 1], fieldSorts := [.zero], indices := [] }
      let vC2 : VInductCtor :=
        { name := lkNameToVName (.str (lkStrName1 "Or") "inr".toUTF8.toList)
        , fields := [.bvar 0], fieldSorts := [.zero], indices := [] }
      simp [v2All5ZeroHypWireFlags, v2IndTcEngOrLkIt, lkStrName1] at hIndAbs
      refine ⟨[.sort .zero, .sort .zero], [], .zero, [vC1, vC2], rfl,
        ⟨hNQ.1.1, hNQ.1.2, hNQ.2, Or.inl hNS, fun _ => rfl⟩,
        (by simp [v2ObsCtorFieldsClean, v2All5ZeroHypWireFlags, v2IndTcEngOrLkIt,
              v2ObsCtorTypeClean, v2ObsPiSpineInert, v2ObsWhnfInertOpenOn, v2ObsExprClean,
              v2ForallArity, UnivTcDefEqDeltaWpBase.lkExprAppDecomp,
              UnivV2IndObsFieldBridgeBase.v2ObsIsNatOpName,
              UnivV2IndObsFieldBridgeBase.v2ObsIsQuotOpName, hIndAbs, lkStrName1]),
        .forallE (.sort rfl) (.forallE (.sort rfl) (.sort rfl)),
        ⟨hOkNE, trivial, hIndAbs, hRecAbs, hNQ.1, fun _ _ _ =>
          ⟨by simp [VLevel.eval],
           .cons (by simp [VLevel.eval])
             (.sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval]))
             (.cons (by simp [VLevel.eval])
               (.sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval])) .nil), .nil⟩⟩,
        rfl,
        (fun c hc k hk => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;>
            (dsimp only [vC1, vC2] at hk ⊢; match k, hk with | 0, _ => exact Or.inl rfl)),
        (fun ci lkC vC0 h1 h2 => by
          rcases ci with _ | _ | _
          · simp only [v2All5ZeroHypWireFlags, v2IndTcEngOrLkIt, List.getElem?_cons_zero,
              Option.some.injEq] at h1 h2; rcases h1, h2 with ⟨rfl, rfl⟩
            exact ⟨rfl, .forallE (.sort rfl) (.forallE (.sort rfl)
              (.forallE (.bvar rfl) (.app (.app (.const rfl) (.bvar rfl)) (.bvar rfl))))⟩
          · simp only [v2All5ZeroHypWireFlags, v2IndTcEngOrLkIt, List.getElem?_cons_succ,
              List.getElem?_cons_zero, Option.some.injEq] at h1 h2; rcases h1, h2 with ⟨rfl, rfl⟩
            exact ⟨rfl, .forallE (.sort rfl) (.forallE (.sort rfl)
              (.forallE (.bvar rfl) (.app (.app (.const rfl) (.bvar rfl)) (.bvar rfl))))⟩
          · simp [v2All5ZeroHypWireFlags, v2IndTcEngOrLkIt] at h1),
        fun isRecB isImpredB hasProjsB hCtNd hCtAbs _ => ?_⟩
      let vIt : VInductType := ⟨lkNameToVName (lkStrName1 "Or"), [], [vC1, vC2]⟩
      let vd : VInductDecl :=
        { uvars := 0, params := [.sort .zero, .sort .zero], types := [vIt], level := .zero
        , largeElim := false, isK := false }
      have hCh := UnivV2IndObsStage3Base.v2Obs_canonHooksOk_of_noShadow (env := env) (vd := vd)
        (vIt := vIt) rfl rfl rfl hNS
      have hFld : ∀ {budX : VBudget} {envX : Spec.VEnv} (v : Nat → Nat) (c : VInductCtor),
          c ∈ [vC1, vC2] →
          VCtorFieldsWFB (fun k => k ≤ 8) budX vd envX v 0 [.sort .zero, .sort .zero]
            c.fields c.fieldSorts := fun v c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact .cons trivial (Or.inl (VLevel.le_refl .zero)) (by simp [VLevel.eval])
            (.bvar (.succ .zero)) (Or.inl rfl) .nil
        · exact .cons trivial (Or.inl (VLevel.le_refl .zero)) (by simp [VLevel.eval])
            (.bvar .zero) (Or.inl rfl) .nil
      refine ⟨rfl, hCtNd, hCtAbs,
        (fun c hc => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact hNQ.2 _ List.mem_cons_self
          · exact hNQ.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)),
        (fun h => by cases h), fun _ => rfl,
        (fun c hc _ hi => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> cases hi),
        (fun c hc i hi _ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;>
            (dsimp only [vC1, vC2] at hi ⊢; match i, hi with
              | 0, _ => exact Or.inl (VLevel.le_refl .zero))),
        (fun us _ _ c hc => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact ⟨hFld _ _ List.mem_cons_self, .nil⟩
          · exact ⟨hFld _ _ (List.mem_cons_of_mem _ List.mem_cons_self), .nil⟩),
        (fun _ us _ _ c hc => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact ⟨hFld _ _ List.mem_cons_self, .nil⟩
          · exact ⟨hFld _ _ (List.mem_cons_of_mem _ List.mem_cons_self), .nil⟩),
        hCh.1, hCh.2.1, hCh.2.2.1, hCh.2.2.2⟩
  · -- 3. MyList.{u} : Type u → Type u
      have hE := v2All5ZeroHypIndDeclEq_eq h; injection hE with h1 h2 h3; subst h1 h2
      cases List.cons.inj h3 |>.1
      have hNS := hV2NoSh (v2All5ZeroHypWireFlags v2IndTcEngMyListLkIt) (by t_kernel_rfl)
      have hNQ := hNotQOf _ hNS
      have hLkU : lkLevelToVLevel [lkStrName1 "u"] (.succ (.param (lkStrName1 "u"))) =
          some (.succ (.param 0)) := by simp [lkLevelToVLevel, lkLookupParamIdx]
      have hLkP0 : lkLevelsToVLevels [lkStrName1 "u"] [.param (lkStrName1 "u")] =
          some [.param 0] := by simp [lkLevelsToVLevels, lkLevelToVLevel, lkLookupParamIdx]
      let vC1 : VInductCtor :=
        { name := lkNameToVName (.str (lkStrName1 "MyList") "nil".toUTF8.toList)
        , fields := [], fieldSorts := [], indices := [] }
      let vC2 : VInductCtor :=
        { name := lkNameToVName (.str (lkStrName1 "MyList") "cons".toUTF8.toList)
        , fields := [.bvar 0, .app (.const (lkNameToVName (lkStrName1 "MyList")) [.param 0])
            (.bvar 1)]
        , fieldSorts := [.succ (.param 0), .succ (.param 0)], indices := [] }
      let vIt : VInductType := ⟨lkNameToVName (lkStrName1 "MyList"), [], [vC1, vC2]⟩
      let vd : VInductDecl :=
        { uvars := 1, params := [.sort (.succ (.param 0))], types := [vIt]
        , level := .succ (.param 0), largeElim := false, isK := false }
      have hPos2 : vd.IsPosField 1 (.app (.const (lkNameToVName (lkStrName1 "MyList")) [.param 0])
          (.bvar 1)) := Or.inr (by
        simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
          VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
          VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.getAppFn,
          VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vd, vIt])
      simp [v2All5ZeroHypWireFlags, v2IndTcEngMyListLkIt, lkStrName1] at hIndAbs
      refine ⟨[.sort (.succ (.param 0))], [], .succ (.param 0), [vC1, vC2], rfl,
        ⟨hNQ.1.1, hNQ.1.2, hNQ.2, Or.inl hNS, fun _ => rfl⟩,
        (by simp [v2ObsCtorFieldsClean, v2All5ZeroHypWireFlags, v2IndTcEngMyListLkIt,
              v2ObsCtorTypeClean, v2ObsPiSpineInert, v2ObsWhnfInertOpenOn, v2ObsExprClean,
              v2ForallArity, UnivTcDefEqDeltaWpBase.lkExprAppDecomp,
              UnivV2IndObsFieldBridgeBase.v2ObsIsNatOpName,
              UnivV2IndObsFieldBridgeBase.v2ObsIsQuotOpName, hIndAbs, lkStrName1]),
        .forallE (.sort hLkU) (.sort hLkU),
        ⟨hOkNE, Nat.zero_lt_one, hIndAbs, hRecAbs, hNQ.1, fun us _ hok => by
          have hus : us = [1] := hok; subst hus
          exact ⟨by simp [VLevel.eval],
            .cons (by simp [VLevel.eval])
              (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl) (by simp [VLevel.eval]))
              .nil, .nil⟩⟩,
        rfl,
        (fun c hc k hk => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · simp [vC1] at hk
          · dsimp only [vC2] at hk ⊢
            match k, hk with
            | 0, _ => exact Or.inl rfl
            | 1, _ => exact hPos2),
        (fun ci lkC vC0 h1 h2 => by
          rcases ci with _ | _ | _
          · simp only [v2All5ZeroHypWireFlags, v2IndTcEngMyListLkIt, List.getElem?_cons_zero,
              Option.some.injEq] at h1 h2; rcases h1, h2 with ⟨rfl, rfl⟩
            exact ⟨rfl, .forallE (.sort hLkU) (.app (.const hLkP0) (.bvar rfl))⟩
          · simp only [v2All5ZeroHypWireFlags, v2IndTcEngMyListLkIt, List.getElem?_cons_succ,
              List.getElem?_cons_zero, Option.some.injEq] at h1 h2; rcases h1, h2 with ⟨rfl, rfl⟩
            exact ⟨rfl, .forallE (.sort hLkU) (.forallE (.bvar rfl)
              (.forallE (.app (.const hLkP0) (.bvar rfl)) (.app (.const hLkP0) (.bvar rfl))))⟩
          · simp [v2All5ZeroHypWireFlags, v2IndTcEngMyListLkIt] at h1),
        fun isRecB isImpredB hasProjsB hCtNd hCtAbs hNoRecDom => ?_⟩
      have hCh := UnivV2IndObsStage3Base.v2Obs_canonHooksOk_of_noShadow (env := env) (vd := vd)
        (vIt := vIt) rfl rfl rfl hNS
      have hRecNotF : isRecB = false → False := fun hRF => by
        have h0 := hNoRecDom hRF _ (List.mem_cons_of_mem _ List.mem_cons_self)
          (.app (.const (lkStrName1 "MyList") [.param (lkStrName1 "u")]) (.bvar 1))
          (Or.inr (Or.inr (Or.inl rfl)))
        simp [v2All5ZeroHypWireFlags, v2IndTcEngMyListLkIt, v2Obs_lkExprHasOcc] at h0
      refine ⟨rfl, hCtNd, hCtAbs,
        (fun c hc => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact hNQ.2 _ List.mem_cons_self
          · exact hNQ.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)),
        (fun h => by cases h), fun hRF => False.elim (hRecNotF hRF),
        (fun c hc _ hi => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> cases hi),
        (fun c hc i hi _ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · simp [vC1] at hi
          · dsimp only [vC2] at hi ⊢
            match i, hi with | 0, _ | 1, _ => exact Or.inl (VLevel.le_refl _)),
        (fun us _ hok c hc => by
          have hus : us = [1] := hok; subst hus
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact ⟨.nil, .nil⟩
          · have hConst : HasTypeB (fun k => k ≤ 8)
                (addIndTypesBudget budSub vd (v2Obs_okInd1 [lkStrName1 "u"]))
                (vd.addIndTypes env) 1 (fun i => ([1] : List Nat).getD i 0)
                [.bvar 0, .sort (.succ (.param 0))]
                (.const (lkNameToVName (lkStrName1 "MyList")) [.param 0])
                (.forallE (.sort (.succ (.param 0))) (.sort (.succ (.param 0)))) := by
              have hIn : (vd.addIndTypes env).constants (lkNameToVName (lkStrName1 "MyList")) =
                  some ⟨1, .forallE (.sort (.succ (.param 0))) (.sort (.succ (.param 0)))⟩ := by
                simp [VInductDecl.addIndTypes, VInductDecl.indTypeExpr, Spec.VEnv.addConstRaw,
                  vd, vIt, VExpr.foralls]
              have h1 := IsDefEqB.constDF (InBound := fun k => k ≤ 8)
                (bud := addIndTypesBudget budSub vd (v2Obs_okInd1 [lkStrName1 "u"]))
                (env := vd.addIndTypes env) (U := 1) (v := fun i => ([1] : List Nat).getD i 0)
                (Γ := [.bvar 0, .sort (.succ (.param 0))])
                (ls1 := [.param 0]) (ls2 := [.param 0]) hIn rfl rfl
                (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact Nat.zero_lt_one)
                (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact Nat.zero_lt_one)
                (VLevel.listEquiv_refl _)
                (by simp [addIndTypesBudget, VInductDecl.indNames, vd, vIt, v2Obs_okInd1,
                      VLevel.eval])
              unfold HasTypeB; simpa [VExpr.instL, VLevel.inst] using h1
            have hApp : HasTypeB (fun k => k ≤ 8)
                (addIndTypesBudget budSub vd (v2Obs_okInd1 [lkStrName1 "u"]))
                (vd.addIndTypes env) 1 (fun i => ([1] : List Nat).getD i 0)
                [.bvar 0, .sort (.succ (.param 0))]
                (.app (.const (lkNameToVName (lkStrName1 "MyList")) [.param 0]) (.bvar 1))
                (.sort (.succ (.param 0))) := by
              unfold HasTypeB; simpa [VExpr.inst] using IsDefEqB.appDF hConst (.bvar (.succ .zero))
            exact ⟨.cons Nat.zero_lt_one (Or.inl (VLevel.le_refl _)) (by simp [VLevel.eval])
              (.bvar .zero) (Or.inl rfl)
              (.cons Nat.zero_lt_one (Or.inl (VLevel.le_refl _)) (by simp [VLevel.eval])
                hApp hPos2 .nil), .nil⟩),
        fun hRF => False.elim (hRecNotF hRF), hCh.1, hCh.2.1, hCh.2.2.1, hCh.2.2.2⟩

private theorem zs_indDecl_specs_param46
    {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {np : Nat} {lkIt : LkInductiveType}
    (hP : v2All5ZeroHypIndDeclEq (.inductDecl lps np [lkIt] false) v2All5ZeroHypOptionDecl = true ∨
      v2All5ZeroHypIndDeclEq (.inductDecl lps np [lkIt] false) v2All5ZeroHypMyProdDecl = true ∨
      v2All5ZeroHypIndDeclEq (.inductDecl lps np [lkIt] false) v2All5ZeroHypMyEqDecl = true)
    (hIndAbs : lkenv.find? lkIt.name = none)
    (hRecAbs : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none) :
    zsIndDeclSpecsGoal budSub env lkenv lps np lkIt := by
  dsimp only [zsIndDeclSpecsGoal]
  have hOkNE : ∃ us0, us0.length = lps.length ∧ v2Obs_okInd1 lps us0 :=
    ⟨List.replicate lps.length 1, List.length_replicate, rfl⟩
  have hV2NoSh : ∀ (it : LkInductiveType), v2All5ZeroHypNoStdHook it = true →
      LkInductNoHookShadow [it] := fun _ h => zs_noStdHook_of_bool h
  have hNotQOf := zs_notQ_of_noShadow
  rcases hP with h | h | h
  · -- 4. Option.{u} : Type u → Type u
      have hE := v2All5ZeroHypIndDeclEq_eq h; injection hE with h1 h2 h3; subst h1 h2
      cases List.cons.inj h3 |>.1
      have hNS := hV2NoSh (v2All5ZeroHypWireFlags v2PolyPropOptionLkIt) (by t_kernel_rfl)
      have hNQ := hNotQOf _ hNS
      have hLkU : lkLevelToVLevel [lkStrName1 "u"] (.succ (.param (lkStrName1 "u"))) =
          some (.succ (.param 0)) := by simp [lkLevelToVLevel, lkLookupParamIdx]
      have hLkP0 : lkLevelsToVLevels [lkStrName1 "u"] [.param (lkStrName1 "u")] =
          some [.param 0] := by simp [lkLevelsToVLevels, lkLevelToVLevel, lkLookupParamIdx]
      let vC1 : VInductCtor :=
        { name := lkNameToVName (.str (lkStrName1 "Option") "none".toUTF8.toList)
        , fields := [], fieldSorts := [], indices := [] }
      let vC2 : VInductCtor :=
        { name := lkNameToVName (.str (lkStrName1 "Option") "some".toUTF8.toList)
        , fields := [.bvar 0], fieldSorts := [.succ (.param 0)], indices := [] }
      let vIt : VInductType := ⟨lkNameToVName (lkStrName1 "Option"), [], [vC1, vC2]⟩
      let vd : VInductDecl :=
        { uvars := 1, params := [.sort (.succ (.param 0))], types := [vIt]
        , level := .succ (.param 0), largeElim := false, isK := false }
      simp [v2All5ZeroHypWireFlags, v2PolyPropOptionLkIt, lkStrName1] at hIndAbs
      refine ⟨[.sort (.succ (.param 0))], [], .succ (.param 0), [vC1, vC2], rfl,
        ⟨hNQ.1.1, hNQ.1.2, hNQ.2, Or.inl hNS, fun _ => rfl⟩,
        (by simp [v2ObsCtorFieldsClean, v2All5ZeroHypWireFlags, v2PolyPropOptionLkIt,
              v2ObsCtorTypeClean, v2ObsPiSpineInert, v2ObsWhnfInertOpenOn, v2ObsExprClean,
              v2ForallArity, UnivTcDefEqDeltaWpBase.lkExprAppDecomp,
              UnivV2IndObsFieldBridgeBase.v2ObsIsNatOpName,
              UnivV2IndObsFieldBridgeBase.v2ObsIsQuotOpName, hIndAbs, lkStrName1]),
        .forallE (.sort hLkU) (.sort hLkU),
        ⟨hOkNE, Nat.zero_lt_one, hIndAbs, hRecAbs, hNQ.1, fun us _ hok => by
          have hus : us = [1] := hok; subst hus
          exact ⟨by simp [VLevel.eval],
            .cons (by simp [VLevel.eval])
              (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl) (by simp [VLevel.eval]))
              .nil, .nil⟩⟩,
        rfl,
        (fun c hc k hk => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · simp [vC1] at hk
          · dsimp only [vC2] at hk ⊢; match k, hk with | 0, _ => exact Or.inl rfl),
        (fun ci lkC vC0 h1 h2 => by
          rcases ci with _ | _ | _
          · simp only [v2All5ZeroHypWireFlags, v2PolyPropOptionLkIt, List.getElem?_cons_zero,
              Option.some.injEq] at h1 h2; rcases h1, h2 with ⟨rfl, rfl⟩
            exact ⟨rfl, .forallE (.sort hLkU) (.app (.const hLkP0) (.bvar rfl))⟩
          · simp only [v2All5ZeroHypWireFlags, v2PolyPropOptionLkIt, List.getElem?_cons_succ,
              List.getElem?_cons_zero, Option.some.injEq] at h1 h2; rcases h1, h2 with ⟨rfl, rfl⟩
            exact ⟨rfl, .forallE (.sort hLkU)
              (.forallE (.bvar rfl) (.app (.const hLkP0) (.bvar rfl)))⟩
          · simp [v2All5ZeroHypWireFlags, v2PolyPropOptionLkIt] at h1),
        fun isRecB isImpredB hasProjsB hCtNd hCtAbs _ => ?_⟩
      have hCh := UnivV2IndObsStage3Base.v2Obs_canonHooksOk_of_noShadow (env := env) (vd := vd)
        (vIt := vIt) rfl rfl rfl hNS
      have hFld : ∀ {budX : VBudget} {envX : Spec.VEnv} (c : VInductCtor), c ∈ [vC1, vC2] →
          VCtorFieldsWFB (fun k => k ≤ 8) budX vd envX (fun i => ([1] : List Nat).getD i 0) 0
            [.sort (.succ (.param 0))] c.fields c.fieldSorts := fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact .nil
        · exact .cons Nat.zero_lt_one (Or.inl (VLevel.le_refl _)) (by simp [VLevel.eval])
            (.bvar .zero) (Or.inl rfl) .nil
      refine ⟨rfl, hCtNd, hCtAbs,
        (fun c hc => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact hNQ.2 _ List.mem_cons_self
          · exact hNQ.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)),
        (fun h => by cases h), fun _ => rfl,
        (fun c hc _ hi => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> cases hi),
        (fun c hc i hi _ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · simp [vC1] at hi
          · dsimp only [vC2] at hi ⊢; match i, hi with | 0, _ => exact Or.inl (VLevel.le_refl _)),
        (fun us _ hok c hc => by
          have hus : us = [1] := hok; subst hus
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact ⟨hFld _ List.mem_cons_self, .nil⟩
          · exact ⟨hFld _ (List.mem_cons_of_mem _ List.mem_cons_self), .nil⟩),
        (fun _ us _ hok c hc => by
          have hus : us = [1] := hok; subst hus
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact ⟨hFld _ List.mem_cons_self, .nil⟩
          · exact ⟨hFld _ (List.mem_cons_of_mem _ List.mem_cons_self), .nil⟩),
        hCh.1, hCh.2.1, hCh.2.2.1, hCh.2.2.2⟩
  · -- 5. MyProd.{u, v} : Type u → Type v → Type (max u v)
      have hE := v2All5ZeroHypIndDeclEq_eq h; injection hE with h1 h2 h3; subst h1 h2
      cases List.cons.inj h3 |>.1
      have hNS := hV2NoSh (v2All5ZeroHypWireFlags v2IndTcEngMyProdLkIt) (by t_kernel_rfl)
      have hNQ := hNotQOf _ hNS
      have hUV : (lkStrName1 "u" == lkStrName1 "v") = false := beq_eq_false_iff_ne.mpr (fun h => by
        have h1 : v2All5ZeroHypNameEq (lkStrName1 "u") (lkStrName1 "v") = true :=
          h ▸ (by t_kernel_rfl : v2All5ZeroHypNameEq (lkStrName1 "u") (lkStrName1 "u") = true)
        have h2 : v2All5ZeroHypNameEq (lkStrName1 "u") (lkStrName1 "v") = false := by t_kernel_rfl
        rw [h2] at h1; cases h1)
      have hLkU : lkLevelToVLevel [lkStrName1 "u", lkStrName1 "v"]
          (.succ (.param (lkStrName1 "u"))) = some (.succ (.param 0)) := by
        simp [lkLevelToVLevel, lkLookupParamIdx]
      have hLkV : lkLevelToVLevel [lkStrName1 "u", lkStrName1 "v"]
          (.succ (.param (lkStrName1 "v"))) = some (.succ (.param 1)) := by
        simp [lkLevelToVLevel, lkLookupParamIdx, hUV]
      have hLkUV : lkLevelToVLevel [lkStrName1 "u", lkStrName1 "v"]
          (.succ (.max (.param (lkStrName1 "u")) (.param (lkStrName1 "v")))) =
          some (.succ (.max (.param 0) (.param 1))) := by
        simp [lkLevelToVLevel, lkLookupParamIdx, hUV]
      have hLkP01 : lkLevelsToVLevels [lkStrName1 "u", lkStrName1 "v"]
          [.param (lkStrName1 "u"), .param (lkStrName1 "v")] = some [.param 0, .param 1] := by
        simp [lkLevelsToVLevels, lkLevelToVLevel, lkLookupParamIdx, hUV]
      let vC : VInductCtor :=
        { name := lkNameToVName (.str (lkStrName1 "MyProd") "mk".toUTF8.toList)
        , fields := [.bvar 1, .bvar 1]
        , fieldSorts := [.succ (.param 0), .succ (.param 1)], indices := [] }
      let vIt : VInductType := ⟨lkNameToVName (lkStrName1 "MyProd"), [], [vC]⟩
      let vd : VInductDecl :=
        { uvars := 2, params := [.sort (.succ (.param 0)), .sort (.succ (.param 1))]
        , types := [vIt], level := .succ (.max (.param 0) (.param 1))
        , largeElim := false, isK := false }
      have hLe0 : (VLevel.succ (.param 0)).LE (.succ (.max (.param 0) (.param 1))) := fun ρ => by
        simp only [VLevel.eval]; exact Nat.succ_le_succ (Nat.le_max_left _ _)
      have hLe1 : (VLevel.succ (.param 1)).LE (.succ (.max (.param 0) (.param 1))) := fun ρ => by
        simp only [VLevel.eval]; exact Nat.succ_le_succ (Nat.le_max_right _ _)
      simp [v2All5ZeroHypWireFlags, v2IndTcEngMyProdLkIt, lkStrName1] at hIndAbs
      refine ⟨[.sort (.succ (.param 0)), .sort (.succ (.param 1))], [],
        .succ (.max (.param 0) (.param 1)), [vC], rfl,
        ⟨hNQ.1.1, hNQ.1.2, hNQ.2, Or.inl hNS, fun _ => rfl⟩,
        (by simp [v2ObsCtorFieldsClean, v2All5ZeroHypWireFlags, v2IndTcEngMyProdLkIt,
              v2ObsCtorTypeClean, v2ObsPiSpineInert, v2ObsWhnfInertOpenOn, v2ObsExprClean,
              v2ForallArity, UnivTcDefEqDeltaWpBase.lkExprAppDecomp,
              UnivV2IndObsFieldBridgeBase.v2ObsIsNatOpName,
              UnivV2IndObsFieldBridgeBase.v2ObsIsQuotOpName, hIndAbs, lkStrName1]),
        .forallE (.sort hLkU) (.forallE (.sort hLkV) (.sort hLkUV)),
        ⟨hOkNE, ⟨Nat.zero_lt_two, Nat.one_lt_two⟩, hIndAbs, hRecAbs, hNQ.1, fun us _ hok => by
          have hus : us = [1, 1] := hok; subst hus
          exact ⟨by simp [VLevel.eval],
            .cons (by simp [VLevel.eval])
              (.sortDF Nat.zero_lt_two Nat.zero_lt_two (fun _ => rfl) (by simp [VLevel.eval]))
              (.cons (by simp [VLevel.eval])
                (.sortDF Nat.one_lt_two Nat.one_lt_two (fun _ => rfl)
                  (by simp [VLevel.eval])) .nil),
            .nil⟩⟩,
        rfl,
        (fun c hc k hk => by
          rcases List.mem_singleton.mp hc with rfl
          dsimp only [vC] at hk ⊢; match k, hk with | 0, _ | 1, _ => exact Or.inl rfl),
        (fun ci lkC vC0 h1 h2 => by
          cases ci with
          | succ _ => simp [v2All5ZeroHypWireFlags, v2IndTcEngMyProdLkIt] at h1
          | zero =>
            simp only [v2All5ZeroHypWireFlags, v2IndTcEngMyProdLkIt, List.getElem?_cons_zero,
              Option.some.injEq] at h1 h2; rcases h1, h2 with ⟨rfl, rfl⟩
            exact ⟨rfl, .forallE (.sort hLkU) (.forallE (.sort hLkV)
              (.forallE (.bvar rfl) (.forallE (.bvar rfl)
                (.app (.app (.const hLkP01) (.bvar rfl)) (.bvar rfl)))))⟩),
        fun isRecB isImpredB hasProjsB hCtNd hCtAbs _ => ?_⟩
      have hCh := UnivV2IndObsStage3Base.v2Obs_canonHooksOk_of_noShadow (env := env) (vd := vd)
        (vIt := vIt) rfl rfl rfl hNS
      have hFld : ∀ {budX : VBudget} {envX : Spec.VEnv},
          VCtorFieldsWFB (fun k => k ≤ 8) budX vd envX (fun i => ([1, 1] : List Nat).getD i 0) 0
            [.sort (.succ (.param 1)), .sort (.succ (.param 0))] vC.fields vC.fieldSorts :=
        .cons Nat.zero_lt_two (Or.inl hLe0) (by simp [VLevel.eval])
          (.bvar (.succ .zero)) (Or.inl rfl)
          (.cons Nat.one_lt_two (Or.inl hLe1) (by simp [VLevel.eval]) (.bvar (.succ .zero))
            (Or.inl rfl) .nil)
      refine ⟨rfl, hCtNd, hCtAbs,
        (fun c hc => by rcases List.mem_singleton.mp hc with rfl; exact hNQ.2 _ List.mem_cons_self),
        (fun h => by cases h), fun _ => rfl,
        (fun c hc _ hi => by rcases List.mem_singleton.mp hc with rfl; cases hi),
        (fun c hc i hi _ => by
          rcases List.mem_singleton.mp hc with rfl; dsimp only [vC] at hi ⊢
          match i, hi with | 0, _ => exact Or.inl hLe0 | 1, _ => exact Or.inl hLe1),
        (fun us _ hok c hc => by
          have hus : us = [1, 1] := hok; subst hus
          rcases List.mem_singleton.mp hc with rfl; exact ⟨hFld, .nil⟩),
        (fun _ us _ hok c hc => by
          have hus : us = [1, 1] := hok; subst hus
          rcases List.mem_singleton.mp hc with rfl; exact ⟨hFld, .nil⟩),
        hCh.1, hCh.2.1, hCh.2.2.1, hCh.2.2.2⟩
  · -- 6. MyEq.{u} : ∀ (α : Sort u), α → α → Prop
      have hE := v2All5ZeroHypIndDeclEq_eq h; injection hE with h1 h2 h3; subst h1 h2
      cases List.cons.inj h3 |>.1
      have hNS := hV2NoSh (v2All5ZeroHypWireFlags v2PolyPropMyEqLkIt) (by t_kernel_rfl)
      have hNQ := hNotQOf _ hNS
      have hLkU : lkLevelToVLevel [lkStrName1 "u"] (.param (lkStrName1 "u")) =
          some (.param 0) := by simp [lkLevelToVLevel, lkLookupParamIdx]
      have hLkP0 : lkLevelsToVLevels [lkStrName1 "u"] [.param (lkStrName1 "u")] =
          some [.param 0] := by simp [lkLevelsToVLevels, lkLevelToVLevel, lkLookupParamIdx]
      let vC : VInductCtor :=
        { name := lkNameToVName (.str (lkStrName1 "MyEq") "refl".toUTF8.toList)
        , fields := [], fieldSorts := [], indices := [.bvar 0] }
      let vIt : VInductType := ⟨lkNameToVName (lkStrName1 "MyEq"), [.bvar 1], [vC]⟩
      let vd : VInductDecl :=
        { uvars := 1, params := [.sort (.param 0), .bvar 0], types := [vIt], level := .zero
        , largeElim := false, isK := false }
      simp [v2All5ZeroHypWireFlags, v2PolyPropMyEqLkIt, lkStrName1] at hIndAbs
      refine ⟨[.sort (.param 0), .bvar 0], [.bvar 1], .zero, [vC], rfl,
        ⟨hNQ.1.1, hNQ.1.2, hNQ.2, Or.inl hNS, fun _ => rfl⟩,
        (by simp [v2ObsCtorFieldsClean, v2All5ZeroHypWireFlags, v2PolyPropMyEqLkIt,
              v2ObsCtorTypeClean, v2ObsPiSpineInert, v2ObsWhnfInertOpenOn, v2ObsExprClean,
              v2ForallArity, UnivTcDefEqDeltaWpBase.lkExprAppDecomp,
              UnivV2IndObsFieldBridgeBase.v2ObsIsNatOpName,
              UnivV2IndObsFieldBridgeBase.v2ObsIsQuotOpName, hIndAbs, lkStrName1]),
        .forallE (.sort hLkU) (.forallE (.bvar rfl) (.forallE (.bvar rfl) (.sort rfl))),
        ⟨hOkNE, trivial, hIndAbs, hRecAbs, hNQ.1, fun us _ hok => by
          have hus : us = [1] := hok; subst hus
          exact ⟨by simp [VLevel.eval],
            .cons (by simp [VLevel.eval])
              (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl) (by simp [VLevel.eval]))
              (.cons (by simp [VLevel.eval]) (.bvar .zero) .nil),
            .cons (by simp [VLevel.eval]) (.bvar (.succ .zero)) .nil⟩⟩,
        rfl,
        (fun c hc k hk => by rcases List.mem_singleton.mp hc with rfl; simp [vC] at hk),
        (fun ci lkC vC0 h1 h2 => by
          cases ci with
          | succ _ => simp [v2All5ZeroHypWireFlags, v2PolyPropMyEqLkIt] at h1
          | zero =>
            simp only [v2All5ZeroHypWireFlags, v2PolyPropMyEqLkIt, List.getElem?_cons_zero,
              Option.some.injEq] at h1 h2; rcases h1, h2 with ⟨rfl, rfl⟩
            exact ⟨rfl, .forallE (.sort hLkU) (.forallE (.bvar rfl)
              (.app (.app (.app (.const hLkP0) (.bvar rfl)) (.bvar rfl)) (.bvar rfl)))⟩),
        fun isRecB isImpredB hasProjsB hCtNd hCtAbs _ => ?_⟩
      have hCh := UnivV2IndObsStage3Base.v2Obs_canonHooksOk_of_noShadow (env := env) (vd := vd)
        (vIt := vIt) rfl rfl rfl hNS
      have hIdx : ∀ {budX : VBudget} {envX : Spec.VEnv},
          VIndexArgsWFB (fun k => k ≤ 8) budX envX 1 2 0 (fun i => ([1] : List Nat).getD i 0)
            [.bvar 0, .sort (.param 0)] [] [.bvar 0] [.bvar 1] :=
        .cons (by
          unfold HasTypeB
          simpa [VExpr.instList, VExpr.bvars, VExpr.liftN, VExpr.inst] using
          (IsDefEqB.bvar .zero : IsDefEqB (fun k => k ≤ 8) _ _ 1
            (fun i => ([1] : List Nat).getD i 0) [.bvar 0, .sort (.param 0)]
            (.bvar 0) (.bvar 0) (.bvar 1)))
          .nil
      refine ⟨rfl, hCtNd, hCtAbs,
        (fun c hc => by rcases List.mem_singleton.mp hc with rfl; exact hNQ.2 _ List.mem_cons_self),
        (fun h => by cases h), fun _ => rfl,
        (fun c hc idx hi => by
          rcases List.mem_singleton.mp hc with rfl
          rcases List.mem_singleton.mp hi with rfl; rfl),
        (fun c hc i hi _ => by rcases List.mem_singleton.mp hc with rfl; simp [vC] at hi),
        (fun us _ hok c hc => by
          have hus : us = [1] := hok; subst hus
          rcases List.mem_singleton.mp hc with rfl; exact ⟨.nil, hIdx⟩),
        (fun _ us _ hok c hc => by
          have hus : us = [1] := hok; subst hus
          rcases List.mem_singleton.mp hc with rfl; exact ⟨.nil, hIdx⟩),
        hCh.1, hCh.2.1, hCh.2.2.1, hCh.2.2.2⟩

/-- Constructive Stage-1/3 pure-spec witness for ANY `v2All5ZeroHypIndDecl = true` (ALL 10 MR 217
shapes + the entire infinite zero-param `.sort u` family!) at ANY `budSub` (ZERO `okDefEq`!). -/
theorem v2All5ZeroHyp_indDecl_specs
    {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {np : Nat} {lkIt : LkInductiveType}
    (hInd : v2All5ZeroHypIndDecl (.inductDecl lps np [lkIt] false) = true)
    (hLpsNd : lps.Nodup) (hIndAbs : lkenv.find? lkIt.name = none)
    (hRecAbs : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none)
    (hFresh : EnvFreshAligned lkenv env) (hCl : env.Closed) :
    ∃ (params indices : List VExpr) (resLvl : VLevel) (vCtors : List VInductCtor),
      params.length = np ∧
      V2IndObsHookGuard env lkenv lps np lkIt ∧
      v2ObsCtorFieldsClean lkenv lkIt = true ∧
      TrExprS env lkenv lps .empty lkIt.type (VExpr.foralls (params ++ indices) (.sort resLvl)) ∧
      v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl
        (v2Obs_okInd1 lps) ∧
      vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) ∧
      (∀ vC ∈ vCtors, ∀ k (hk : k < vC.fields.length),
        (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
          resLvl false false).IsPosField k (vC.fields[k]'hk)) ∧
      (∀ (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
        lkIt.ctors[ci]? = some lkC → vCtors[ci]? = some vC →
        let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
        let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl false false
        lkNameToVName lkC.name = vC.name ∧
        TrExprS (vd.addIndTypes env) lkenv lps .empty lkC.type (vd.ctorTypeExpr vIt vC)) ∧
      (∀ (isRecB isImpredB hasProjsB : Bool),
        (lkIt.ctors.map (fun c => lkNameToVName c.name)).Nodup →
        (∀ c ∈ lkIt.ctors,
          lkenv.find? c.name = none ∧ lkNameToVName c.name ≠ lkNameToVName lkIt.name ∧
          lkNameToVName c.name ≠ (lkNameToVName lkIt.name).mkRec) →
        (isRecB = false → ∀ c ∈ lkIt.ctors, ∀ dom, v2Obs_inForallDom c.type dom →
          v2Obs_lkExprHasOcc lkIt.name dom = false) →
        v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl vCtors
          (v2Obs_okInd1 lps) isRecB isImpredB false hasProjsB false) := by
  unfold v2All5ZeroHypIndDecl at hInd
  rcases Bool.or_eq_true_iff.mp hInd with hZ | hP6
  · exact zs_indDecl_specs_zeroParam hZ hLpsNd hIndAbs hRecAbs hFresh hCl
  · unfold v2All5ZeroHypParam6Ind at hP6; simp only [Bool.or_eq_true] at hP6
    rcases hP6 with ((((h | h) | h) | h) | h) | h
    · exact zs_indDecl_specs_param13 (Or.inl h) hIndAbs hRecAbs
    · exact zs_indDecl_specs_param13 (Or.inr (Or.inl h)) hIndAbs hRecAbs
    · exact zs_indDecl_specs_param13 (Or.inr (Or.inr h)) hIndAbs hRecAbs
    · exact zs_indDecl_specs_param46 (Or.inl h) hIndAbs hRecAbs
    · exact zs_indDecl_specs_param46 (Or.inr (Or.inl h)) hIndAbs hRecAbs
    · exact zs_indDecl_specs_param46 (Or.inr (Or.inr h)) hIndAbs hRecAbs

end

#assert_std3 v2All5ZeroHypNameEq_eq
#assert_std3 v2All5ZeroHypVNameEq_refl
#assert_std3 v2All5ZeroHypVNameEq_eq
#assert_std3 v2All5ZeroHypVNameEq_ne
#assert_std3 v2All5ZeroHypLevelEq_eq
#assert_std3 v2All5ZeroHypLevelsEq_eq
#assert_std3 v2All5ZeroHypNamesEq_eq
#assert_std3 v2All5ZeroHypBiEq_eq
#assert_std3 v2All5ZeroHypExprEq_eq
#assert_std3 v2All5ZeroHypCtorsEq_eq
#assert_std3 v2All5ZeroHypIndDeclEq_eq
#assert_std3 v2All5ZeroHyp_indDecl_pre
#assert_std3 v2All5ZeroHyp_indDecl_specs

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypIndSpec
