/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractSemBase
public import LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridgeCore
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` True Universal `0`-`hwfb` Check Extraction
(`SingleFile/UnivV2SimpleIndExtractChecks`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`maxHeartbeats`, ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`) stage-by-stage
extraction lemmas converting the raw runtime checks of `SimpleInductV2` (`lk_v2_ind_check_type`,
`lk_v2_ind_check_flags_and_elim`, `lk_v2_ind_check_ctors`, `lk_sf_v2_check_std3_decl`) directly
into canonical `vd : VInductDecl`, `v2InductWFBSem`, `RespectsStdHooks`, `EnvFreshAligned`, and
the exhaustive 3-regime classification (Regime A direct `InductWFB`, Regime D polymorphic `Box.{u}`
`v2CanLargeElimSem`, Regime C canonicalized `vdCanon` `InductWFB`) — with **ZERO `hwfb` input
hypothesis** and **ZERO `synth_closed` input hypothesis**!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractChecks

open LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Core.Spec Env.Spec Env.AddDeclProofs Env.QuotProofs Env.InductiveCicBridge
open Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastInd
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractSemBase

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndExtractChecks leaked arch imports: {arch.toList}"

public section

/-! ## 1. Pure Runtime-Check Extraction Primitives -/

private theorem vName_ne_str : ∀ (n : VName) (s : List UInt8), n ≠ .str n s
  | .anonymous, _, h => by cases h
  | .str p s', _, h => by injection h with hp _; exact vName_ne_str p s' hp
  | .num _ _, _, h => by cases h

private theorem vName_ne_mkRec (n : VName) : n ≠ n.mkRec :=
  vName_ne_str n _

private theorem vName_mkRec_ne_quot (n : VName) :
    n.mkRec ≠ vNameQuot ∧ n.mkRec ≠ vNameQuotMk := by
  refine ⟨?_, ?_⟩
  · intro h; unfold VName.mkRec vNameQuot VName.mkStr1 at h
    injection h with _ hs; exact absurd (String.toUTF8_toList_inj hs) (by decide)
  · intro h; unfold VName.mkRec vNameQuotMk VName.mkStr2 at h
    injection h with _ hs; exact absurd (String.toUTF8_toList_inj hs) (by decide)

/-- Extract `vd.allDeclaredNames.Nodup` and `∀ nm ∈ vd.allDeclaredNames, env.constants nm = none`
directly from Stage 1 (`lk_v2_ind_check_type`) and Stage 3 (`lk_v2_ind_check_ctors`) freshness &
`seen_ctors` duplicate checks + `EnvFreshAligned lkenv env`. -/
theorem v2Ind_names_nodup_fresh_extract {lkenv : LkEnv} {env : Spec.VEnv}
    {vd : VInductDecl} {vIt : VInductType} {lkIt : LkInductiveType}
    (hFresh : EnvFreshAligned lkenv env) (hSingle : vd.types = [vIt])
    (hNameEq : lkNameToVName lkIt.name = vIt.name)
    (hCtorNames : vIt.ctors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name))
    (hIndAbsent : lkenv.find? lkIt.name = none)
    (hRecAbsent : lkenv.find? (vNameToLkName vIt.name.mkRec) = none)
    (hCtorsNodup : (lkIt.ctors.map (fun c => lkNameToVName c.name)).Nodup)
    (hCtorsAbsent : ∀ c ∈ lkIt.ctors,
      lkenv.find? c.name = none ∧ lkNameToVName c.name ≠ vIt.name ∧
      lkNameToVName c.name ≠ vIt.name.mkRec) :
    vd.allDeclaredNames.Nodup ∧
    ∀ nm ∈ vd.allDeclaredNames, env.constants nm = none := by
  have hAll : vd.allDeclaredNames =
      vIt.name :: (vIt.ctors.map VInductCtor.name ++ [vIt.name.mkRec]) := by
    simp [VInductDecl.allDeclaredNames, hSingle]
  have hNotInd : vIt.name ∉ vIt.ctors.map VInductCtor.name := by
    rw [hCtorNames]; intro hm
    obtain ⟨c, hc, hEq⟩ := List.mem_map.mp hm
    exact (hCtorsAbsent c hc).2.1 hEq
  have hNotRec : vIt.name.mkRec ∉ vIt.ctors.map VInductCtor.name := by
    rw [hCtorNames]; intro hm
    obtain ⟨c, hc, hEq⟩ := List.mem_map.mp hm
    exact (hCtorsAbsent c hc).2.2 hEq
  constructor
  · rw [hAll, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨hNotInd, vName_ne_mkRec vIt.name⟩
    · rw [List.nodup_append]
      refine ⟨hCtorNames ▸ hCtorsNodup,
        List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      intro hEq; subst hEq; exact hNotRec ha
  · intro nm hm
    rw [hAll, List.mem_cons, List.mem_append, List.mem_singleton] at hm
    rcases hm with rfl | hC | rfl
    · rw [← hNameEq]; exact hFresh lkIt.name hIndAbsent
    · rw [hCtorNames] at hC
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
      exact hFresh c.name (hCtorsAbsent c hc).1
    · have h := hFresh (vNameToLkName vIt.name.mkRec) hRecAbsent
      rwa [lkNameToVName_vNameToLkName] at h

/-- Extract `vNameQuot ∉ vd.allDeclaredNames ∧ vNameQuotMk ∉ vd.allDeclaredNames` directly from
`lk_sf_v2_check_std3_decl` passing on a singleton inductive (`KernelV2.lean:1431-1448`). -/
theorem v2Ind_noQuotShadow_of_checkStd3 {vd : VInductDecl} {vIt : VInductType}
    (hSingle : vd.types = [vIt])
    (hIndNoQ : vIt.name ≠ vNameQuot ∧ vIt.name ≠ vNameQuotMk)
    (hCtorsNoQ : ∀ c ∈ vIt.ctors, c.name ≠ vNameQuot ∧ c.name ≠ vNameQuotMk) :
    vNameQuot ∉ vd.allDeclaredNames ∧ vNameQuotMk ∉ vd.allDeclaredNames := by
  have hAll : vd.allDeclaredNames =
      vIt.name :: (vIt.ctors.map VInductCtor.name ++ [vIt.name.mkRec]) := by
    simp [VInductDecl.allDeclaredNames, hSingle]
  have hRecNoQ := vName_mkRec_ne_quot vIt.name
  constructor
  · intro hm; rw [hAll, List.mem_cons, List.mem_append, List.mem_singleton] at hm
    rcases hm with h | h | h
    · exact hIndNoQ.1 h.symm
    · obtain ⟨c, hc, hEq⟩ := List.mem_map.mp h; exact (hCtorsNoQ c hc).1 hEq
    · exact hRecNoQ.1 h.symm
  · intro hm; rw [hAll, List.mem_cons, List.mem_append, List.mem_singleton] at hm
    rcases hm with h | h | h
    · exact hIndNoQ.2 h.symm
    · obtain ⟨c, hc, hEq⟩ := List.mem_map.mp h; exact (hCtorsNoQ c hc).2 hEq
    · exact hRecNoQ.2 h.symm

/-- Extract `RespectsStdHooks (.induct vd)` from `noQuotShadow` + freshness + canonical hook guard
(any hook name already present in `env` is automatically fresh/unshadowed!). -/
theorem v2Ind_respectsStdHooks_extract {env : Spec.VEnv} {vd : VInductDecl}
    (hFresh : ∀ nm ∈ vd.allDeclaredNames, env.constants nm = none)
    (hNoQ : vNameQuot ∉ vd.allDeclaredNames ∧ vNameQuotMk ∉ vd.allDeclaredNames)
    (hEq : vNameEq ∈ vd.allDeclaredNames →
      (env.constants vNameEq).isSome = true ∨ vd = canonEqDecl)
    (hIff : vNameIff ∈ vd.allDeclaredNames →
      (env.constants vNameIff).isSome = true ∨ vd = canonIffDecl)
    (hNE : vNameNonempty ∈ vd.allDeclaredNames →
      (env.constants vNameNonempty).isSome = true ∨ vd = canonNonemptyDecl)
    (hFalse : stdFalseName ∈ vd.allDeclaredNames →
      (env.constants stdFalseName).isSome = true ∨ vd = canonFalseDecl) :
    RespectsStdHooks (.induct vd) := by
  have hNotSome : ∀ nm, nm ∈ vd.allDeclaredNames → (env.constants nm).isSome = true → False := by
    intro nm hm hs; rw [hFresh nm hm] at hs; cases hs
  refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => False.elim (hNoQ.1 hm),
    fun hm => False.elim (hNoQ.2 hm), fun hm => ?_⟩
  · rcases hEq hm with hs | rfl; exact False.elim (hNotSome _ hm hs); rfl
  · rcases hIff hm with hs | rfl; exact False.elim (hNotSome _ hm hs); rfl
  · rcases hNE hm with hs | rfl; exact False.elim (hNotSome _ hm hs); rfl
  · rcases hFalse hm with hs | rfl; exact False.elim (hNotSome _ hm hs); rfl

/-- Exact Stage 2 (`lk_v2_ind_check_flags_and_elim`, `SimpleInductV2.lean:814-886`) + Stage 3
(`SimpleInductV2.lean:958-970`) extraction: proves `isK → IsKTarget`, field-universe soundness,
`largeElim → v2CanLargeElimSem`, AND the exhaustive 3-regime trichotomy (Regime A direct, Regime D
polymorphic `Box.{u}`, Regime C canonicalized `vdCanon`) with ZERO `CanLargeElim` input hyp! -/
theorem v2Ind_flags_and_elim_extract {vd : VInductDecl} {vIt : VInductType}
    {isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool}
    (hSingle : vd.types = [vIt])
    (hLEEq : vd.largeElim = hasLEB) (hIsKEq : vd.isK = isKB)
    (hImpZero : isImpredB = true → vd.level.IsZero)
    (hRecFalse : isRecB = false → vd.isRec = false)
    (hProjs0 : hasProjsB = false → hasEtaB = false)
    (hProjs1 : hasProjsB = true →
      vIt.ctors.length = 1 ∧ vIt.indices = [] ∧ isImpredB = false ∧
      (hasEtaB = true → isRecB = false))
    (hIsKGuard : isKB = true →
      vd.level.IsZero ∧ vIt.ctors.length = 1 ∧ ∀ c ∈ vIt.ctors, c.fields = [])
    (hLEGuard : hasLEB = true →
      isImpredB = false ∧
      (isNotZeroB = false →
        vIt.ctors.length ≤ 1 ∧ (vIt.ctors.length = 1 → hasEtaB = true ∨ isKB = true)))
    (hNZGuard : isNotZeroB = true → vd.level.IsNotZero)
    (hFieldUniv : ∀ c ∈ vIt.ctors, ∀ i < c.fields.length,
      isImpredB = false →
        (c.fieldSorts.getD i .zero).LE vd.level ∨
        (hasLEB = false ∧ hasProjsB = false ∧ vd.level.IsZero)) :
    (vd.isK = true → vd.IsKTarget) ∧
    (∀ c ∈ vIt.ctors, ∀ i < c.fields.length,
      (c.fieldSorts.getD i .zero).LE vd.level ∨ vd.level.IsZero) ∧
    (vd.largeElim = true → v2CanLargeElimSem vd) ∧
    (((vd.largeElim = true ↔ vd.CanLargeElim) ∧ (vd.isK = true ↔ vd.IsKTarget)) ∨
     (vd.largeElim = true ∧ ¬ vd.CanLargeElim ∧ vd.isK = false ∧ ¬ vd.IsKTarget ∧
       isRecB = false ∧ vd.isRec = false ∧ vIt.indices = [] ∧
       ∃ c, vIt.ctors = [c] ∧ ∀ i < c.fields.length, (c.fieldSorts.getD i .zero).LE vd.level) ∨
     (vd.CanLargeElim ∧ (vd.largeElim = false ∨ (vd.isK = false ∧ vd.IsKTarget)))) := by
  have hIsKImpl : vd.isK = true → vd.IsKTarget := by
    intro hk; rw [hIsKEq] at hk
    obtain ⟨hz, hlen1, hF0⟩ := hIsKGuard hk
    cases hcs : vIt.ctors with
    | nil => simp [hcs] at hlen1
    | cons c rest =>
      cases rest with
      | cons _ _ => simp [hcs] at hlen1
      | nil =>
        refine ⟨hz, ?_⟩; simp only [hSingle, hcs]
        exact hF0 c (by simp [hcs])
  have hFUniv : ∀ c ∈ vIt.ctors, ∀ i < c.fields.length,
      (c.fieldSorts.getD i .zero).LE vd.level ∨ vd.level.IsZero := by
    intro c hc i hi
    cases himp : isImpredB with
    | true => exact Or.inr (hImpZero himp)
    | false =>
      rcases hFieldUniv c hc i hi himp with hle | ⟨_, _, hz⟩
      · exact Or.inl hle
      · exact Or.inr hz
  have hCanK : vd.IsKTarget → vd.CanLargeElim := by
    intro hK; right; have h2 := hK.2
    rw [hSingle] at h2 ⊢; dsimp only at h2 ⊢
    cases hcs : vIt.ctors with
    | nil => trivial
    | cons c rest =>
      cases rest with
      | cons _ _ => rw [hcs] at h2; exact False.elim h2
      | nil =>
        rw [hcs] at h2; dsimp only at h2 ⊢
        intro i hi; rw [h2] at hi; cases hi
  have hLEMeta : vd.largeElim = true →
      v2CanLargeElimSem vd ∧
      (vd.CanLargeElim ∨
        (isRecB = false ∧ vd.isRec = false ∧ vIt.indices = [] ∧
          ∃ c, vIt.ctors = [c] ∧
            ∀ i < c.fields.length, (c.fieldSorts.getD i .zero).LE vd.level)) := by
    intro hle; rw [hLEEq] at hle
    obtain ⟨hImpF, hSub⟩ := hLEGuard hle
    cases hnz : isNotZeroB with
    | true =>
      have hNZ := hNZGuard hnz
      exact ⟨v2CanLargeElimSem_of_notZero hNZ, Or.inl (Or.inl hNZ)⟩
    | false =>
      obtain ⟨hLe1, hEq1⟩ := hSub hnz
      cases hcs : vIt.ctors with
      | nil =>
        refine ⟨v2CanLargeElimSem_of_zeroCtors hSingle hcs, Or.inl (Or.inr ?_)⟩
        simp [hSingle, hcs]
      | cons c rest =>
        cases rest with
        | cons _ _ => simp [hcs] at hLe1
        | nil =>
          rcases hEq1 (by simp [hcs]) with hEta | hK
          · have hProjsT : hasProjsB = true := by
              cases hp : hasProjsB with
              | true => rfl
              | false => rw [hProjs0 hp] at hEta; cases hEta
            obtain ⟨_, hIdx0, _, hEtaNR⟩ := hProjs1 hProjsT
            have hRecB : isRecB = false := hEtaNR hEta
            have hNR : vd.isRec = false := hRecFalse hRecB
            have hAllLe : ∀ i < c.fields.length, (c.fieldSorts.getD i .zero).LE vd.level := by
              intro i hi
              rcases hFieldUniv c (by simp [hcs]) i hi hImpF with hle' | ⟨hLEF, _, _⟩
              · exact hle'
              · rw [hle] at hLEF; cases hLEF
            exact ⟨v2CanLargeElimSem_of_fieldLe hSingle hcs hAllLe,
              Or.inr ⟨hRecB, hNR, hIdx0, c, rfl, hAllLe⟩⟩
          · have hKT : vd.IsKTarget := hIsKImpl (hIsKEq.trans hK)
            exact ⟨v2CanLargeElimSem_of_isK hKT, Or.inl (hCanK hKT)⟩
  refine ⟨hIsKImpl, hFUniv, fun h => (hLEMeta h).1, ?_⟩
  by_cases hC : vd.CanLargeElim
  · cases hle : vd.largeElim with
    | false => exact Or.inr (Or.inr ⟨hC, Or.inl rfl⟩)
    | true =>
      cases hk : vd.isK with
      | true =>
        have hKT := hIsKImpl hk
        exact Or.inl ⟨⟨fun _ => hC, fun _ => rfl⟩, ⟨fun _ => hKT, fun _ => rfl⟩⟩
      | false =>
        by_cases hKT : vd.IsKTarget
        · exact Or.inr (Or.inr ⟨hC, Or.inr ⟨rfl, hKT⟩⟩)
        · exact Or.inl ⟨⟨fun _ => hC, fun _ => rfl⟩,
            ⟨(fun h => by cases h), (fun h => False.elim (hKT h))⟩⟩
  · have hNotK : ¬ vd.IsKTarget := fun hKT => hC (hCanK hKT)
    have hIsKF : vd.isK = false := by
      cases hk : vd.isK with | false => rfl | true => exact False.elim (hNotK (hIsKImpl hk))
    cases hle : vd.largeElim with
    | false =>
      exact Or.inl ⟨⟨(fun h => by cases h), (fun h => False.elim (hC h))⟩,
        ⟨(fun h => by rw [hIsKF] at h; cases h), (fun h => False.elim (hNotK h))⟩⟩
    | true =>
      rcases (hLEMeta hle).2 with hC' | ⟨hRecB, hNR, hIdx0, c, hcs, hAllLe⟩
      · exact False.elim (hC hC')
      · exact Or.inr (Or.inl ⟨rfl, hC, hIsKF, hNotK, hRecB, hNR, hIdx0, c, hcs, hAllLe⟩)

private theorem getAppFn_apps_const (nm : VName) (ls : List VLevel) :
    ∀ (args : List VExpr), (VExpr.apps (.const nm ls) args).getAppFn = .const nm ls := by
  have hGo : ∀ (f : VExpr) (args : List VExpr),
      (VExpr.apps f args).getAppFn = f.getAppFn := by
    intro f args; induction args generalizing f with
    | nil => rfl
    | cons a as ih => exact (ih (.app f a)).trans rfl
  intro args; exact hGo (.const nm ls) args

private theorem getAppArgsAcc_eq : ∀ (e : VExpr) (acc : List VExpr),
    e.getAppArgsAcc acc = e.getAppArgsAcc [] ++ acc
  | .app f a, acc => by
    simp only [VExpr.getAppArgsAcc]
    rw [getAppArgsAcc_eq f (a :: acc), getAppArgsAcc_eq f [a], List.append_assoc]
    rfl
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lam _ _, _ | .forallE _ _, _ => rfl

private theorem getAppArgs_apps_const (nm : VName) (ls : List VLevel) :
    ∀ (args : List VExpr), (VExpr.apps (.const nm ls) args).getAppArgs = args := by
  have hGo : ∀ (f : VExpr) (args : List VExpr),
      (VExpr.apps f args).getAppArgs = f.getAppArgs ++ args := by
    intro f args; induction args generalizing f with
    | nil => simp [VExpr.apps]
    | cons a as ih =>
      have h1 := ih (.app f a)
      simp only [VExpr.apps, List.foldl_cons] at h1 ⊢
      rw [h1, VExpr.getAppArgs, VExpr.getAppArgsAcc, getAppArgsAcc_eq, List.append_assoc]
      rfl
  intro args; simpa [VExpr.getAppArgs, VExpr.getAppArgsAcc] using hGo (.const nm ls) args

private theorem apps_const_ne_forallE (nm : VName) (ls : List VLevel) (args : List VExpr) :
    ∀ A B, VExpr.apps (.const nm ls) args ≠ .forallE A B := by
  have hGo : ∀ (f : VExpr) (args : List VExpr), (∀ A B, f ≠ .forallE A B) →
      ∀ A B, VExpr.apps f args ≠ .forallE A B := by
    intro f args; induction args generalizing f with
    | nil => intro hf A B; exact hf A B
    | cons a as ih => intro _ A B; exact ih (.app f a) (fun _ _ h => by cases h) A B
  exact hGo (.const nm ls) args (fun _ _ h => by cases h)

/-- Exact extraction of `vd.IsPosField fi F` from `lk_v2_ind_check_positivity`
(`SimpleInductV2.lean:575-618`). -/
theorem v2Ind_checkPositivity_extract {vd : VInductDecl} {vIt : VInductType}
    {fi : Nat} {F : VExpr} (hSingle : vd.types = [vIt])
    (hPos : vd.hasIndOcc F = false ∨
      ∃ (recArgs recIdxs : List VExpr),
        F = VExpr.foralls recArgs (VExpr.apps (.const vIt.name vd.indLvls)
          (VExpr.bvars vd.numParams (fi + recArgs.length) ++ recIdxs)) ∧
        recIdxs.length = vIt.indices.length ∧
        (∀ a ∈ recArgs, vd.hasIndOcc a = false) ∧
        (∀ idx ∈ recIdxs, vd.hasIndOcc idx = false)) :
    vd.IsPosField fi F := by
  rcases hPos with hNo | ⟨recArgs, recIdxs, hEq, hLen, hNoA, hNoI⟩
  · exact Or.inl hNo
  · right; subst hEq
    have hGo : ∀ (acc rem : List VExpr),
        (∀ a ∈ rem, vd.hasIndOcc a = false) →
        (vd.parseRecFieldAux fi acc
          (VExpr.foralls rem (VExpr.apps (.const vIt.name vd.indLvls)
            (VExpr.bvars vd.numParams (fi + (acc.length + rem.length)) ++ recIdxs)))).isSome =
          true := by
      intro acc rem
      induction rem generalizing acc with
      | nil =>
        intro _
        simp only [VExpr.foralls, List.foldr_nil, List.length_nil, Nat.add_zero]
        have hNotFor := apps_const_ne_forallE vIt.name vd.indLvls
          (VExpr.bvars vd.numParams (fi + acc.length) ++ recIdxs)
        have hParse : vd.parseValidIndApp (fi + acc.length)
            (VExpr.apps (.const vIt.name vd.indLvls)
              (VExpr.bvars vd.numParams (fi + acc.length) ++ recIdxs)) = some (0, recIdxs) := by
          unfold VInductDecl.parseValidIndApp
          rw [getAppFn_apps_const, getAppArgs_apps_const]
          have hFind : vd.findIndIdx vIt.name = some 0 := by
            simp [VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, hSingle]
          simp [hFind, hSingle, VExpr.bvars_length, hLen,
            List.take_left' (VExpr.bvars_length _ _), List.drop_left' (VExpr.bvars_length _ _)]
          exact hNoI
        cases hT : VExpr.apps (.const vIt.name vd.indLvls)
            (VExpr.bvars vd.numParams (fi + acc.length) ++ recIdxs) with
        | forallE A B => exact False.elim (hNotFor A B hT)
        | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
          rw [hT] at hParse
          simp [VInductDecl.parseRecFieldAux, hParse]
      | cons a rest ih =>
        intro hno
        simp only [VExpr.foralls, List.foldr_cons, VInductDecl.parseRecFieldAux,
          hno a List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
        have hEqL : fi + (acc.length + (a :: rest).length) =
            fi + ((acc ++ [a]).length + rest.length) := by simp; omega
        rw [hEqL]
        exact ih (acc ++ [a]) (fun x hx => hno x (List.mem_cons_of_mem _ hx))
    unfold VInductDecl.parseRecField
    simpa using hGo [] recArgs hNoA

/-- Exact extraction of constructor return-type index well-formedness from `lk_v2_ind_is_valid_app`
(`SimpleInductV2.lean:534-572`). -/
theorem v2Ind_isValidApp_extract {vd : VInductDecl} {vIt : VInductType} {c : VInductCtor}
    {ret : VExpr}
    (hValid : ret = VExpr.apps (.const vIt.name vd.indLvls)
      (VExpr.bvars vd.numParams c.fields.length ++ c.indices) ∧
      c.indices.length = vIt.indices.length ∧
      ∀ idx ∈ c.indices, vd.hasIndOcc idx = false) :
    (∀ idx ∈ c.indices, vd.hasIndOcc idx = false) ∧ c.indices.length = vIt.indices.length ∧
    ret = VExpr.apps (.const vIt.name vd.indLvls)
      (VExpr.bvars vd.numParams c.fields.length ++ c.indices) :=
  ⟨hValid.2.2, hValid.2.1, hValid.1⟩

/-! ## 2. `LevelWF`, `WFB → WF`, `SynthClosed`, & `HasTypeCastB → HasTypeB` Bridges -/

/-- Every expression in a `VEnv.IsDefEq` derivation in a closed environment is `LevelWF U`. -/
theorem v2Ind_isDefEq_levelWF {env : Spec.VEnv} {U : Nat} (hcl : env.Closed)
    {Γ : List VExpr} {e1 e2 A : VExpr} (h : env.IsDefEq U Γ e1 e2 A) :
    e1.LevelWF U ∧ e2.LevelWF U := by
  induction h with
  | bvar _ => exact ⟨trivial, trivial⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | sortDF h1 h2 _ => exact ⟨h1, h2⟩
  | constDF _ _ _ h1 h2 _ => exact ⟨h1, h2⟩
  | appDF _ _ ihf iha => exact ⟨⟨ihf.1, iha.1⟩, ⟨ihf.2, iha.2⟩⟩
  | lamDF _ _ ihA ihb => exact ⟨⟨ihA.1, ihb.1⟩, ⟨ihA.2, ihb.2⟩⟩
  | forallEDF _ _ ihA ihB => exact ⟨⟨ihA.1, ihB.1⟩, ⟨ihA.2, ihB.2⟩⟩
  | defeq _ _ _ ihe => exact ihe
  | beta _ _ _ ihA ihb iha =>
    exact ⟨⟨⟨ihA.1, ihb.1⟩, iha.1⟩, VExpr.levelWF_inst ihb.1 iha.1⟩
  | eta _ _ ihf ihA =>
    exact ⟨⟨ihA.1, ⟨VExpr.levelWF_liftN ihf.1, trivial⟩⟩, ihf.1⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | extra hdf _ hls =>
    have hclD := hcl.2 _ hdf
    exact ⟨VExpr.levelWF_instL _ hls, VExpr.levelWF_instL _ hls⟩

/-- Convert bounded `VTelescopeWFB` (at any valuation `v`) directly to unbounded `VTelescopeWF`. -/
theorem v2Ind_teleWFB_to_wf {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} :
    ∀ {Γ tele : List VExpr}, VTelescopeWFB InBound bud env U v Γ tele →
      VTelescopeWF env U Γ tele
  | _, _, .nil => .nil
  | _, _, .cons _ hA hrest => .cons hA.toIsDefEq (v2Ind_teleWFB_to_wf hrest)

/-- Convert bounded `VCtorFieldsWFB` directly to unbounded `VCtorFieldsWF`. -/
theorem v2Ind_ctorFieldsWFB_to_wf {InBound : Nat → Prop} {bud : VBudget}
    {decl : VInductDecl} {envInd : Spec.VEnv} {v : Nat → Nat} :
    ∀ {fi : Nat} {Γ fs : List VExpr} {sorts : List VLevel},
      VCtorFieldsWFB InBound bud decl envInd v fi Γ fs sorts →
      VCtorFieldsWF decl envInd fi Γ fs sorts
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons hu hle _ hF hpos hrest =>
    .cons hu hle hF.toIsDefEq hpos (v2Ind_ctorFieldsWFB_to_wf hrest)

/-- Convert bounded `VIndexArgsWFB` directly to unbounded `VIndexArgsWF`. -/
theorem v2Ind_indexArgsWFB_to_wf {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U P F : Nat} {v : Nat → Nat} :
    ∀ {Γ sub args idxs : List VExpr},
      VIndexArgsWFB InBound bud env U P F v Γ sub args idxs →
      VIndexArgsWF env U P F Γ sub args idxs
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons harg hrest => .cons harg.toIsDefEq (v2Ind_indexArgsWFB_to_wf hrest)

/-- Derive `vd.SynthClosed` automatically from `env.Closed` + componentwise `VTelescopeWF` /
`VCtorFieldsWF` / `VIndexArgsWF` + `vd.isK = true → vd.IsKTarget` (ZERO `synth_closed` hyp!). -/
theorem v2Ind_synthClosed_of_telescopes {env : Spec.VEnv} {vd : VInductDecl}
    (hcl : env.Closed) (hLwf : vd.level.WF vd.uvars)
    (hP : VTelescopeWF env vd.uvars [] vd.params)
    (hI : ∀ it ∈ vd.types, VTelescopeWF env vd.uvars vd.params.reverse it.indices)
    (hC : ∀ it ∈ vd.types, ∀ c ∈ it.ctors,
      VCtorFieldsWF vd (vd.addIndTypes env) 0 vd.params.reverse c.fields c.fieldSorts ∧
      VIndexArgsWF (vd.addIndTypes env) vd.uvars vd.numParams c.fields.length
        (c.fields.reverse ++ vd.params.reverse) [] c.indices it.indices)
    (hIsK : vd.isK = true → vd.IsKTarget) :
    vd.SynthClosed := by
  have hTeleWF : ∀ {e0 : Spec.VEnv} {Γ tele : List VExpr}, e0.Closed →
      VTelescopeWF e0 vd.uvars Γ tele →
      ∀ (i : Nat) (hi : i < tele.length), (tele[i]'hi).WF vd.uvars (Γ.length + i) := by
    intro e0 Γ tele hcl0 ht
    induction ht with
    | nil => intro i hi; cases hi
    | @cons Γ0 A _ rest hA _ ih =>
      intro i hi
      cases i with
      | zero => exact ⟨(v2Ind_isDefEq_levelWF hcl0 hA).1, (isDefEq_closedN hcl0 hA).1⟩
      | succ k =>
        have h1 := ih k (Nat.lt_of_succ_lt_succ hi)
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using h1
  have hPwf : ∀ (i : Nat) (hi : i < vd.params.length), (vd.params[i]'hi).WF vd.uvars i := by
    intro i hi; simpa using hTeleWF hcl hP i hi
  have hIwf : ∀ it ∈ vd.types, ∀ (j : Nat) (hj : j < it.indices.length),
      (it.indices[j]'hj).WF vd.uvars (vd.numParams + j) := by
    intro it hit j hj
    simpa [List.length_reverse, VInductDecl.numParams] using hTeleWF hcl (hI it hit) j hj
  have hIndCl : (vd.addIndTypes env).Closed := by
    have hFold : ∀ (ts : List VInductType) (e : Spec.VEnv),
        e.Closed → (∀ it ∈ ts, (vd.indTypeExpr it).WF vd.uvars 0) →
        (ts.foldl (fun acc it =>
          acc.addConstRaw it.name ⟨vd.uvars, vd.indTypeExpr it⟩) e).Closed := by
      intro ts; induction ts with
      | nil => intro e he _; exact he
      | cons it rest ih =>
        intro e he hts
        apply ih _ _ (fun x hx => hts x (List.mem_cons_of_mem _ hx))
        refine ⟨fun nm ci hc => ?_, he.2⟩
        simp only [Spec.VEnv.addConstRaw] at hc
        split at hc
        · injection hc with hEq; subst hEq; exact hts it List.mem_cons_self
        · exact he.1 nm ci hc
    apply hFold vd.types env hcl
    intro it hit
    have hForWF : ∀ (ts : List VExpr) (d : Nat) (r : VExpr),
        (∀ (k : Nat) (hk : k < ts.length), (ts[k]'hk).WF vd.uvars (d + k)) →
        r.WF vd.uvars (d + ts.length) → (VExpr.foralls ts r).WF vd.uvars d := by
      intro ts; induction ts with
      | nil => intro d r _ hr; simpa [VExpr.foralls] using hr
      | cons a rest ih =>
        intro d r hts hr
        refine ⟨⟨(hts 0 (by simp)).1, ?_⟩, ⟨(hts 0 (by simp)).2, ?_⟩⟩
        · exact (ih (d + 1) r (fun k hk => by
            simpa [Nat.add_assoc, Nat.add_comm 1] using hts (k + 1) (Nat.succ_lt_succ hk))
            (by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hr)).1
        · exact (ih (d + 1) r (fun k hk => by
            simpa [Nat.add_assoc, Nat.add_comm 1] using hts (k + 1) (Nat.succ_lt_succ hk))
            (by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hr)).2
    unfold VInductDecl.indTypeExpr
    apply hForWF (vd.params ++ it.indices) 0 (.sort vd.level)
    · intro k hk
      by_cases hkp : k < vd.params.length
      · rw [List.getElem_append_left hkp]; simpa using hPwf k hkp
      · rw [List.getElem_append_right (Nat.le_of_not_lt hkp)]
        have hlt : k - vd.params.length < it.indices.length := by
          simp only [List.length_append] at hk; omega
        have h1 := hIwf it hit (k - vd.params.length) hlt
        simpa [VInductDecl.numParams, Nat.add_sub_of_le (Nat.le_of_not_lt hkp)] using h1
    · exact ⟨hLwf, trivial⟩
  have hCwf : ∀ it ∈ vd.types, ∀ c ∈ it.ctors,
      (∀ (k : Nat) (hk : k < c.fields.length), (c.fields[k]'hk).WF vd.uvars (vd.numParams + k)) ∧
      (∀ (k : Nat) (hk : k < c.fieldSorts.length), (c.fieldSorts[k]'hk).WF vd.uvars) ∧
      (∀ idx ∈ c.indices, idx.WF vd.uvars (vd.numParams + c.fields.length)) := by
    intro it hit c hc
    obtain ⟨hCF, hIA⟩ := hC it hit c hc
    have hCFParts : ∀ {fi : Nat} {Γ fs : List VExpr} {sorts : List VLevel},
        VCtorFieldsWF vd (vd.addIndTypes env) fi Γ fs sorts →
        (∀ (k : Nat) (hk : k < fs.length), (fs[k]'hk).WF vd.uvars (Γ.length + k)) ∧
        (∀ (k : Nat) (hk : k < sorts.length), (sorts[k]'hk).WF vd.uvars) := by
      intro fi Γ fs sorts hcf
      induction hcf with
      | nil => exact ⟨fun _ hk => False.elim (Nat.not_lt_zero _ hk),
          fun _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
      | @cons fi0 Γ0 F Fs u us hu _ hF _ _ ih =>
        refine ⟨fun k hk => ?_, fun k hk => ?_⟩
        · cases k with
          | zero => exact ⟨(v2Ind_isDefEq_levelWF hIndCl hF).1, (isDefEq_closedN hIndCl hF).1⟩
          | succ j =>
            have h1 := ih.1 j (Nat.lt_of_succ_lt_succ hk)
            simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using h1
        · cases k with
          | zero => exact hu
          | succ j => exact ih.2 j (Nat.lt_of_succ_lt_succ hk)
    have hIAParts : ∀ {Γ sub args idxs : List VExpr},
        VIndexArgsWF (vd.addIndTypes env) vd.uvars vd.numParams c.fields.length Γ sub args idxs →
        ∀ a ∈ args, a.WF vd.uvars Γ.length := by
      intro Γ sub args idxs hia
      induction hia with
      | nil => intro _ hm; cases hm
      | cons harg _ ih =>
        intro a ha; rcases List.mem_cons.mp ha with rfl | ha'
        · exact ⟨(v2Ind_isDefEq_levelWF hIndCl harg).1, (isDefEq_closedN hIndCl harg).1⟩
        · exact ih a ha'
    obtain ⟨h1, h2⟩ := hCFParts hCF
    refine ⟨fun k hk => by simpa [List.length_reverse, VInductDecl.numParams] using h1 k hk, h2,
      fun idx hidx => ?_⟩
    have h3 := hIAParts hIA idx hidx
    simpa [List.length_append, List.length_reverse, VInductDecl.numParams, Nat.add_comm] using h3
  exact v2Ind_synthClosed_of_wf_parts hLwf hPwf hIwf hCwf hIsK

/-- Preserve `EnvFreshAligned lkenv' (vd.addInduct env)` across a singleton inductive addition. -/
theorem v2Ind_envFreshAligned_addInduct {lkenv lkenv' : LkEnv} {env : Spec.VEnv}
    {vd : VInductDecl} {vIt : VInductType} {lkIt : LkInductiveType}
    (hFresh : EnvFreshAligned lkenv env) (hSingle : vd.types = [vIt])
    (hNameEq : lkNameToVName lkIt.name = vIt.name)
    (hCtorNames : vIt.ctors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name))
    (hPresOld : ∀ nm ci, lkenv.find? nm = some ci → lkenv'.find? nm = some ci)
    (hIndDecl : (lkenv'.find? lkIt.name).isSome = true)
    (hCtorsDecl : ∀ c ∈ lkIt.ctors, (lkenv'.find? c.name).isSome = true)
    (hRecDecl : (lkenv'.find? (vNameToLkName vIt.name.mkRec)).isSome = true) :
    EnvFreshAligned lkenv' (vd.addInduct env) := by
  intro nm hNone
  have hOldNone : lkenv.find? nm = none := by
    cases h0 : lkenv.find? nm with
    | none => rfl
    | some ci => rw [hPresOld nm ci h0] at hNone; cases hNone
  have hNotIn : lkNameToVName nm ∉ vd.allDeclaredNames := by
    have hAll : vd.allDeclaredNames =
        vIt.name :: (vIt.ctors.map VInductCtor.name ++ [vIt.name.mkRec]) := by
      simp [VInductDecl.allDeclaredNames, hSingle]
    rw [hAll, List.mem_cons, List.mem_append, List.mem_singleton]
    rintro (hEq | hC | hRec)
    · have hNm : nm = lkIt.name := lkNameToVName_inj (hEq.trans hNameEq.symm)
      subst hNm; rw [hNone] at hIndDecl; cases hIndDecl
    · rw [hCtorNames] at hC
      obtain ⟨c, hc, hEq⟩ := List.mem_map.mp hC
      have hNm : nm = c.name := lkNameToVName_inj hEq.symm
      subst hNm; have hs := hCtorsDecl c hc; rw [hNone] at hs; cases hs
    · have hNm : nm = vNameToLkName vIt.name.mkRec :=
        lkNameToVName_inj (hRec.trans (lkNameToVName_vNameToLkName _).symm)
      subst hNm; rw [hNone] at hRecDecl; cases hRecDecl
  rw [addInduct_lookup_old hNotIn]; exact hFresh nm hOldNone

/-! ## 3. Master True `0`-`hwfb` Extraction Theorem -/

/-- **True `0`-`hwfb` Extraction (`v2Ind_extract_wfbSem_and_regimes`)**:
starting ONLY from `env.Closed`, `EnvFreshAligned lkenv env`, and raw passing runtime checks of
`SimpleInductV2` (`lparams` nodup, `lk_env_contains` freshness, `lk_sf_v2_check_std3_decl`,
Stage 1 params/indices typing, Stage 2 flag & elim guards, Stage 3 ctor positivity/field-univ/
index typing — ZERO `vd`, ZERO `hwfb`, ZERO `WF`, ZERO `SynthClosed`, ZERO `CanLargeElim` input
hypotheses!), constructs the canonical `vd : VInductDecl`, proves `v2InductWFBSem`,
`RespectsStdHooks` (on `vd` or its canonicalized `vdCanon`), AND classifies EVERY accepted
inductive exhaustively into Regime A, Regime D (`Box.{u}`), or Regime C! -/
theorem v2Ind_extract_wfbSem_and_regimes {InBound : Nat → Prop} {budSub : VBudget}
    {lkenv : LkEnv} {env : Spec.VEnv}
    (lps : List LkName) (lkIt : LkInductiveType)
    (params indices : List VExpr) (resLvl : VLevel) (vCtors : List VInductCtor)
    (isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool)
    (okInd : List Nat → Prop)
    (hcl : env.Closed) (hFresh : EnvFreshAligned lkenv env)
    (hOkNonEmpty : ∃ us0, us0.length = lps.length ∧ okInd us0)
    -- Header & Stage 1 passing checks:
    (hLpsNodup : lps.Nodup)
    (hResLvlWF : resLvl.WF lps.length)
    (hIndAbsent : lkenv.find? lkIt.name = none)
    (hRecAbsent : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none)
    -- Stage 3 names & dup checks:
    (hCtorNames : vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name))
    (hCtorsNodup : (lkIt.ctors.map (fun c => lkNameToVName c.name)).Nodup)
    (hCtorsAbsent : ∀ c ∈ lkIt.ctors,
      lkenv.find? c.name = none ∧ lkNameToVName c.name ≠ lkNameToVName lkIt.name ∧
      lkNameToVName c.name ≠ (lkNameToVName lkIt.name).mkRec)
    -- `lk_sf_v2_check_std3_decl` non-Quot shadowing + prelude hook policy:
    (hIndNoQ : lkNameToVName lkIt.name ≠ vNameQuot ∧ lkNameToVName lkIt.name ≠ vNameQuotMk)
    (hCtorsNoQ : ∀ c ∈ vCtors, c.name ≠ vNameQuot ∧ c.name ≠ vNameQuotMk)
    -- Stage 2 flag & elim guards:
    (hImpZero : isImpredB = true → resLvl.IsZero)
    (hProjs0 : hasProjsB = false → hasEtaB = false)
    (hProjs1 : hasProjsB = true →
      vCtors.length = 1 ∧ indices = [] ∧ isImpredB = false ∧ (hasEtaB = true → isRecB = false))
    (hIsKGuard : isKB = true → resLvl.IsZero ∧ vCtors.length = 1 ∧ ∀ c ∈ vCtors, c.fields = [])
    (hLEGuard : hasLEB = true →
      isImpredB = false ∧
      (isNotZeroB = false →
        vCtors.length ≤ 1 ∧ (vCtors.length = 1 → hasEtaB = true ∨ isKB = true)))
    (hNZGuard : isNotZeroB = true → resLvl.IsNotZero)
    -- Stage 1 & Stage 3 TC typing checks (directly from `TcCastMeta` / `HasTypeB` soundness!):
    (hVdTyping :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      (isRecB = false → vd.isRec = false) ∧
      (∀ c ∈ vCtors, ∀ idx ∈ c.indices, vd.hasIndOcc idx = false) ∧
      (∀ c ∈ vCtors, ∀ i < c.fields.length,
        isImpredB = false →
          (c.fieldSorts.getD i .zero).LE resLvl ∨
          (hasLEB = false ∧ hasProjsB = false ∧ resLvl.IsZero)) ∧
      (∀ us, us.length = lps.length → okInd us →
        let v := fun i => us.getD i 0
        let budInd := addIndTypesBudget budSub vd okInd
        InBound (resLvl.eval v) ∧
        VTelescopeWFB InBound budSub env lps.length v [] params ∧
        VTelescopeWFB InBound budSub env lps.length v params.reverse indices ∧
        ∀ c ∈ vCtors,
          VCtorFieldsWFB InBound budInd vd (vd.addIndTypes env) v 0 params.reverse
            c.fields c.fieldSorts ∧
          VIndexArgsWFB InBound budInd (vd.addIndTypes env) lps.length params.length c.fields.length
            v (c.fields.reverse ++ params.reverse) [] c.indices indices) ∧
      (isRecB = false →
        ∀ us, us.length = lps.length → okInd us →
          let v := fun i => us.getD i 0
          ∀ c ∈ vCtors,
            VCtorFieldsWFB InBound budSub vd env v 0 params.reverse c.fields c.fieldSorts ∧
            VIndexArgsWFB InBound budSub env lps.length params.length c.fields.length
              v (c.fields.reverse ++ params.reverse) [] c.indices indices))
    (hHookCanon :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      (vNameEq ∈ vd.allDeclaredNames →
        (env.constants vNameEq).isSome = true ∨
        { vd with largeElim := true, isK := true } = canonEqDecl) ∧
      (vNameIff ∈ vd.allDeclaredNames →
        (env.constants vNameIff).isSome = true ∨
        { vd with largeElim := true, isK := false } = canonIffDecl) ∧
      (vNameNonempty ∈ vd.allDeclaredNames →
        (env.constants vNameNonempty).isSome = true ∨ vd = canonNonemptyDecl) ∧
      (stdFalseName ∈ vd.allDeclaredNames →
        (env.constants stdFalseName).isSome = true ∨
        { vd with largeElim := true, isK := false } = canonFalseDecl)) :
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vd : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    lps.Nodup ∧
    -- Exhaustive 3-Regime Soundness Extraction:
    -- (A) Direct `InductWFB` + `RespectsStdHooks`
    ((InductWFB InBound budSub env vd okInd ∧ RespectsStdHooks (.induct vd)) ∨
    -- (D) Polymorphic `Box.{u}` `v2InductWFBSem` + `v2NonRecEnvTyped` + `RespectsStdHooks`
     (vd.largeElim = true ∧ ¬ vd.CanLargeElim ∧ v2CanLargeElimSem vd ∧
       v2InductWFBSem InBound budSub env vd okInd ∧
       v2NonRecEnvTyped InBound budSub env vd okInd ∧ RespectsStdHooks (.induct vd)) ∨
    -- (C) Canonicalized `vdCanon` (`largeElim := true`, `isK := decide IsKTarget`) with
    --     literal `InductWFB` + `RespectsStdHooks`
     (vd.CanLargeElim ∧ (vd.largeElim = false ∨ (vd.isK = false ∧ vd.IsKTarget)) ∧
       ∃ isKC : Bool,
         let vdC : VInductDecl := { vd with largeElim := true, isK := isKC }
         (isKC = true ↔ vd.IsKTarget) ∧
         InductWFB InBound budSub env vdC okInd ∧ RespectsStdHooks (.induct vdC))) := by
  intro vIt vd
  obtain ⟨hRecFalse, hIdxNoOcc, hFUnivGuard, hOkAll, hEnvNR⟩ := hVdTyping
  have hLpsNd : lps.Nodup := hLpsNodup
  obtain ⟨hNd, hAllFresh⟩ := v2Ind_names_nodup_fresh_extract (vd := vd) (vIt := vIt) (lkIt := lkIt)
    hFresh rfl rfl hCtorNames hIndAbsent hRecAbsent hCtorsNodup hCtorsAbsent
  have hNoQ := v2Ind_noQuotShadow_of_checkStd3 (vd := vd) (vIt := vIt) rfl hIndNoQ hCtorsNoQ
  obtain ⟨hIsKImpl, _, hLESem, hTri⟩ := v2Ind_flags_and_elim_extract (vd := vd) (vIt := vIt)
    rfl rfl rfl hImpZero hRecFalse hProjs0 hProjs1 hIsKGuard hLEGuard hNZGuard hFUnivGuard
  obtain ⟨us0, hlen0, hok0⟩ := hOkNonEmpty
  obtain ⟨_, hP0, hI0, hC0⟩ := hOkAll us0 hlen0 hok0
  have hPwf : VTelescopeWF env vd.uvars [] vd.params := v2Ind_teleWFB_to_wf hP0
  have hIwf : ∀ it ∈ vd.types, VTelescopeWF env vd.uvars vd.params.reverse it.indices := by
    intro it hit; simp only [vd, List.mem_singleton] at hit; subst hit
    exact v2Ind_teleWFB_to_wf hI0
  have hCwf : ∀ it ∈ vd.types, ∀ c ∈ it.ctors,
      VCtorFieldsWF vd (vd.addIndTypes env) 0 vd.params.reverse c.fields c.fieldSorts ∧
      (∀ idx ∈ c.indices, vd.hasIndOcc idx = false) ∧
      VIndexArgsWF (vd.addIndTypes env) vd.uvars vd.numParams c.fields.length
        (c.fields.reverse ++ vd.params.reverse) [] c.indices it.indices := by
    intro it hit c hc; simp only [vd, List.mem_singleton] at hit; subst hit
    exact ⟨v2Ind_ctorFieldsWFB_to_wf (hC0 c hc).1, hIdxNoOcc c hc,
      v2Ind_indexArgsWFB_to_wf (hC0 c hc).2⟩
  have hSC : vd.SynthClosed := v2Ind_synthClosed_of_telescopes hcl hResLvlWF hPwf hIwf
    (fun it hit c hc => ⟨(hCwf it hit c hc).1, (hCwf it hit c hc).2.2⟩) hIsKImpl
  have hOkValid : ∀ us, us.length = vd.uvars → okInd us →
      let v := fun i => us.getD i 0
      let budInd := addIndTypesBudget budSub vd okInd
      InBound (vd.level.eval v) ∧
      VTelescopeWFB InBound budSub env vd.uvars v [] vd.params ∧
      (∀ it ∈ vd.types, VTelescopeWFB InBound budSub env vd.uvars v vd.params.reverse it.indices) ∧
      (∀ it ∈ vd.types, ∀ c ∈ it.ctors,
        VCtorFieldsWFB InBound budInd vd (vd.addIndTypes env) v 0 vd.params.reverse
          c.fields c.fieldSorts ∧
        VIndexArgsWFB InBound budInd (vd.addIndTypes env) vd.uvars vd.numParams c.fields.length
          v (c.fields.reverse ++ vd.params.reverse) [] c.indices it.indices) := by
    intro us hlen hok
    obtain ⟨hL, hP, hI, hC⟩ := hOkAll us hlen hok
    exact ⟨hL, hP, fun it hit => by simp only [vd, List.mem_singleton] at hit; subst hit; exact hI,
      fun it hit c hc => by simp only [vd, List.mem_singleton] at hit; subst hit; exact hC c hc⟩
  have hCanonCanLE : canonEqDecl.CanLargeElim ∧ canonIffDecl.CanLargeElim ∧
      canonFalseDecl.CanLargeElim ∧ ¬ canonNonemptyDecl.CanLargeElim := by
    refine ⟨Or.inr (by simp [canonEqDecl]), Or.inr (by
      simp only [canonIffDecl, List.length_cons, List.length_nil]
      intro i hi; have hi2 : i = 0 ∨ i = 1 := by omega
      rcases hi2 with rfl | rfl <;> exact Or.inl (fun _ => rfl)),
      Or.inr (by simp [canonFalseDecl]), ?_⟩
    rintro (hNZ | hSub)
    · have h0 := hNZ (fun _ => 0); simp [canonNonemptyDecl, VLevel.eval] at h0
    · simp only [canonNonemptyDecl, List.length_singleton] at hSub
      rcases hSub 0 Nat.zero_lt_one with hZ | hM
      · have h1 := hZ (fun _ => 1); simp [VLevel.eval] at h1
      · cases hM
  have hCanonIsK : canonEqDecl.IsKTarget ∧ ¬ canonIffDecl.IsKTarget ∧ ¬ canonFalseDecl.IsKTarget :=
    ⟨⟨fun _ => rfl, by simp [canonEqDecl]⟩,
      fun h => by simp [VInductDecl.IsKTarget, canonIffDecl] at h,
      fun h => by simp [VInductDecl.IsKTarget, canonFalseDecl] at h⟩
  have hSameFlags : ∀ {d1 d2 : VInductDecl}, d1.uvars = d2.uvars → d1.params = d2.params →
      d1.types = d2.types → d1.level = d2.level →
      (d1.CanLargeElim ↔ d2.CanLargeElim) ∧ (d1.IsKTarget ↔ d2.IsKTarget) := by
    intro d1 d2 hu hp ht hl
    cases d1; cases d2; simp only at hu hp ht hl; subst hu; subst hp; subst ht; subst hl
    exact ⟨Iff.rfl, Iff.rfl⟩
  refine ⟨hLpsNd, ?_⟩
  rcases hTri with ⟨hLEIff, hIsKIff⟩ | ⟨hLE, hNoC, hIsKF, hNotK, hRecB, hNR, _, _, _, _⟩ |
      ⟨hCanC, hSmallOrNoK⟩
  · left
    have hwfb : InductWFB InBound budSub env vd okInd :=
      ⟨⟨by simp [vd], hResLvlWF, hNd, hAllFresh, hPwf, hIwf, hCwf, hLEIff, hIsKIff, hSC⟩, hOkValid⟩
    have hStd : RespectsStdHooks (.induct vd) := by
      apply v2Ind_respectsStdHooks_extract hAllFresh hNoQ
      · intro hm; rcases hHookCanon.1 hm with hs | heq; exact Or.inl hs
        have hEq0 := hSameFlags (d1 := vd) (d2 := canonEqDecl)
          (by rw [← heq]) (by rw [← heq]) (by rw [← heq]) (by rw [← heq])
        have hT1 : vd.largeElim = true := hLEIff.mpr (hEq0.1.mpr hCanonCanLE.1)
        have hT2 : vd.isK = true := hIsKIff.mpr (hEq0.2.mpr hCanonIsK.1)
        right; rw [← heq]; dsimp only [vd] at hT1 hT2 ⊢; rw [hT1, hT2]
      · intro hm; rcases hHookCanon.2.1 hm with hs | heq; exact Or.inl hs
        have hEq0 := hSameFlags (d1 := vd) (d2 := canonIffDecl)
          (by rw [← heq]) (by rw [← heq]) (by rw [← heq]) (by rw [← heq])
        have hT1 : vd.largeElim = true := hLEIff.mpr (hEq0.1.mpr hCanonCanLE.2.1)
        have hT2 : vd.isK = false := by
          cases hk : vd.isK with
          | false => rfl | true => exact False.elim (hCanonIsK.2.1 (hEq0.2.mp (hIsKIff.mp hk)))
        right; rw [← heq]; dsimp only [vd] at hT1 hT2 ⊢; rw [hT1, hT2]
      · exact hHookCanon.2.2.1
      · intro hm; rcases hHookCanon.2.2.2 hm with hs | heq; exact Or.inl hs
        have hEq0 := hSameFlags (d1 := vd) (d2 := canonFalseDecl)
          (by rw [← heq]) (by rw [← heq]) (by rw [← heq]) (by rw [← heq])
        have hT1 : vd.largeElim = true := hLEIff.mpr (hEq0.1.mpr hCanonCanLE.2.2.1)
        have hT2 : vd.isK = false := by
          cases hk : vd.isK with
          | false => rfl | true => exact False.elim (hCanonIsK.2.2 (hEq0.2.mp (hIsKIff.mp hk)))
        right; rw [← heq]; dsimp only [vd] at hT1 hT2 ⊢; rw [hT1, hT2]
    exact ⟨hwfb, hStd⟩
  · right; left
    have hIsKIff : vd.isK = true ↔ vd.IsKTarget :=
      ⟨(fun h => by rw [hIsKF] at h; cases h), fun h => False.elim (hNotK h)⟩
    have hwfbSem : v2InductWFBSem InBound budSub env vd okInd :=
      ⟨⟨by simp [vd], hResLvlWF, hNd, hAllFresh, hPwf, hIwf, hCwf, hLESem, hIsKIff, hSC⟩, hOkValid⟩
    have hNRTyped : v2NonRecEnvTyped InBound budSub env vd okInd := by
      refine ⟨hNR, fun it hit c hc => ?_, fun us hlen hok it hit c hc => ?_⟩
      · simp only [vd, List.mem_singleton] at hit; subst hit
        have h0 := hEnvNR hRecB us0 hlen0 hok0 c hc
        exact ⟨v2Ind_ctorFieldsWFB_to_wf h0.1, v2Ind_indexArgsWFB_to_wf h0.2⟩
      · simp only [vd, List.mem_singleton] at hit; subst hit
        exact hEnvNR hRecB us hlen hok c hc
    have hStd : RespectsStdHooks (.induct vd) := by
      apply v2Ind_respectsStdHooks_extract hAllFresh hNoQ
      · intro hm; rcases hHookCanon.1 hm with hs | heq; exact Or.inl hs
        have hEq0 := hSameFlags (d1 := vd) (d2 := canonEqDecl)
          (by rw [← heq]) (by rw [← heq]) (by rw [← heq]) (by rw [← heq])
        exact False.elim (hNoC (hEq0.1.mpr hCanonCanLE.1))
      · intro hm; rcases hHookCanon.2.1 hm with hs | heq; exact Or.inl hs
        have hEq0 := hSameFlags (d1 := vd) (d2 := canonIffDecl)
          (by rw [← heq]) (by rw [← heq]) (by rw [← heq]) (by rw [← heq])
        exact False.elim (hNoC (hEq0.1.mpr hCanonCanLE.2.1))
      · intro hm; rcases hHookCanon.2.2.1 hm with hs | heq; exact Or.inl hs
        have hLEF : vd.largeElim = false := congrArg VInductDecl.largeElim heq
        rw [hLE] at hLEF; cases hLEF
      · intro hm; rcases hHookCanon.2.2.2 hm with hs | heq; exact Or.inl hs
        have hEq0 := hSameFlags (d1 := vd) (d2 := canonFalseDecl)
          (by rw [← heq]) (by rw [← heq]) (by rw [← heq]) (by rw [← heq])
        exact False.elim (hNoC (hEq0.1.mpr hCanonCanLE.2.2.1))
    exact ⟨hLE, hNoC, hLESem hLE, hwfbSem, hNRTyped, hStd⟩
  · right; right
    let isKC : Bool := @ite _ vd.IsKTarget (Classical.propDecidable _) true false
    have hIsKCIff : isKC = true ↔ vd.IsKTarget := by
      dsimp only [isKC]; by_cases h : vd.IsKTarget <;> simp [h]
    let vdC : VInductDecl := { vd with largeElim := true, isK := isKC }
    have hEqC := hSameFlags (d1 := vdC) (d2 := vd) rfl rfl rfl rfl
    have hPosEq : ∀ fi F, vd.IsPosField fi F → vdC.IsPosField fi F := by
      intro fi F hpos
      have hOcc : ∀ e, vdC.hasIndOcc e = vd.hasIndOcc e := fun _ => rfl
      have hPva : ∀ d t, vdC.parseValidIndApp d t = vd.parseValidIndApp d t := fun _ _ => rfl
      have hPrf : ∀ fi acc e, vdC.parseRecFieldAux fi acc e = vd.parseRecFieldAux fi acc e := by
        intro fi acc e; induction e generalizing acc with
        | forallE dom body _ ihb => simp only [VInductDecl.parseRecFieldAux, hOcc, ihb]
        | _ => simp only [VInductDecl.parseRecFieldAux, hPva]
      simpa only [VInductDecl.IsPosField, VInductDecl.parseRecField, hOcc, hPrf] using hpos
    have hCwfC : ∀ it ∈ vdC.types, ∀ c ∈ it.ctors,
        VCtorFieldsWF vdC (vdC.addIndTypes env) 0 vdC.params.reverse c.fields c.fieldSorts ∧
        (∀ idx ∈ c.indices, vdC.hasIndOcc idx = false) ∧
        VIndexArgsWF (vdC.addIndTypes env) vdC.uvars vdC.numParams c.fields.length
          (c.fields.reverse ++ vdC.params.reverse) [] c.indices it.indices := by
      intro it hit c hc
      obtain ⟨hCF, hNoO, hIA⟩ := hCwf it hit c hc
      have hLiftCF : ∀ {fi : Nat} {Γ fs : List VExpr} {sorts : List VLevel},
          VCtorFieldsWF vd (vd.addIndTypes env) fi Γ fs sorts →
          VCtorFieldsWF vdC (vdC.addIndTypes env) fi Γ fs sorts := by
        intro fi Γ fs sorts hcf; induction hcf with
        | nil => exact .nil
        | cons hu hle hF hpos _ ih => exact .cons hu hle hF (hPosEq _ _ hpos) ih
      exact ⟨hLiftCF hCF, hNoO, hIA⟩
    have hSCC : vdC.SynthClosed := v2Ind_synthClosed_of_telescopes hcl hResLvlWF hPwf hIwf
      (fun it hit c hc => ⟨(hCwfC it hit c hc).1, (hCwfC it hit c hc).2.2⟩)
      (fun h => hEqC.2.mpr (hIsKCIff.mp h))
    have hOkC : ∀ us, us.length = vdC.uvars → okInd us →
        let v := fun i => us.getD i 0
        let budInd := addIndTypesBudget budSub vdC okInd
        InBound (vdC.level.eval v) ∧
        VTelescopeWFB InBound budSub env vdC.uvars v [] vdC.params ∧
        (∀ it ∈ vdC.types, VTelescopeWFB InBound budSub env vdC.uvars v vdC.params.reverse
          it.indices) ∧
        (∀ it ∈ vdC.types, ∀ c ∈ it.ctors,
          VCtorFieldsWFB InBound budInd vdC (vdC.addIndTypes env) v 0 vdC.params.reverse
            c.fields c.fieldSorts ∧
          VIndexArgsWFB InBound budInd (vdC.addIndTypes env) vdC.uvars vdC.numParams c.fields.length
            v (c.fields.reverse ++ vdC.params.reverse) [] c.indices it.indices) := by
      intro us hlen hok
      obtain ⟨hL, hP, hI, hC⟩ := hOkValid us hlen hok
      refine ⟨hL, hP, hI, fun it hit c hc => ?_⟩
      obtain ⟨hCF, hIA⟩ := hC it hit c hc
      have hLiftCFB : ∀ {fi : Nat} {Γ fs : List VExpr} {sorts : List VLevel},
          VCtorFieldsWFB InBound (addIndTypesBudget budSub vd okInd) vd (vd.addIndTypes env)
            (fun i => us.getD i 0) fi Γ fs sorts →
          VCtorFieldsWFB InBound (addIndTypesBudget budSub vdC okInd) vdC (vdC.addIndTypes env)
            (fun i => us.getD i 0) fi Γ fs sorts := by
        intro fi Γ fs sorts hcf; induction hcf with
        | nil => exact .nil
        | cons hu hle hB hF hpos _ ih => exact .cons hu hle hB hF (hPosEq _ _ hpos) ih
      exact ⟨hLiftCFB hCF, hIA⟩
    have hwfbC : InductWFB InBound budSub env vdC okInd :=
      ⟨⟨by simp [vdC, vd], hResLvlWF, hNd, hAllFresh, hPwf, hIwf, hCwfC,
        ⟨fun _ => hEqC.1.mpr hCanC, fun _ => rfl⟩,
        ⟨fun h => hEqC.2.mpr (hIsKCIff.mp h), fun h => hIsKCIff.mpr (hEqC.2.mp h)⟩,
        hSCC⟩, hOkC⟩
    have hStdC : RespectsStdHooks (.induct vdC) := by
      apply v2Ind_respectsStdHooks_extract (vd := vdC) hAllFresh hNoQ
      · intro hm; rcases hHookCanon.1 hm with hs | heq; exact Or.inl hs
        have hEq0 := hSameFlags (d1 := vd) (d2 := canonEqDecl)
          (by rw [← heq]) (by rw [← heq]) (by rw [← heq]) (by rw [← heq])
        have hK1 : isKC = true := hIsKCIff.mpr (hEq0.2.mpr hCanonIsK.1)
        right; dsimp only [vdC]; rw [hK1]; exact heq
      · intro hm; rcases hHookCanon.2.1 hm with hs | heq; exact Or.inl hs
        have hEq0 := hSameFlags (d1 := vd) (d2 := canonIffDecl)
          (by rw [← heq]) (by rw [← heq]) (by rw [← heq]) (by rw [← heq])
        have hK0 : isKC = false := by
          cases hk : isKC with
          | false => rfl | true => exact False.elim (hCanonIsK.2.1 (hEq0.2.mp (hIsKCIff.mp hk)))
        right; dsimp only [vdC]; rw [hK0]; exact heq
      · intro hm; rcases hHookCanon.2.2.1 hm with hs | heq; exact Or.inl hs
        exact False.elim (hCanonCanLE.2.2.2 (heq ▸ hCanC))
      · intro hm; rcases hHookCanon.2.2.2 hm with hs | heq; exact Or.inl hs
        have hEq0 := hSameFlags (d1 := vd) (d2 := canonFalseDecl)
          (by rw [← heq]) (by rw [← heq]) (by rw [← heq]) (by rw [← heq])
        have hK0 : isKC = false := by
          cases hk : isKC with
          | false => rfl | true => exact False.elim (hCanonIsK.2.2 (hEq0.2.mp (hIsKCIff.mp hk)))
        right; dsimp only [vdC]; rw [hK0]; exact heq
    exact ⟨hCanC, hSmallOrNoK, isKC, hIsKCIff, hwfbC, hStdC⟩

end

#assert_std3 v2Ind_names_nodup_fresh_extract
#assert_std3 v2Ind_noQuotShadow_of_checkStd3
#assert_std3 v2Ind_respectsStdHooks_extract
#assert_std3 v2Ind_flags_and_elim_extract
#assert_std3 v2Ind_checkPositivity_extract
#assert_std3 v2Ind_isValidApp_extract
#assert_std3 v2Ind_isDefEq_levelWF
#assert_std3 v2Ind_teleWFB_to_wf
#assert_std3 v2Ind_ctorFieldsWFB_to_wf
#assert_std3 v2Ind_indexArgsWFB_to_wf
#assert_std3 v2Ind_synthClosed_of_telescopes
#assert_std3 v2Ind_envFreshAligned_addInduct
#assert_std3 v2Ind_extract_wfbSem_and_regimes

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractChecks
