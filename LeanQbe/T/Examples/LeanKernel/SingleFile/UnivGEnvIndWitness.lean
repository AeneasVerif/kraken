/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.Consistency
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndCustom
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBoolId
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Zero-Hypothesis Inductive-Chain Witness (`empty → Eq.{u} → Quot → Bool → def myId.{u}`)
(`SingleFile/UnivGEnvIndWitness`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) **`0`-hypothesis** (`!ty.isForall`,
compile-time `#eval`-verified!) concrete witness stepping the full 4-stage environment chain:

  `VEnv.empty`
    → `envEq` (`vEqDecl.addInduct`, via `gEnvIndState_addCustomInduct` / `gEnvIndState_envEq`)
    → `envQuot` (`envEq.addQuot`, via `gEnvIndState_addQuot`)
    → `envQuotBool` (`vBoolDecl.addInduct`, via `gEnvIndState_addCustomInduct`)
    → `envChain` (`def myId.{u}`, via `gEnvIndState_addDefn`)

purely through the general inductive combinators in `UnivGEnvIndBase`/`Decl`/`QuotTop`/`Custom`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndWitness

open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase (InBound8)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicWitness
  (vNameMyId vMyIdTy vMyIdVal vMyIdDf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBoolId
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndDecl
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuotStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuotTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndCustom

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivGEnvIndWitness leaked arch imports: {arch.toList}"

public section

/-! ## 1. 4-Stage Environment & Budget Chain (`empty → Eq.{u} → Quot → Bool → def myId.{u}`) -/

noncomputable abbrev H8 : SemHierarchy InBound8 := boundedHierarchy8

@[expose] def envQuotBool : Spec.VEnv := vBoolDecl.addInduct envQuot

@[expose] def envChain : Spec.VEnv :=
  (envQuotBool.addConstRaw vNameMyId ⟨1, vMyIdTy⟩).addDefEq vMyIdDf

@[expose] def budEq8 : VBudget := budEq InBound8

@[expose] def budQuot8 : VBudget :=
  { okConst := fun c us =>
      if c = vNameQuot ∨ c = vNameQuotMk ∨ c = vNameQuotInd then
        match us with | [u] => InBound8 (max 1 u + 1) | _ => False
      else if c = vNameQuotLift then
        match us with | [u, w] => InBound8 (max 1 u + 1) ∧ InBound8 (w + 1) | _ => False
      else budEq8.okConst c us
  , okDefEq := fun df us =>
      if df = vQuotLiftDefEq then
        match us with | [u, w] => InBound8 (max 1 u + 1) ∧ InBound8 (w + 1) | _ => False
      else if df = vQuotIndDefEq then match us with | [u] => InBound8 (max 1 u + 1) | _ => False
      else budEq8.okDefEq df us }

@[expose] def budBool8 : VBudget :=
  { okConst := fun c us =>
      if c = vNameBool ∨ c = vNameBoolFalse ∨ c = vNameBoolTrue then us = []
      else if c = vNameBool.mkRec then match us with | [u] => InBound8 (u + 1) | _ => False
      else budQuot8.okConst c us
  , okDefEq := fun df us =>
      if df = boolIotaFalseDfB ∨ df = boolIotaTrueDfB then
        match us with | [u] => InBound8 (u + 1) | _ => False
      else budQuot8.okDefEq df us }

@[expose] def budChain8 : VBudget :=
  { okConst := fun c us =>
      if c = vNameMyId then match us with | [u] => InBound8 (u + 1) | _ => False
      else budBool8.okConst c us
  , okDefEq := fun df us =>
      if df = vMyIdDf then match us with | [u] => InBound8 (u + 1) | _ => False
      else budBool8.okDefEq df us }

private theorem envQuot_const_eq (c : VName) :
    envQuot.constants c =
      if c = vNameQuotInd then some ⟨1, vQuotIndType⟩
      else if c = vNameQuotLift then some ⟨2, vQuotLiftType⟩
      else if c = vNameQuotMk then some ⟨1, vQuotMkType⟩
      else if c = vNameQuot then some ⟨1, vQuotType⟩
      else envEq.constants c := rfl

private theorem envQuotBool_const_eq (c : VName) :
    envQuotBool.constants c =
      if c = vNameBool.mkRec then some ⟨1, boolRecTyB⟩
      else if c = vNameBoolTrue then some ⟨0, .const vNameBool []⟩
      else if c = vNameBoolFalse then some ⟨0, .const vNameBool []⟩
      else if c = vNameBool then some ⟨0, .sort (.succ .zero)⟩
      else envQuot.constants c := rfl

private theorem ne_eq_quot_all :
    ∀ c ∈ [vNameEq, vNameEqRefl, vNameEq.mkRec],
      c ≠ vNameQuot ∧ c ≠ vNameQuotMk ∧ c ≠ vNameQuotLift ∧ c ≠ vNameQuotInd := by
  intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨vName_ne_str1 (by decide), VName.mkStr1_ne_mkStr2 "Eq" "Quot" "mk",
      VName.mkStr1_ne_mkStr2 "Eq" "Quot" "lift", VName.mkStr1_ne_mkStr2 "Eq" "Quot" "ind"⟩
  · exact ⟨(VName.mkStr1_ne_mkStr2 "Quot" "Eq" "refl").symm, vName_ne_str2_fst (by decide),
      vName_ne_str2_fst (by decide), vName_ne_str2_fst (by decide)⟩
  · exact ⟨(VName.mkStr1_ne_mkStr2 "Quot" "Eq" "rec").symm, vName_ne_str2_fst (by decide),
      vName_ne_str2_fst (by decide), vName_ne_str2_fst (by decide)⟩

private theorem envQuotBool_myId_none : envQuotBool.constants vNameMyId = none := by
  have h1 : vNameMyId ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "myId" "Bool" "rec"
  have h2 : vNameMyId ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "myId" "Bool" "true"
  have h3 : vNameMyId ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "myId" "Bool" "false"
  have h4 : vNameMyId ≠ vNameBool := vName_ne_str1 (by decide)
  have h5 : vNameMyId ≠ vNameQuotInd := VName.mkStr1_ne_mkStr2 "myId" "Quot" "ind"
  have h6 : vNameMyId ≠ vNameQuotLift := VName.mkStr1_ne_mkStr2 "myId" "Quot" "lift"
  have h7 : vNameMyId ≠ vNameQuotMk := VName.mkStr1_ne_mkStr2 "myId" "Quot" "mk"
  have h8 : vNameMyId ≠ vNameQuot := vName_ne_str1 (by decide)
  have h9 : vNameMyId ≠ vNameEq.mkRec := VName.mkStr1_ne_mkStr2 "myId" "Eq" "rec"
  have h10 : vNameMyId ≠ vNameEqRefl := VName.mkStr1_ne_mkStr2 "myId" "Eq" "refl"
  have h11 : vNameMyId ≠ vNameEq := vName_ne_str1 (by decide)
  rw [envQuotBool_const_eq, envQuot_const_eq, envEq_const_eq, ite_eq_right h1, ite_eq_right h2,
    ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7,
    ite_eq_right h8, ite_eq_right h9, ite_eq_right h10, ite_eq_right h11]

/-! ## 2. Step 1 & Step 2: `empty → Eq.{u}` (`gEnvIndState_envEq`) & `→ Quot` (`addQuot`) -/

theorem gEnvIndState_envEq8 : GEnvIndState H8 budEq8 envEq := gEnvIndState_envEq H8

private theorem quotBudOk8 : QuotBudOk InBound8 budEq8 budQuot8 envEq := by
  obtain ⟨_, hneQL, _, hneML, _, hneLI⟩ := quotNames_ne
  have hneDfLI : vQuotLiftDefEq ≠ vQuotIndDefEq := fun h => by
    have := congrArg VDefEq.uvars h; cases this
  have hEqDfNot : ∀ {df : VDefEq}, envEq.defeqs df → df ≠ vQuotLiftDefEq ∧ df ≠ vQuotIndDefEq := by
    intro df hd
    obtain ⟨b1, r1, t1, b2, r2, t2, hDfs⟩ : ∃ b1 r1 t1 b2 r2 t2, vEqDecl.allDefEqs =
        [⟨2, .lam (.sort (.param 1)) b1, r1, t1⟩, ⟨2, .lam (.sort (.param 1)) b2, r2, t2⟩] :=
      ⟨_, _, _, _, _, _, rfl⟩
    simp only [envEq, VInductDecl.addInduct, Spec.VEnv.addDefEqList, addInduct_prefix_defeqs,
      Spec.VEnv.empty, false_or, hDfs, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;>
      exact ⟨fun h => by have := congrArg VDefEq.lhs h; simp [vQuotLiftDefEq, VExpr.lams] at this,
        fun h => by have := congrArg VDefEq.uvars h; cases this⟩
  refine
    { old_const := fun c _ _ hc => by
        rw [envEq_const_eq] at hc
        have hMem : c ∈ [vNameEq, vNameEqRefl, vNameEq.mkRec] := by
          split at hc
          · subst_vars; simp
          · split at hc
            · subst_vars; simp
            · split at hc
              · subst_vars; simp
              · cases hc
        obtain ⟨h1, h2, h3, h4⟩ := ne_eq_quot_all c hMem; simp [budQuot8, h1, h2, h3, h4]
    , old_defeq := fun _ _ hd => by obtain ⟨h1, h2⟩ := hEqDfNot hd; simp [budQuot8, h1, h2]
    , quot_bound := fun _ h => by
        rcases h with h | h | h | h <;> simp [budQuot8, hneDfLI.symm] at h <;> exact h
    , lift_bound := fun _ _ h => by
        rcases h with h | h <;> simp [budQuot8, hneQL.symm, hneML.symm, hneLI] at h <;> exact h
    , quot_sync := fun _ => by simp [budQuot8]
    , lift_sync := fun u w h => by
        have hB : InBound8 (max 1 u + 1) ∧ InBound8 (w + 1) := by
          rcases h with h | h <;> simp [budQuot8, hneQL.symm, hneML.symm, hneLI] at h <;> exact h
        obtain ⟨h1, h2, h3, h4⟩ := ne_eq_quot_all vNameEq (by simp)
        exact ⟨by simp [budQuot8, budEq8, budEq, h1, h2, h3, h4, hB.2],
          by simp [budQuot8, hB.1], by simp [budQuot8, hB.1],
          by simp [budQuot8, hneQL.symm, hneML.symm, hneLI, hB.1, hB.2],
          by simp [budQuot8, hB.1, hB.2]⟩
    , ind_sync := fun u h => by
        have hB : InBound8 (max 1 u + 1) := by
          rcases h with h | h <;> simp [budQuot8, hneDfLI.symm] at h <;> exact h
        exact ⟨by simp [budQuot8, hB], by simp [budQuot8, hB],
          by simp [budQuot8, hB], by simp [budQuot8, hneDfLI.symm, hB]⟩ }

theorem gEnvIndState_envQuot8 : GEnvIndState H8 budQuot8 envQuot :=
  gEnvIndState_addQuot gEnvIndState_envEq8 nv_quot_precond quotBudOk8

/-! ## 3. Step 3: `envQuot → envQuotBool` (`vBoolDecl`) via `gEnvIndState_addCustomInduct` -/

private theorem vBoolDecl_allNames_eq :
    vBoolDecl.allDeclaredNames = [vNameBool, vNameBoolFalse, vNameBoolTrue, vNameBool.mkRec] := rfl

private theorem vBoolDecl_wf_envQuot : vBoolDecl.WF envQuot :=
  { nonempty := by decide, level_wf := trivial, names_nodup := vBoolDecl_wf.names_nodup,
    params_wf := .nil,
    indices_wf := fun it hit => by
      simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
      subst hit; exact .nil,
    ctors_wf := fun it hit c hc => by
      simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact ⟨.nil, (fun _ h => nomatch h), .nil⟩,
    largeElim_iff := vBoolDecl_wf.largeElim_iff, isK_iff := vBoolDecl_wf.isK_iff,
    synth_closed := vBoolDecl_wf.synth_closed,
    names_fresh := fun nm hnm => by
      have hStr2 : ∀ s, envQuot.constants (VName.mkStr2 "Bool" s) = none := fun s => by
        rw [envQuot_const_eq, envEq_const_eq]
        have h1 : VName.mkStr2 "Bool" s ≠ vNameQuotInd := vName_ne_str2_fst (by decide)
        have h2 : VName.mkStr2 "Bool" s ≠ vNameQuotLift := vName_ne_str2_fst (by decide)
        have h3 : VName.mkStr2 "Bool" s ≠ vNameQuotMk := vName_ne_str2_fst (by decide)
        have h4 : VName.mkStr2 "Bool" s ≠ vNameQuot := (VName.mkStr1_ne_mkStr2 "Quot" "Bool" s).symm
        have h5 : VName.mkStr2 "Bool" s ≠ vNameEq.mkRec := vName_ne_str2_fst (by decide)
        have h6 : VName.mkStr2 "Bool" s ≠ vNameEqRefl := vName_ne_str2_fst (by decide)
        have h7 : VName.mkStr2 "Bool" s ≠ vNameEq := (VName.mkStr1_ne_mkStr2 "Eq" "Bool" s).symm
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
          ite_eq_right h5, ite_eq_right h6, ite_eq_right h7]
      rw [vBoolDecl_allNames_eq] at hnm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl | rfl
      · rw [envQuot_const_eq, envEq_const_eq,
          ite_eq_right (show vNameBool ≠ vNameQuotInd from VName.mkStr1_ne_mkStr2 _ _ _),
          ite_eq_right (show vNameBool ≠ vNameQuotLift from VName.mkStr1_ne_mkStr2 _ _ _),
          ite_eq_right (show vNameBool ≠ vNameQuotMk from VName.mkStr1_ne_mkStr2 _ _ _),
          ite_eq_right (show vNameBool ≠ vNameQuot from vName_ne_str1 (by decide)),
          ite_eq_right (show vNameBool ≠ vNameEq.mkRec from VName.mkStr1_ne_mkStr2 _ _ _),
          ite_eq_right (show vNameBool ≠ vNameEqRefl from VName.mkStr1_ne_mkStr2 _ _ _),
          ite_eq_right (show vNameBool ≠ vNameEq from vName_ne_str1 (by decide))]
      · exact hStr2 "false"
      · exact hStr2 "true"
      · exact hStr2 "rec" }

private theorem boolCtor_const_ok {budA : VBudget} {envA : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M' : VName → List VLevel → H8.Val} (hclA : envA.Closed)
    (hcBA : envA.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩)
    (hokBA : budA.okConst vNameBool []) (hMB : M' vNameBool [] = gBoolType H8 budA envA U v)
    (isTrue : Bool)
    (hcCA : envA.constants (if isTrue then vNameBoolTrue else vNameBoolFalse) =
      some ⟨0, .const vNameBool []⟩)
    (hokCA : budA.okConst (if isTrue then vNameBoolTrue else vNameBoolFalse) [])
    (hMC : M' (if isTrue then vNameBoolTrue else vNameBoolFalse) [] =
      if isTrue then gBoolTrue H8 else gBoolFalse H8) :
    let nm := if isTrue then vNameBoolTrue else vNameBoolFalse
    let ty := (VExpr.const vNameBool []).instL []
    (∃ u, u.WF U ∧ InBound8 (u.eval v) ∧
      H8.mem (gEval H8 budA envA U v M' [] ty) (gSortCar H8 budA envA U v u)) ∧
    GTypeSem H8 budA envA U v M' [] ty ∧
    H8.mem (M' nm []) (gEffCar H8 budA envA U v (gEval H8 budA envA U v M' [] ty)) ∧
    (∀ Δ, gSpineSyn H8 budA envA U v M' [] ty Δ []) ∧
    (∀ Δ, gEffRel H8 budA envA U v (gEval H8 budA envA U v M' [] ty)
      (M' nm []) Δ (.const nm [])) := by
  have hBT := (gBoolType_mem_gSortCar H8 budA envA U v hclA hcBA hokBA).2
  refine ⟨⟨.succ .zero, trivial, H8.inBound_one,
      by simpa [VExpr.instL, List.map_nil, gEval, hMB] using hBT⟩,
    ⟨.succ .zero, trivial, H8.inBound_one,
      by simpa [VExpr.instL, List.map_nil, gEval, hMB] using hBT⟩, ?_,
    fun Δ => by
      simp only [VExpr.instL, List.map_nil, gSpineSyn, gEval, hMB, vExprInstSub]
      unfold gBoolType; rw [gSyn_gType]; exact gBoolSyn_self H8 budA envA U v hcBA hokBA Δ, ?_⟩
  · rw [hMC]; simp only [VExpr.instL, List.map_nil, gEval, hMB,
      gEffCar_gBoolType H8 budA envA U v hclA hcBA hokBA, mem_gBoolCar_iff]
    cases isTrue <;> simp
  · intro Δ; rw [hMC]; simp only [VExpr.instL, List.map_nil, gEval, hMB]
    cases isTrue
    · exact (gEffRel_gBoolFalse_iff H8 budA envA U v hclA hcBA hokBA).mpr
        (.constDF hcCA rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokCA)
    · exact (gEffRel_gBoolTrue_iff H8 budA envA U v hclA hcBA hokBA).mpr
        (.constDF hcCA rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokCA)

private theorem boolIota_lam_new
    (hcB3 : envQuotBool.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩)
    (hcF3 : envQuotBool.constants vNameBoolFalse = some ⟨0, .const vNameBool []⟩)
    (hcT3 : envQuotBool.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩)
    (hcR3 : envQuotBool.constants vNameBool.mkRec = some ⟨1, boolRecTyB⟩)
    {df : VDefEq} {us : List Nat} (hd : df ∈ vBoolDecl.allDefEqs) (hlen : us.length = df.uvars)
    (hok : budBool8.okDefEq df us) :
    let v0 := fun i => us.getD i 0
    (∀ A b, df.lhs = .lam A b →
      ∃ u B, u.WF df.uvars ∧ InBound8 (u.eval v0) ∧ df.type = .forallE A B ∧
        HasTypeB InBound8 budBool8 envQuotBool df.uvars v0 [] A (.sort u) ∧
        HasTypeB InBound8 budBool8 envQuotBool df.uvars v0 [A] b B) ∧
    (∀ A b, df.rhs = .lam A b →
      ∃ u B, u.WF df.uvars ∧ InBound8 (u.eval v0) ∧ df.type = .forallE A B ∧
        HasTypeB InBound8 budBool8 envQuotBool df.uvars v0 [] A (.sort u) ∧
        HasTypeB InBound8 budBool8 envQuotBool df.uvars v0 [A] b B) := by
  have hneRB : vNameBool.mkRec ≠ vNameBool := (VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec").symm
  have hneRF : vNameBool.mkRec ≠ vNameBoolFalse := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
  have hneRT : vNameBool.mkRec ≠ vNameBoolTrue := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
  have hAllDf : vBoolDecl.allDefEqs = [boolIotaFalseDfB, boolIotaTrueDfB] := rfl
  simp only [hAllDf, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> (
    rcases us with _ | ⟨k, _ | _⟩ <;> simp [boolIotaFalseDfB, boolIotaTrueDfB] at hlen
    simp only [budBool8, true_or, or_true, ↓reduceIte] at hok
    let v0 : Nat → Nat := fun i => [k].getD i 0
    have hBk : InBound8 k := H8.inBound_down (Nat.le_succ _) hok
    have hBim0 : InBound8 ((VLevel.imax (.succ .zero) (.succ (.param 0))).eval v0) :=
      inBound_imax H8 H8.inBound_one (w := .succ (.param 0))
        (by simpa [v0, VLevel.eval] using hok)
    have hBT : ∀ {Γ'}, HasTypeB InBound8 budBool8 envQuotBool 1 v0 Γ' (.const vNameBool [])
        (.sort (.succ .zero)) := fun {_} =>
      .constDF hcB3 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil (by simp [budBool8])
    have hFT : ∀ {Γ'}, HasTypeB InBound8 budBool8 envQuotBool 1 v0 Γ' (.const vNameBoolFalse [])
        (.const vNameBool []) := fun {_} =>
      .constDF hcF3 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil (by simp [budBool8])
    have hTT : ∀ {Γ'}, HasTypeB InBound8 budBool8 envQuotBool 1 v0 Γ' (.const vNameBoolTrue [])
        (.const vNameBool []) := fun {_} =>
      .constDF hcT3 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil (by simp [budBool8])
    let M_ty := VExpr.forallE (.const vNameBool []) (.sort (.param 0))
    have hDom : HasTypeB InBound8 budBool8 envQuotBool 1 v0 [] M_ty
        (.sort (.imax (.succ .zero) (.succ (.param 0)))) :=
      .forallEDF H8.inBound_one (w := .succ (.param 0)) (by simpa [v0, VLevel.eval] using hok)
        hBT (.sortDF (by simp [VLevel.WF]) (by simp [VLevel.WF]) (VLevel.equiv_refl _)
          (by simpa [v0, VLevel.eval] using hok))
    have hF1 : HasTypeB InBound8 budBool8 envQuotBool 1 v0 [M_ty]
        (.app (.bvar 0) (.const vNameBoolFalse [])) (.sort (.param 0)) := by
      have h0 : HasTypeB InBound8 budBool8 envQuotBool 1 v0 [M_ty] (.bvar 0) M_ty := .bvar .zero
      simpa [HasTypeB, M_ty, VExpr.inst] using IsDefEqB.appDF h0 hFT
    have hT2 : HasTypeB InBound8 budBool8 envQuotBool 1 v0
        [.app (.bvar 0) (.const vNameBoolFalse []), M_ty]
        (.app (.bvar 1) (.const vNameBoolTrue [])) (.sort (.param 0)) := by
      have h1 : HasTypeB InBound8 budBool8 envQuotBool 1 v0
          [.app (.bvar 0) (.const vNameBoolFalse []), M_ty] (.bvar 1) M_ty := .bvar (.succ .zero)
      simpa [HasTypeB, M_ty, VExpr.inst] using IsDefEqB.appDF h1 hTT
    have hRecApp : ∀ c, (∀ Γ', HasTypeB InBound8 budBool8 envQuotBool 1 v0 Γ' (.const c [])
        (.const vNameBool [])) →
        HasTypeB InBound8 budBool8 envQuotBool 1 v0
          [.app (.bvar 1) (.const vNameBoolTrue []),
           .app (.bvar 0) (.const vNameBoolFalse []), M_ty]
          (.app (.app (.app (.app (.const vNameBool.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
            (.bvar 0)) (.const c [])) (.app (.bvar 2) (.const c [])) := fun c hc => by
      have hokR : budBool8.okConst vNameBool.mkRec (List.map (VLevel.eval v0) [.param 0]) := by
        simpa [budBool8, hneRB, hneRF, hneRT, v0, VLevel.eval] using hok
      have hR0 : HasTypeB InBound8 budBool8 envQuotBool 1 v0
          [.app (.bvar 1) (.const vNameBoolTrue []),
           .app (.bvar 0) (.const vNameBoolFalse []), M_ty]
          (.const vNameBool.mkRec [.param 0])
          (.forallE M_ty (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
            (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
              (.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0)))))) := by
        have hC : HasTypeB InBound8 budBool8 envQuotBool 1 v0
            [.app (.bvar 1) (.const vNameBoolTrue []),
             .app (.bvar 0) (.const vNameBoolFalse []), M_ty]
            (.const vNameBool.mkRec [.param 0]) (boolRecTyB.instL [.param 0]) :=
          .constDF hcR3 rfl rfl (by simp [VLevel.WF]) (by simp [VLevel.WF])
            (.cons (VLevel.equiv_refl _) .nil) hokR
        simpa only [HasTypeB, boolRecTyB, M_ty, VExpr.instL, VLevel.inst, List.map_nil,
          List.getD_cons_zero] using hC
      have h1 := IsDefEqB.appDF hR0 (.bvar (.succ (.succ .zero)))
      rw [show (VExpr.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
          (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
            (.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0))))).inst (.bvar 2) 0 =
          .forallE (.app (.bvar 2) (.const vNameBoolFalse []))
            (.forallE (.app (.bvar 3) (.const vNameBoolTrue []))
              (.forallE (.const vNameBool []) (.app (.bvar 5) (.bvar 0)))) from by
        simp [VExpr.inst, VExpr.liftN]] at h1
      have h2 := IsDefEqB.appDF h1 (.bvar (.succ .zero))
      rw [show (VExpr.forallE (.app (.bvar 3) (.const vNameBoolTrue []))
          (.forallE (.const vNameBool []) (.app (.bvar 5) (.bvar 0)))).inst (.bvar 1) 0 =
          .forallE (.app (.bvar 2) (.const vNameBoolTrue []))
            (.forallE (.const vNameBool []) (.app (.bvar 4) (.bvar 0))) from by
        simp [VExpr.inst]] at h2
      have h3 := IsDefEqB.appDF h2 (.bvar .zero)
      rw [show (VExpr.forallE (.const vNameBool []) (.app (.bvar 4) (.bvar 0))).inst (.bvar 0) 0 =
          .forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0)) from by
        simp [VExpr.inst]] at h3
      simpa [HasTypeB, VExpr.inst, VExpr.liftN] using IsDefEqB.appDF h3 (hc _))
  · refine ⟨fun A b h => by
      simp only [boolIotaFalseDfB] at h; injection h with hA hb; subst hA; subst hb
      exact ⟨.imax (.succ .zero) (.succ (.param 0)), _,
        by simp [boolIotaFalseDfB, VLevel.WF], hBim0, rfl, hDom,
        .lamDF (by simpa [v0, VLevel.eval] using hBk) hF1
          (.lamDF (by simpa [v0, VLevel.eval] using hBk) hT2
            (hRecApp vNameBoolFalse fun _ => hFT))⟩,
      fun A b h => by
      simp only [boolIotaFalseDfB] at h; injection h with hA hb; subst hA; subst hb
      exact ⟨.imax (.succ .zero) (.succ (.param 0)), _,
        by simp [boolIotaFalseDfB, VLevel.WF], hBim0, rfl, hDom,
        .lamDF (by simpa [v0, VLevel.eval] using hBk) hF1
          (.lamDF (by simpa [v0, VLevel.eval] using hBk) hT2 (.bvar (.succ .zero)))⟩⟩
  · refine ⟨fun A b h => by
      simp only [boolIotaTrueDfB] at h; injection h with hA hb; subst hA; subst hb
      exact ⟨.imax (.succ .zero) (.succ (.param 0)), _,
        by simp [boolIotaTrueDfB, VLevel.WF], hBim0, rfl, hDom,
        .lamDF (by simpa [v0, VLevel.eval] using hBk) hF1
          (.lamDF (by simpa [v0, VLevel.eval] using hBk) hT2
            (hRecApp vNameBoolTrue fun _ => hTT))⟩,
      fun A b h => by
      simp only [boolIotaTrueDfB] at h; injection h with hA hb; subst hA; subst hb
      exact ⟨.imax (.succ .zero) (.succ (.param 0)), _,
        by simp [boolIotaTrueDfB, VLevel.WF], hBim0, rfl, hDom,
        .lamDF (by simpa [v0, VLevel.eval] using hBk) hF1
          (.lamDF (by simpa [v0, VLevel.eval] using hBk) hT2 (.bvar .zero))⟩⟩

private theorem boolPluginSpec8 :
    InductPluginSpec H8 budQuot8 budBool8 envQuot vBoolDecl := by
  have hneRB : vNameBool.mkRec ≠ vNameBool := (VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec").symm
  have hneRF : vNameBool.mkRec ≠ vNameBoolFalse := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
  have hneRT : vNameBool.mkRec ≠ vNameBoolTrue := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
  have hneTF : vNameBoolTrue ≠ vNameBoolFalse := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
  have hneTB : vNameBoolTrue ≠ vNameBool := (VName.mkStr1_ne_mkStr2 "Bool" "Bool" "true").symm
  have hneFB : vNameBoolFalse ≠ vNameBool := (VName.mkStr1_ne_mkStr2 "Bool" "Bool" "false").symm
  have hAllDf : vBoolDecl.allDefEqs = [boolIotaFalseDfB, boolIotaTrueDfB] := rfl
  have hcB3 : envQuotBool.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩ := by
    rw [envQuotBool_const_eq]; simp [hneRB.symm, hneTB.symm, hneFB.symm]
  have hcF3 : envQuotBool.constants vNameBoolFalse = some ⟨0, .const vNameBool []⟩ := by
    rw [envQuotBool_const_eq]; simp [hneRF.symm, hneTF.symm]
  have hcT3 : envQuotBool.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩ := by
    rw [envQuotBool_const_eq]; simp [hneRT.symm]
  have hcR3 : envQuotBool.constants vNameBool.mkRec = some ⟨1, boolRecTyB⟩ := by
    rw [envQuotBool_const_eq]; simp
  have hdF3 : envQuotBool.defeqs boolIotaFalseDfB :=
    Or.inr (by rw [hAllDf]; exact List.mem_cons_self ..)
  have hdT3 : envQuotBool.defeqs boolIotaTrueDfB :=
    Or.inr (by rw [hAllDf]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hokB3 : budBool8.okConst vNameBool [] := by simp [budBool8]
  have hokF3 : budBool8.okConst vNameBoolFalse [] := by simp [budBool8]
  have hokT3 : budBool8.okConst vNameBoolTrue [] := by simp [budBool8]
  have hBT : ∀ {U v Γ'}, HasTypeB InBound8 budBool8 envQuotBool U v Γ' (.const vNameBool [])
      (.sort (.succ .zero)) := fun {_ _ _} =>
    .constDF hcB3 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokB3
  have hFT : ∀ {U v Γ'}, HasTypeB InBound8 budBool8 envQuotBool U v Γ' (.const vNameBoolFalse [])
      (.const vNameBool []) := fun {_ _ _} =>
    .constDF hcF3 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokF3
  have hTT : ∀ {U v Γ'}, HasTypeB InBound8 budBool8 envQuotBool U v Γ' (.const vNameBoolTrue [])
      (.const vNameBool []) := fun {_ _ _} =>
    .constDF hcT3 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokT3
  have hNoQ : vNameQuot ∉ vBoolDecl.allDeclaredNames := by
    rw [vBoolDecl_allNames_eq]; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨vName_ne_str1 (by decide), VName.mkStr1_ne_mkStr2 "Quot" "Bool" "false",
      VName.mkStr1_ne_mkStr2 "Quot" "Bool" "true", VName.mkStr1_ne_mkStr2 "Quot" "Bool" "rec"⟩
  have hNotInd : ∀ {decl' : VInductDecl} {d : Nat} {hd : d < decl'.types.length},
      boolRecTyB ≠ decl'.indTypeExpr (decl'.types[d]'hd) ∧
      VExpr.const vNameBool [] ≠ decl'.indTypeExpr (decl'.types[d]'hd) :=
    ⟨by change VExpr.foralls [_, _, _, _] (.app (.bvar 3) (.bvar 0)) ≠ _
        exact not_indTy_of_nonSort (fun _ h => by cases h) (fun _ _ h => by cases h),
     not_indTy_of_nonSort (bs := []) (fun _ h => by cases h) (fun _ _ h => by cases h)⟩
  refine
    { wf := vBoolDecl_wf_envQuot
    , no_quot := hNoQ
    , old_const := fun c _ _ hc => by
        have hNB : c ∉ vBoolDecl.allDeclaredNames := fun hm => by
          rw [vBoolDecl_wf_envQuot.names_fresh c hm] at hc; cases hc
        rw [vBoolDecl_allNames_eq] at hNB
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNB
        simp [budBool8, hNB.1, hNB.2.1, hNB.2.2.1, hNB.2.2.2]
    , old_defeq := fun df _ hd => by
        have hN := (allDefEqs_lam_headed_and_fresh gEnvIndState_envQuot8.uses_only
          vBoolDecl_wf_envQuot).2 df hd
        simp only [hAllDf, List.mem_cons, List.not_mem_nil, or_false, not_or] at hN
        simp [budBool8, hN.1, hN.2]
    , lam_new := fun _ _ hd hlen hok => boolIota_lam_new hcB3 hcF3 hcT3 hcR3 hd hlen hok
    , ty_equiv_new := ?_
    , sem_extend := ?_ }
  · intro c ci ls1 ls2 U v hMem hc h1 h2 hw1 hw2 heq hok
    change envQuotBool.constants c = some ci at hc; rw [envQuotBool_const_eq] at hc
    split at hc
    · rename_i h; subst h; injection hc with hci; subst hci
      rcases ls1 with _ | ⟨l1, _ | _⟩ <;> simp at h1
      rcases ls2 with _ | ⟨l2, _ | _⟩ <;> simp at h2
      simp only [budBool8, hneRB, hneRF, hneRT, or_self, ↓reduceIte, List.map_cons,
        List.map_nil] at hok
      have hl12 : l1.Equiv l2 := by cases heq with | cons h _ => exact h
      have hBl1 : InBound8 (l1.eval v) := H8.inBound_down (Nat.le_succ _) hok
      have hB1 : InBound8 ((VLevel.succ .zero).eval v) := H8.inBound_one
      have hBim0 := inBound_imax H8 hB1 (w := .succ l1) hok; have hBwR := inBound_imax H8 hB1 hBl1
      have hBim2 := inBound_imax H8 hBl1 hBwR; have hBim1 := inBound_imax H8 hBl1 hBim2
      let M1 := VExpr.forallE (.const vNameBool []) (.sort l1)
      have hV0 : HasTypeB InBound8 budBool8 envQuotBool U v [M1] (.bvar 0) M1 := .bvar .zero
      have hV1 : HasTypeB InBound8 budBool8 envQuotBool U v
          [.app (.bvar 0) (.const vNameBoolFalse []), M1] (.bvar 1) M1 := .bvar (.succ .zero)
      have hV3 : HasTypeB InBound8 budBool8 envQuotBool U v
          [.const vNameBool [], .app (.bvar 1) (.const vNameBoolTrue []),
           .app (.bvar 0) (.const vNameBoolFalse []), M1] (.bvar 3) M1 :=
        .bvar (.succ (.succ (.succ .zero)))
      simp only [boolRecTyB, VExpr.instL, VLevel.inst, List.getD_cons_zero, List.map_nil]
      refine ⟨.imax (.imax (.succ .zero) (.succ l1)) (.imax l1 (.imax l1 (.imax (.succ .zero) l1))),
        inBound_imax H8 hBim0 hBim1,
        .forallEDF (u := .imax (.succ .zero) (.succ l1)) hBim0 hBim1
          (.forallEDF (u := .succ .zero) (w := .succ l1) hB1 hok hBT
            (.sortDF (hw1 l1 (by simp)) (hw2 l2 (by simp)) hl12 hok))
          (.forallEDF (u := l1) hBl1 hBim2
            (by simpa [HasTypeB, envQuotBool, M1, VExpr.inst] using IsDefEqB.appDF hV0 hFT)
            (.forallEDF (u := l1) hBl1 hBwR
              (by simpa [HasTypeB, envQuotBool, M1, VExpr.inst] using IsDefEqB.appDF hV1 hTT)
              (.forallEDF (u := .succ .zero) (w := l1) hB1 hBl1 hBT
                (by simpa [HasTypeB, envQuotBool, M1, VExpr.inst] using
                  IsDefEqB.appDF hV3 (.bvar .zero)))))⟩
    · split at hc
      · injection hc with hci; subst hci; exact ⟨.succ .zero, H8.inBound_one, hBT⟩
      · split at hc
        · injection hc with hci; subst hci; exact ⟨.succ .zero, H8.inBound_one, hBT⟩
        · split at hc
          · injection hc with hci; subst hci
            exact ⟨.succ (.succ .zero), by simp [InBound8, VLevel.eval],
              .sortDF trivial trivial (VLevel.equiv_refl _)
                (by simp [InBound8, VLevel.inst, VLevel.eval])⟩
          · rename_i h1 h2 h3 h4
            rw [vBoolDecl_allNames_eq] at hMem
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with h | h | h | h
            · exact False.elim (h4 h)
            · exact False.elim (h3 h)
            · exact False.elim (h2 h)
            · exact False.elim (h1 h)
  · intro budA envA hAmb3A U v hvPos M _ hTag0
    have hcBA := hAmb3A.env_le.1 _ _ hcB3; have hcFA := hAmb3A.env_le.1 _ _ hcF3
    have hcTA := hAmb3A.env_le.1 _ _ hcT3; have hcRA := hAmb3A.env_le.1 _ _ hcR3
    have hdFA := hAmb3A.env_le.2 _ hdF3; have hdTA := hAmb3A.env_le.2 _ hdT3
    have hokBA : budA.okConst vNameBool [] := (hAmb3A.const_iff _ _ _ hcB3).mpr hokB3
    have hokFA : budA.okConst vNameBoolFalse [] := (hAmb3A.const_iff _ _ _ hcF3).mpr hokF3
    have hokTA : budA.okConst vNameBoolTrue [] := (hAmb3A.const_iff _ _ _ hcT3).mpr hokT3
    let M' : VName → List VLevel → H8.Val := fun c ls =>
      if c = vNameBool.mkRec then
        match ls with
        | [l] => @ite _ (InBound8 (l.eval v + 1) ∧ budA.okConst vNameBool.mkRec [l.eval v])
            (Classical.propDecidable _) (gBoolRecVal H8 budA envA U v l) H8.empty
        | _ => H8.empty
      else if c = vNameBoolTrue then match ls with | [] => gBoolTrue H8 | _ => H8.empty
      else if c = vNameBoolFalse then match ls with | [] => gBoolFalse H8 | _ => H8.empty
      else if c = vNameBool then match ls with | [] => gBoolType H8 budA envA U v | _ => H8.empty
      else M c ls
    have hAgree : ∀ c ci, envQuot.constants c = some ci → ∀ ls, M' c ls = M c ls := by
      intro c ci hc ls
      have hNB : c ∉ vBoolDecl.allDeclaredNames := fun hm => by
        rw [vBoolDecl_wf_envQuot.names_fresh c hm] at hc; cases hc
      rw [vBoolDecl_allNames_eq] at hNB
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNB
      simp [M', hNB.1, hNB.2.1, hNB.2.2.1, hNB.2.2.2]
    have hConM' : ∀ {c : VName} {ls1 ls2 : List VLevel},
        (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) → VLevel.ListEquiv ls1 ls2 →
        M' c ls1 = M' c ls2 := by
      intro c ls1 ls2 hw1 hw2 heq
      by_cases h1 : c = vNameBool.mkRec
      · subst h1; simp only [M', ↓reduceIte]
        cases heq with
        | nil => rfl
        | @cons l1 l2 _ _ hl ht => cases ht with
          | nil =>
            dsimp only; have hev : l1.eval v = l2.eval v := hl v
            by_cases hG : InBound8 (l1.eval v + 1) ∧ budA.okConst vNameBool.mkRec [l1.eval v]
            · rw [ite_eq_left hG, ite_eq_left (hev ▸ hG)]
              exact gBoolRecVal_congr H8 budA envA U v hAmb3A.envA_closed hvPos
                hcBA hcFA hcTA hcRA hokBA hokFA hokTA
                (hw1 _ (by simp)) (hw2 _ (by simp)) hl hG.1 hG.2
            · rw [ite_eq_right hG, ite_eq_right (hev ▸ hG)]
          | cons _ _ => rfl
      · by_cases h2 : c = vNameBoolTrue
        · subst h2; simp only [M', hneRT.symm, ↓reduceIte]; cases heq <;> rfl
        · by_cases h3 : c = vNameBoolFalse
          · subst h3; simp only [M', hneRF.symm, hneTF.symm, ↓reduceIte]; cases heq <;> rfl
          · by_cases h4 : c = vNameBool
            · subst h4; simp only [M', hneRB.symm, hneTB.symm, hneFB.symm, ↓reduceIte]
              cases heq <;> rfl
            · simp only [M', h1, h2, h3, h4, ↓reduceIte]; exact hTag0.const_congr_all hw1 hw2 heq
    have hMB : M' vNameBool [] = gBoolType H8 budA envA U v := by
      simp [M', hneRB.symm, hneTB.symm, hneFB.symm]
    have hMF : M' vNameBoolFalse [] = gBoolFalse H8 := by simp [M', hneRF.symm, hneTF.symm]
    have hMT : M' vNameBoolTrue [] = gBoolTrue H8 := by simp [M', hneRT.symm]
    have hMR : ∀ l, InBound8 (l.eval v + 1) → budA.okConst vNameBool.mkRec [l.eval v] →
        M' vNameBool.mkRec [l] = gBoolRecVal H8 budA envA U v l := fun l h1 h2 => by
      simp only [M', ↓reduceIte]; exact ite_eq_left ⟨h1, h2⟩
    refine ⟨M', hAgree, hConM', ?_, ?_, ?_, ?_⟩
    · intro c ci ls hMem hc hlen hwf hokA
      change envQuotBool.constants c = some ci at hc; rw [envQuotBool_const_eq] at hc
      split at hc
      · rename_i h; subst h; injection hc with hci; subst hci
        rcases ls with _ | ⟨l, _ | _⟩ <;> simp at hlen
        have hok3 := (hAmb3A.const_iff _ _ _ hcR3).mp hokA
        simp only [budBool8, hneRB, hneRF, hneRT, or_self, ↓reduceIte,
          List.map_cons, List.map_nil] at hok3
        rw [hMR l hok3 (by simpa only [List.map_cons, List.map_nil] using hokA)]
        exact gBoolRec_const_spec H8 budA envA U v hAmb3A.envA_closed hvPos hcBA hcFA hcTA hcRA
          hdFA hdTA hokBA hokFA hokTA hMB hMF hMT (hwf l (by simp)) hok3
          (by simpa only [List.map_cons, List.map_nil] using hokA)
          ((hAmb3A.defeq_iff _ _ hdF3).mpr
            (by simpa only [budBool8, true_or, ↓reduceIte] using hok3))
          ((hAmb3A.defeq_iff _ _ hdT3).mpr
            (by simpa only [budBool8, or_true, ↓reduceIte] using hok3))
      · split at hc
        · rename_i h; subst h; injection hc with hci; subst hci
          cases ls with | cons _ _ => simp at hlen | nil =>
          exact boolCtor_const_ok hAmb3A.envA_closed hcBA hokBA hMB true hcTA hokTA hMT
        · split at hc
          · rename_i h; subst h; injection hc with hci; subst hci
            cases ls with | cons _ _ => simp at hlen | nil =>
            exact boolCtor_const_ok hAmb3A.envA_closed hcBA hokBA hMB false hcFA hokFA hMF
          · split at hc
            · rename_i h; subst h; injection hc with hci; subst hci
              cases ls with | cons _ _ => simp at hlen | nil =>
              have hS1 := (isGTypeAt_gSort H8 budA envA U v hAmb3A.envA_closed hvPos
                (l := .succ .zero) trivial (by simp [InBound8, VLevel.eval])).2
              have hBT := (gBoolType_mem_gSortCar H8 budA envA U v hAmb3A.envA_closed hcBA hokBA).2
              refine ⟨⟨.succ (.succ .zero), trivial, by simp [InBound8, VLevel.eval],
                  by simpa [VExpr.instL, VLevel.inst, gEval] using hS1⟩,
                ⟨trivial, H8.inBound_one⟩,
                by rw [hMB]; simpa [VExpr.instL, VLevel.inst, gEval, gEffCar_gSort H8 budA envA U v
                    (l := .succ .zero) trivial H8.inBound_one] using hBT,
                fun Δ => by
                  simp only [VExpr.instL, VLevel.inst, gSpineSyn, gEval, vExprInstSub]
                  unfold gSort; dsimp only; rw [gSyn_gType, decKSet_encKSet]
                  exact gSortSyn_self InBound8 budA envA U v (l := .succ .zero) trivial Δ,
                fun Δ => by
                  rw [hMB]; simp only [VExpr.instL, VLevel.inst, gEval]
                  rw [gEffRel_gSort H8 budA envA U v (l := .succ .zero) trivial H8.inBound_one hBT,
                    gBoolType, gSyn_gType]
                  exact gBoolSyn_self H8 budA envA U v hcBA hokBA Δ⟩
            · rename_i h1 h2 h3 h4
              rw [vBoolDecl_allNames_eq] at hMem
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
              rcases hMem with h | h | h | h
              · exact False.elim (h4 h)
              · exact False.elim (h3 h)
              · exact False.elim (h2 h)
              · exact False.elim (h1 h)
    · intro df ls hd hlen hwf hokA
      simp only [hAllDf, List.mem_cons, List.not_mem_nil, or_false] at hd
      let M'' : VName → List VLevel → H8.Val := fun c ls =>
        if c = vNameBool.mkRec then gBoolRecVal H8 budA envA U v (ls.getD 0 .zero) else M' c ls
      have hMB'' : M'' vNameBool [] = gBoolType H8 budA envA U v := by
        simp [M'', hneRB.symm, hMB]
      have hMF'' : M'' vNameBoolFalse [] = gBoolFalse H8 := by simp [M'', hneRF.symm, hMF]
      have hMT'' : M'' vNameBoolTrue [] = gBoolTrue H8 := by simp [M'', hneRT.symm, hMT]
      have hMR'' : ∀ l', M'' vNameBool.mkRec [l'] = gBoolRecVal H8 budA envA U v l' :=
        fun _ => by simp [M'']
      have hNoRec : ∀ (e : VExpr), e.hasConst (fun c => c == vNameBool.mkRec) = false →
          (∀ ρ, gEval H8 budA envA U v M' ρ e = gEval H8 budA envA U v M'' ρ e) ∧
          (∀ ρ, GTypeSem H8 budA envA U v M' ρ e ↔ GTypeSem H8 budA envA U v M'' ρ e) ∧
          (∀ ρ Δ σ, gSpineSyn H8 budA envA U v M' ρ e Δ σ ↔
            gSpineSyn H8 budA envA U v M'' ρ e Δ σ) := by
        intro e he
        have hAg : ∀ c ls', (c == vNameBool.mkRec) = false → M' c ls' = M'' c ls' := by
          intro c ls' hc; simp [M'', show c ≠ vNameBool.mkRec from fun h => by subst h; simp at hc]
        exact ⟨fun ρ => gEval_congr_M H8 budA envA U v hAg e ρ he,
          fun ρ => gTypeSem_congr_M H8 budA envA U v hAg e ρ he,
          fun ρ Δ σ => gSpineSyn_congr_M H8 budA envA U v hAg e ρ Δ σ he⟩
      have hIota : ∀ (isTrue : Bool) (l : VLevel),
          let df0 := match isTrue with | true => boolIotaTrueDfB | false => boolIotaFalseDfB
          l.WF U → InBound8 (l.eval v + 1) → envA.defeqs df0 → budA.okDefEq df0 [l.eval v] →
          gEval H8 budA envA U v M' [] (df0.lhs.instL [l]) =
            gEval H8 budA envA U v M' [] (df0.rhs.instL [l]) ∧
          (∃ u, u.WF U ∧ InBound8 (u.eval v) ∧
            H8.mem (gEval H8 budA envA U v M' [] (df0.type.instL [l]))
              (gSortCar H8 budA envA U v u)) ∧
          GTypeSem H8 budA envA U v M' [] (df0.type.instL [l]) ∧
          H8.mem (gEval H8 budA envA U v M' [] (df0.lhs.instL [l]))
            (gEffCar H8 budA envA U v (gEval H8 budA envA U v M' [] (df0.type.instL [l]))) ∧
          (∀ l', l'.WF U → InBound8 (l'.eval v) →
            H8.mem (gEval H8 budA envA U v M' [] (df0.lhs.instL [l]))
              (gSortCar H8 budA envA U v l') →
            GTypeSem H8 budA envA U v M' [] (df0.lhs.instL [l]) ∧
            GTypeSem H8 budA envA U v M' [] (df0.rhs.instL [l])) ∧
          (∀ A B, df0.lhs.instL [l] = .forallE A B →
            ∀ Δ, gSpineSyn H8 budA envA U v M' [] (df0.lhs.instL [l]) Δ []) ∧
          (∀ A B, df0.rhs.instL [l] = .forallE A B →
            ∀ Δ, gSpineSyn H8 budA envA U v M' [] (df0.rhs.instL [l]) Δ []) ∧
          (∀ Δ, gSpineSyn H8 budA envA U v M' [] (df0.type.instL [l]) Δ []) ∧
          (∀ Δ, gEffRel H8 budA envA U v (gEval H8 budA envA U v M' [] (df0.type.instL [l]))
            (gEval H8 budA envA U v M' [] (df0.lhs.instL [l])) Δ (df0.lhs.instL [l])) ∧
          (∀ Δ, gEffRel H8 budA envA U v (gEval H8 budA envA U v M' [] (df0.type.instL [l]))
            (gEval H8 budA envA U v M' [] (df0.rhs.instL [l])) Δ (df0.rhs.instL [l])) := by
        intro isTrue l df0 hwl hok3 hd0 hok0
        have hokRA : budA.okConst vNameBool.mkRec [l.eval v] :=
          (hAmb3A.const_iff _ _ _ hcR3).mpr (by simp [budBool8, hneRB, hneRF, hneRT, hok3])
        have hEqRL : M' vNameBool.mkRec [l] = M'' vNameBool.mkRec [l] := by
          rw [hMR l hok3 hokRA, hMR'' l]
        have hSp := gBool_iota_defeq_spec H8 budA envA U v hAmb3A.envA_closed hvPos hcBA hcFA hcTA
          hokBA hokFA hokTA hMB'' hMF'' hMT'' hMR'' isTrue (by cases isTrue <;> rfl) hd0
          hwl hok3 hok0
        have hTR := hNoRec (df0.type.instL [l]) (by
          cases isTrue <;> simp [df0, boolIotaFalseDfB, boolIotaTrueDfB, VExpr.instL,
            VExpr.hasConst, hneRB.symm, hneRF.symm, hneRT.symm])
        have hRR := hNoRec (df0.rhs.instL [l]) (by
          cases isTrue <;> simp [df0, boolIotaFalseDfB, boolIotaTrueDfB, VExpr.instL,
            VExpr.hasConst, hneRB.symm, hneRF.symm, hneRT.symm])
        have hLEq : gEval H8 budA envA U v M' [] (df0.lhs.instL [l]) =
            gEval H8 budA envA U v M'' [] (df0.lhs.instL [l]) := by
          cases isTrue <;> simp only [df0, boolIotaFalseDfB, boolIotaTrueDfB, VExpr.instL,
            List.map_cons, List.map_nil, VLevel.inst, List.getD_cons_zero, gEval,
            hMB, hMF, hMT, hMB'', hMF'', hMT'', hEqRL]
        refine ⟨by rw [hLEq, hRR.1]; exact hSp.1, by rw [hTR.1]; exact hSp.2.1,
          (hTR.2.1 []).mpr hSp.2.2.1, by rw [hLEq, hTR.1]; exact hSp.2.2.2.1,
          fun _ _ _ hm => False.elim (by
            rw [hLEq, hSp.1] at hm
            cases isTrue <;>
              simp only [df0, boolIotaFalseDfB, boolIotaTrueDfB, VExpr.instL, VLevel.inst,
                gEval] at hm <;> exact gLam_not_mem_gSortCar H8 _ _ _ _ _ _ _ hm),
          fun _ _ h => by cases isTrue <;> simp [df0, boolIotaFalseDfB, boolIotaTrueDfB,
            VExpr.instL] at h,
          fun _ _ h => by cases isTrue <;> simp [df0, boolIotaFalseDfB, boolIotaTrueDfB,
            VExpr.instL] at h,
          fun Δ => (hTR.2.2 [] Δ []).mpr (hSp.2.2.2.2.2.2.2.1 Δ),
          fun Δ => by rw [hTR.1, hLEq]; exact hSp.2.2.2.2.2.2.2.2.1 Δ,
          fun Δ => by rw [hTR.1, hRR.1]; exact hSp.2.2.2.2.2.2.2.2.2 Δ⟩
      rcases hd with rfl | rfl
      · rcases ls with _ | ⟨l, _ | _⟩ <;> simp [boolIotaFalseDfB] at hlen
        have hok3 := (hAmb3A.defeq_iff _ _ hdF3).mp hokA
        simp only [budBool8, true_or, ↓reduceIte, List.map_cons, List.map_nil] at hok3
        exact hIota false l (hwf l (by simp)) hok3 hdFA
          (by simpa only [List.map_cons, List.map_nil] using hokA)
      · rcases ls with _ | ⟨l, _ | _⟩ <;> simp [boolIotaTrueDfB] at hlen
        have hok3 := (hAmb3A.defeq_iff _ _ hdT3).mp hokA
        simp only [budBool8, or_true, ↓reduceIte, List.map_cons, List.map_nil] at hok3
        exact hIota true l (hwf l (by simp)) hok3 hdTA
          (by simpa only [List.map_cons, List.map_nil] using hokA)
    · intro decl' d hd ls argVals w hMem hc _ _ hmem
      change envQuotBool.constants _ = _ at hc; rw [envQuotBool_const_eq] at hc
      split at hc
      · injection hc with hci; exact False.elim (hNotInd.1 (VConstant.mk.inj hci).2)
      · split at hc
        · injection hc with hci; exact False.elim (hNotInd.2 (VConstant.mk.inj hci).2)
        · split at hc
          · injection hc with hci; exact False.elim (hNotInd.2 (VConstant.mk.inj hci).2)
          · split at hc
            · rename_i hNm; rw [hNm] at hmem ⊢
              simp only [M', hneRB.symm, hneTB.symm, hneFB.symm, ↓reduceIte] at hmem ⊢
              cases ls with
              | cons _ _ =>
                rw [gApps_empty] at hmem
                exact False.elim (not_mem_empty_gSortCar H8 _ _ _ _ _ hmem)
              | nil => cases argVals with
                | cons _ _ =>
                  simp only [gApps_cons, gBoolType, gApp_gType, gApps_empty] at hmem
                  exact False.elim (not_mem_empty_gSortCar H8 _ _ _ _ _ hmem)
                | nil =>
                  simp only [gApps_nil, gBoolType, gTag_gType, H8.fst_pair]
                  exact ⟨fun h => absurd (H8.natVal_inj h) (by decide),
                         fun h => absurd (H8.natVal_inj h) (by decide)⟩
            · rename_i h1 h2 h3 h4
              rw [vBoolDecl_allNames_eq] at hMem
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
              rcases hMem with h | h | h | h
              · exact False.elim (h4 h)
              · exact False.elim (h3 h)
              · exact False.elim (h2 h)
              · exact False.elim (h1 h)
    · intro decl' d hd us1 us2 args1 args2 w1 w2 hMem hc _ _ _ _ _ _ hm1 hm2 ha1 ha2 _
      change envQuotBool.constants _ = _ at hc; rw [envQuotBool_const_eq] at hc
      split at hc
      · injection hc with hci; exact False.elim (hNotInd.1 (VConstant.mk.inj hci).2)
      · split at hc
        · injection hc with hci; exact False.elim (hNotInd.2 (VConstant.mk.inj hci).2)
        · split at hc
          · injection hc with hci; exact False.elim (hNotInd.2 (VConstant.mk.inj hci).2)
          · split at hc
            · rename_i hNm; injection hc with hci
              have hTeleNil : decl'.params ++ (decl'.types[d]'hd).indices = [] := by
                have hT := (VConstant.mk.inj hci).2; dsimp only [VInductDecl.indTypeExpr] at hT
                cases hL : decl'.params ++ (decl'.types[d]'hd).indices with
                | nil => rfl | cons _ _ => rw [hL] at hT; simp [VExpr.foralls] at hT
              have hLen0 : decl'.numParams + (decl'.types[d]'hd).indices.length = 0 := by
                have := congrArg List.length hTeleNil; simpa [VInductDecl.numParams] using this
              rw [hLen0] at ha1 ha2; rw [hNm] at hm1 hm2
              simp only [M', hneRB.symm, hneTB.symm, hneFB.symm, ↓reduceIte] at hm1 hm2
              cases us1 with
              | cons _ _ =>
                rw [gApps_empty] at hm1
                exact False.elim (not_mem_empty_gSortCar H8 _ _ _ _ _ hm1)
              | nil => cases us2 with
                | cons _ _ =>
                  rw [gApps_empty] at hm2
                  exact False.elim (not_mem_empty_gSortCar H8 _ _ _ _ _ hm2)
                | nil => exact ⟨.nil, fun _ hk1 _ => by omega⟩
            · rename_i h1 h2 h3 h4
              rw [vBoolDecl_allNames_eq] at hMem
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
              rcases hMem with h | h | h | h
              · exact False.elim (h4 h)
              · exact False.elim (h3 h)
              · exact False.elim (h2 h)
              · exact False.elim (h1 h)

theorem gEnvIndState_envQuotBool8 : GEnvIndState H8 budBool8 envQuotBool :=
  gEnvIndState_addCustomInduct gEnvIndState_envQuot8 boolPluginSpec8

/-! ## 4. Step 4: `envQuotBool → envChain` (`def myId.{u}`) via `gEnvIndState_addDefn` -/

theorem gEnvIndState_envChain8 : GEnvIndState H8 budChain8 envChain := by
  have hNeId : ∀ c ci, envQuotBool.constants c = some ci → c ≠ vNameMyId := fun c _ hc h => by
    subst h; rw [envQuotBool_myId_none] at hc; cases hc
  have hNeDf : ∀ df, envQuotBool.defeqs df → df ≠ vMyIdDf := fun df hd h => by
    subst h; have hU := gEnvIndState_envQuotBool8.uses_only.2 vMyIdDf hd
    have hL : vMyIdDf.lhs.hasConst (fun n => (envQuotBool.constants n).isNone) = true := by
      simp [vMyIdDf, VExpr.hasConst, envQuotBool_myId_none]
    rw [hL] at hU; cases hU.1
  have hDfEq : (⟨1, .const vNameMyId (VLevel.params 1), vMyIdVal, vMyIdTy⟩ : VDefEq) =
      vMyIdDf := rfl
  exact gEnvIndState_addDefn gEnvIndState_envQuotBool8 envQuotBool_myId_none
    (vName_ne_str1 (by decide))
    (by simp [vMyIdTy, VExpr.WF, VExpr.LevelWF, VLevel.WF, VExpr.ClosedN])
    (by simp [vMyIdVal, VExpr.WF, VExpr.LevelWF, VLevel.WF, VExpr.ClosedN])
    (by simp [vMyIdTy, VExpr.hasConst]) (by simp [vMyIdVal, VExpr.hasConst])
    (fun _ _ _ _ => by
      change VExpr.foralls [.sort (.param 0), .bvar 0] (.bvar 1) ≠ _
      exact not_indTy_of_nonSort (fun _ h => by cases h) (fun _ _ h => by cases h))
    (fun c ci _ hc => by simp [budChain8, hNeId c ci hc])
    (fun df _ hd => by simp [budChain8, hNeDf df hd])
    (fun _ _ hok => by rw [hDfEq]; simpa [budChain8] using hok)
    (fun us hlen hok => by
      rw [hDfEq] at hok; rcases us with _ | ⟨u, _ | _⟩ <;> simp at hlen
      have hBs : InBound8 (u + 1) := by rcases hok with h | h <;> simpa [budChain8] using h
      have hBu : InBound8 u := H8.inBound_down (Nat.le_succ _) hBs
      exact .lamDF (by simpa [VLevel.eval] using hBs)
        (.sortDF (by simp [VLevel.WF]) (by simp [VLevel.WF]) (VLevel.equiv_refl _)
          (by simpa [VLevel.eval] using hBs))
        (.lamDF (by simpa [VLevel.eval] using hBu) (.bvar .zero) (.bvar .zero)))
    (fun us hlen hok => by
      rw [hDfEq] at hok; rcases us with _ | ⟨u, _ | _⟩ <;> simp at hlen
      have hBs : InBound8 (u + 1) := by rcases hok with h | h <;> simpa [budChain8] using h
      have hBu : InBound8 u := H8.inBound_down (Nat.le_succ _) hBs
      refine ⟨.imax (.succ (.param 0)) (.imax (.param 0) (.param 0)), by simp [VLevel.WF],
        inBound_imax H8 (by simpa [VLevel.eval] using hBs)
          (inBound_imax H8 (by simpa [VLevel.eval] using hBu) (by simpa [VLevel.eval] using hBu)),
        .forallE (by simpa [VLevel.eval] using hBs)
          (inBound_imax H8 (by simpa [VLevel.eval] using hBu) (by simpa [VLevel.eval] using hBu))
          (.sort (by simp [VLevel.WF]) (by simpa [VLevel.eval] using hBs))
          (.forallE (by simpa [VLevel.eval] using hBu) (by simpa [VLevel.eval] using hBu)
            (.bvar .zero) (.bvar (.succ .zero)))⟩)
    (defnRhsSynOk_lam fun us hlen hok => by
      rw [hDfEq] at hok; rcases us with _ | ⟨u, _ | _⟩ <;> simp at hlen
      have hBs : InBound8 (u + 1) := by simpa [budChain8] using hok
      have hBu : InBound8 u := H8.inBound_down (Nat.le_succ _) hBs
      exact ⟨.succ (.param 0), by simp [VLevel.WF], by simpa [VLevel.eval] using hBs,
        .sortDF (by simp [VLevel.WF]) (by simp [VLevel.WF]) (VLevel.equiv_refl _)
          (by simpa [VLevel.eval] using hBs),
        .lamDF (by simpa [VLevel.eval] using hBu) (.bvar .zero) (.bvar .zero)⟩)

/-! ## 5. Zero-Hypothesis (`isForall = false`) End-to-End Witness & Positive Derivations -/

/-- **Zero-Hypothesis (`0`-hyp, `!ty.isForall`) Inductive-Chain Witness (`empty → Eq.{u} → Quot →
Bool → def myId.{u}`):** unconditionally discharges `GEnvIndState`, `QuotInitialized`,
`CastBTypeTo13Wf`, `PiDomTransferCastBWf`, `BetaOneSoundCastBWf`, `WhnfRecSpineMetaCastBWf`
(non-vacuous `quot_inj`, `ind_inj`, `pi_ind_disj`, `sort_ind_disj`), PLUS concrete positive
`HasTypeCastB` derivations (`Eq.refl.{1}`, `Bool.true`, `myId.{6}`)! -/
theorem wit_genvInd_chain_zero_hyp :
    GEnvIndState H8 budChain8 envChain ∧
    QuotInitialized envChain ∧
    CastBTypeTo13Wf InBound8 budChain8 envChain (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    PiDomTransferCastBWf InBound8 budChain8 envChain (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    BetaOneSoundCastBWf InBound8 budChain8 envChain (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    WhnfRecSpineMetaCastBWf InBound8 budChain8 envChain (fun _ _ _ _ _ _ => False)
      ({ constants := [] } : LkEnv) (fun _ => 1) ∧
    HasTypeCastB InBound8 budChain8 envChain (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
      (VExpr.apps (.const vNameEqRefl [.succ .zero])
        [.const vNameBool [], .const vNameBoolTrue []])
      (VExpr.apps (.const vNameEq [.succ .zero])
        [.const vNameBool [], .const vNameBoolTrue [], .const vNameBoolTrue []]) ∧
    HasTypeCastB InBound8 budChain8 envChain (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
      (.const vNameBoolTrue []) (.const vNameBool []) ∧
    HasTypeCastB InBound8 budChain8 envChain (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
      (.const vNameMyId [.succ (.succ (.succ (.succ (.succ (.succ .zero)))))])
      (vMyIdTy.instL [.succ (.succ (.succ (.succ (.succ (.succ .zero)))))]) := by
  have S := gEnvIndState_envChain8
  have hM := S.to_gEnvModel (v := fun _ => 1) (fun _ => Nat.le_refl 1)
  have hleQ : envQuot.LE envChain := by
    have h1 := VInductDecl.le_addInduct vBoolDecl_wf_envQuot
    have h2 : envQuotBool.LE envChain :=
      ⟨(Spec.VEnv.le_addConstRaw envQuotBool_myId_none).1, fun _ hd => Or.inl hd⟩
    exact ⟨fun c ci hc => h2.1 c ci (h1.1 c ci hc), fun df hd => h2.2 df (h1.2 df hd)⟩
  have hleE : envEq.LE envChain :=
    ⟨fun c ci hc => hleQ.1 c ci ((Spec.VEnv.le_addQuot nv_quot_precond).1 c ci hc),
     fun df hd => hleQ.2 df ((Spec.VEnv.le_addQuot nv_quot_precond).2 df hd)⟩
  have hQI0 := Spec.VEnv.quotInitialized_addQuot envEq
  have hQI : QuotInitialized envChain :=
    ⟨hleQ.1 _ _ hQI0.1, hleQ.1 _ _ hQI0.2.1, hleQ.1 _ _ hQI0.2.2.1,
     hleQ.1 _ _ hQI0.2.2.2.1, hleQ.2 _ hQI0.2.2.2.2.1, hleQ.2 _ hQI0.2.2.2.2.2⟩
  have hWhnf : WhnfRecSpineMetaCastBWf InBound8 budChain8 envChain (fun _ _ _ _ _ _ => False)
      ({ constants := [] } : LkEnv) (fun _ => 1) :=
    whnfRecSpineMetaCastBWf_of_gEnvModel H8 S.closed (fun _ => Nat.le_refl 1) hM
      S.syn_inv S.lam_inv_cast
      (fun hwf hInd hPi hI => S.to_pi_ind_disj (fun _ => Nat.le_refl 1) hwf hInd hPi hI)
      (fun hwf hInd hI => S.to_sort_ind_disj (fun _ => Nat.le_refl 1) hwf hInd hI)
      (fun hwf hQ hα1 hr1 hα2 hr2 hx1 hx2 =>
        S.to_quot_inj (fun _ => Nat.le_refl 1) hwf hQ hα1 hr1 hα2 hr2 hx1 hx2)
      (fun hwf hDfs hc hP1 hI1 hP2 hI2 hlenP hlenI hx1 hx2 =>
        S.to_ind_inj (fun _ => Nat.le_refl 1) hwf hDfs hc hP1 hI1 hP2 hI2 hlenP hlenI hx1 hx2)
      (fun _ _ hF _ => by simp [LkEnv.find?] at hF)
  have hneIdB : vNameMyId ≠ vNameBool := vName_ne_str1 (by decide)
  have hneIdT : vNameMyId ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "myId" "Bool" "true"
  have hcB : envChain.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩ := by
    change (if vNameBool = vNameMyId then some ⟨1, vMyIdTy⟩
      else envQuotBool.constants vNameBool) = _
    rw [ite_eq_right hneIdB.symm, envQuotBool_const_eq,
      ite_eq_right (show vNameBool ≠ vNameBool.mkRec from
        VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec"),
      ite_eq_right (show vNameBool ≠ vNameBoolTrue from
        VName.mkStr1_ne_mkStr2 "Bool" "Bool" "true"),
      ite_eq_right (show vNameBool ≠ vNameBoolFalse from
        VName.mkStr1_ne_mkStr2 "Bool" "Bool" "false"),
      ite_eq_left rfl]
  have hcT : envChain.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩ := by
    change (if vNameBoolTrue = vNameMyId then some ⟨1, vMyIdTy⟩
      else envQuotBool.constants vNameBoolTrue) = _
    rw [ite_eq_right hneIdT.symm, envQuotBool_const_eq,
      ite_eq_right (show vNameBoolTrue ≠ vNameBool.mkRec from
        VName.mkStr2_ne_of_snd_ne (by decide)),
      ite_eq_left rfl]
  have hcRefl : envChain.constants vNameEqRefl = some ⟨1, vEqReflTy⟩ :=
    hleE.1 _ _ (by
      rw [envEq_const_eq,
        ite_eq_right (show vNameEqRefl ≠ vNameEq.mkRec from
          VName.mkStr2_ne_of_snd_ne (by decide)),
        ite_eq_left rfl])
  have hcId : envChain.constants vNameMyId = some ⟨1, vMyIdTy⟩ := by
    change (if vNameMyId = vNameMyId then some ⟨1, vMyIdTy⟩
      else envQuotBool.constants vNameMyId) = _
    exact ite_eq_left rfl
  have hBoolTy : HasTypeCastB InBound8 budChain8 envChain (fun _ _ _ _ _ _ => False) 0 (fun _ => 1)
      [] (.const vNameBool []) (.sort (.succ .zero)) :=
    .constDF hcB rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      (by simp [budChain8, budBool8, hneIdB.symm])
  have hTrueTy : HasTypeCastB InBound8 budChain8 envChain (fun _ _ _ _ _ _ => False) 0 (fun _ => 1)
      [] (.const vNameBoolTrue []) (.const vNameBool []) :=
    .constDF hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      (by simp [budChain8, budBool8, hneIdT.symm])
  have hReflTy : HasTypeCastB InBound8 budChain8 envChain (fun _ _ _ _ _ _ => False) 0 (fun _ => 1)
      [] (VExpr.apps (.const vNameEqRefl [.succ .zero])
          [.const vNameBool [], .const vNameBoolTrue []])
      (VExpr.apps (.const vNameEq [.succ .zero])
          [.const vNameBool [], .const vNameBoolTrue [], .const vNameBoolTrue []]) := by
    have hokRefl : budChain8.okConst vNameEqRefl [1] := by
      obtain ⟨h1, h2, h3, h4⟩ := ne_eq_quot_all vNameEqRefl (by simp)
      have hb1 : vNameEqRefl ≠ vNameMyId := (VName.mkStr1_ne_mkStr2 "myId" "Eq" "refl").symm
      have hb2 : vNameEqRefl ≠ vNameBool := (VName.mkStr1_ne_mkStr2 "Bool" "Eq" "refl").symm
      have hb3 : vNameEqRefl ≠ vNameBoolFalse := vName_ne_str2_fst (by decide : "Eq" ≠ "Bool")
      have hb4 : vNameEqRefl ≠ vNameBoolTrue := vName_ne_str2_fst (by decide : "Eq" ≠ "Bool")
      have hb5 : vNameEqRefl ≠ vNameBool.mkRec := vName_ne_str2_fst (by decide : "Eq" ≠ "Bool")
      simp [budChain8, budBool8, budQuot8, budEq8, budEq, InBound8, h1, h2, h3, h4,
        hb1, hb2, hb3, hb4, hb5]
    have hC : HasTypeCastB InBound8 budChain8 envChain (fun _ _ _ _ _ _ => False) 0 (fun _ => 1)
        [] (.const vNameEqRefl [.succ .zero]) (vEqReflTy.instL [.succ .zero]) :=
      .constDF hcRefl rfl rfl (by simp [VLevel.WF]) (by simp [VLevel.WF])
        (VLevel.listEquiv_refl _) (by simpa [VLevel.eval] using hokRefl)
    have h1 := IsDefEqCastB.appDF hC hBoolTy
    have h2 := IsDefEqCastB.appDF (by
      simpa [vEqReflTy, VExpr.apps, VExpr.instL, VLevel.inst, VExpr.inst, VExpr.liftN,
        VExpr.liftN_zero] using h1) hTrueTy
    simpa [HasTypeCastB, VExpr.apps, VExpr.inst, VExpr.liftN_zero, VExpr.inst_liftN] using h2
  have hId6 : HasTypeCastB InBound8 budChain8 envChain (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
      (.const vNameMyId [.succ (.succ (.succ (.succ (.succ (.succ .zero)))))])
      (vMyIdTy.instL [.succ (.succ (.succ (.succ (.succ (.succ .zero)))))]) :=
    .constDF hcId rfl rfl (by simp [VLevel.WF]) (by simp [VLevel.WF]) (VLevel.listEquiv_refl _)
      (by simp [budChain8, InBound8, VLevel.eval])
  exact ⟨S, hQI,
    castBTypeTo13Wf_of_gEnvModel H8 S.closed (fun _ => Nat.le_refl 1) hM S.syn_inv,
    piDomTransferCastBWf_of_gEnvModel H8 S.closed (fun _ => Nat.le_refl 1) hM S.syn_inv,
    betaOneSoundCastBWf_of_gEnvModel H8 S.closed (fun _ => Nat.le_refl 1) hM S.syn_inv,
    hWhnf, hReflTy, hTrueTy, hId6⟩

end

/-! ## Compile-Time Zero-Hypothesis (`isForall = false`) Verification Guard -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nm := ``wit_genvInd_chain_zero_hyp
  let some ci := env.find? nm
    | throwError "missing witness declaration {nm}"
  if ci.type.isForall then
    throwError "witness {nm} MUST have 0 hypotheses (`isForall = false`), got: {ci.type}"

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 H8
#assert_std3 envQuotBool
#assert_std3 envChain
#assert_std3 budEq8
#assert_std3 budQuot8
#assert_std3 budBool8
#assert_std3 budChain8
#assert_std3 gEnvIndState_envEq8
#assert_std3 gEnvIndState_envQuot8
#assert_std3 gEnvIndState_envQuotBool8
#assert_std3 gEnvIndState_envChain8
#assert_std3 wit_genvInd_chain_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndWitness
