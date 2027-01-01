/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitDom
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeClean
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargeL1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage13SemProps
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Post-Inductive Literal (`natVal` & `strVal`) Zero-Hyp — Shard 3a:
  Pure Stage-1/3 Spec Witnesses for 4-Index `NativeBinWp` (`SingleFile/UnivV2PostIndLitWpSpec`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev
.*Hyp`**):

1. **`v2PiLit_nbwp_pre` & `v2PiLit_nbwp_looseZero` & `v2PiLit_nbwp_arity_le16`**:
   syntactic preconditions (`lps.length ≤ 16`, `np ≤ 16`, `ctors.length ≤ 64`, `v2ObsIsPiSort`,
   non-lit names, all 5 wire flags `false`, ctor arities, `structLooseBVarRange = 0`,
   `v2ForallArity ≤ 16`) for ANY `v2PiLitIsNativeBinWpDecl (.inductDecl lps np [lkIt] false) =
   true`.
2. **`v2PiLit_nbwp_specs`**:
   for EVERY `v2PiLitIsNativeBinWpDecl (.inductDecl lps np [lkIt] false) = true` over ANY
   `(budSub, env, lkenv, tab)` with `v2LitHasNativeBinWpDepsTab tab = true`,
   `v2PiLitSymTabInv tab budSub env`, `lkenv.find? lkIt.name = none`,
   `lkenv.find? rec = none`, constructively produces `(params = [], indices = [String, ByteArray,
   ByteArray, UInt64], resLvl = .zero, vCtors)` with `V2IndObsHookGuard`,
   `v2ObsCtorFieldsClean`, `TrExprS`, `v2Stage1CheckOk`, `IsPosField`, ctor `TrExprS`, and
   `v2Stage3CheckOk` — using symbolic `trStrLit` and `trNatLit` (NEVER unfolding big `Nat`
   literals)!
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
    throwError "SingleFile.UnivV2PostIndLitWpSpec leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitWpSpec

open Core.Spec Core.Expr Core.Name Core.Level
open Env.Decl Env.Spec Env.InductiveCicBridge Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Model
open UnivAddDeclIndWpBase (lkStdHookNames lkInductDeclaredNames LkInductNoHookShadow)
open UnivMetaIndPreserveWitness (vNameUInt64W)
open UnivKissatGEnvEnv (vNameByteArray vNameByteArrayMk vNameNativeBinWp vNameNativeBinWpCtor)
open UnivV2SimpleIndSafeChecksBase (v2ForallArity)
open UnivV2SimpleIndExtractTop (v2Stage1CheckOk v2Stage3CheckOk)
open UnivV2IndObsBase (V2IndObsHookGuard v2ObsIsPiSort v2Obs_inForallDom v2Obs_lkExprHasOcc)
open UnivV2IndObsDischargeL1 (v2Obs_singleVd)
open UnivV2IndObsStage13SemProps (v2Obs_okInd1)
open UnivV2IndObsFieldBridgeBase (v2ObsWhnfInertOpenOn)
open UnivV2IndObsFieldBridgeClean (v2ObsCtorFieldsClean v2ObsCtorTypeClean v2ObsExprClean)
open UnivV2All5ZeroHypIndSpec (v2All5ZeroHypNameEq_eq v2All5ZeroHypExprEq_eq
  v2All5ZeroHypVNameEq_ne)
open UnivV2PostIndLitTc UnivV2PostIndLitDom

/-! ## 1. Shape Unpacking & Symbolic `hasConst` Helpers -/

private theorem nbwp_shape {lps : List LkName} {np : Nat} {lkIt : LkInductiveType}
    (h : v2PiLitIsNativeBinWpDecl (.inductDecl lps np [lkIt] false) = true) :
    ∃ (n0 n1 n2 n3 : LkName) (bi0 bi1 bi2 bi3 : LkBinderInfo)
      (symBs : List UInt8) (b0Nat b1Nat workCap : Nat),
      lps = [] ∧ np = 0 ∧ lkIt.name = lkStrName1 "NativeBinWp" ∧
      lkIt.isImpredicative = false ∧ lkIt.isK = false ∧ lkIt.hasProjections = false ∧
      lkIt.hasEta = false ∧ lkIt.hasLargeElim = false ∧
      lkIt.type = .forallE n0 (.const (lkStrName1 "String") [])
        (.forallE n1 (.const (lkStrName1 "ByteArray") [])
          (.forallE n2 (.const (lkStrName1 "ByteArray") [])
            (.forallE n3 (.const (lkStrName1 "UInt64") []) (.sort .zero) bi3) bi2) bi1) bi0 ∧
      lkIt.ctors =
        [{ name := lkStrName2 "NativeBinWp" "mk_bv_unsat"
         , type := .app (.app (.app (.app (.const (lkStrName1 "NativeBinWp") [])
             (.lit (.strVal symBs)))
             (.app (.const (lkStrName2 "ByteArray" "mk") []) (.lit (.natVal b0Nat))))
             (.app (.const (lkStrName2 "ByteArray" "mk") []) (.lit (.natVal b1Nat))))
             (.lit (.natVal workCap)) }] := by
  cases lps with | cons _ _ => cases h | nil =>
  cases np with | succ _ => cases h | zero =>
  simp only [v2PiLitIsNativeBinWpDecl, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hNmB, hImp⟩, hK⟩, hPrj⟩, hEta⟩, hLE⟩, hTyM⟩, hCtM⟩ := h
  have hNm := v2All5ZeroHypNameEq_eq hNmB
  rcases hTy : lkIt.type with _ | _ | _ | _ | _ | _ | _ | ⟨n0, d0, b0, bi0⟩ | _ | _ | _ | _ <;>
    try (rw [hTy] at hTyM; cases hTyM)
  rcases b0 with _ | _ | _ | _ | _ | _ | _ | ⟨n1, d1, b1, bi1⟩ | _ | _ | _ | _ <;>
    try (rw [hTy] at hTyM; cases hTyM)
  rcases b1 with _ | _ | _ | _ | _ | _ | _ | ⟨n2, d2, b2, bi2⟩ | _ | _ | _ | _ <;>
    try (rw [hTy] at hTyM; cases hTyM)
  rcases b2 with _ | _ | _ | _ | _ | _ | _ | ⟨n3, d3, b3, bi3⟩ | _ | _ | _ | _ <;>
    try (rw [hTy] at hTyM; cases hTyM)
  rcases b3 with _ | _ | _ | ⟨l3⟩ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    try (rw [hTy] at hTyM; cases hTyM)
  cases l3 <;> try (rw [hTy] at hTyM; cases hTyM)
  rw [hTy] at hTyM; simp only [Bool.and_eq_true] at hTyM
  have hd0 := v2All5ZeroHypExprEq_eq hTyM.1.1.1; subst d0
  have hd1 := v2All5ZeroHypExprEq_eq hTyM.1.1.2; subst d1
  have hd2 := v2All5ZeroHypExprEq_eq hTyM.1.2; subst d2
  have hd3 := v2All5ZeroHypExprEq_eq hTyM.2; subst d3
  rcases hCt : lkIt.ctors with _ | ⟨⟨cnm, cty⟩, _ | _⟩ <;> try (rw [hCt] at hCtM; cases hCtM)
  rw [hCt] at hCtM; simp only [Bool.and_eq_true] at hCtM
  have hcNm := v2All5ZeroHypNameEq_eq hCtM.1; subst cnm
  have hCT := hCtM.2
  cases cty with | app f1 a4 => ?_ | _ => cases hCT
  cases f1 with | app f2 a3 => ?_ | _ => cases hCT
  cases f2 with | app f3 a2 => ?_ | _ => cases hCT
  cases f3 with | app f4 a1 => ?_ | _ => cases hCT
  cases f4 with | const nmWp lsWp => ?_ | _ => cases hCT
  cases lsWp with | nil => ?_ | cons _ _ => cases hCT
  cases a1 with | lit l1v => ?_ | _ => cases hCT
  cases l1v with | natVal _ => cases hCT | strVal symBs => ?_
  cases a2 with | app ba1 l2e => ?_ | _ => cases hCT
  cases ba1 with | const nmBa1 lsBa1 => ?_ | _ => cases hCT
  cases lsBa1 with | nil => ?_ | cons _ _ => cases hCT
  cases l2e with | lit l2v => ?_ | _ => cases hCT
  cases l2v with | natVal b0Nat => ?_ | strVal _ => cases hCT
  cases a3 with | app ba2 l3e => ?_ | _ => cases hCT
  cases ba2 with | const nmBa2 lsBa2 => ?_ | _ => cases hCT
  cases lsBa2 with | nil => ?_ | cons _ _ => cases hCT
  cases l3e with | lit l3v => ?_ | _ => cases hCT
  cases l3v with | natVal b1Nat => ?_ | strVal _ => cases hCT
  cases a4 with | lit l4 => ?_ | _ => cases hCT
  cases l4 with | natVal workCap => ?_ | strVal _ => cases hCT
  simp only [Bool.and_eq_true] at hCT
  have hW := v2All5ZeroHypNameEq_eq hCT.1.1; subst nmWp
  have hB1 := v2All5ZeroHypNameEq_eq hCT.1.2; subst nmBa1
  have hB2 := v2All5ZeroHypNameEq_eq hCT.2; subst nmBa2
  exact ⟨n0, n1, n2, n3, bi0, bi1, bi2, bi3, symBs, b0Nat, b1Nat, workCap,
    rfl, rfl, hNm, hImp, hK, hPrj, hEta, hLE, rfl, rfl⟩

private theorem nbwp_trNatLit_hasConst {p : VName → Bool}
    (hZ : p vNameNatZero = false) (hS : p vNameNatSucc = false) :
    ∀ n : Nat, (trNatLit n).hasConst p = false
  | 0 => hZ
  | n + 1 => by simp [trNatLit, vNatSucc, VExpr.hasConst, hS, nbwp_trNatLit_hasConst hZ hS n]

private theorem nbwp_trStrLit_hasConst {p : VName → Bool}
    (hZ : p vNameNatZero = false) (hS : p vNameNatSucc = false)
    (hCh : p vNameChar = false) (hOfN : p vNameCharOfNat = false)
    (hNil : p vNameListNil = false) (hCons : p vNameListCons = false)
    (hOfL : p vNameStringOfList = false) (bs : List UInt8) :
    (trStrLit bs).hasConst p = false := by
  unfold trStrLit; dsimp only; simp only [VExpr.hasConst, hOfL, Bool.false_or]
  generalize lkUtf8CodePoints bs = cps
  induction cps with
  | nil => simp [VExpr.hasConst, hNil, hCh]
  | cons cp rest ih => simp [VExpr.hasConst, hCons, hCh, hOfN, nbwp_trNatLit_hasConst hZ hS, ih]

private theorem nbwp_vName_beq_false {a b : VName} (h : a ≠ b) : (a == b) = false :=
  beq_eq_false_iff_ne.mpr h

/-! ## 2. Public Preconditions & Pure Stage-1/3 Spec Witness -/

public section

theorem v2PiLit_nbwp_pre {lps : List LkName} {np : Nat} {lkIt : LkInductiveType}
    (hInd : v2PiLitIsNativeBinWpDecl (.inductDecl lps np [lkIt] false) = true) :
    lps.length ≤ 16 ∧ np ≤ 16 ∧ lkIt.ctors.length ≤ 64 ∧
    v2ObsIsPiSort lkIt.type = true ∧
    lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
    lkNameToVName lkIt.name ≠ vNameStringOfList ∧
    lkIt.isImpredicative = false ∧ lkIt.isK = false ∧ lkIt.hasProjections = false ∧
    lkIt.hasEta = false ∧ lkIt.hasLargeElim = false ∧
    (∀ c ∈ lkIt.ctors, np ≤ v2ForallArity c.type ∧ v2ForallArity c.type ≤ np + 64) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, hNm, hImp, hK, hPrj, hEta, hLE,
    hTy, hCt⟩ := nbwp_shape hInd
  refine ⟨by decide, by decide, by rw [hCt]; simp, by rw [hTy]; rfl,
    by rw [hNm]; exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
    by rw [hNm]; exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
    by rw [hNm]; exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
    hImp, hK, hPrj, hEta, hLE, fun c hc => by
      rw [hCt, List.mem_singleton] at hc; subst hc; simp [v2ForallArity]⟩

theorem v2PiLit_nbwp_looseZero {lps : List LkName} {np : Nat} {lkIt : LkInductiveType}
    (hInd : v2PiLitIsNativeBinWpDecl (.inductDecl lps np [lkIt] false) = true) :
    lkIt.type.structLooseBVarRange = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hTy, _⟩ := nbwp_shape hInd
  rw [hTy]; rfl

theorem v2PiLit_nbwp_arity_le16 {lps : List LkName} {np : Nat} {lkIt : LkInductiveType}
    (hInd : v2PiLitIsNativeBinWpDecl (.inductDecl lps np [lkIt] false) = true) :
    v2ForallArity lkIt.type ≤ 16 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hTy, _⟩ := nbwp_shape hInd
  rw [hTy]; simp [v2ForallArity]

/-- Constructive Stage-1/3 pure-spec witness for ANY `v2PiLitIsNativeBinWpDecl = true` at ANY
`(budSub, env, lkenv, tab)` satisfying `v2LitHasNativeBinWpDepsTab tab = true` and
`v2PiLitSymTabInv tab budSub env` (symbolic in `symBs`, `b0Nat`, `b1Nat`, `workCap`!). -/
theorem v2PiLit_nbwp_specs {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {tab : V2PiLitSymTab} {lps : List LkName} {np : Nat} {lkIt : LkInductiveType}
    (hInd : v2PiLitIsNativeBinWpDecl (.inductDecl lps np [lkIt] false) = true)
    (hDeps : v2LitHasNativeBinWpDepsTab tab = true)
    (hTab : v2PiLitSymTabInv tab budSub env)
    (hIndAbs : lkenv.find? lkIt.name = none)
    (hRecAbs : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none) :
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
  obtain ⟨n0, n1, n2, n3, bi0, bi1, bi2, bi3, symBs, b0Nat, b1Nat, workCap,
    rfl, rfl, hNm, _, hK, _, _, _, hTy, hCt⟩ := nbwp_shape hInd
  obtain ⟨hStrTab, hBA, hBAOk, hBAMk, hBAMkOk, hU64, hU64Ok, hDfU64, hDfU64Ok⟩ :=
    v2LitHasNativeBinWpDepsTab_props hTab hDeps
  obtain ⟨_, _, _, _, hZ, hZOk, hS, hSOk, hStr, hStrOk, hCh, hChOk, hOfN, hOfNOk, _, _,
    hNil, hNilOk, hCons, hConsOk, hOfL, hOfLOk⟩ := v2LitHasStrTab_props hTab hStrTab
  let indices : List VExpr :=
    [.const vNameString [], .const vNameByteArray [], .const vNameByteArray [],
     .const vNameUInt64W []]
  let cIdx : List VExpr :=
    [trStrLit symBs, .app (.const vNameByteArrayMk []) (trNatLit b0Nat),
     .app (.const vNameByteArrayMk []) (trNatLit b1Nat), trNatLit workCap]
  let vC0 : VInductCtor := ⟨vNameNativeBinWpCtor, [], [], cIdx⟩
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, [vC0]⟩
  let vd : VInductDecl := v2Obs_singleVd 0 [] vIt .zero false false
  have hNoShadow : LkInductNoHookShadow [lkIt] := by
    intro nm hnm hm
    simp only [lkInductDeclaredNames, hNm, hCt, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    simp only [lkStdHookNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hm with h | h | h <;> exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl) h
  have hHook : V2IndObsHookGuard env lkenv [] 0 lkIt :=
    ⟨by rw [hNm]; exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
     by rw [hNm]; exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
     fun c hc => by
       rw [hCt, List.mem_singleton] at hc; subst hc
       exact ⟨v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
         v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)⟩,
     Or.inl hNoShadow, fun _ => hK⟩
  have hClean : v2ObsCtorFieldsClean lkenv lkIt = true := by
    have hFindNone : lkenv.find? (lkStrName1 "NativeBinWp") = none := hNm ▸ hIndAbs
    have hNotNatQ :
        (!UnivV2IndObsFieldBridgeBase.v2ObsIsNatOpName (lkStrName1 "NativeBinWp") &&
         !UnivV2IndObsFieldBridgeBase.v2ObsIsQuotOpName (lkStrName1 "NativeBinWp")) = true := by
      t_kernel_rfl
    simp only [v2ObsCtorFieldsClean, hCt, List.all_cons, List.all_nil, Bool.and_true,
      v2ObsCtorTypeClean, v2ObsWhnfInertOpenOn, v2ObsExprClean,
      UnivTcDefEqDeltaWpBase.lkExprAppDecomp, hFindNone, hNotNatQ]
  have hIndTr :
      TrExprS env lkenv [] .empty lkIt.type (VExpr.foralls ([] ++ indices) (.sort .zero)) := by
    rw [hTy]; dsimp only [indices, List.nil_append, VExpr.foralls]
    exact .forallE (.const rfl) (.forallE (.const rfl)
      (.forallE (.const rfl) (.forallE (.const rfl) (.sort rfl))))
  have hS1 : v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv [] lkIt [] indices .zero
      (v2Obs_okInd1 []) := by
    refine ⟨⟨[], rfl, rfl⟩, trivial, hIndAbs, hRecAbs,
      ⟨by rw [hNm]; exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
       by rw [hNm]; exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)⟩,
      fun us _ _ => ?_⟩
    refine ⟨show (0 : Nat) ≤ 8 by decide, .nil, ?_⟩
    have hC1 : ∀ {c : VName} {Γ : List VExpr},
        env.constants c = some ⟨0, .sort (.succ .zero)⟩ → budSub.okConst c [] →
        HasTypeB (fun k => k ≤ 8) budSub env 0 (fun i => us.getD i 0) Γ
          (.const c []) (.sort (.succ .zero)) := fun hc hok =>
      .constDF hc rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hok
    exact .cons (u := .succ .zero) (show (1 : Nat) ≤ 8 by decide) (hC1 hStr hStrOk)
      (.cons (u := .succ .zero) (show (1 : Nat) ≤ 8 by decide) (hC1 hBA hBAOk)
        (.cons (u := .succ .zero) (show (1 : Nat) ≤ 8 by decide) (hC1 hBA hBAOk)
          (.cons (u := .succ .zero) (show (1 : Nat) ≤ 8 by decide) (hC1 hU64 hU64Ok) .nil)))
  have hIdxArgsGen : ∀ (bud' : VBudget) (env' : Spec.VEnv) (v : Nat → Nat),
      env'.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ → bud'.okConst vNameNatZero [] →
      env'.constants vNameNatSucc =
        some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ →
      bud'.okConst vNameNatSucc [] →
      env'.constants vNameChar = some ⟨0, .sort (.succ .zero)⟩ → bud'.okConst vNameChar [] →
      env'.constants vNameCharOfNat =
        some ⟨0, .forallE (.const vNameNat []) (.const vNameChar [])⟩ →
      bud'.okConst vNameCharOfNat [] →
      env'.constants vNameListNil =
        some ⟨1, .forallE (.sort (.succ (.param 0)))
          (.app (.const vNameList [.param 0]) (.bvar 0))⟩ →
      bud'.okConst vNameListNil [0] →
      env'.constants vNameListCons =
        some ⟨1, .forallE (.sort (.succ (.param 0))) (.forallE (.bvar 0)
          (.forallE (.app (.const vNameList [.param 0]) (.bvar 1))
            (.app (.const vNameList [.param 0]) (.bvar 2))))⟩ →
      bud'.okConst vNameListCons [0] →
      env'.constants vNameStringOfList =
        some ⟨0, .forallE (.app (.const vNameList [.zero]) (.const vNameChar []))
          (.const vNameString [])⟩ →
      bud'.okConst vNameStringOfList [] →
      env'.constants vNameByteArrayMk =
        some ⟨0, .forallE (.const vNameNat []) (.const vNameByteArray [])⟩ →
      bud'.okConst vNameByteArrayMk [] →
      env'.defeqs ⟨0, .const vNameUInt64W [], .const vNameNat [], .sort (.succ .zero)⟩ →
      bud'.okDefEq ⟨0, .const vNameUInt64W [], .const vNameNat [], .sort (.succ .zero)⟩ [] →
      VIndexArgsWFB (fun k => k ≤ 8) bud' env' 0 0 0 v [] [] cIdx indices := by
    intro bud' env' v hZ' hZOk' hS' hSOk' hCh' hChOk' hOfN' hOfNOk' hNil' hNilOk' hCons' hConsOk'
      hOfL' hOfLOk' hBAMk' hBAMkOk' hDf' hDfOk'
    have hT0 :
        HasTypeB (fun k => k ≤ 8) bud' env' 0 v [] (trStrLit symBs) (.const vNameString []) :=
      v2Lit_trStrLit_hasTypeB hZ' hS' hCh' hOfN' hNil' hCons' hOfL'
        hZOk' hSOk' hChOk' hOfNOk' hNilOk' hConsOk' hOfLOk' symBs
    have hBAMkT : HasTypeB (fun k => k ≤ 8) bud' env' 0 v [] (.const vNameByteArrayMk [])
        (.forallE (.const vNameNat []) (.const vNameByteArray [])) :=
      .constDF hBAMk' rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hBAMkOk'
    have hT1 : HasTypeB (fun k => k ≤ 8) bud' env' 0 v []
        (.app (.const vNameByteArrayMk []) (trNatLit b0Nat)) (.const vNameByteArray []) := by
      simpa [HasTypeB, VExpr.inst] using
        IsDefEqB.appDF hBAMkT (v2Lit_trNatLit_hasTypeB hZ' hS' hZOk' hSOk' b0Nat)
    have hT2 : HasTypeB (fun k => k ≤ 8) bud' env' 0 v []
        (.app (.const vNameByteArrayMk []) (trNatLit b1Nat)) (.const vNameByteArray []) := by
      simpa [HasTypeB, VExpr.inst] using
        IsDefEqB.appDF hBAMkT (v2Lit_trNatLit_hasTypeB hZ' hS' hZOk' hSOk' b1Nat)
    have hT3 : HasTypeB (fun k => k ≤ 8) bud' env' 0 v [] (trNatLit workCap)
        (.const vNameUInt64W []) := by
      have hEx := IsDefEqB.extra (InBound := fun k => k ≤ 8) (U := 0) (v := v) (Γ := [])
        (ls := []) hDf' rfl (fun _ h => nomatch h) hDfOk'
      have hDfEq : IsDefEqB (fun k => k ≤ 8) bud' env' 0 v []
          (.const vNameNat []) (.const vNameUInt64W []) (.sort (.succ .zero)) :=
        .symm (by simpa [VLevel.params, VExpr.instL, VLevel.inst] using hEx)
      exact .defeq (u := .succ .zero) (show (1 : Nat) ≤ 8 by decide) hDfEq
        (v2Lit_trNatLit_hasTypeB hZ' hS' hZOk' hSOk' workCap)
    exact .cons hT0 (.cons hT1 (.cons hT2 (.cons hT3 .nil)))
  refine ⟨[], indices, .zero, [vC0], rfl, hHook, hClean, hIndTr, hS1,
    by rw [hCt]; rfl,
    fun vC hvC k hk => by simp [vC0] at hvC; subst hvC; simp at hk,
    fun ci lkC vC hlkC hvC => ?_, fun isRecB isImpredB hasProjsB hCtNd hCtFr _ => ?_⟩
  · cases ci with
    | succ _ => simp at hvC
    | zero =>
      rw [hCt] at hlkC; simp only [List.getElem?_cons_zero, Option.some.injEq] at hlkC hvC
      subst hlkC hvC
      refine ⟨rfl, ?_⟩
      dsimp only [vIt, vC0, cIdx, VInductDecl.ctorTypeExpr, VInductDecl.indLvls, VLevel.params,
        VExpr.foralls, VExpr.apps, VExpr.bvars, v2Obs_singleVd]
      rw [hNm]
      exact .app (.app (.app (.app (.const rfl) .lit) (.app (.const rfl) .lit))
        (.app (.const rfl) .lit)) .lit
  · have hAddConst : ∀ {c : VName} {ci : VConstant}, c ≠ vNameNativeBinWp →
        env.constants c = some ci → (vd.addIndTypes env).constants c = some ci := by
      intro c ci hne hc
      dsimp only [VInductDecl.addIndTypes, vd, v2Obs_singleVd, vIt, List.foldl,
        Spec.VEnv.addConstRaw]
      rw [hNm, lkNameToVName_lkStrName1]
      rw [ite_eq_right (show c ≠ VName.mkStr1 "NativeBinWp" from hne)]; exact hc
    have hAddBud : ∀ {c : VName} {us : List Nat}, c ≠ vNameNativeBinWp →
        budSub.okConst c us →
        (addIndTypesBudget budSub vd (v2Obs_okInd1 [])).okConst c us := by
      intro c us hne hok
      dsimp only [addIndTypesBudget, VInductDecl.indNames, vd, v2Obs_singleVd, vIt]
      rw [hNm, lkNameToVName_lkStrName1]
      change (if ([vNameNativeBinWp].contains c) then _ else budSub.okConst c us)
      rw [show ([vNameNativeBinWp].contains c) = false by
        simp only [List.contains, List.elem, nbwp_vName_beq_false hne]]
      exact hok
    have hAddDf : (vd.addIndTypes env).defeqs = env.defeqs := rfl
    have hAddBudDf : (addIndTypesBudget budSub vd (v2Obs_okInd1 [])).okDefEq = budSub.okDefEq := rfl
    have hIdxNoOcc : ∀ idx ∈ cIdx, vd.hasIndOcc idx = false := by
      intro idx hidx
      have hIndNmEq : vd.indNames = [vNameNativeBinWp] := by
        simp [VInductDecl.indNames, vd, v2Obs_singleVd, vIt, hNm]; rfl
      have hNe : ∀ c, c ≠ vNameNativeBinWp → (vd.indNames.contains c) = false := fun c hne => by
        rw [hIndNmEq]
        simp only [List.contains, List.elem, nbwp_vName_beq_false hne]
      have hZNe := hNe vNameNatZero (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl))
      have hSNe := hNe vNameNatSucc (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl))
      have hBNe := hNe vNameByteArrayMk (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl))
      unfold VInductDecl.hasIndOcc
      simp only [cIdx, List.mem_cons, List.not_mem_nil, or_false] at hidx
      rcases hidx with rfl | rfl | rfl | rfl
      · exact nbwp_trStrLit_hasConst hZNe hSNe
          (hNe vNameChar (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)))
          (hNe vNameCharOfNat (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)))
          (hNe vNameListNil (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)))
          (hNe vNameListCons (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)))
          (hNe vNameStringOfList (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl))) symBs
      · simp only [VExpr.hasConst, hBNe, nbwp_trNatLit_hasConst hZNe hSNe, Bool.or_self]
      · simp only [VExpr.hasConst, hBNe, nbwp_trNatLit_hasConst hZNe hSNe, Bool.or_self]
      · exact nbwp_trNatLit_hasConst hZNe hSNe workCap
    have hNotInAll : ∀ x, x ≠ vNameNativeBinWp → x ≠ vNameNativeBinWpCtor →
        x ≠ vNameNativeBinWp.mkRec → x ∉ vd.allDeclaredNames := fun x h1 h2 h3 hm => by
      simp only [VInductDecl.allDeclaredNames, vd, v2Obs_singleVd, vIt,
        vC0, hNm, lkNameToVName_lkStrName1, List.map_cons, List.map_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · exact h1 rfl
      · exact h2 rfl
      · exact h3 rfl
    refine ⟨by rw [hCt]; rfl, hCtNd, hCtFr,
      fun c hc => by
        simp only [List.mem_singleton] at hc; subst hc
        exact ⟨v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
          v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)⟩,
      (fun h => by cases h),
      (fun _ => by unfold VInductDecl.isRec; dsimp only [vd, v2Obs_singleVd, vIt, vC0]; rfl),
      fun c hc idx hidx => by
        simp only [List.mem_singleton] at hc; subst hc; exact hIdxNoOcc idx hidx,
      fun c hc i hi => by
        simp only [List.mem_singleton] at hc; subst hc; exact absurd hi (Nat.not_lt_zero i),
      fun us _ _ c hc => by
        simp only [List.mem_singleton] at hc; subst hc
        refine ⟨.nil, hIdxArgsGen _ _ _
          (hAddConst (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)) hZ)
          (hAddBud (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)) hZOk)
          (hAddConst (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)) hS)
          (hAddBud (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)) hSOk)
          (hAddConst (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)) hCh)
          (hAddBud (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)) hChOk)
          (hAddConst (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)) hOfN)
          (hAddBud (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)) hOfNOk)
          (hAddConst (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)) hNil)
          (hAddBud (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)) hNilOk)
          (hAddConst (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)) hCons)
          (hAddBud (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)) hConsOk)
          (hAddConst (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)) hOfL)
          (hAddBud (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)) hOfLOk)
          (hAddConst (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)) hBAMk)
          (hAddBud (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)) hBAMkOk)
          (hAddDf ▸ hDfU64) (hAddBudDf ▸ hDfU64Ok)⟩,
      fun _ us _ _ c hc => by
        simp only [List.mem_singleton] at hc; subst hc
        exact ⟨.nil, hIdxArgsGen budSub env _ hZ hZOk hS hSOk hCh hChOk hOfN hOfNOk
          hNil hNilOk hCons hConsOk hOfL hOfLOk hBAMk hBAMkOk hDfU64 hDfU64Ok⟩,
      fun hm => False.elim (hNotInAll vNameEq (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl))
        (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)) (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)) hm),
      fun hm => False.elim (hNotInAll vNameIff (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl))
        (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)) (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)) hm),
      fun hm => False.elim (hNotInAll vNameNonempty (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl))
        (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)) (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)) hm),
      fun hm => False.elim (hNotInAll stdFalseName (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl))
        (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)) (v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)) hm)⟩

end

#assert_std3 v2PiLit_nbwp_pre
#assert_std3 v2PiLit_nbwp_looseZero
#assert_std3 v2PiLit_nbwp_arity_le16
#assert_std3 v2PiLit_nbwp_specs

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitWpSpec
