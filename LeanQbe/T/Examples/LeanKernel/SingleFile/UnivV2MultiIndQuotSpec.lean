/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotDom
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeClean
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargeL1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage13SemProps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage3Base
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Multi-Inductive + Accepted `Eq.{u}` & `.quotDecl` Zero-Hyp — Shard 2a:
  Pure Spec Witnesses for Canonical `Eq.{u}`, `Nat`, `String`, & `ByteArray`
  (`SingleFile/UnivV2MultiIndQuotSpec`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev
.*Hyp`**):

1. **`v2Miq_extraIndDecl_pre` & `v2Miq_extraIndDecl_looseZero`**:
   syntactic preconditions (`lps.length ≤ 16`, `np ≤ 16`, `ctors.length ≤ 64`, `v2ObsIsPiSort`,
   non-lit names, all 5 wire flags `false`, ctor arities, `structLooseBVarRange = 0`) for ALL 4
   extra canonical inductives (`Eq.{u}`, `Nat`, `String`, `ByteArray`).
2. **`v2Miq_extraIndDecl_specs`**:
   for EVERY `v2MiqExtraIndDecl hasNat hasEqRefl (.inductDecl lps np [lkIt] false) = true` over ANY
   `(budSub, env, lkenv)` with `lkenv.find? ind = none`, `lkenv.find? rec = none`,
   `EnvFreshAligned lkenv env`, `env.Closed`, `v2MiqNatInv hasNat budSub env lkenv`, and
   `v2MiqNoEqReflInv hasEqRefl lkenv`, constructively produces `(params, indices, resLvl, vCtors)`
   with `V2IndObsHookGuard` (including full `LkInductHookSafe` via `canonEqDecl` for canonical
   `Eq.{u}`!), `v2ObsCtorFieldsClean`, `TrExprS`, `v2Stage1CheckOk`, `IsPosField`, ctor `TrExprS`,
   and `v2Stage3CheckOk` — ZERO `okDefEq` required!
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
    throwError "SingleFile.UnivV2MultiIndQuotSpec leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotSpec

open Core.Spec Core.Expr Core.Name Core.Level
open Env.Decl Env.Spec Env.AddDeclProofs Env.InductiveCicBridge Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Model
open UnivAddDeclIndWpBase (lkStdHookNames lkInductDeclaredNames LkInductNoHookShadow
  LkInductHookSafe)
open UnivV2SimpleIndSafeChecksBase (v2ForallArity)
open UnivV2SimpleIndExtractTop (v2Stage1CheckOk v2Stage3CheckOk)
open UnivV2IndObsBase (V2IndObsHookGuard v2ObsIsPiSort v2Obs_inForallDom v2Obs_lkExprHasOcc)
open UnivV2IndObsDischargeL1 (v2Obs_singleVd)
open UnivV2IndObsStage13SemProps (v2Obs_okInd1)
open UnivV2IndObsStage3Base (v2Obs_canonHooksOk_of_noShadow)
open UnivV2IndObsFieldBridgeBase (v2ObsPiSpineInert v2ObsWhnfInertOpenOn)
open UnivV2IndObsFieldBridgeClean (v2ObsCtorFieldsClean v2ObsCtorTypeClean v2ObsExprClean)
open UnivV2All5ZeroHypDom UnivV2All5ZeroHypIndSpec UnivV2MultiIndQuotDom

/-! ## 1. Shape Unpacking Helpers (`Eq.{u}`, `Nat`, `String`, `ByteArray`) -/

private theorem ms_eq_refl_ty_shape {u : LkName} {e : LkExpr}
    (h : (match e with
       | .forallE _ (.sort (.param u1))
           (.forallE _ (.bvar 0)
             (.app (.app (.app (.const eqNm [.param u2]) (.bvar 1)) (.bvar 0)) (.bvar 0)) _) _ =>
         v2All5ZeroHypNameEq eqNm (lkStrName1 "Eq") &&
         v2All5ZeroHypNameEq u1 u && v2All5ZeroHypNameEq u2 u
       | _ => false) = true) :
    ∃ (cn0 cn1 : LkName) (cbi0 cbi1 : LkBinderInfo),
      e = .forallE cn0 (.sort (.param u))
        (.forallE cn1 (.bvar 0)
          (.app (.app (.app (.const (lkStrName1 "Eq") [.param u]) (.bvar 1))
            (.bvar 0)) (.bvar 0)) cbi1) cbi0 := by
  split at h
  · rename_i cn0 u1 cn1 eqNm u2 cbi1 cbi0
    simp only [Bool.and_eq_true] at h
    have h1 := v2All5ZeroHypNameEq_eq h.1.1
    have h2 := v2All5ZeroHypNameEq_eq h.1.2
    have h3 := v2All5ZeroHypNameEq_eq h.2
    subst eqNm u1 u2; exact ⟨cn0, cn1, cbi0, cbi1, rfl⟩
  · cases h

private theorem ms_eq_shape {lps : List LkName} {np : Nat} {lkIt : LkInductiveType}
    (h : v2MiqIsCanonEqDecl (.inductDecl lps np [lkIt] false) = true) :
    ∃ (u n0 n1 n2 cn0 cn1 : LkName) (bi0 bi1 bi2 cbi0 cbi1 : LkBinderInfo),
      lps = [u] ∧ np = 2 ∧ lkIt.name = lkStrName1 "Eq" ∧
      lkIt.isImpredicative = false ∧ lkIt.isK = false ∧ lkIt.hasProjections = false ∧
      lkIt.hasEta = false ∧ lkIt.hasLargeElim = false ∧
      lkIt.type = .forallE n0 (.sort (.param u))
        (.forallE n1 (.bvar 0) (.forallE n2 (.bvar 1) (.sort .zero) bi2) bi1) bi0 ∧
      lkIt.ctors = [{ name := lkStrName2 "Eq" "refl"
                    , type := .forallE cn0 (.sort (.param u))
                        (.forallE cn1 (.bvar 0)
                          (.app (.app (.app (.const (lkStrName1 "Eq") [.param u]) (.bvar 1))
                            (.bvar 0)) (.bvar 0)) cbi1) cbi0 }] := by
  cases lps with
  | nil => cases h
  | cons u tl =>
    cases tl with
    | cons _ _ => cases h
    | nil =>
      cases np with
      | zero => cases h
      | succ n1 =>
        cases n1 with
        | zero => cases h
        | succ n2 =>
          cases n2 with
          | succ _ => cases h
          | zero =>
            simp only [v2MiqIsCanonEqDecl, Bool.and_eq_true, Bool.not_eq_true'] at h
            obtain ⟨⟨⟨⟨⟨⟨⟨hNmB, hImp⟩, hK⟩, hPrj⟩, hEta⟩, hLE⟩, hTyM⟩, hCtM⟩ := h
            have hNm := v2All5ZeroHypNameEq_eq hNmB
            rcases hTy : lkIt.type with _ | _ | _ | _ | _ | _ | _ | ⟨n0, d0, b0, bi0⟩ | _ | _ |
                _ | _ <;> try (rw [hTy] at hTyM; cases hTyM)
            rcases d0 with _ | _ | _ | ⟨l0⟩ | _ | _ | _ | _ | _ | _ | _ | _ <;>
              try (rw [hTy] at hTyM; cases hTyM)
            rcases l0 with _ | _ | _ | _ | ⟨u0⟩ | _ <;> try (rw [hTy] at hTyM; cases hTyM)
            rcases b0 with _ | _ | _ | _ | _ | _ | _ | ⟨n1, d1, b1, bi1⟩ | _ | _ | _ | _ <;>
              try (rw [hTy] at hTyM; cases hTyM)
            rcases d1 with ⟨i1⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
              try (rw [hTy] at hTyM; cases hTyM)
            cases i1 with | succ _ => rw [hTy] at hTyM; cases hTyM | zero =>
            rcases b1 with _ | _ | _ | _ | _ | _ | _ | ⟨n2, d2, b2, bi2⟩ | _ | _ | _ | _ <;>
              try (rw [hTy] at hTyM; cases hTyM)
            rcases d2 with ⟨i2⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
              try (rw [hTy] at hTyM; cases hTyM)
            rcases i2 with _ | ⟨_ | _⟩ <;> try (rw [hTy] at hTyM; cases hTyM)
            rcases b2 with _ | _ | _ | ⟨l2⟩ | _ | _ | _ | _ | _ | _ | _ | _ <;>
              try (rw [hTy] at hTyM; cases hTyM)
            cases l2 <;> try (rw [hTy] at hTyM; cases hTyM)
            rw [hTy] at hTyM; have hu0 := v2All5ZeroHypNameEq_eq hTyM; subst u0
            rcases hCt : lkIt.ctors with _ | ⟨⟨cnm, cty⟩, _ | _⟩ <;>
              try (rw [hCt] at hCtM; cases hCtM)
            rw [hCt] at hCtM; simp only [Bool.and_eq_true] at hCtM
            have hcNm := v2All5ZeroHypNameEq_eq hCtM.1; subst cnm
            obtain ⟨cn0, cn1, cbi0, cbi1, hCtyEq⟩ := ms_eq_refl_ty_shape hCtM.2
            subst cty
            exact ⟨u, n0, n1, n2, cn0, cn1, bi0, bi1, bi2, cbi0, cbi1,
              rfl, rfl, hNm, hImp, hK, hPrj, hEta, hLE, rfl, rfl⟩

private theorem ms_nat_shape {lps : List LkName} {np : Nat} {lkIt : LkInductiveType}
    (h : v2MiqIsCanonNatDecl (.inductDecl lps np [lkIt] false) = true) :
    ∃ (n0 : LkName) (bi0 : LkBinderInfo),
      lps = [] ∧ np = 0 ∧ lkIt.name = lkStrName1 "Nat" ∧
      lkIt.type = .sort (.succ .zero) ∧
      lkIt.isImpredicative = false ∧ lkIt.isK = false ∧ lkIt.hasProjections = false ∧
      lkIt.hasEta = false ∧ lkIt.hasLargeElim = false ∧
      lkIt.ctors =
        [ { name := lkStrName2 "Nat" "zero", type := .const (lkStrName1 "Nat") [] }
        , { name := lkStrName2 "Nat" "succ"
          , type := .forallE n0 (.const (lkStrName1 "Nat") [])
              (.const (lkStrName1 "Nat") []) bi0 } ] := by
  cases lps with | cons _ _ => cases h | nil =>
  cases np with | succ _ => cases h | zero =>
  simp only [v2MiqIsCanonNatDecl, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hNmB, hTyB⟩, hImp⟩, hK⟩, hPrj⟩, hEta⟩, hLE⟩, hCtM⟩ := h
  have hNm := v2All5ZeroHypNameEq_eq hNmB
  have hTy := v2All5ZeroHypExprEq_eq hTyB
  rcases hCt : lkIt.ctors with _ | ⟨⟨nA, tA⟩, _ | ⟨⟨nB, tB⟩, _ | _⟩⟩ <;>
    try (rw [hCt] at hCtM; cases hCtM)
  rw [hCt] at hCtM; simp only [Bool.and_eq_true] at hCtM
  have hnA := v2All5ZeroHypNameEq_eq hCtM.1.1.1; subst hnA
  have htA := v2All5ZeroHypExprEq_eq hCtM.1.1.2; subst htA
  have hnB := v2All5ZeroHypNameEq_eq hCtM.1.2; subst hnB
  have hM := hCtM.2
  rcases tB with _ | _ | _ | _ | _ | _ | _ | ⟨n0, d0, b0, bi0⟩ | _ | _ | _ | _ <;> try cases hM
  simp only [Bool.and_eq_true] at hM
  have hd0 := v2All5ZeroHypExprEq_eq hM.1; subst hd0
  have hb0 := v2All5ZeroHypExprEq_eq hM.2; subst hb0
  exact ⟨n0, bi0, rfl, rfl, hNm, hTy, hImp, hK, hPrj, hEta, hLE, rfl⟩

private theorem ms_str_shape {lps : List LkName} {np : Nat} {lkIt : LkInductiveType}
    (h : v2MiqIsCanonStringDecl (.inductDecl lps np [lkIt] false) = true) :
    ∃ (n0 : LkName) (bi0 : LkBinderInfo),
      lps = [] ∧ np = 0 ∧ lkIt.name = lkStrName1 "String" ∧
      lkIt.type = .sort (.succ .zero) ∧
      lkIt.isImpredicative = false ∧ lkIt.isK = false ∧ lkIt.hasProjections = false ∧
      lkIt.hasEta = false ∧ lkIt.hasLargeElim = false ∧
      lkIt.ctors =
        [{ name := lkStrName2 "String" "mk"
         , type := .forallE n0 (.const (lkStrName1 "Nat") [])
             (.const (lkStrName1 "String") []) bi0 }] := by
  cases lps with | cons _ _ => cases h | nil =>
  cases np with | succ _ => cases h | zero =>
  simp only [v2MiqIsCanonStringDecl, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hNmB, hTyB⟩, hImp⟩, hK⟩, hPrj⟩, hEta⟩, hLE⟩, hCtM⟩ := h
  have hNm := v2All5ZeroHypNameEq_eq hNmB
  have hTy := v2All5ZeroHypExprEq_eq hTyB
  rcases hCt : lkIt.ctors with _ | ⟨⟨nA, tA⟩, _ | _⟩ <;> try (rw [hCt] at hCtM; cases hCtM)
  rw [hCt] at hCtM; simp only [Bool.and_eq_true] at hCtM
  have hnA := v2All5ZeroHypNameEq_eq hCtM.1; subst hnA
  have hM := hCtM.2
  rcases tA with _ | _ | _ | _ | _ | _ | _ | ⟨n0, d0, b0, bi0⟩ | _ | _ | _ | _ <;> try cases hM
  simp only [Bool.and_eq_true] at hM
  have hd0 := v2All5ZeroHypExprEq_eq hM.1; subst hd0
  have hb0 := v2All5ZeroHypExprEq_eq hM.2; subst hb0
  exact ⟨n0, bi0, rfl, rfl, hNm, hTy, hImp, hK, hPrj, hEta, hLE, rfl⟩

private theorem ms_ba_shape {lps : List LkName} {np : Nat} {lkIt : LkInductiveType}
    (h : v2MiqIsCanonByteArrayDecl (.inductDecl lps np [lkIt] false) = true) :
    ∃ (n0 : LkName) (bi0 : LkBinderInfo),
      lps = [] ∧ np = 0 ∧ lkIt.name = lkStrName1 "ByteArray" ∧
      lkIt.type = .sort (.succ .zero) ∧
      lkIt.isImpredicative = false ∧ lkIt.isK = false ∧ lkIt.hasProjections = false ∧
      lkIt.hasEta = false ∧ lkIt.hasLargeElim = false ∧
      lkIt.ctors =
        [{ name := lkStrName2 "ByteArray" "mk"
         , type := .forallE n0 (.const (lkStrName1 "Nat") [])
             (.const (lkStrName1 "ByteArray") []) bi0 }] := by
  cases lps with | cons _ _ => cases h | nil =>
  cases np with | succ _ => cases h | zero =>
  simp only [v2MiqIsCanonByteArrayDecl, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hNmB, hTyB⟩, hImp⟩, hK⟩, hPrj⟩, hEta⟩, hLE⟩, hCtM⟩ := h
  have hNm := v2All5ZeroHypNameEq_eq hNmB
  have hTy := v2All5ZeroHypExprEq_eq hTyB
  rcases hCt : lkIt.ctors with _ | ⟨⟨nA, tA⟩, _ | _⟩ <;> try (rw [hCt] at hCtM; cases hCtM)
  rw [hCt] at hCtM; simp only [Bool.and_eq_true] at hCtM
  have hnA := v2All5ZeroHypNameEq_eq hCtM.1; subst hnA
  have hM := hCtM.2
  rcases tA with _ | _ | _ | _ | _ | _ | _ | ⟨n0, d0, b0, bi0⟩ | _ | _ | _ | _ <;> try cases hM
  simp only [Bool.and_eq_true] at hM
  have hd0 := v2All5ZeroHypExprEq_eq hM.1; subst hd0
  have hb0 := v2All5ZeroHypExprEq_eq hM.2; subst hb0
  exact ⟨n0, bi0, rfl, rfl, hNm, hTy, hImp, hK, hPrj, hEta, hLE, rfl⟩

/-! ## 2. Canonical `Eq.{u}` `LkInductHookSafe` & Shared Helpers -/

private theorem ms_lkenv_setConst_self {lkenv : LkEnv} {ci : LkConstInfo} :
    (lkenv.setConst ci).find? ci.name = some ci := by
  unfold LkEnv.find? LkEnv.setConst; simp

private theorem ms_lkenv_setConst_ne {lkenv : LkEnv} {ci : LkConstInfo} {nm : LkName}
    (hne : nm ≠ ci.name) : (lkenv.setConst ci).find? nm = lkenv.find? nm := by
  unfold LkEnv.find? LkEnv.setConst; simp only [List.find?_cons]
  have hbeq : (ci.name == nm) = false := beq_eq_false_iff_ne.mpr hne.symm
  simp only [hbeq]; congr 1; generalize lkenv.constants = xs
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    by_cases hp : p.1 == ci.name
    · have hne' : (p.1 == nm) = false := by rw [beq_eq_false_iff_ne, eq_of_beq hp]; exact hne.symm
      simp only [List.filter_cons, List.find?_cons, bne, hp, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hne']; exact ih
    · have hne' : (p.1 != ci.name) = true := by simp [bne, hp]
      simp only [List.filter_cons, hne', ↓reduceIte, List.find?_cons]
      by_cases hpm : p.1 == nm <;> simp [hpm, ih]

private theorem ms_fresh_u (u : LkName) : ∃ m : LkName, m ≠ u := by
  cases u with
  | anonymous => exact ⟨lkStrName1 "m", fun h => by cases h⟩
  | str _ _ => exact ⟨.num .anonymous 0, fun h => by cases h⟩
  | num _ n => exact ⟨.num .anonymous (n + 1), fun h => by injection h; omega⟩

private theorem ms_eq_wf {env : Spec.VEnv} {lkenv : LkEnv}
    (hFresh : EnvFreshAligned lkenv env)
    (hIndAbs : lkenv.find? (lkStrName1 "Eq") = none)
    (hReflAbs : lkenv.find? (lkStrName2 "Eq" "refl") = none)
    (hRecAbs : lkenv.find? (vNameToLkName vNameEq.mkRec) = none) :
    canonEqDecl.WF env :=
  { nonempty := by decide
  , level_wf := trivial
  , names_nodup := by
      simp only [VInductDecl.allDeclaredNames, canonEqDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
        and_true, not_false_eq_true]
      exact ⟨⟨v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
        v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)⟩,
        v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)⟩
  , names_fresh := fun nm hnm => by
      simp only [VInductDecl.allDeclaredNames, canonEqDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl
      · simpa [lkNameToVName_lkStrName1, vNameEq] using hFresh _ hIndAbs
      · simpa [lkNameToVName_lkStrName2, vNameEqRefl] using hFresh _ hReflAbs
      · simpa [lkNameToVName_vNameToLkName] using hFresh _ hRecAbs
  , params_wf := .cons (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl))
      (.cons (.bvar .zero) .nil)
  , indices_wf := fun it hit => by
      simp [canonEqDecl] at hit; subst hit; exact .cons (.bvar (.succ .zero)) .nil
  , ctors_wf := fun it hit c0 hc0 => by
      simp [canonEqDecl] at hit; subst hit; simp at hc0; subst hc0
      exact ⟨.nil, (fun idx h => by simp at h; subst h; rfl), .cons (.bvar .zero) .nil⟩
  , largeElim_iff := ⟨fun _ => Or.inr (by simp [canonEqDecl]), fun _ => rfl⟩
  , isK_iff := ⟨fun _ => ⟨fun _ => rfl, by simp [canonEqDecl]⟩, fun _ => rfl⟩
  , synth_closed := VInductDecl.synthClosed_of_bool (by decide) }

private theorem ms_eq_recTy {env : Spec.VEnv} (hWf : canonEqDecl.WF env) :
    let e4 := canonEqDecl.addInduct env
    e4.IsType 1 [] vEqReflType ∧
    e4.IsType 2 [] (canonEqDecl.recTypeExpr 0 canonEqDecl.types[0]) := by
  intro e4
  have hEqC4 : e4.constants vNameEq = some ⟨1, vEqType⟩ := by
    simpa [e4, canonEqDecl, vEqType, VInductDecl.indTypeExpr, VExpr.foralls] using
      (addInduct_const_lookup hWf).1 0 (by decide)
  have hReflC4 : e4.constants vNameEqRefl = some ⟨1, vEqReflType⟩ := by
    simpa [e4, canonEqDecl, vEqReflType, VInductDecl.ctorTypeExpr, VInductDecl.indLvls,
      VInductDecl.numParams, VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars] using
      (addInduct_const_lookup hWf).2.1 0 (by decide) 0 (by decide)
  have hEqAppAt : ∀ (U : Nat) (l : VLevel) (hl : l.WF U) (Γ : List VExpr),
      e4.HasType U Γ (.const vNameEq [l])
        (.forallE (.sort l) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) := by
    intro U l hl Γ
    have h0 := VEnv.IsDefEq.constDF (env := e4) (U := U) (Γ := Γ) hEqC4 rfl rfl
      (fun x hx => by simp at hx; subst hx; exact hl)
      (fun x hx => by simp at hx; subst hx; exact hl) (.cons (fun _ => rfl) .nil)
    simpa [VEnv.HasType, vEqType, VExpr.instL, VLevel.inst] using h0
  have hReflTy : e4.IsType 1 [] vEqReflType := by
    have h1 := VEnv.IsDefEq.appDF (hEqAppAt 1 (.param 0) Nat.zero_lt_one
      [.bvar 0, .sort (.param 0)]) (.bvar (.succ .zero))
    simp only [VExpr.inst, VExpr.liftN_zero] at h1
    have h2 := VEnv.IsDefEq.appDF h1 (.bvar .zero)
    simp only [VExpr.inst] at h2
    exact ⟨_, .forallEDF (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl))
      (.forallEDF (.bvar .zero) (.appDF h2 (.bvar .zero)))⟩
  have hEqReflAt2 : ∀ Γ, e4.HasType 2 Γ (.const vNameEqRefl [.param 1])
      (.forallE (.sort (.param 1)) (.forallE (.bvar 0)
        (VExpr.apps (.const vNameEq [.param 1]) [.bvar 1, .bvar 0, .bvar 0]))) := fun Γ => by
    have h0 := VEnv.IsDefEq.constDF (env := e4) (U := 2) (Γ := Γ)
      (ls1 := [.param 1]) (ls2 := [.param 1]) hReflC4 rfl rfl
      (fun x hx => by simp at hx; subst hx; exact Nat.one_lt_two)
      (fun x hx => by simp at hx; subst hx; exact Nat.one_lt_two) (.cons (fun _ => rfl) .nil)
    simpa [VEnv.HasType, vEqReflType, VExpr.instL, VLevel.inst, VExpr.apps] using h0
  have hEqApp2 : ∀ Γ {α a b : VExpr}, e4.HasType 2 Γ α (.sort (.param 1)) →
      e4.HasType 2 Γ a α → e4.HasType 2 Γ b α →
      e4.HasType 2 Γ (VExpr.apps (.const vNameEq [.param 1]) [α, a, b]) (.sort .zero) := by
    intro Γ α a b hα ha hb
    have h1 := VEnv.IsDefEq.appDF (hEqAppAt 2 (.param 1) Nat.one_lt_two Γ) hα
    simp only [VExpr.inst, VExpr.liftN_zero] at h1
    have h2 := VEnv.IsDefEq.appDF h1 ha
    simp only [VExpr.inst, show ¬ (1 < 0 + 1) by decide, ↓reduceIte, Nat.zero_add,
      VExpr.inst_liftN] at h2
    exact .appDF h2 hb
  have hMot : e4.HasType 2 [.bvar 0, .sort (.param 1)]
      (.forallE (.bvar 1) (.forallE (VExpr.apps (.const vNameEq [.param 1])
        [.bvar 2, .bvar 1, .bvar 0]) (.sort (.param 0))))
      (.sort (.imax (.param 1) (.imax .zero (.succ (.param 0))))) :=
    .forallEDF (.bvar (.succ .zero))
      (.forallEDF (hEqApp2 _ (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero)) (.bvar .zero))
        (.sortDF Nat.zero_lt_two Nat.zero_lt_two (fun _ => rfl)))
  let Γmin : List VExpr :=
    [.forallE (.bvar 1) (.forallE (VExpr.apps (.const vNameEq [.param 1])
      [.bvar 2, .bvar 1, .bvar 0]) (.sort (.param 0))),
     .bvar 0, .sort (.param 1)]
  have hReflPf : e4.HasType 2 Γmin
      (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1])
      (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 1]) := by
    have h1 := VEnv.IsDefEq.appDF (hEqReflAt2 Γmin) (.bvar (.succ (.succ .zero)))
    simp only [VExpr.inst, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN_zero] at h1
    have h2 := VEnv.IsDefEq.appDF h1 (.bvar (.succ .zero))
    simpa [VEnv.HasType, VExpr.inst, VExpr.apps, List.foldl_cons, List.foldl_nil,
      VExpr.liftN] using h2
  have hMin : e4.HasType 2 Γmin
      (.app (.app (.bvar 0) (.bvar 1))
        (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]))
      (.sort (.param 0)) := by
    have hb0 : e4.HasType 2 Γmin (.bvar 0)
        (.forallE (.bvar 2) (.forallE (VExpr.apps (.const vNameEq [.param 1])
          [.bvar 3, .bvar 2, .bvar 0]) (.sort (.param 0)))) := .bvar .zero
    have h1 := VEnv.IsDefEq.appDF hb0 (.bvar (.succ .zero))
    simp only [VExpr.inst, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] at h1
    exact .appDF h1 hReflPf
  let Γret : List VExpr :=
    [VExpr.apps (.const vNameEq [.param 1]) [.bvar 4, .bvar 3, .bvar 0], .bvar 3,
     .app (.app (.bvar 0) (.bvar 1))
       (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]),
     .forallE (.bvar 1) (.forallE (VExpr.apps (.const vNameEq [.param 1])
       [.bvar 2, .bvar 1, .bvar 0]) (.sort (.param 0))),
     .bvar 0, .sort (.param 1)]
  have hRet : e4.HasType 2 Γret (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)) (.sort (.param 0)) := by
    have hb3 : e4.HasType 2 Γret (.bvar 3)
        (.forallE (.bvar 5) (.forallE (VExpr.apps (.const vNameEq [.param 1])
          [.bvar 6, .bvar 5, .bvar 0]) (.sort (.param 0)))) :=
      .bvar (.succ (.succ (.succ .zero)))
    have h1 := VEnv.IsDefEq.appDF hb3 (.bvar (.succ .zero))
    simp only [VExpr.inst, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] at h1
    exact .appDF h1 (.bvar .zero)
  refine ⟨hReflTy, ⟨_, .forallEDF (.sortDF (l1 := .param 1) (l2 := .param 1)
    Nat.one_lt_two Nat.one_lt_two (fun _ => rfl))
    (.forallEDF (.bvar .zero) (.forallEDF hMot (.forallEDF hMin
      (.forallEDF (.bvar (.succ (.succ (.succ .zero))))
        (.forallEDF (hEqApp2 _ (.bvar (.succ (.succ (.succ (.succ .zero)))))
          (.bvar (.succ (.succ (.succ .zero)))) (.bvar .zero)) hRet)))))⟩⟩

private theorem ms_eq_hookSafe {env : Spec.VEnv} {lkenv : LkEnv} {u : LkName}
    {lkIt : LkInductiveType}
    (hEqD : v2MiqIsCanonEqDecl (.inductDecl [u] 2 [lkIt] false) = true)
    (hFresh : EnvFreshAligned lkenv env) (hCl : env.Closed)
    (hIndAbs : lkenv.find? lkIt.name = none)
    (hRecAbs : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none)
    (hReflAbs : lkenv.find? (lkStrName2 "Eq" "refl") = none) :
    LkInductHookSafe lkenv env [u] 2 [lkIt] := by
  obtain ⟨u', n0, n1, n2, cn0, cn1, bi0, bi1, bi2, cbi0, cbi1, hLps, _, hNm,
    _, _, _, _, _, hTy, hCt⟩ := ms_eq_shape hEqD
  injection hLps with huEq; subst huEq
  have hIndAbs' : lkenv.find? (lkStrName1 "Eq") = none := hNm ▸ hIndAbs
  have hRecAbs' : lkenv.find? (vNameToLkName vNameEq.mkRec) = none := by
    have hEqV : lkNameToVName (lkStrName1 "Eq") = vNameEq := rfl
    rw [← hEqV, ← hNm]; exact hRecAbs
  have hWf := ms_eq_wf hFresh hIndAbs' hReflAbs hRecAbs'
  let e4 := canonEqDecl.addInduct env
  obtain ⟨hReflTyE4, hEqRecTy⟩ := ms_eq_recTy hWf
  obtain ⟨mNm, hmNeU⟩ := ms_fresh_u u
  have hNdRec : [mNm, u].Nodup :=
    List.nodup_cons.mpr ⟨by simp [hmNeU], List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩⟩
  have hEqRecWf : (canonEqDecl.recTypeExpr 0 canonEqDecl.types[0]).WF [mNm, u].length 0 := by
    have hCl4 := VInductDecl.closed_addInduct hCl hWf
    have hIn := (addInduct_const_lookup hWf).2.2 0 (by decide)
    have h1 := hCl4.1 _ _ hIn
    simpa [canonEqDecl, VInductDecl.recUvars] using h1
  let cRefl : LkConstructor :=
    { name := lkStrName2 "Eq" "refl"
    , type := .forallE cn0 (.sort (.param u))
        (.forallE cn1 (.bvar 0)
          (.app (.app (.app (.const (lkStrName1 "Eq") [.param u]) (.bvar 1)) (.bvar 0)) (.bvar 0))
          cbi1) cbi0 }
  let ivE : LkInductiveVal :=
    { toConstantVal := ⟨lkStrName1 "Eq", [u], lkIt.type⟩, numParams := 2, numIndices := 1
    , all := [lkStrName1 "Eq"], ctors := [lkStrName2 "Eq" "refl"], numNested := 0
    , isRec := false, isUnsafe := false, isImpredicative := false, isK := false
    , hasProjections := false, hasEta := false, hasLargeElim := false, isReflexive := false }
  let cvE : LkConstructorVal :=
    { toConstantVal := ⟨lkStrName2 "Eq" "refl", [u], cRefl.type⟩, induct := lkStrName1 "Eq"
    , cidx := 0, numParams := 2, numFields := 0, isUnsafe := false }
  let vRule0 := canonEqDecl.mkRecRule 0 canonEqDecl.types[0].ctors[0]
  have hRuleWf : vRule0.rhs.WF [mNm, u].length 0 := by
    have hEqR : vRule0.rhs =
        .lam (.sort (.param 1))
          (.lam (.bvar 0)
            (.lam (.forallE (.bvar 1) (.forallE
              (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 0])
              (.sort (.param 0))))
              (.lam (.app (.app (.bvar 0) (.bvar 1))
                (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]))
                (.bvar 0)))) := rfl
    rw [hEqR]
    simp [VExpr.WF, VExpr.LevelWF, VExpr.ClosedN, VLevel.WF, VExpr.apps]
  let rvE : LkRecursorVal :=
    { toConstantVal := ⟨vNameToLkName vNameEq.mkRec, [mNm, u],
        v2All5ZeroHyp_vExprToLkExpr [mNm, u] (canonEqDecl.recTypeExpr 0 canonEqDecl.types[0])⟩
    , all := [lkStrName1 "Eq"], numParams := 2, numIndices := 1, numMotives := 1, numMinors := 1
    , rules := [⟨lkStrName2 "Eq" "refl", vRule0.nfields,
        v2All5ZeroHyp_vExprToLkExpr [mNm, u] vRule0.rhs⟩]
    , k := true, isUnsafe := false }
  let lkenv' := ((lkenv.setConst (.inductInfo ivE)).setConst (.ctorInfo cvE)).setConst
    (.recInfo rvE)
  have hEqNmV : lkNameToVName (lkStrName1 "Eq") = vNameEq := rfl
  have hReflNmV : lkNameToVName (lkStrName2 "Eq" "refl") = vNameEqRefl := rfl
  have hEqNeR : lkStrName1 "Eq" ≠ vNameToLkName vNameEq.mkRec := fun h =>
    v2All5ZeroHypVNameEq_ne (by t_kernel_rfl : v2All5ZeroHypVNameEq vNameEq vNameEq.mkRec = false)
      (by have h1 := congrArg lkNameToVName h
          rw [hEqNmV, lkNameToVName_vNameToLkName] at h1; exact h1)
  have hEqNeRf : lkStrName1 "Eq" ≠ lkStrName2 "Eq" "refl" := fun h =>
    v2All5ZeroHypVNameEq_ne (by t_kernel_rfl : v2All5ZeroHypVNameEq vNameEq vNameEqRefl = false)
      (by have h1 := congrArg lkNameToVName h; rw [hEqNmV, hReflNmV] at h1; exact h1)
  have hRfNeR : lkStrName2 "Eq" "refl" ≠ vNameToLkName vNameEq.mkRec := fun h =>
    v2All5ZeroHypVNameEq_ne
      (by t_kernel_rfl : v2All5ZeroHypVNameEq vNameEqRefl vNameEq.mkRec = false)
      (by have h1 := congrArg lkNameToVName h
          rw [hReflNmV, lkNameToVName_vNameToLkName] at h1; exact h1)
  right; refine ⟨canonEqDecl, by simp, rfl, rfl, ?_, lkenv', rfl,
    List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩, canonEqDecl, rfl, rfl, rfl, .induct hWf,
    rfl, rfl, fun nm ci hf => ?_, fun d0 it0 vIt0 hd1 hd2 => ?_⟩
  · simp only [canonEqDecl, VInductDecl.allDeclaredNames, lkInductDeclaredNames, hNm, hCt,
      List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, lkNameToVName_lkStrName1, lkNameToVName_lkStrName2,
      vNameEq, vNameEqRefl]
  · have h1 : nm ≠ (LkConstInfo.inductInfo ivE).name := fun h => by
      dsimp only [LkConstInfo.name, LkConstInfo.toConstantVal, ivE] at h
      subst h; rw [hIndAbs'] at hf; cases hf
    have h2 : nm ≠ (LkConstInfo.ctorInfo cvE).name := fun h => by
      dsimp only [LkConstInfo.name, LkConstInfo.toConstantVal, cvE] at h
      subst h; rw [hReflAbs] at hf; cases hf
    have h3 : nm ≠ (LkConstInfo.recInfo rvE).name := fun h => by
      dsimp only [LkConstInfo.name, LkConstInfo.toConstantVal, rvE] at h
      subst h; rw [hRecAbs'] at hf; cases hf
    dsimp only [lkenv']
    rw [ms_lkenv_setConst_ne (ci := .recInfo rvE) h3,
      ms_lkenv_setConst_ne (ci := .ctorInfo cvE) h2,
      ms_lkenv_setConst_ne (ci := .inductInfo ivE) h1]; exact hf
  · cases d0 with
    | succ _ => simp at hd1
    | zero =>
      simp only [canonEqDecl, List.getElem?_cons_zero, Option.some.injEq] at hd1 hd2
      subst hd1; subst hd2
      have hsu : lkLevelToVLevel [u] (.param u) = some (.param 0) := by
        simp [lkLevelToVLevel, lkLookupParamIdx]
      have hTrTy0 : TrExprS env lkenv [u] .empty lkIt.type vEqType := by
        rw [hTy]; exact .forallE (.sort hsu) (.forallE (.bvar rfl)
          (.forallE (.bvar rfl) (.sort rfl)))
      have hTrTy : TrExprS e4 lkenv' [u] .empty lkIt.type vEqType := by
        rw [hTy]; exact .forallE (.sort hsu) (.forallE (.bvar rfl)
          (.forallE (.bvar rfl) (.sort rfl)))
      have hTrRf0 : TrExprS (canonEqDecl.addIndTypes env) lkenv' [u] .empty cRefl.type
          vEqReflType :=
        .forallE (.sort hsu) (.forallE (.bvar rfl)
          (.app (.app (.app (.const (by simp [lkLevelsToVLevels, hsu]))
            (.bvar rfl)) (.bvar rfl)) (.bvar rfl)))
      have hTrRf : TrExprS e4 lkenv' [u] .empty cRefl.type vEqReflType :=
        .forallE (.sort hsu) (.forallE (.bvar rfl)
          (.app (.app (.app (.const (by simp [lkLevelsToVLevels, hsu]))
            (.bvar rfl)) (.bvar rfl)) (.bvar rfl)))
      have hIndTy0 : env.IsType 1 [] vEqType :=
        ⟨_, .forallEDF (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl))
          (.forallEDF (.bvar .zero) (.forallEDF (.bvar (.succ .zero))
            (.sortDF trivial trivial (fun _ => rfl))))⟩
      have hIndTyE4 : e4.IsType 1 [] vEqType :=
        ⟨_, .forallEDF (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl))
          (.forallEDF (.bvar .zero) (.forallEDF (.bvar (.succ .zero))
            (.sortDF trivial trivial (fun _ => rfl))))⟩
      have hReflTy0 : (canonEqDecl.addIndTypes env).IsType 1 [] vEqReflType := by
        have hEqIn : (canonEqDecl.addIndTypes env).constants vNameEq = some ⟨1, vEqType⟩ := by
          simp [VInductDecl.addIndTypes, canonEqDecl, vEqType, Spec.VEnv.addConstRaw,
            VInductDecl.indTypeExpr, VExpr.foralls]
        have hEqApp1 : (canonEqDecl.addIndTypes env).HasType 1 [.bvar 0, .sort (.param 0)]
            (.const vNameEq [.param 0])
            (.forallE (.sort (.param 0))
              (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) := by
          have h0 := VEnv.IsDefEq.constDF (env := canonEqDecl.addIndTypes env) (U := 1)
            (Γ := [.bvar 0, .sort (.param 0)]) (ls1 := [.param 0]) (ls2 := [.param 0]) hEqIn rfl rfl
            (fun x hx => by simp at hx; subst hx; exact Nat.zero_lt_one)
            (fun x hx => by simp at hx; subst hx; exact Nat.zero_lt_one) (.cons (fun _ => rfl) .nil)
          simpa [VEnv.HasType, vEqType, VExpr.instL, VLevel.inst] using h0
        have h1 := VEnv.IsDefEq.appDF hEqApp1 (.bvar (.succ .zero))
        simp only [VExpr.inst, VExpr.liftN_zero] at h1
        have h2 := VEnv.IsDefEq.appDF h1 (.bvar .zero)
        simp only [VExpr.inst] at h2
        exact ⟨_, .forallEDF (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl))
          (.forallEDF (.bvar .zero) (.appDF h2 (.bvar .zero)))⟩
      have hTrRec : TrExprS e4 lkenv' [mNm, u] .empty rvE.toConstantVal.type
          (canonEqDecl.recTypeExpr 0 canonEqDecl.types[0]) :=
        v2Miq_vExprToLkExpr_tr hNdRec hEqRecWf (fun _ hi => nomatch hi)
      have hRuleHasTy : ∃ rTy, e4.HasType 2 [] vRule0.rhs rTy := by
        have hEqC4 : e4.constants vNameEq = some ⟨1, vEqType⟩ := by
          simpa [e4, canonEqDecl, vEqType, VInductDecl.indTypeExpr, VExpr.foralls] using
            (addInduct_const_lookup hWf).1 0 (by decide)
        have hReflC4 : e4.constants vNameEqRefl = some ⟨1, vEqReflType⟩ := by
          simpa [e4, canonEqDecl, vEqReflType, VInductDecl.ctorTypeExpr, VInductDecl.indLvls,
            VInductDecl.numParams, VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars] using
            (addInduct_const_lookup hWf).2.1 0 (by decide) 0 (by decide)
        have hEqApp2 : ∀ Γ {α a b : VExpr}, e4.HasType 2 Γ α (.sort (.param 1)) →
            e4.HasType 2 Γ a α → e4.HasType 2 Γ b α →
            e4.HasType 2 Γ (VExpr.apps (.const vNameEq [.param 1]) [α, a, b]) (.sort .zero) := by
          intro Γ α a b hα ha hb
          have h0 := VEnv.IsDefEq.constDF (env := e4) (U := 2) (Γ := Γ)
            (ls1 := [.param 1]) (ls2 := [.param 1]) hEqC4 rfl rfl
            (fun x hx => by simp at hx; subst hx; exact Nat.one_lt_two)
            (fun x hx => by simp at hx; subst hx; exact Nat.one_lt_two) (.cons (fun _ => rfl) .nil)
          have h0' : e4.HasType 2 Γ (.const vNameEq [.param 1])
              (.forallE (.sort (.param 1))
                (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) := by
            simpa [VEnv.HasType, vEqType, VExpr.instL, VLevel.inst] using h0
          have h1 := VEnv.IsDefEq.appDF h0' hα; simp only [VExpr.inst, VExpr.liftN_zero] at h1
          have h2 := VEnv.IsDefEq.appDF h1 ha
          simp only [VExpr.inst, show ¬ (1 < 0 + 1) by decide, ↓reduceIte, Nat.zero_add,
            VExpr.inst_liftN] at h2
          exact .appDF h2 hb
        have hMot : e4.HasType 2 [.bvar 0, .sort (.param 1)]
            (.forallE (.bvar 1) (.forallE (VExpr.apps (.const vNameEq [.param 1])
              [.bvar 2, .bvar 1, .bvar 0]) (.sort (.param 0))))
            (.sort (.imax (.param 1) (.imax .zero (.succ (.param 0))))) :=
          .forallEDF (.bvar (.succ .zero))
            (.forallEDF
              (hEqApp2 _ (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero)) (.bvar .zero))
              (.sortDF Nat.zero_lt_two Nat.zero_lt_two (fun _ => rfl)))
        let Γmin : List VExpr :=
          [.forallE (.bvar 1) (.forallE (VExpr.apps (.const vNameEq [.param 1])
            [.bvar 2, .bvar 1, .bvar 0]) (.sort (.param 0))),
           .bvar 0, .sort (.param 1)]
        have hMin : e4.HasType 2 Γmin
            (.app (.app (.bvar 0) (.bvar 1))
              (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]))
            (.sort (.param 0)) := by
          have h0 := VEnv.IsDefEq.constDF (env := e4) (U := 2) (Γ := Γmin)
            (ls1 := [.param 1]) (ls2 := [.param 1]) hReflC4 rfl rfl
            (fun x hx => by simp at hx; subst hx; exact Nat.one_lt_two)
            (fun x hx => by simp at hx; subst hx; exact Nat.one_lt_two) (.cons (fun _ => rfl) .nil)
          have hRf : e4.HasType 2 Γmin (.const vNameEqRefl [.param 1])
              (.forallE (.sort (.param 1)) (.forallE (.bvar 0)
                (VExpr.apps (.const vNameEq [.param 1]) [.bvar 1, .bvar 0, .bvar 0]))) := by
            simpa [VEnv.HasType, vEqReflType, VExpr.instL, VLevel.inst, VExpr.apps] using h0
          have h1 := VEnv.IsDefEq.appDF hRf (.bvar (.succ (.succ .zero)))
          simp only [VExpr.inst, VExpr.apps, List.foldl_cons, List.foldl_nil,
            VExpr.liftN_zero] at h1
          have h2 := VEnv.IsDefEq.appDF h1 (.bvar (.succ .zero))
          have hRfPf : e4.HasType 2 Γmin
              (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1])
              (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 1]) := by
            simpa [VEnv.HasType, VExpr.inst, VExpr.apps, List.foldl_cons, List.foldl_nil,
              VExpr.liftN] using h2
          have hb0 : e4.HasType 2 Γmin (.bvar 0)
              (.forallE (.bvar 2) (.forallE (VExpr.apps (.const vNameEq [.param 1])
                [.bvar 3, .bvar 2, .bvar 0]) (.sort (.param 0)))) := .bvar .zero
          have ha1 := VEnv.IsDefEq.appDF hb0 (.bvar (.succ .zero))
          simp only [VExpr.inst, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] at ha1
          exact .appDF ha1 hRfPf
        exact ⟨_, .lamDF (.sortDF (l1 := .param 1) (l2 := .param 1) Nat.one_lt_two Nat.one_lt_two
          (fun _ => rfl)) (.lamDF (.bvar .zero) (.lamDF hMot (.lamDF hMin (.bvar .zero))))⟩
      refine ⟨by simpa [hNm], by simp [hCt],
        ⟨vEqType, _, hTrTy0, hIndTy0.choose_spec⟩,
        ⟨ivE, by
          dsimp only [lkenv']
          rw [hNm, ms_lkenv_setConst_ne (ci := .recInfo rvE) hEqNeR,
            ms_lkenv_setConst_ne (ci := .ctorInfo cvE) hEqNeRf]
          exact ms_lkenv_setConst_self (ci := .inductInfo ivE),
         hNm.symm, rfl, rfl, rfl, by simp [ivE, hNm], by simp [ivE, hCt], rfl, rfl, rfl, rfl,
         List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩, rfl, hTrTy, hIndTyE4⟩,
        fun ci0 c0 vc0 h1 h2 => ?_,
        ⟨rvE, ms_lkenv_setConst_self (ci := .recInfo rvE),
         by simp [rvE, hNm], rfl, rfl, rfl, rfl, rfl, rfl, by simp [rvE],
         fun ci0 lkR lkC0 vC0 hR1 hC1 hVC1 => ?_,
         hNdRec, rfl, hTrRec, hEqRecTy⟩⟩
      · cases ci0 with
        | succ _ => rw [hCt] at h1; cases h1
        | zero =>
          rw [hCt] at h1; simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
          rw [← h1, ← h2]
          exact ⟨rfl, ⟨vEqReflType, _, hTrRf0, hReflTy0.choose_spec⟩, cvE,
            by dsimp only [lkenv']; rw [ms_lkenv_setConst_ne (ci := .recInfo rvE) hRfNeR]
               exact ms_lkenv_setConst_self (ci := .ctorInfo cvE),
            rfl, rfl, hNm.symm, rfl, rfl, rfl, rfl,
            List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩, rfl, hTrRf, hReflTyE4⟩
      · cases ci0 with
        | succ _ => simp [rvE] at hR1
        | zero =>
          rw [hCt] at hC1
          simp only [rvE, List.getElem?_cons_zero, Option.some.injEq] at hR1 hC1 hVC1
          subst hR1; subst hC1; subst hVC1
          obtain ⟨rTy, hrTy⟩ := hRuleHasTy
          exact ⟨rfl, rfl, vRule0.rhs, rTy,
            v2Miq_vExprToLkExpr_tr hNdRec hRuleWf (fun _ hi => nomatch hi), hrTy⟩

private theorem ms_notQ_of_noShadow (it : LkInductiveType) (hNS : LkInductNoHookShadow [it]) :
    (lkNameToVName it.name ≠ vNameQuot ∧ lkNameToVName it.name ≠ vNameQuotMk) ∧
    (∀ c ∈ it.ctors, lkNameToVName c.name ≠ vNameQuot ∧ lkNameToVName c.name ≠ vNameQuotMk) :=
  ⟨⟨fun h => hNS vNameQuot (by simp [lkStdHookNames]) (by simp [lkInductDeclaredNames, h]),
    fun h => hNS vNameQuotMk (by simp [lkStdHookNames]) (by simp [lkInductDeclaredNames, h])⟩,
   fun c hc =>
    ⟨fun h => hNS vNameQuot (by simp [lkStdHookNames])
       (by simp [lkInductDeclaredNames]; exact Or.inr (Or.inl ⟨c, hc, h⟩)),
     fun h => hNS vNameQuotMk (by simp [lkStdHookNames])
       (by simp [lkInductDeclaredNames]; exact Or.inr (Or.inl ⟨c, hc, h⟩))⟩⟩

/-! ## 3. Public Preconditions, Loose-BVar-0, & Stage-1/3 Spec Witnesses -/

public section

/-- Syntactic preconditions extracted directly from `v2MiqExtraIndDecl hasNat hasEqRefl = true`. -/
theorem v2Miq_extraIndDecl_pre {hasNat hasEqRefl : Bool} {lps : List LkName} {np : Nat}
    {lkIt : LkInductiveType}
    (hInd : v2MiqExtraIndDecl hasNat hasEqRefl (.inductDecl lps np [lkIt] false) = true) :
    lps.length ≤ 16 ∧ np ≤ 16 ∧ lkIt.ctors.length ≤ 64 ∧
    v2ObsIsPiSort lkIt.type = true ∧
    lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
    lkNameToVName lkIt.name ≠ vNameStringOfList ∧
    lkIt.isImpredicative = false ∧ lkIt.isK = false ∧ lkIt.hasProjections = false ∧
    lkIt.hasEta = false ∧ lkIt.hasLargeElim = false ∧
    (∀ c ∈ lkIt.ctors, np ≤ v2ForallArity c.type ∧ v2ForallArity c.type ≤ np + 64) := by
  unfold v2MiqExtraIndDecl at hInd
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hInd
  rcases hInd with (⟨_, hEq⟩ | hNat) | ⟨_, hStr | hBa⟩
  · obtain ⟨u, _, _, _, _, _, _, _, _, _, _, rfl, rfl, hNm, hImp, hK, hPrj, hEta, hLE,
      hTy, hCt⟩ := ms_eq_shape hEq
    refine ⟨by simp, by decide, by rw [hCt]; simp, by rw [hTy]; rfl,
      by rw [hNm]; exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
      by rw [hNm]; exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
      by rw [hNm]; exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
      hImp, hK, hPrj, hEta, hLE, fun c hc => by
        rw [hCt, List.mem_singleton] at hc; subst hc; simp [v2ForallArity]⟩
  · obtain ⟨_, _, rfl, rfl, hNm, hTy, hImp, hK, hPrj, hEta, hLE, hCt⟩ := ms_nat_shape hNat
    refine ⟨by decide, by decide, by rw [hCt]; simp, by rw [hTy]; rfl,
      by rw [hNm]; exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
      by rw [hNm]; exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
      by rw [hNm]; exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
      hImp, hK, hPrj, hEta, hLE, fun c hc => by
        rw [hCt] at hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> simp [v2ForallArity]⟩
  · obtain ⟨_, _, rfl, rfl, hNm, hTy, hImp, hK, hPrj, hEta, hLE, hCt⟩ := ms_str_shape hStr
    refine ⟨by decide, by decide, by rw [hCt]; simp, by rw [hTy]; rfl,
      by rw [hNm]; exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
      by rw [hNm]; exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
      by rw [hNm]; exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
      hImp, hK, hPrj, hEta, hLE, fun c hc => by
        rw [hCt, List.mem_singleton] at hc; subst hc; simp [v2ForallArity]⟩
  · obtain ⟨_, _, rfl, rfl, hNm, hTy, hImp, hK, hPrj, hEta, hLE, hCt⟩ := ms_ba_shape hBa
    refine ⟨by decide, by decide, by rw [hCt]; simp, by rw [hTy]; rfl,
      by rw [hNm]; exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
      by rw [hNm]; exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
      by rw [hNm]; exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
      hImp, hK, hPrj, hEta, hLE, fun c hc => by
        rw [hCt, List.mem_singleton] at hc; subst hc; simp [v2ForallArity]⟩

theorem v2Miq_extraIndDecl_looseZero {hasNat hasEqRefl : Bool} {lps : List LkName} {np : Nat}
    {lkIt : LkInductiveType}
    (hInd : v2MiqExtraIndDecl hasNat hasEqRefl (.inductDecl lps np [lkIt] false) = true) :
    lkIt.type.structLooseBVarRange = 0 := by
  unfold v2MiqExtraIndDecl at hInd
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hInd
  rcases hInd with (⟨_, hEq⟩ | hNat) | ⟨_, hStr | hBa⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hTy, _⟩ := ms_eq_shape hEq
    rw [hTy]; rfl
  · obtain ⟨_, _, _, _, _, hTy, _⟩ := ms_nat_shape hNat; rw [hTy]; rfl
  · obtain ⟨_, _, _, _, _, hTy, _⟩ := ms_str_shape hStr; rw [hTy]; rfl
  · obtain ⟨_, _, _, _, _, hTy, _⟩ := ms_ba_shape hBa; rw [hTy]; rfl

/-- Constructive Stage-1/3 pure-spec witness for ANY `v2MiqExtraIndDecl hasNat hasEqRefl = true`
(`Eq.{u}`, `Nat`, `String`, `ByteArray`) at ANY `budSub` satisfying
`v2MiqNatInv hasNat budSub env lkenv` and `v2MiqNoEqReflInv hasEqRefl lkenv` (ZERO `okDefEq`!). -/
theorem v2Miq_extraIndDecl_specs {hasNat hasEqRefl : Bool} {budSub : VBudget} {env : Spec.VEnv}
    {lkenv : LkEnv} {lps : List LkName} {np : Nat} {lkIt : LkInductiveType}
    (hInd : v2MiqExtraIndDecl hasNat hasEqRefl (.inductDecl lps np [lkIt] false) = true)
    (hIndAbs : lkenv.find? lkIt.name = none)
    (hRecAbs : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none)
    (hFresh : EnvFreshAligned lkenv env) (hCl : env.Closed)
    (hNatInv : v2MiqNatInv hasNat budSub env lkenv)
    (hNoRfInv : v2MiqNoEqReflInv hasEqRefl lkenv) :
    ∃ (params indices : List VExpr) (resLvl : VLevel) (vCtors : List VInductCtor),
      params.length = np ∧
      (v2MiqIsCanonNatDecl (.inductDecl lps np [lkIt] false) = true →
        indices = [] ∧ resLvl = .succ .zero) ∧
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
  have hOkNE : ∃ us0, us0.length = lps.length ∧ v2Obs_okInd1 lps us0 :=
    ⟨List.replicate lps.length 1, List.length_replicate, rfl⟩
  unfold v2MiqExtraIndDecl at hInd
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hInd
  rcases hInd with (⟨hNoRf, hEq⟩ | hNat) | ⟨hHasNat, hStr | hBa⟩
  · -- Case 1: Canonical `Eq.{u}`
    obtain ⟨u, n0, n1, n2, cn0, cn1, bi0, bi1, bi2, cbi0, cbi1, rfl, rfl, hNm,
      hImp, hK, hPrj, hEta, hLE, hTy, hCt⟩ := ms_eq_shape hEq
    have hLkU : lkLevelToVLevel [u] (.param u) = some (.param 0) := by
      simp [lkLevelToVLevel, lkLookupParamIdx]
    have hLkP0 : lkLevelsToVLevels [u] [.param u] = some [.param 0] := by
      simp [lkLevelsToVLevels, hLkU]
    let vC : VInductCtor :=
      { name := vNameEqRefl, fields := [], fieldSorts := [], indices := [.bvar 0] }
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, [.bvar 1], [vC]⟩
    let vd : VInductDecl :=
      { uvars := 1, params := [.sort (.param 0), .bvar 0], types := [vIt], level := .zero
      , largeElim := false, isK := false }
    have hNQ : (lkNameToVName lkIt.name ≠ vNameQuot ∧ lkNameToVName lkIt.name ≠ vNameQuotMk) ∧
        (∀ c ∈ lkIt.ctors, lkNameToVName c.name ≠ vNameQuot ∧ lkNameToVName c.name ≠ vNameQuotMk) :=
      ⟨⟨by rw [hNm]; exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
        by rw [hNm]; exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)⟩,
       fun c hc => by
        rw [hCt, List.mem_singleton] at hc; subst hc
        exact ⟨v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
          v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)⟩⟩
    have hIndAbsEq : lkenv.find? (lkStrName1 "Eq") = none := hNm ▸ hIndAbs
    have hClean : v2ObsCtorFieldsClean lkenv lkIt = true := by
      have hNotNat : UnivV2IndObsFieldBridgeBase.v2ObsIsNatOpName (lkStrName1 "Eq") = false := by
        t_kernel_rfl
      have hNotQuot : UnivV2IndObsFieldBridgeBase.v2ObsIsQuotOpName (lkStrName1 "Eq") = false := by
        t_kernel_rfl
      simp [v2ObsCtorFieldsClean, hCt, v2ObsCtorTypeClean, v2ObsPiSpineInert,
        v2ObsWhnfInertOpenOn, v2ObsExprClean, v2ForallArity,
        UnivTcDefEqDeltaWpBase.lkExprAppDecomp, hNotNat, hNotQuot, hIndAbsEq]
    refine ⟨[.sort (.param 0), .bvar 0], [.bvar 1], .zero, [vC], rfl,
      (fun h => by simp [v2MiqIsCanonNatDecl] at h),
      ⟨hNQ.1.1, hNQ.1.2, hNQ.2,
        ms_eq_hookSafe hEq hFresh hCl hIndAbs hRecAbs (hNoRfInv hNoRf), fun _ => hK⟩,
      hClean,
      (by rw [hTy]; exact .forallE (.sort hLkU) (.forallE (.bvar rfl)
            (.forallE (.bvar rfl) (.sort rfl)))),
      ⟨hOkNE, trivial, hIndAbs, hRecAbs, hNQ.1, fun us _ hok => by
        have hus : us = [1] := hok; subst hus
        exact ⟨by simp [VLevel.eval],
          .cons (by simp [VLevel.eval])
            (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl) (by simp [VLevel.eval]))
            (.cons (by simp [VLevel.eval]) (.bvar .zero) .nil),
          .cons (by simp [VLevel.eval]) (.bvar (.succ .zero)) .nil⟩⟩,
      (by simp [hCt, vC, lkNameToVName_lkStrName2, vNameEqRefl]),
      (fun c hc k hk => by rcases List.mem_singleton.mp hc with rfl; simp [vC] at hk),
      (fun ci lkC vC0 h1 h2 => by
        cases ci with
        | succ _ => rw [hCt] at h1; cases h1
        | zero =>
          rw [hCt] at h1
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2; subst h1; subst h2
          refine ⟨rfl, ?_⟩
          have h1 : TrExprS (v2Obs_singleVd 1 [.sort (.param 0), .bvar 0]
              ⟨lkNameToVName lkIt.name, [.bvar 1], [vC]⟩ .zero false false |>.addIndTypes env)
              lkenv [u] .empty
              (.forallE cn0 (.sort (.param u)) (.forallE cn1 (.bvar 0)
                (.app (.app (.app (.const (lkStrName1 "Eq") [.param u]) (.bvar 1)) (.bvar 0))
                  (.bvar 0)) cbi1) cbi0)
              (.forallE (.sort (.param 0)) (.forallE (.bvar 0)
                (.app (.app (.app (.const vNameEq [.param 0]) (.bvar 1)) (.bvar 0)) (.bvar 0)))) :=
            .forallE (.sort hLkU) (.forallE (.bvar rfl)
              (.app (.app (.app (.const hLkP0) (.bvar rfl)) (.bvar rfl)) (.bvar rfl)))
          simpa [VInductDecl.ctorTypeExpr, VInductDecl.indLvls, VInductDecl.numParams,
            VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars, v2Obs_singleVd, vC, hNm,
            lkNameToVName_lkStrName1, vNameEq] using h1),
      fun isRecB isImpredB hasProjsB hCtNd hCtAbs _ => ?_⟩
    have hIdx : ∀ {budX : VBudget} {envX : Spec.VEnv},
        VIndexArgsWFB (fun k => k ≤ 8) budX envX 1 2 0 (fun i => ([1] : List Nat).getD i 0)
          [.bvar 0, .sort (.param 0)] [] [.bvar 0] [.bvar 1] :=
      .cons (by
        unfold HasTypeB
        simpa [VExpr.instList, VExpr.bvars, VExpr.liftN, VExpr.inst] using
          (IsDefEqB.bvar .zero : IsDefEqB (fun k => k ≤ 8) _ _ 1
            (fun i => ([1] : List Nat).getD i 0) [.bvar 0, .sort (.param 0)]
            (.bvar 0) (.bvar 0) (.bvar 1))) .nil
    have hVdCanonEq : { vd with largeElim := true, isK := true } = canonEqDecl := by
      dsimp only [vd, vIt, vC]; rw [hNm]; rfl
    have hNotOther : ∀ nm, v2All5ZeroHypVNameEq nm vNameEq = false →
        v2All5ZeroHypVNameEq nm vNameEqRefl = false →
        v2All5ZeroHypVNameEq nm vNameEq.mkRec = false → nm ∉ vd.allDeclaredNames := by
      intro nm h1 h2 h3 hm
      have hEqA : vd.allDeclaredNames = [vNameEq, vNameEqRefl, vNameEq.mkRec] := by
        simp only [VInductDecl.allDeclaredNames, vd, vIt, vC, hNm, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append]
        rfl
      rw [hEqA] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · exact v2All5ZeroHypVNameEq_ne h1 rfl
      · exact v2All5ZeroHypVNameEq_ne h2 rfl
      · exact v2All5ZeroHypVNameEq_ne h3 rfl
    refine ⟨by simp [hCt, vC, lkNameToVName_lkStrName2, vNameEqRefl], hCtNd, hCtAbs,
      (fun c hc => by
        rcases List.mem_singleton.mp hc with rfl
        exact ⟨v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
          v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)⟩),
      (fun h => by cases h), fun _ => rfl,
      (fun c hc idx hi => by
        rcases List.mem_singleton.mp hc with rfl; rcases List.mem_singleton.mp hi with rfl; rfl),
      (fun c hc i hi _ => by rcases List.mem_singleton.mp hc with rfl; simp [vC] at hi),
      (fun us _ hok c hc => by
        have hus : us = [1] := hok; subst hus
        rcases List.mem_singleton.mp hc with rfl; exact ⟨.nil, hIdx⟩),
      (fun _ us _ hok c hc => by
        have hus : us = [1] := hok; subst hus
        rcases List.mem_singleton.mp hc with rfl; exact ⟨.nil, hIdx⟩),
      (fun _ => Or.inr hVdCanonEq),
      (fun hm => False.elim (hNotOther _ (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) hm)),
      (fun hm => False.elim (hNotOther _ (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) hm)),
      (fun hm => False.elim (hNotOther _ (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) hm))⟩
  · -- Case 2: Canonical `Nat`
    obtain ⟨n0, bi0, rfl, rfl, hNm, hTy, hImp, hK, hPrj, hEta, hLE, hCt⟩ := ms_nat_shape hNat
    have hNS : LkInductNoHookShadow [lkIt] := by
      intro nm hnm hm
      simp only [lkInductDeclaredNames, hNm, hCt, List.map_cons, List.map_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hm
      simp only [lkStdHookNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hm with h | h | h | h <;> exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl) h
    have hNQ := ms_notQ_of_noShadow lkIt hNS
    let vC1 : VInductCtor := { name := vNameNatZero, fields := [], fieldSorts := [], indices := [] }
    let vC2 : VInductCtor :=
      { name := vNameNatSucc, fields := [.const vNameNat []], fieldSorts := [.succ .zero]
      , indices := [] }
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, [], [vC1, vC2]⟩
    let vd : VInductDecl :=
      { uvars := 0, params := [], types := [vIt], level := .succ .zero
      , largeElim := false, isK := false }
    have hVNm : vIt.name = vNameNat := by dsimp only [vIt]; rw [hNm]; rfl
    have hPosSucc : vd.IsPosField 0 (.const vNameNat []) := Or.inr (by
      simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp,
        VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, VInductDecl.indLvls,
        VInductDecl.numParams, VLevel.params, VExpr.getAppFn, VExpr.getAppArgs,
        VExpr.getAppArgsAcc, VExpr.bvars, vd, vIt, hNm, lkNameToVName_lkStrName1, vNameNat])
    have hIndAbsNat : lkenv.find? (lkStrName1 "Nat") = none := hNm ▸ hIndAbs
    have hClean : v2ObsCtorFieldsClean lkenv lkIt = true := by
      simp [v2ObsCtorFieldsClean, hCt, v2ObsCtorTypeClean, v2ObsPiSpineInert,
        v2ObsWhnfInertOpenOn, v2ObsExprClean, v2ForallArity, hIndAbsNat]
    refine ⟨[], [], .succ .zero, [vC1, vC2], rfl, (fun _ => ⟨rfl, rfl⟩),
      ⟨hNQ.1.1, hNQ.1.2, hNQ.2, Or.inl hNS, fun _ => hK⟩, hClean,
      (by rw [hTy]; exact .sort rfl),
      ⟨hOkNE, trivial, hIndAbs, hRecAbs, hNQ.1, fun _ _ _ => ⟨by simp [VLevel.eval], .nil, .nil⟩⟩,
      (by simp [hCt, vC1, vC2, lkNameToVName_lkStrName2, vNameNatZero, vNameNatSucc]),
      (fun c hc k hk => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · simp [vC1] at hk
        · dsimp only [vC2] at hk ⊢; match k, hk with | 0, _ => exact hPosSucc),
      (fun ci lkC vC0 h1 h2 => by
        rw [hCt] at h1; rcases ci with _ | _ | _
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2; subst h1; subst h2
          exact ⟨rfl, by simpa [VInductDecl.ctorTypeExpr, VInductDecl.indLvls,
            VInductDecl.numParams, VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars,
            v2Obs_singleVd, vC1, hNm, lkNameToVName_lkStrName1, vNameNat] using
              (TrExprS.const rfl : TrExprS _ lkenv [] .empty
                (.const (lkStrName1 "Nat") []) (.const vNameNat []))⟩
        · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq] at h1 h2; subst h1; subst h2
          exact ⟨rfl, by simpa [VInductDecl.ctorTypeExpr, VInductDecl.indLvls,
            VInductDecl.numParams, VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars,
            v2Obs_singleVd, vC2, hNm, lkNameToVName_lkStrName1, vNameNat] using
              (TrExprS.forallE (.const rfl) (.const rfl) : TrExprS _ lkenv [] .empty
                (.forallE n0 (.const (lkStrName1 "Nat") []) (.const (lkStrName1 "Nat") []) bi0)
                (.forallE (.const vNameNat []) (.const vNameNat [])))⟩
        · simp at h1),
      fun isRecB isImpredB hasProjsB hCtNd hCtAbs hNoRecDom => ?_⟩
    have hCh := v2Obs_canonHooksOk_of_noShadow (env := env) (vd := vd) (vIt := vIt) rfl rfl
      (by dsimp only [vIt, vC1, vC2]; rw [hCt]; rfl) hNS
    have hRecNotF : isRecB = false → False := fun hRF => by
      have h0 := hNoRecDom hRF
        { name := lkStrName2 "Nat" "succ"
        , type := .forallE n0 (.const (lkStrName1 "Nat") []) (.const (lkStrName1 "Nat") []) bi0 }
        (by rw [hCt]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (.const (lkStrName1 "Nat") []) (Or.inl rfl)
      simp [v2Obs_lkExprHasOcc, hNm] at h0
    have hNatConst : ∀ (v : Nat → Nat),
        HasTypeB (fun k => k ≤ 8) (addIndTypesBudget budSub vd (v2Obs_okInd1 []))
          (vd.addIndTypes env) 0 v [] (.const vNameNat []) (.sort (.succ .zero)) := fun v => by
      have hcIn : (vd.addIndTypes env).constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := by
        simp [VInductDecl.addIndTypes, VInductDecl.indTypeExpr, Spec.VEnv.addConstRaw, vd, vIt,
          hNm, lkNameToVName_lkStrName1, vNameNat, VExpr.foralls]
      have hInNat : vd.indNames.contains vNameNat = true := by
        rw [List.contains_iff_mem]; simp [VInductDecl.indNames, vd, hVNm]
      have hOkB : (addIndTypesBudget budSub vd (v2Obs_okInd1 [])).okConst vNameNat [] := by
        dsimp only [addIndTypesBudget]; rw [hInNat]; rfl
      exact IsDefEqB.constDF hcIn rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOkB
    refine ⟨by simp [hCt, vC1, vC2, lkNameToVName_lkStrName2, vNameNatZero, vNameNatSucc],
      hCtNd, hCtAbs,
      (fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact ⟨v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
            v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)⟩
        · exact ⟨v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
            v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)⟩),
      (fun h => by cases h), fun hRF => False.elim (hRecNotF hRF),
      (fun c hc _ hi => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> cases hi),
      (fun c hc i hi _ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · simp [vC1] at hi
        · dsimp only [vC2] at hi ⊢; match i, hi with | 0, _ => exact Or.inl (VLevel.le_refl _)),
      (fun us _ _ c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact ⟨.nil, .nil⟩
        · exact ⟨.cons trivial (Or.inl (VLevel.le_refl _)) (by simp [VLevel.eval])
            (hNatConst _) hPosSucc .nil, .nil⟩),
      fun hRF => False.elim (hRecNotF hRF), hCh.1, hCh.2.1, hCh.2.2.1, hCh.2.2.2⟩
  · -- Case 3: Canonical `String` (using `v2MiqNatInv`)
    obtain ⟨n0, bi0, rfl, rfl, hNm, hTy, hImp, hK, hPrj, hEta, hLE, hCt⟩ := ms_str_shape hStr
    obtain ⟨hNatC, hNatB, ivNat, hNatLk⟩ := hNatInv hHasNat
    have hNS : LkInductNoHookShadow [lkIt] := by
      intro nm hnm hm
      simp only [lkInductDeclaredNames, hNm, hCt, List.map_cons, List.map_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hm
      simp only [lkStdHookNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hm with h | h | h <;> exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl) h
    have hNQ := ms_notQ_of_noShadow lkIt hNS
    let vC : VInductCtor :=
      { name := lkNameToVName (lkStrName2 "String" "mk"), fields := [.const vNameNat []]
      , fieldSorts := [.succ .zero], indices := [] }
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, [], [vC]⟩
    let vd : VInductDecl :=
      { uvars := 0, params := [], types := [vIt], level := .succ .zero
      , largeElim := false, isK := false }
    have hNatNeStr : vNameNat ≠ lkNameToVName lkIt.name := by
      rw [hNm]; exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)
    have hNoOccNat : vd.hasIndOcc (.const vNameNat []) = false := by
      have hNotIn : vd.indNames.contains vNameNat = false :=
        Bool.eq_false_iff.mpr fun hm => by
          have h1 := List.contains_iff_mem.mp hm
          simp only [VInductDecl.indNames, vd, vIt, List.map_cons, List.map_nil,
            List.mem_singleton] at h1
          exact hNatNeStr h1
      exact hNotIn
    have hPos : vd.IsPosField 0 (.const vNameNat []) := Or.inl hNoOccNat
    have hIndAbsStr : lkenv.find? (lkStrName1 "String") = none := hNm ▸ hIndAbs
    have hClean : v2ObsCtorFieldsClean lkenv lkIt = true := by
      simp [v2ObsCtorFieldsClean, hCt, v2ObsCtorTypeClean, v2ObsPiSpineInert,
        v2ObsWhnfInertOpenOn, v2ObsExprClean, v2ForallArity, hNatLk, hIndAbsStr]
    have hNatTyOf : ∀ {budX : VBudget} {envX : Spec.VEnv} (v : Nat → Nat),
        envX.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ → budX.okConst vNameNat [] →
        HasTypeB (fun k => k ≤ 8) budX envX 0 v [] (.const vNameNat []) (.sort (.succ .zero)) :=
      fun _ hc hb =>
        IsDefEqB.constDF hc rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hb
    have hNatInAdd : (vd.addIndTypes env).constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := by
      simp [VInductDecl.addIndTypes, Spec.VEnv.addConstRaw, vd, vIt, hNatNeStr, hNatC]
    have hNatBudAdd : (addIndTypesBudget budSub vd (v2Obs_okInd1 [])).okConst vNameNat [] := by
      have hNotIn : vd.indNames.contains vNameNat = false :=
        Bool.eq_false_iff.mpr fun hm => by
          have h1 := List.contains_iff_mem.mp hm
          simp only [VInductDecl.indNames, vd, vIt, List.map_cons, List.map_nil,
            List.mem_singleton] at h1
          exact hNatNeStr h1
      dsimp only [addIndTypesBudget]; rw [hNotIn]; exact hNatB
    refine ⟨[], [], .succ .zero, [vC], rfl, (fun h => by
        simp only [v2MiqIsCanonNatDecl, hNm, Bool.and_eq_true] at h
        have hf : v2All5ZeroHypNameEq (lkStrName1 "String") (lkStrName1 "Nat") = false := by
          t_kernel_rfl
        rw [hf] at h; cases h.1.1.1.1.1.1.1),
      ⟨hNQ.1.1, hNQ.1.2, hNQ.2, Or.inl hNS, fun _ => hK⟩, hClean,
      (by rw [hTy]; exact .sort rfl),
      ⟨hOkNE, trivial, hIndAbs, hRecAbs, hNQ.1, fun _ _ _ => ⟨by simp [VLevel.eval], .nil, .nil⟩⟩,
      (by simp [hCt, vC]),
      (fun c hc k hk => by
        rcases List.mem_singleton.mp hc with rfl
        dsimp only [vC] at hk ⊢; match k, hk with | 0, _ => exact hPos),
      (fun ci lkC vC0 h1 h2 => by
        rw [hCt] at h1; cases ci with
        | succ _ => simp at h1
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2; subst h1; subst h2
          exact ⟨rfl, by simpa [VInductDecl.ctorTypeExpr, VInductDecl.indLvls,
            VInductDecl.numParams, VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars,
            v2Obs_singleVd, vC, hNm, lkNameToVName_lkStrName1, vNameNat] using
              (TrExprS.forallE (.const rfl) (.const rfl) : TrExprS _ lkenv [] .empty
                (.forallE n0 (.const (lkStrName1 "Nat") []) (.const (lkStrName1 "String") []) bi0)
                (.forallE (.const vNameNat [])
                  (.const (lkNameToVName (lkStrName1 "String")) [])))⟩),
      fun isRecB isImpredB hasProjsB hCtNd hCtAbs _ => ?_⟩
    have hCh := v2Obs_canonHooksOk_of_noShadow (env := env) (vd := vd) (vIt := vIt) rfl rfl
      (by dsimp only [vIt, vC]; rw [hCt]; rfl) hNS
    refine ⟨by simp [hCt, vC], hCtNd, hCtAbs,
      (fun c hc => by
        rcases List.mem_singleton.mp hc with rfl
        exact ⟨v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
          v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)⟩),
      (fun h => by cases h),
      (fun _ => by
        change vd.isRec = false; simp only [VInductDecl.isRec, vd, vIt, vC, List.any_cons,
          List.any_nil, Bool.or_false, hNoOccNat]),
      (fun c hc _ hi => by rcases List.mem_singleton.mp hc with rfl; cases hi),
      (fun c hc i hi _ => by
        rcases List.mem_singleton.mp hc with rfl
        dsimp only [vC] at hi ⊢; match i, hi with | 0, _ => exact Or.inl (VLevel.le_refl _)),
      (fun _ _ _ c hc => by rcases List.mem_singleton.mp hc with rfl; exact ⟨.cons trivial
          (Or.inl (VLevel.le_refl _)) (by simp [VLevel.eval]) (hNatTyOf _ hNatInAdd hNatBudAdd)
          hPos .nil, .nil⟩),
      (fun _ _ _ _ c hc => by rcases List.mem_singleton.mp hc with rfl; exact ⟨.cons trivial
          (Or.inl (VLevel.le_refl _)) (by simp [VLevel.eval]) (hNatTyOf _ hNatC hNatB)
          hPos .nil, .nil⟩),
      hCh.1, hCh.2.1, hCh.2.2.1, hCh.2.2.2⟩
  · -- Case 4: Canonical `ByteArray` (using `v2MiqNatInv`)
    obtain ⟨n0, bi0, rfl, rfl, hNm, hTy, hImp, hK, hPrj, hEta, hLE, hCt⟩ := ms_ba_shape hBa
    obtain ⟨hNatC, hNatB, ivNat, hNatLk⟩ := hNatInv hHasNat
    have hNS : LkInductNoHookShadow [lkIt] := by
      intro nm hnm hm
      simp only [lkInductDeclaredNames, hNm, hCt, List.map_cons, List.map_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hm
      simp only [lkStdHookNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hm with h | h | h <;> exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl) h
    have hNQ := ms_notQ_of_noShadow lkIt hNS
    let vC : VInductCtor :=
      { name := lkNameToVName (lkStrName2 "ByteArray" "mk"), fields := [.const vNameNat []]
      , fieldSorts := [.succ .zero], indices := [] }
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, [], [vC]⟩
    let vd : VInductDecl :=
      { uvars := 0, params := [], types := [vIt], level := .succ .zero
      , largeElim := false, isK := false }
    have hNatNeBa : vNameNat ≠ lkNameToVName lkIt.name := by
      rw [hNm]; exact v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)
    have hNoOccNat : vd.hasIndOcc (.const vNameNat []) = false := by
      have hNotIn : vd.indNames.contains vNameNat = false :=
        Bool.eq_false_iff.mpr fun hm => by
          have h1 := List.contains_iff_mem.mp hm
          simp only [VInductDecl.indNames, vd, vIt, List.map_cons, List.map_nil,
            List.mem_singleton] at h1
          exact hNatNeBa h1
      exact hNotIn
    have hPos : vd.IsPosField 0 (.const vNameNat []) := Or.inl hNoOccNat
    have hIndAbsBa : lkenv.find? (lkStrName1 "ByteArray") = none := hNm ▸ hIndAbs
    have hClean : v2ObsCtorFieldsClean lkenv lkIt = true := by
      simp [v2ObsCtorFieldsClean, hCt, v2ObsCtorTypeClean, v2ObsPiSpineInert,
        v2ObsWhnfInertOpenOn, v2ObsExprClean, v2ForallArity, hNatLk, hIndAbsBa]
    have hNatTyOf : ∀ {budX : VBudget} {envX : Spec.VEnv} (v : Nat → Nat),
        envX.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ → budX.okConst vNameNat [] →
        HasTypeB (fun k => k ≤ 8) budX envX 0 v [] (.const vNameNat []) (.sort (.succ .zero)) :=
      fun _ hc hb =>
        IsDefEqB.constDF hc rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hb
    have hNatInAdd : (vd.addIndTypes env).constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := by
      simp [VInductDecl.addIndTypes, Spec.VEnv.addConstRaw, vd, vIt, hNatNeBa, hNatC]
    have hNatBudAdd : (addIndTypesBudget budSub vd (v2Obs_okInd1 [])).okConst vNameNat [] := by
      have hNotIn : vd.indNames.contains vNameNat = false :=
        Bool.eq_false_iff.mpr fun hm => by
          have h1 := List.contains_iff_mem.mp hm
          simp only [VInductDecl.indNames, vd, vIt, List.map_cons, List.map_nil,
            List.mem_singleton] at h1
          exact hNatNeBa h1
      dsimp only [addIndTypesBudget]; rw [hNotIn]; exact hNatB
    refine ⟨[], [], .succ .zero, [vC], rfl, (fun h => by
        simp only [v2MiqIsCanonNatDecl, hNm, Bool.and_eq_true] at h
        have hf : v2All5ZeroHypNameEq (lkStrName1 "ByteArray") (lkStrName1 "Nat") = false := by
          t_kernel_rfl
        rw [hf] at h; cases h.1.1.1.1.1.1.1),
      ⟨hNQ.1.1, hNQ.1.2, hNQ.2, Or.inl hNS, fun _ => hK⟩, hClean,
      (by rw [hTy]; exact .sort rfl),
      ⟨hOkNE, trivial, hIndAbs, hRecAbs, hNQ.1, fun _ _ _ => ⟨by simp [VLevel.eval], .nil, .nil⟩⟩,
      (by simp [hCt, vC]),
      (fun c hc k hk => by
        rcases List.mem_singleton.mp hc with rfl
        dsimp only [vC] at hk ⊢; match k, hk with | 0, _ => exact hPos),
      (fun ci lkC vC0 h1 h2 => by
        rw [hCt] at h1; cases ci with
        | succ _ => simp at h1
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2; subst h1; subst h2
          exact ⟨rfl, by simpa [VInductDecl.ctorTypeExpr, VInductDecl.indLvls,
            VInductDecl.numParams, VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars,
            v2Obs_singleVd, vC, hNm, lkNameToVName_lkStrName1, vNameNat] using
              (TrExprS.forallE (.const rfl) (.const rfl) : TrExprS _ lkenv [] .empty
                (.forallE n0 (.const (lkStrName1 "Nat") [])
                  (.const (lkStrName1 "ByteArray") []) bi0)
                (.forallE (.const vNameNat [])
                  (.const (lkNameToVName (lkStrName1 "ByteArray")) [])))⟩),
      fun isRecB isImpredB hasProjsB hCtNd hCtAbs _ => ?_⟩
    have hCh := v2Obs_canonHooksOk_of_noShadow (env := env) (vd := vd) (vIt := vIt) rfl rfl
      (by dsimp only [vIt, vC]; rw [hCt]; rfl) hNS
    refine ⟨by simp [hCt, vC], hCtNd, hCtAbs,
      (fun c hc => by
        rcases List.mem_singleton.mp hc with rfl
        exact ⟨v2All5ZeroHypVNameEq_ne (by t_kernel_rfl),
          v2All5ZeroHypVNameEq_ne (by t_kernel_rfl)⟩),
      (fun h => by cases h),
      (fun _ => by
        change vd.isRec = false; simp only [VInductDecl.isRec, vd, vIt, vC, List.any_cons,
          List.any_nil, Bool.or_false, hNoOccNat]),
      (fun c hc _ hi => by rcases List.mem_singleton.mp hc with rfl; cases hi),
      (fun c hc i hi _ => by
        rcases List.mem_singleton.mp hc with rfl
        dsimp only [vC] at hi ⊢; match i, hi with | 0, _ => exact Or.inl (VLevel.le_refl _)),
      (fun _ _ _ c hc => by rcases List.mem_singleton.mp hc with rfl; exact ⟨.cons trivial
          (Or.inl (VLevel.le_refl _)) (by simp [VLevel.eval]) (hNatTyOf _ hNatInAdd hNatBudAdd)
          hPos .nil, .nil⟩),
      (fun _ _ _ _ c hc => by rcases List.mem_singleton.mp hc with rfl; exact ⟨.cons trivial
          (Or.inl (VLevel.le_refl _)) (by simp [VLevel.eval]) (hNatTyOf _ hNatC hNatB)
          hPos .nil, .nil⟩),
      hCh.1, hCh.2.1, hCh.2.2.1, hCh.2.2.2⟩

end

#assert_std3 v2Miq_extraIndDecl_pre
#assert_std3 v2Miq_extraIndDecl_looseZero
#assert_std3 v2Miq_extraIndDecl_specs

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2MultiIndQuotSpec
