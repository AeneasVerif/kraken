/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.WnfTactics
public import LeanQbe.T.Logic.C0Grind
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaKissatStep
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Concrete 10-Declaration `bs_kissat` Inductive Chain Helpers
(`SingleFile/UnivMetaStructEtaWitnessHelpers`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) concrete construction of ALL **10/10
declarations of `bs_kissat` / `bs_kissat_cic`** (`False`, `Nat`, `String`, `UInt64`, `ByteArray`,
`Eq.{u}`, 4-index `NativeBinWp`, `evalNativeBinRc`, `bvSolveRc`, `kissat_unsat_ok`) with
`WFStd3CastB7`, `DEnvModel boundedHierarchy8`, `DOneCtorProjSem`, `DStructDepth0` on `String` and
`ByteArray`, `DefEqs*InvCastB`, `DefEqsLamInv13`, `TrEnvCastB`, `StructProjEtaEnvOk`,
`AllFieldStructsNonRec1Field`, and `AllEtaStructsNonRec1Field`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaWitnessHelpers

open scoped LeanQbe.T.BvHom
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase (hasTypeCastB_lift_closed0)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepthInd
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitnessHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaProj
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaKissatStep

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaStructEtaWitnessHelpers leaked arch imports: {arch.toList}"

private theorem addInduct_lookup_not_mem_wh {decl : VInductDecl} {env : Spec.VEnv} {nm : VName}
    (hnot : nm ∉ decl.allDeclaredNames) : (decl.addInduct env).constants nm = env.constants nm :=
  addInduct_lookup_old hnot

private theorem not_mem_decl_of_root_wh {decl : VInductDecl} {nm : VName} {ra rb : String}
    (h1 : vNameRoot nm = some ra.toUTF8.toList)
    (h2 : ∀ x ∈ decl.allDeclaredNames, vNameRoot x = some rb.toUTF8.toList)
    (hne : ra ≠ rb) : nm ∉ decl.allDeclaredNames := fun hm =>
  vName_ne_of_root_w h1 (h2 _ hm) hne rfl

private theorem root_false_wh : ∀ x ∈ vFalseDecl.allDeclaredNames,
    vNameRoot x = some "False".toUTF8.toList := fun x hx => by
  simp only [VInductDecl.allDeclaredNames, vFalseDecl, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> rfl

private theorem root_nat_wh : ∀ x ∈ vNatDecl.allDeclaredNames,
    vNameRoot x = some "Nat".toUTF8.toList := fun x hx => by
  simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> rfl

private theorem root_str_wh : ∀ x ∈ vStringDeclKw.allDeclaredNames,
    vNameRoot x = some "String".toUTF8.toList := fun x hx => by
  simp only [VInductDecl.allDeclaredNames, vStringDeclKw, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> rfl

private theorem root_ba_wh : ∀ x ∈ vByteArrayDeclKw.allDeclaredNames,
    vNameRoot x = some "ByteArray".toUTF8.toList := fun x hx => by
  simp only [VInductDecl.allDeclaredNames, vByteArrayDeclKw, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> rfl

private theorem root_eq_wh : ∀ x ∈ vEqDecl.allDeclaredNames,
    vNameRoot x = some "Eq".toUTF8.toList := fun x hx => by
  simp only [VInductDecl.allDeclaredNames, vEqDecl, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> rfl

private theorem root_wp_wh (eSym eB0 eB1 eWork : VExpr) :
    ∀ x ∈ (vNativeBinWpDecl eSym eB0 eB1 eWork).allDeclaredNames,
      vNameRoot x = some "NativeBinWp".toUTF8.toList := fun x hx => by
  simp only [VInductDecl.allDeclaredNames, vNativeBinWpDecl, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> rfl

private theorem addInductBudget_okConst_other_wh {InBoundInd : Nat → Prop} {bud : VBudget}
    {decl : VInductDecl} {okInd : List Nat → Prop} {nm : VName} {us : List Nat}
    (hnot : nm ∉ decl.allDeclaredNames) :
    (addInductBudget (InBound := InBoundInd) bud decl okInd).okConst nm us ↔ bud.okConst nm us := by
  have c1 : decl.indNames.contains nm = false := by
    cases h : decl.indNames.contains nm; · rfl
    · exact False.elim (hnot (List.mem_append_left _ (List.mem_append_left _ (List.elem_iff.mp h))))
  have c2 : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains nm = false := by
    cases h : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains nm; · rfl
    · exact False.elim (hnot (List.mem_append_left _
        (List.mem_append_right _ (List.elem_iff.mp h))))
  have c3 : (decl.types.map fun it => it.name.mkRec).contains nm = false := by
    cases h : (decl.types.map fun it => it.name.mkRec).contains nm; · rfl
    · exact False.elim (hnot (List.mem_append_right _ (List.elem_iff.mp h)))
  dsimp only [addInductBudget]; rw [c1, c2, c3]; rfl

private theorem isNone_false_of_ne_none_w {α : Type} {o : Option α} (h : o ≠ none) :
    o.isNone = false :=
  Option.isNone_eq_false_iff.mpr (Option.isSome_iff_ne_none.mpr h)

private theorem envKissat6_fresh_of_root_wh {nm : VName} {r : String}
    (hrt : vNameRoot nm = some r.toUTF8.toList)
    (h1 : r ≠ "False") (h2 : r ≠ "Nat") (h3 : r ≠ "String") (h4 : r ≠ "UInt64")
    (h5 : r ≠ "ByteArray") (h6 : r ≠ "Eq") : envKissat6.constants nm = none := by
  rw [envKissat6, addInduct_lookup_not_mem_wh (not_mem_decl_of_root_wh hrt root_eq_wh h6)]
  rw [envKissat5, addInduct_lookup_not_mem_wh (not_mem_decl_of_root_wh hrt root_ba_wh h5)]
  have hne4 : nm ≠ vNameUInt64W := vName_ne_of_root_w hrt rfl h4
  simp only [envKissat4, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne4, ↓reduceIte]
  rw [envKissat3, addInduct_lookup_not_mem_wh (not_mem_decl_of_root_wh hrt root_str_wh h3)]
  rw [envKissat2, addInduct_lookup_not_mem_wh (not_mem_decl_of_root_wh hrt root_nat_wh h2)]
  rw [envKissat1, addInduct_lookup_not_mem_wh (not_mem_decl_of_root_wh hrt root_false_wh h1)]
  rfl

private theorem app_const_trNatLit_wf_wh (c : VName) (n : Nat) :
    (VExpr.app (.const c []) (trNatLit n)).WF 0 0 :=
  ⟨⟨(fun _ h => by cases h), (trNatLit_wf 0 0 n).1⟩, ⟨trivial, (trNatLit_wf 0 0 n).2⟩⟩

private theorem isDefEqB_mono_inBound_wh {IB1 IB2 : Nat → Prop} (hIB : ∀ k, IB1 k → IB2 k)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
    {e1 e2 A : VExpr} (h : IsDefEqB IB1 bud env U v Γ e1 e2 A) :
    IsDefEqB IB2 bud env U v Γ e1 e2 A := by
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq hB => exact .sortDF h1 h2 heq (hIB _ hB)
  | constDF hc hl1 hl2 h1 h2 heq hok => exact .constDF hc hl1 hl2 h1 h2 heq hok
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF hB _ _ ihA ihb => exact .lamDF (hIB _ hB) ihA ihb
  | forallEDF hB1 hB2 _ _ ihA ihB => exact .forallEDF (hIB _ hB1) (hIB _ hB2) ihA ihB
  | defeq hB _ _ ihAB ihe => exact .defeq (hIB _ hB) ihAB ihe
  | beta hB _ _ _ ihA ihb iha => exact .beta (hIB _ hB) ihA ihb iha
  | eta hB _ _ ihf ihA => exact .eta (hIB _ hB) ihf ihA
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | extra hdf hlen hwf hok => exact .extra hdf hlen hwf hok

public section

/-! ## 1. Complete 10-Declaration `bs_kissat` / `bs_kissat_cic` Concrete Definitions -/

/-- Exact UTF-8 `Nat` encoding of `"bv_solve_bytes_buf"` (for `String.mk`). -/
@[expose] def kissatSymNat : Nat :=
  LeanQbe.T.Native.encodeBytes "bv_solve_bytes_buf".toUTF8.data.toList

/-- Exact `VExpr` index arguments for `NativeBinWp.mk_bv_unsat` matching `bs_kissat`. -/
@[expose] def eSymK : VExpr := .app (.const vNameStringMkW []) (trNatLit kissatSymNat)
@[expose] def eB0K : VExpr := .app (.const vNameByteArrayMkW []) (trNatLit kissatUnsatProgNat)
@[expose] def eB1K : VExpr := .app (.const vNameByteArrayMkW []) (trNatLit kissatFuelNat)
@[expose] def eWorkK : VExpr := trNatLit kissatWorkCap

/-- Exact 4-index `Prop` K-target `VInductDecl` for `bs_kissat`'s Declaration 7 (`NativeBinWp`). -/
@[expose] def vNativeBinWpDeclK : VInductDecl := vNativeBinWpDecl eSymK eB0K eB1K eWorkK

@[expose] def vEvalNativeBinRcDfK : VDefEq :=
  ⟨0, .const vNameEvalNativeBinRcW [], vEvalNativeBinRcVal 20, vEvalNativeBinRcTy⟩

@[expose] def vBvSolveRcDfK : VDefEq :=
  ⟨0, .const vNameBvSolveRcW [], vBvSolveRcVal eSymK, vBvSolveRcTy eSymK⟩

/-- Complete 10-declaration `Spec.VEnv` chain extending `envKissat6` through Decls 7..10! -/
@[expose] def envKissat7 : Spec.VEnv := vNativeBinWpDeclK.addInduct envKissat6
@[expose] def envKissat8 : Spec.VEnv :=
  (envKissat7.addConstRaw vNameEvalNativeBinRcW ⟨0, vEvalNativeBinRcTy⟩).addDefEq
    vEvalNativeBinRcDfK
@[expose] def envKissat9 : Spec.VEnv :=
  (envKissat8.addConstRaw vNameBvSolveRcW ⟨0, vBvSolveRcTy eSymK⟩).addDefEq vBvSolveRcDfK
@[expose] def envKissat10 : Spec.VEnv :=
  envKissat9.addConstRaw vNameKissatUnsatOkW ⟨0, vKissatUnsatOkTy eSymK eB0K eB1K eWorkK 20⟩

/-- Matching `VBudget` chain across ALL 10 declarations (`InBound7` headroom inside `Sort 0..8`)! -/
@[expose] def budKissat7 : VBudget :=
  addInductBudget (InBound := InBound7) budKissat6 vNativeBinWpDeclK (fun _ => True)
@[expose] def budKissat8 : VBudget :=
  budAddDefn budKissat7 vNameEvalNativeBinRcW vEvalNativeBinRcDfK (fun _ => True)
@[expose] def budKissat9 : VBudget :=
  budAddDefn budKissat8 vNameBvSolveRcW vBvSolveRcDfK (fun _ => True)
@[expose] def budKissat10 : VBudget :=
  budAddConst budKissat9 vNameKissatUnsatOkW (fun _ => True)

/-- Matching `LkEnv` for ALL 10 declarations WITH **LIVE `hasProjections = true` and `hasEta = true`
on BOTH `String` AND `ByteArray`**! -/
@[expose] def lkenvKissat10 : LkEnv :=
  let eNat := LkExpr.const (lkStrName1 "Nat") []
  let eStr := LkExpr.const (lkStrName1 "String") []
  let eU64 := LkExpr.const (lkStrName1 "UInt64") []
  let eBA := LkExpr.const (lkStrName1 "ByteArray") []
  let eStrMk := LkExpr.const (lkStrName2 "String" "mk") []
  let eBAMk := LkExpr.const (lkStrName2 "ByteArray" "mk") []
  let eWp := LkExpr.const (lkStrName1 "NativeBinWp") []
  let uLv := LkLevel.param (lkStrName1 "u")
  let eEqU := LkExpr.const (lkStrName1 "Eq") [uLv]
  let lkSym := LkExpr.app eStrMk (.lit (.natVal kissatSymNat))
  let lkB0 := LkExpr.app eBAMk (.lit (.natVal kissatUnsatProgNat))
  let lkB1 := LkExpr.app eBAMk (.lit (.natVal kissatFuelNat))
  let lkWork := LkExpr.lit (.natVal kissatWorkCap)
  let lkWp4 := LkExpr.app (.app (.app (.app eWp (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)
  let lkWp3 := LkExpr.app (.app (.app (.app eWp lkSym) (.bvar 2)) (.bvar 1)) (.bvar 0)
  let lkEvTy : LkExpr := .forallE (lkStrName1 "sym") eStr (.forallE (lkStrName1 "b0") eBA
    (.forallE (lkStrName1 "b1") eBA (.forallE (lkStrName1 "w") eU64
      (.forallE (lkStrName1 "h") lkWp4 eU64 .default) .default) .default) .default) .default
  let lkEvVal : LkExpr := .lam (lkStrName1 "sym") eStr (.lam (lkStrName1 "b0") eBA
    (.lam (lkStrName1 "b1") eBA (.lam (lkStrName1 "w") eU64
      (.lam (lkStrName1 "h") lkWp4 (.lit (.natVal 20)) .default) .default) .default) .default)
    .default
  let lkBvTy : LkExpr := .forallE (lkStrName1 "b0") eBA (.forallE (lkStrName1 "b1") eBA
    (.forallE (lkStrName1 "w") eU64 (.forallE (lkStrName1 "h") lkWp3 eU64 .default) .default)
    .default) .default
  let lkBvVal : LkExpr := .lam (lkStrName1 "b0") eBA (.lam (lkStrName1 "b1") eBA
    (.lam (lkStrName1 "w") eU64 (.lam (lkStrName1 "h") lkWp3
      (.app (.app (.app (.app (.app (.const (lkStrName1 "evalNativeBinRc") []) lkSym)
        (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)) .default) .default) .default) .default
  let lkOkTy : LkExpr := .app (.app (.app (.const (lkStrName1 "Eq") [.succ .zero]) eU64)
    (.app (.app (.app (.app (.app (.const (lkStrName1 "evalNativeBinRc") []) lkSym) lkB0) lkB1)
      lkWork) (.const (lkStrName2 "NativeBinWp" "mk_bv_unsat") []))) (.lit (.natVal 20))
  let lkOkVal : LkExpr := .app (.app (.const (lkStrName2 "Eq" "refl") [.succ .zero]) eU64)
    (.lit (.natVal 20))
  { constants :=
      [ (lkStrName1 "kissat_unsat_ok", .thmInfo
          { toConstantVal := ⟨lkStrName1 "kissat_unsat_ok", [], lkOkTy⟩
            value := lkOkVal, all := [lkStrName1 "kissat_unsat_ok"] })
      , (lkStrName1 "bvSolveRc", .defnInfo
          { toConstantVal := ⟨lkStrName1 "bvSolveRc", [], lkBvTy⟩
            value := lkBvVal, hints := .regularHint 3#32, safety := .safeDef
            all := [lkStrName1 "bvSolveRc"] })
      , (lkStrName1 "evalNativeBinRc", .defnInfo
          { toConstantVal := ⟨lkStrName1 "evalNativeBinRc", [], lkEvTy⟩
            value := lkEvVal, hints := .regularHint 2#32, safety := .safeDef
            all := [lkStrName1 "evalNativeBinRc"] })
      , (lkStrName2 "NativeBinWp" "mk_bv_unsat", .ctorInfo
          { toConstantVal := ⟨lkStrName2 "NativeBinWp" "mk_bv_unsat", [],
              .app (.app (.app (.app eWp lkSym) lkB0) lkB1) lkWork⟩
            induct := lkStrName1 "NativeBinWp", cidx := 0, numParams := 0, numFields := 0
            isUnsafe := false })
      , (lkStrName1 "NativeBinWp", .inductInfo
          { toConstantVal := ⟨lkStrName1 "NativeBinWp", [],
              .forallE (lkStrName1 "sym") eStr (.forallE (lkStrName1 "b0") eBA
                (.forallE (lkStrName1 "b1") eBA (.forallE (lkStrName1 "w") eU64
                  (.sort .zero) .default) .default) .default) .default⟩
            numParams := 0, numIndices := 4, all := [lkStrName1 "NativeBinWp"]
            ctors := [lkStrName2 "NativeBinWp" "mk_bv_unsat"], numNested := 0
            isRec := false, isUnsafe := false, isReflexive := false
            hasProjections := false, hasEta := false })
      , (lkStrName2 "Eq" "refl", .ctorInfo
          { toConstantVal := ⟨lkStrName2 "Eq" "refl", [lkStrName1 "u"],
              .forallE (lkStrName1 "α") (.sort uLv) (.forallE (lkStrName1 "a") (.bvar 0)
                (.app (.app (.app eEqU (.bvar 1)) (.bvar 0)) (.bvar 0)) .default) .default⟩
            induct := lkStrName1 "Eq", cidx := 0, numParams := 2, numFields := 0
            isUnsafe := false })
      , (lkStrName1 "Eq", .inductInfo
          { toConstantVal := ⟨lkStrName1 "Eq", [lkStrName1 "u"],
              .forallE (lkStrName1 "α") (.sort uLv) (.forallE (lkStrName1 "a") (.bvar 0)
                (.forallE (lkStrName1 "b") (.bvar 1) (.sort .zero) .default) .default) .default⟩
            numParams := 2, numIndices := 1, all := [lkStrName1 "Eq"]
            ctors := [lkStrName2 "Eq" "refl"], numNested := 0
            isRec := false, isUnsafe := false, isReflexive := false
            hasProjections := false, hasEta := false })
      , (lkStrName2 "ByteArray" "mk", .ctorInfo
          { toConstantVal := ⟨lkStrName2 "ByteArray" "mk", [],
              .forallE (lkStrName1 "a") eNat eBA .default⟩
            induct := lkStrName1 "ByteArray", cidx := 0, numParams := 0, numFields := 1
            isUnsafe := false })
      , (lkStrName1 "ByteArray", .inductInfo
          { toConstantVal := ⟨lkStrName1 "ByteArray", [], .sort (.succ .zero)⟩
            numParams := 0, numIndices := 0, all := [lkStrName1 "ByteArray"]
            ctors := [lkStrName2 "ByteArray" "mk"], numNested := 0
            isRec := false, isUnsafe := false, isReflexive := false
            hasProjections := true, hasEta := true })
      , (lkStrName1 "UInt64", .defnInfo
          { toConstantVal := ⟨lkStrName1 "UInt64", [], .sort (.succ .zero)⟩
            value := eNat, hints := .regularHint 1#32, safety := .safeDef
            all := [lkStrName1 "UInt64"] })
      , (lkStrName2 "String" "mk", .ctorInfo
          { toConstantVal := ⟨lkStrName2 "String" "mk", [],
              .forallE (lkStrName1 "a") eNat eStr .default⟩
            induct := lkStrName1 "String", cidx := 0, numParams := 0, numFields := 1
            isUnsafe := false })
      , (lkStrName1 "String", .inductInfo
          { toConstantVal := ⟨lkStrName1 "String", [], .sort (.succ .zero)⟩
            numParams := 0, numIndices := 0, all := [lkStrName1 "String"]
            ctors := [lkStrName2 "String" "mk"], numNested := 0
            isRec := false, isUnsafe := false, isReflexive := false
            hasProjections := true, hasEta := true })
      , (lkStrName2 "Nat" "succ", .ctorInfo
          { toConstantVal := ⟨lkStrName2 "Nat" "succ", [],
              .forallE (lkStrName1 "a") eNat eNat .default⟩
            induct := lkStrName1 "Nat", cidx := 1, numParams := 0, numFields := 1
            isUnsafe := false })
      , (lkStrName2 "Nat" "zero", .ctorInfo
          { toConstantVal := ⟨lkStrName2 "Nat" "zero", [], eNat⟩
            induct := lkStrName1 "Nat", cidx := 0, numParams := 0, numFields := 0
            isUnsafe := false })
      , (lkStrName1 "Nat", .inductInfo
          { toConstantVal := ⟨lkStrName1 "Nat", [], .sort (.succ .zero)⟩
            numParams := 0, numIndices := 0, all := [lkStrName1 "Nat"]
            ctors := [lkStrName2 "Nat" "zero", lkStrName2 "Nat" "succ"], numNested := 0
            isRec := true, isUnsafe := false, isReflexive := false
            hasProjections := false, hasEta := false })
      , (lkStrName1 "False", .inductInfo
          { toConstantVal := ⟨lkStrName1 "False", [], .sort .zero⟩
            numParams := 0, numIndices := 0, all := [lkStrName1 "False"]
            ctors := [], numNested := 0
            isRec := false, isUnsafe := false, isReflexive := false
            hasProjections := false, hasEta := false }) ]
    quotInit := false
    trustLevel := 0 }

/-- Helper: any `VDefEq` with `.const` LHS is NOT in `decl.allDefEqs` (so `addInductBudget`
preserves its `okDefEq` unconditionally!). -/
theorem const_lhs_not_in_induct_defeqs {df : VDefEq} {c : VName} {ls : List VLevel}
    (hlhs : df.lhs = .const c ls) (decl : VInductDecl) :
    ¬ (df ∈ decl.iotaDefEqs ∨ df ∈ decl.kDefEq?.toList) ∧
    ¬ (df ∈ decl.structEtaDefEq?.toList ∨ df ∈ decl.projRedDefEqs ∨
        df ∈ decl.unitEqDefEq?.toList) := by
  have hneLams : ∀ {xs b}, xs ≠ [] → VExpr.lams xs b ≠ .const c ls := by
    intro xs b hne; cases xs with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => intro h; cases h
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · rcases hm with hI | hK
    · unfold VInductDecl.iotaDefEqs at hI
      have hgo : ∀ mi cs, df ∈ VInductDecl.iotaDefEqs.go decl mi cs → False := by
        intro mi cs; induction cs generalizing mi with
        | nil => intro h; cases h
        | cons p rest ih =>
          rcases p with ⟨d, ct⟩; intro h; unfold VInductDecl.iotaDefEqs.go at h
          split at h
          · next it hget =>
            simp only [List.mem_cons] at h
            rcases h with hEq | hRest
            · have hL := (congrArg VDefEq.lhs hEq).symm.trans hlhs
              unfold VInductDecl.mkIotaDefEq at hL
              have hpos : 0 < decl.types.length :=
                Nat.lt_of_le_of_lt (Nat.zero_le d) (List.getElem?_eq_some_iff.mp hget).1
              have hne : decl.params.map decl.shiftRec ++ decl.motiveTele ++ decl.minorTele ++
                  ct.fields.mapIdx (fun i fi =>
                    (decl.shiftRec fi).liftN (decl.types.length + decl.allCtors.length) i) ≠ [] :=
                fun he => by
                  have hl := congrArg List.length he
                  simp only [List.length_append, VInductDecl.motiveTele, List.length_mapIdx,
                    List.length_map, List.length_nil] at hl; omega
              exact hneLams hne hL
            · exact ih _ hRest
          · exact ih _ h
      exact hgo 0 decl.allCtors hI
    · unfold VInductDecl.kDefEq? at hK; split at hK
      · simp at hK
      · split at hK
        · split at hK
          · simp only [Option.toList_some, List.mem_singleton] at hK
            exact hneLams (by simp) ((congrArg VDefEq.lhs hK).symm.trans hlhs)
          · simp at hK
        · simp at hK
  · rcases hm with hE | hP | hU
    · unfold VInductDecl.structEtaDefEq? at hE; split at hE
      · simp at hE
      · split at hE
        · split at hE
          · simp only [Option.toList_some, List.mem_singleton] at hE
            exact hneLams (by simp) ((congrArg VDefEq.lhs hE).symm.trans hlhs)
          · simp at hE
        · simp at hE
    · unfold VInductDecl.projRedDefEqs at hP; split at hP
      · simp at hP
      · split at hP
        · split at hP
          · next ct _ =>
            simp only [List.mem_map, List.mem_range] at hP
            obtain ⟨i, hi, hEq⟩ := hP
            have hne : decl.params ++ ct.fields ≠ [] := fun he => by
              have hl := congrArg List.length he
              simp only [List.length_append, List.length_nil] at hl; omega
            exact hneLams hne ((congrArg VDefEq.lhs hEq).trans hlhs)
          · simp at hP
        · simp at hP
    · unfold VInductDecl.unitEqDefEq? at hU; split at hU
      · simp at hU
      · split at hU
        · simp only [Option.toList_some, List.mem_singleton] at hU
          exact hneLams (by simp) ((congrArg VDefEq.lhs hU).symm.trans hlhs)
        · simp at hU

/-! ## 2. Exact Lookup & Prefix Certification (`envKissat6` → `envKissat10`, `WFStd3CastB7`!) -/

theorem envKissat6_prefix_cert :
    WFStd3CastB7 budKissat6 budKissat6 envKissat6 ocKissat6 ∧
    envKissat6.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
    envKissat6.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ ∧
    envKissat6.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ ∧
    envKissat6.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ ∧
    envKissat6.constants vNameString = some ⟨0, .sort (.succ .zero)⟩ ∧
    envKissat6.constants vNameStringMkW =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameString [])⟩ ∧
    envKissat6.constants vNameUInt64W = some ⟨0, .sort (.succ .zero)⟩ ∧
    envKissat6.defeqs vUInt64DfW ∧
    envKissat6.constants vNameByteArrayW = some ⟨0, .sort (.succ .zero)⟩ ∧
    envKissat6.constants vNameByteArrayMkW =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameByteArrayW [])⟩ ∧
    envKissat6.constants vNameEq = some ⟨1, vEqType⟩ ∧
    envKissat6.constants vNameEqRefl = some ⟨1, vEqReflType⟩ ∧
    budKissat6.okConst vNameNat [] ∧ budKissat6.okConst vNameNatZero [] ∧
    budKissat6.okConst vNameNatSucc [] ∧ budKissat6.okConst vNameString [] ∧
    budKissat6.okConst vNameStringMkW [] ∧ budKissat6.okConst vNameUInt64W [] ∧
    budKissat6.okDefEq vUInt64DfW [] ∧ budKissat6.okConst vNameByteArrayW [] ∧
    budKissat6.okConst vNameByteArrayMkW [] ∧ budKissat6.okConst vNameEq [1] ∧
    budKissat6.okConst vNameEqRefl [1] := by
  have hWF6 : WFStd3CastB7 budKissat6 budKissat6 envKissat6 ocKissat6 :=
    nv_indPreserve_bs_kissat_audit_and_chain_zero_hyp.{0}.2.2.2.2.2.2.1.1
  have hF1 : envKissat1.constants stdFalseName = some ⟨0, .sort .zero⟩ := by
    have h1 : vNameFalse ≠ vNameFalse.mkRec := VName.mkStr1_ne_mkStr2 "False" "False" "rec"
    change envKissat1.constants vNameFalse = some ⟨0, .sort .zero⟩
    simp [envKissat1, VInductDecl.addInduct, Spec.VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vFalseDecl,
      Spec.VEnv.addConstRaw, VInductDecl.indTypeExpr, VExpr.foralls, h1]
  have hN2 : envKissat2.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ ∧
      envKissat2.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ ∧
      envKissat2.constants vNameNatSucc =
        some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ := by
    have h1 : vNameNat ≠ vNameNat.mkRec := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "rec"
    have h2 : vNameNat ≠ vNameNatSucc := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "succ"
    have h3 : vNameNat ≠ vNameNatZero := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "zero"
    have h4 : vNameNatZero ≠ vNameNat.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
    have h5 : vNameNatZero ≠ vNameNatSucc := VName.mkStr2_ne_of_snd_ne (by decide)
    have h6 : vNameNatSucc ≠ vNameNat.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
    refine ⟨?_, ?_, ?_⟩ <;>
    simp [envKissat2, VInductDecl.addInduct, Spec.VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vNatDecl,
      Spec.VEnv.addConstRaw, VInductDecl.indTypeExpr, VInductDecl.ctorTypeExpr, VExpr.foralls,
      VExpr.apps, VExpr.bvars, VInductDecl.indLvls, VInductDecl.numParams, VLevel.params,
      h1, h2, h3, h4, h5, h6]
  have hS3 : envKissat3.constants vNameString = some ⟨0, .sort (.succ .zero)⟩ ∧
      envKissat3.constants vNameStringMkW =
        some ⟨0, .forallE (.const vNameNat []) (.const vNameString [])⟩ := by
    have h1 : vNameString ≠ vNameString.mkRec := VName.mkStr1_ne_mkStr2 "String" "String" "rec"
    have h2 : vNameString ≠ VName.mkStr2 "String" "mk" :=
      VName.mkStr1_ne_mkStr2 "String" "String" "mk"
    have h3 : VName.mkStr2 "String" "mk" ≠ vNameString.mkRec :=
      VName.mkStr2_ne_of_snd_ne (by decide)
    refine ⟨?_, ?_⟩
    · simp [envKissat3, VInductDecl.addInduct, Spec.VEnv.addDefEqList, VInductDecl.addRecs,
        VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vStringDeclKw,
        Spec.VEnv.addConstRaw, VInductDecl.indTypeExpr, VExpr.foralls, h1, h2]
    · change envKissat3.constants (VName.mkStr2 "String" "mk") = _
      simp [envKissat3, VInductDecl.addInduct, Spec.VEnv.addDefEqList, VInductDecl.addRecs,
        VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vStringDeclKw,
        Spec.VEnv.addConstRaw, VInductDecl.ctorTypeExpr, VExpr.foralls, VExpr.apps, VExpr.bvars,
        VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, h3]
  have hB5 : envKissat5.constants vNameByteArrayW = some ⟨0, .sort (.succ .zero)⟩ ∧
      envKissat5.constants vNameByteArrayMkW =
        some ⟨0, .forallE (.const vNameNat []) (.const vNameByteArrayW [])⟩ := by
    have h1 : VName.mkStr1 "ByteArray" ≠ (VName.mkStr1 "ByteArray").mkRec :=
      VName.mkStr1_ne_mkStr2 "ByteArray" "ByteArray" "rec"
    have h2 : VName.mkStr1 "ByteArray" ≠ VName.mkStr2 "ByteArray" "mk" :=
      VName.mkStr1_ne_mkStr2 "ByteArray" "ByteArray" "mk"
    have h3 : VName.mkStr2 "ByteArray" "mk" ≠ (VName.mkStr1 "ByteArray").mkRec :=
      VName.mkStr2_ne_of_snd_ne (by decide)
    refine ⟨?_, ?_⟩
    · change envKissat5.constants (VName.mkStr1 "ByteArray") = _
      simp [envKissat5, VInductDecl.addInduct, Spec.VEnv.addDefEqList, VInductDecl.addRecs,
        VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vByteArrayDeclKw,
        Spec.VEnv.addConstRaw, VInductDecl.indTypeExpr, VExpr.foralls, h1, h2]
    · change envKissat5.constants (VName.mkStr2 "ByteArray" "mk") = _
      simp [envKissat5, VInductDecl.addInduct, Spec.VEnv.addDefEqList, VInductDecl.addRecs,
        VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vByteArrayDeclKw,
        Spec.VEnv.addConstRaw, VInductDecl.ctorTypeExpr, VExpr.foralls, VExpr.apps, VExpr.bvars,
        VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, vNameByteArrayW, h3]
  have hE6 : envKissat6.constants vNameEq = some ⟨1, vEqType⟩ ∧
      envKissat6.constants vNameEqRefl = some ⟨1, vEqReflType⟩ := by
    have h1 : vNameEq ≠ vNameEq.mkRec := VName.mkStr1_ne_mkStr2 "Eq" "Eq" "rec"
    have h2 : vNameEq ≠ vNameEqRefl := VName.mkStr1_ne_mkStr2 "Eq" "Eq" "refl"
    have h3 : vNameEqRefl ≠ vNameEq.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
    refine ⟨?_, ?_⟩ <;>
    simp [envKissat6, VInductDecl.addInduct, Spec.VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vEqDecl,
      Spec.VEnv.addConstRaw, VInductDecl.indTypeExpr, VInductDecl.ctorTypeExpr, VExpr.foralls,
      VExpr.apps, VExpr.bvars, VInductDecl.indLvls, VInductDecl.numParams, VLevel.params,
      vEqType, vEqReflType, h1, h2, h3]
  have hLift6 : ∀ {nm : VName} {r : String}, vNameRoot nm = some r.toUTF8.toList →
      r ≠ "Eq" → envKissat6.constants nm = envKissat5.constants nm := fun hrt hne =>
    addInduct_lookup_not_mem_wh (not_mem_decl_of_root_wh hrt root_eq_wh hne)
  have hLift5 : ∀ {nm : VName} {r : String}, vNameRoot nm = some r.toUTF8.toList →
      r ≠ "ByteArray" → envKissat5.constants nm = envKissat4.constants nm := fun hrt hne =>
    addInduct_lookup_not_mem_wh (not_mem_decl_of_root_wh hrt root_ba_wh hne)
  have hLift4 : ∀ {nm : VName} {r : String}, vNameRoot nm = some r.toUTF8.toList →
      r ≠ "UInt64" → envKissat4.constants nm = envKissat3.constants nm := fun hrt hne => by
    have h := vName_ne_of_root_w (b := vNameUInt64W) (rb := "UInt64") hrt rfl hne
    simp [envKissat4, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, h]
  have hLift3 : ∀ {nm : VName} {r : String}, vNameRoot nm = some r.toUTF8.toList →
      r ≠ "String" → envKissat3.constants nm = envKissat2.constants nm := fun hrt hne =>
    addInduct_lookup_not_mem_wh (not_mem_decl_of_root_wh hrt root_str_wh hne)
  have hLift2 : ∀ {nm : VName} {r : String}, vNameRoot nm = some r.toUTF8.toList →
      r ≠ "Nat" → envKissat2.constants nm = envKissat1.constants nm := fun hrt hne =>
    addInduct_lookup_not_mem_wh (not_mem_decl_of_root_wh hrt root_nat_wh hne)
  have hU64Df6 : envKissat6.defeqs vUInt64DfW := by
    apply Or.inl; rw [addInduct_prefix_defeqs]
    apply Or.inl; rw [addInduct_prefix_defeqs]
    exact Or.inr rfl
  have hBudLift : ∀ {nm : VName} {r : String} {us : List Nat},
      vNameRoot nm = some r.toUTF8.toList →
      (r ≠ "Eq" → (budKissat6.okConst nm us ↔ budKissat5.okConst nm us)) ∧
      (r ≠ "ByteArray" → (budKissat5.okConst nm us ↔ budKissat4.okConst nm us)) ∧
      (r ≠ "UInt64" → (budKissat4.okConst nm us ↔ budKissat3.okConst nm us)) ∧
      (r ≠ "String" → (budKissat3.okConst nm us ↔ budKissat2.okConst nm us)) := fun hrt =>
    ⟨fun h => addInductBudget_okConst_other_wh (not_mem_decl_of_root_wh hrt root_eq_wh h),
     fun h => addInductBudget_okConst_other_wh (not_mem_decl_of_root_wh hrt root_ba_wh h),
     fun h => by
       dsimp only [budKissat4, budAddDefn]; rw [ite_eq_right (vName_ne_of_root_w hrt rfl h)],
     fun h => addInductBudget_okConst_other_wh (not_mem_decl_of_root_wh hrt root_str_wh h)⟩
  refine ⟨hWF6,
    by rw [hLift6 (r := "False") rfl (by decide), hLift5 (r := "False") rfl (by decide),
        hLift4 (r := "False") rfl (by decide), hLift3 (r := "False") rfl (by decide),
        hLift2 (r := "False") rfl (by decide)]; exact hF1,
    by rw [hLift6 (r := "Nat") rfl (by decide), hLift5 (r := "Nat") rfl (by decide),
        hLift4 (r := "Nat") rfl (by decide), hLift3 (r := "Nat") rfl (by decide)]; exact hN2.1,
    by rw [hLift6 (r := "Nat") rfl (by decide), hLift5 (r := "Nat") rfl (by decide),
        hLift4 (r := "Nat") rfl (by decide), hLift3 (r := "Nat") rfl (by decide)]; exact hN2.2.1,
    by rw [hLift6 (r := "Nat") rfl (by decide), hLift5 (r := "Nat") rfl (by decide),
        hLift4 (r := "Nat") rfl (by decide), hLift3 (r := "Nat") rfl (by decide)]; exact hN2.2.2,
    by rw [hLift6 (r := "String") rfl (by decide), hLift5 (r := "String") rfl (by decide),
        hLift4 (r := "String") rfl (by decide)]; exact hS3.1,
    by rw [hLift6 (r := "String") rfl (by decide), hLift5 (r := "String") rfl (by decide),
        hLift4 (r := "String") rfl (by decide)]; exact hS3.2,
    by rw [hLift6 (r := "UInt64") rfl (by decide), hLift5 (r := "UInt64") rfl (by decide)]
       simp [envKissat4, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw],
    hU64Df6,
    by rw [hLift6 (r := "ByteArray") rfl (by decide)]; exact hB5.1,
    by rw [hLift6 (r := "ByteArray") rfl (by decide)]; exact hB5.2,
    hE6.1, hE6.2,
    by rw [(hBudLift (r := "Nat") rfl).1 (by decide), (hBudLift (r := "Nat") rfl).2.1 (by decide),
        (hBudLift (r := "Nat") rfl).2.2.1 (by decide),
        (hBudLift (r := "Nat") rfl).2.2.2 (by decide)]
       simp [budKissat2, addInductBudget, VInductDecl.indNames, vNatDecl],
    by rw [(hBudLift (r := "Nat") rfl).1 (by decide), (hBudLift (r := "Nat") rfl).2.1 (by decide),
        (hBudLift (r := "Nat") rfl).2.2.1 (by decide),
        (hBudLift (r := "Nat") rfl).2.2.2 (by decide)]
       simp [budKissat2, addInductBudget, VInductDecl.indNames, vNatDecl],
    by rw [(hBudLift (r := "Nat") rfl).1 (by decide), (hBudLift (r := "Nat") rfl).2.1 (by decide),
        (hBudLift (r := "Nat") rfl).2.2.1 (by decide),
        (hBudLift (r := "Nat") rfl).2.2.2 (by decide)]
       simp [budKissat2, addInductBudget, VInductDecl.indNames, vNatDecl],
    by rw [(hBudLift (r := "String") rfl).1 (by decide),
        (hBudLift (r := "String") rfl).2.1 (by decide),
        (hBudLift (r := "String") rfl).2.2.1 (by decide)]
       simp [budKissat3, addInductBudget, VInductDecl.indNames, vStringDeclKw],
    by rw [(hBudLift (r := "String") rfl).1 (by decide),
        (hBudLift (r := "String") rfl).2.1 (by decide),
        (hBudLift (r := "String") rfl).2.2.1 (by decide)]
       simp [budKissat3, addInductBudget, VInductDecl.indNames, vStringDeclKw, vNameStringMkW],
    by rw [(hBudLift (r := "UInt64") rfl).1 (by decide),
        (hBudLift (r := "UInt64") rfl).2.1 (by decide)]
       simp [budKissat4, budAddDefn],
    by have h1 : budKissat4.okDefEq vUInt64DfW [] := by simp [budKissat4, budAddDefn]
       have h2 : budKissat5.okDefEq vUInt64DfW [] := by
         obtain ⟨ha, hb⟩ := const_lhs_not_in_induct_defeqs (df := vUInt64DfW) rfl vByteArrayDeclKw
         dsimp only [budKissat5, addInductBudget]
         rw [ite_eq_right ha, ite_eq_right hb]; exact h1
       obtain ⟨ha, hb⟩ := const_lhs_not_in_induct_defeqs (df := vUInt64DfW) rfl vEqDecl
       dsimp only [budKissat6, addInductBudget]
       rw [ite_eq_right ha, ite_eq_right hb]; exact h2,
    by rw [(hBudLift (r := "ByteArray") rfl).1 (by decide)]
       simp [budKissat5, addInductBudget, VInductDecl.indNames, vByteArrayDeclKw, vNameByteArrayW],
    by rw [(hBudLift (r := "ByteArray") rfl).1 (by decide)]
       simp [budKissat5, addInductBudget, VInductDecl.indNames,
         vByteArrayDeclKw, vNameByteArrayMkW],
    by simp [budKissat6, addInductBudget, VInductDecl.indNames, vEqDecl, okLe5],
    by simp [budKissat6, addInductBudget, VInductDecl.indNames, vEqDecl, okLe5]⟩

/-- **Complete 10-Declaration `WFStd3CastB7` Chain (`envKissat6 → envKissat7 → envKissat8 →
envKissat9 → envKissat10`, `<= std3`, `0` `OmegaInaccessible`!)** -/
theorem envKissat10_wf7_cert :
    WFStd3CastB7 budKissat7 budKissat7 envKissat7 ocKissat6 ∧
    WFStd3CastB7 budKissat8 budKissat8 envKissat8 ocKissat6 ∧
    WFStd3CastB7 budKissat9 budKissat9 envKissat9 ocKissat6 ∧
    WFStd3CastB7 budKissat10 budKissat10 envKissat10 ocKissat6 ∧
    InductWFB InBound7 budKissat6 envKissat6 vNativeBinWpDeclK (fun _ => True) ∧
    envKissat10.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
    envKissat10.constants vNameKissatUnsatOkW =
      some ⟨0, vKissatUnsatOkTy eSymK eB0K eB1K eWorkK 20⟩ ∧
    budKissat10.okConst vNameKissatUnsatOkW [] ∧
    (envKissat7.constants vNameEvalNativeBinRcW = none ∧
      vEvalNativeBinRcTy.hasConst (fun n => (envKissat7.constants n).isNone) = false ∧
      (vEvalNativeBinRcVal 20).hasConst (fun n => (envKissat7.constants n).isNone) = false ∧
      HasTypeCastB InBound8 budKissat7 envKissat7 ocKissat6 0 (fun _ => 0) []
        (vEvalNativeBinRcVal 20) vEvalNativeBinRcTy) ∧
    (envKissat8.constants vNameBvSolveRcW = none ∧
      (vBvSolveRcTy eSymK).hasConst (fun n => (envKissat8.constants n).isNone) = false ∧
      (vBvSolveRcVal eSymK).hasConst (fun n => (envKissat8.constants n).isNone) = false ∧
      HasTypeCastB InBound8 budKissat8 envKissat8 ocKissat6 0 (fun _ => 0) []
        (vBvSolveRcVal eSymK) (vBvSolveRcTy eSymK)) ∧
    (envKissat9.constants vNameKissatUnsatOkW = none ∧
      (vKissatUnsatOkTy eSymK eB0K eB1K eWorkK 20).hasConst
        (fun n => (envKissat9.constants n).isNone) = false ∧
      HasTypeCastB InBound8 budKissat9 envKissat9 ocKissat6 0 (fun _ => 0) []
        (vKissatUnsatOkVal 20) (vKissatUnsatOkTy eSymK eB0K eB1K eWorkK 20)) := by
  obtain ⟨hWF6, hF6, hN6, hZ6, hS6, hStr6, hStrMk6, hU64_6, hU64Df6, hBA6, hBAMk6, hEq6, hEqR6,
    hOkN6, hOkZ6, hOkS6, hOkStr6, hOkStrMk6, hOkU64_6, hOkU64Df6, hOkBA6, hOkBAMk6, hOkEq6,
    hOkEqR6⟩ := envKissat6_prefix_cert
  -- Step 7: `NativeBinWp` (4-index `Prop` K-target!)
  have hSymWf : eSymK.WF 0 0 := app_const_trNatLit_wf_wh vNameStringMkW kissatSymNat
  have hB0Wf : eB0K.WF 0 0 := app_const_trNatLit_wf_wh vNameByteArrayMkW kissatUnsatProgNat
  have hB1Wf : eB1K.WF 0 0 := app_const_trNatLit_wf_wh vNameByteArrayMkW kissatFuelNat
  have hWorkWf : eWorkK.WF 0 0 := trNatLit_wf 0 0 kissatWorkCap
  have hNoWp : ∀ (n : VName) (r : String), vNameRoot n = some r.toUTF8.toList →
      r ≠ "NativeBinWp" → [vNameNativeBinWpW].contains n = false := fun n r hrt hne => by
    simp only [List.contains_eq_mem, List.mem_singleton, decide_eq_false_iff_not]
    exact vName_ne_of_root_w hrt rfl hne
  have hSymNo : eSymK.hasConst (fun n => [vNameNativeBinWpW].contains n) = false := by
    simp only [eSymK, VExpr.hasConst, hNoWp vNameStringMkW "String" rfl (by decide),
      trNatLit_hasConst_false _ (hNoWp vNameNatZero "Nat" rfl (by decide))
        (hNoWp vNameNatSucc "Nat" rfl (by decide)), Bool.or_self]
  have hB0No : eB0K.hasConst (fun n => [vNameNativeBinWpW].contains n) = false := by
    simp only [eB0K, VExpr.hasConst, hNoWp vNameByteArrayMkW "ByteArray" rfl (by decide),
      trNatLit_hasConst_false _ (hNoWp vNameNatZero "Nat" rfl (by decide))
        (hNoWp vNameNatSucc "Nat" rfl (by decide)), Bool.or_self]
  have hB1No : eB1K.hasConst (fun n => [vNameNativeBinWpW].contains n) = false := by
    simp only [eB1K, VExpr.hasConst, hNoWp vNameByteArrayMkW "ByteArray" rfl (by decide),
      trNatLit_hasConst_false _ (hNoWp vNameNatZero "Nat" rfl (by decide))
        (hNoWp vNameNatSucc "Nat" rfl (by decide)), Bool.or_self]
  have hWorkNo : eWorkK.hasConst (fun n => [vNameNativeBinWpW].contains n) = false :=
    trNatLit_hasConst_false _ (hNoWp vNameNatZero "Nat" rfl (by decide))
      (hNoWp vNameNatSucc "Nat" rfl (by decide)) kissatWorkCap
  have hSymT13 : envKissat6.HasType 0 [] eSymK (.const vNameString []) := by
    simpa [VEnv.HasType, eSymK, VExpr.instL, VExpr.inst] using
      VEnv.IsDefEq.appDF (.constDF hStrMk6 rfl rfl (by simp) (by simp) .nil)
        (trNatLit_hasType13 hZ6 hS6 kissatSymNat)
  have hB0T13 : envKissat6.HasType 0 [] eB0K (.const vNameByteArrayW []) := by
    simpa [VEnv.HasType, eB0K, VExpr.instL, VExpr.inst] using
      VEnv.IsDefEq.appDF (.constDF hBAMk6 rfl rfl (by simp) (by simp) .nil)
        (trNatLit_hasType13 hZ6 hS6 kissatUnsatProgNat)
  have hB1T13 : envKissat6.HasType 0 [] eB1K (.const vNameByteArrayW []) := by
    simpa [VEnv.HasType, eB1K, VExpr.instL, VExpr.inst] using
      VEnv.IsDefEq.appDF (.constDF hBAMk6 rfl rfl (by simp) (by simp) .nil)
        (trNatLit_hasType13 hZ6 hS6 kissatFuelNat)
  have hWorkT13 : envKissat6.HasType 0 [] eWorkK (.const vNameUInt64W []) := by
    have hEqU : envKissat6.IsDefEq 0 [] (.const vNameNat []) (.const vNameUInt64W [])
        (.sort (.succ .zero)) := .symm (by
      simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using
        VEnv.IsDefEq.extra (env := envKissat6) (U := 0) (Γ := []) (ls := []) hU64Df6 rfl (by simp))
    exact .defeq hEqU (trNatLit_hasType13 hZ6 hS6 kissatWorkCap)
  have hSymTB6 : HasTypeB InBound7 budKissat6 envKissat6 0 (fun _ => 0) [] eSymK
      (.const vNameString []) := by
    simpa [HasTypeB, eSymK, VExpr.instL, VExpr.inst] using
      IsDefEqB.appDF (.constDF hStrMk6 rfl rfl (by simp) (by simp) .nil hOkStrMk6)
        (trNatLit_hasTypeB hZ6 hS6 hOkZ6 hOkS6 kissatSymNat)
  have hB0TB6 : HasTypeB InBound7 budKissat6 envKissat6 0 (fun _ => 0) [] eB0K
      (.const vNameByteArrayW []) := by
    simpa [HasTypeB, eB0K, VExpr.instL, VExpr.inst] using
      IsDefEqB.appDF (.constDF hBAMk6 rfl rfl (by simp) (by simp) .nil hOkBAMk6)
        (trNatLit_hasTypeB hZ6 hS6 hOkZ6 hOkS6 kissatUnsatProgNat)
  have hB1TB6 : HasTypeB InBound7 budKissat6 envKissat6 0 (fun _ => 0) [] eB1K
      (.const vNameByteArrayW []) := by
    simpa [HasTypeB, eB1K, VExpr.instL, VExpr.inst] using
      IsDefEqB.appDF (.constDF hBAMk6 rfl rfl (by simp) (by simp) .nil hOkBAMk6)
        (trNatLit_hasTypeB hZ6 hS6 hOkZ6 hOkS6 kissatFuelNat)
  have hWorkTB6 : HasTypeB InBound7 budKissat6 envKissat6 0 (fun _ => 0) [] eWorkK
      (.const vNameUInt64W []) := by
    have hEqU : IsDefEqB InBound7 budKissat6 envKissat6 0 (fun _ => 0) [] (.const vNameNat [])
        (.const vNameUInt64W []) (.sort (.succ .zero)) := .symm (by
      simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using
        IsDefEqB.extra (InBound := InBound7) (bud := budKissat6) (env := envKissat6) (U := 0)
          (v := fun _ => 0) (Γ := []) (ls := []) hU64Df6 rfl (by simp) hOkU64Df6)
    exact .defeq (by simp [VLevel.eval, InBound7]) hEqU
      (trNatLit_hasTypeB hZ6 hS6 hOkZ6 hOkS6 kissatWorkCap)
  have hWpWFB : InductWFB InBound7 budKissat6 envKissat6 vNativeBinWpDeclK (fun _ => True) :=
    vNativeBinWpDecl_wfb
      (fun nm hnm => envKissat6_fresh_of_root_wh (root_wp_wh _ _ _ _ nm hnm)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      hStr6 hBA6 hU64_6 hOkStr6 hOkBA6 hOkU64_6 hSymWf hB0Wf hB1Wf hWorkWf
      hSymNo hB0No hB1No hWorkNo hSymT13 hB0T13 hB1T13 hWorkT13 hSymTB6 hB0TB6 hB1TB6 hWorkTB6
  have hWF7 : WFStd3CastB7 budKissat7 budKissat7 envKissat7 ocKissat6 := by
    have hoc : (fun I np ni nf nrecs curIdx =>
        ocKissat6 I np ni nf nrecs curIdx ∨
          DeclOneCtorField (.induct vNativeBinWpDeclK) I np ni nf nrecs curIdx) = ocKissat6 := by
      funext I np ni nf nrecs curIdx
      exact propext ⟨fun h => h.elim id (fun ⟨_, _, hts, hcs, _, _, _, _, _, hlt, _⟩ => by
        simp [vNativeBinWpDeclK, vNativeBinWpDecl] at hts; subst hts; simp at hcs; subst hcs
        simp at hlt), Or.inl⟩
    exact hoc ▸ .decl hWF6 (.induct hWpWFB (vNativeBinWpDecl_respectsStdHooks _ _ _ _))
  -- Lift lookups/budgets to `envKissat7` / `budKissat7`:
  have hLe67 : envKissat6.LE envKissat7 := VInductDecl.le_addInduct hWpWFB.wf
  have hBud7Old : ∀ {nm : VName} {r : String} {us : List Nat},
      vNameRoot nm = some r.toUTF8.toList → r ≠ "NativeBinWp" →
      budKissat6.okConst nm us → budKissat7.okConst nm us := fun hrt hne h =>
    (addInductBudget_okConst_other_wh (not_mem_decl_of_root_wh hrt (root_wp_wh _ _ _ _) hne)).mpr h
  have hWp7 : envKissat7.constants vNameNativeBinWpW =
      some ⟨0, .forallE (.const vNameString []) (.forallE (.const vNameByteArrayW [])
        (.forallE (.const vNameByteArrayW [])
          (.forallE (.const vNameUInt64W []) (.sort .zero))))⟩ :=
    (addInduct_const_lookup hWpWFB.wf).1 0 (by simp [vNativeBinWpDeclK, vNativeBinWpDecl])
  have hWpC7 : envKissat7.constants vNameNativeBinWpCtorW =
      some ⟨0, .app (.app (.app (.app (.const vNameNativeBinWpW []) eSymK) eB0K) eB1K) eWorkK⟩ := by
    have h0 := (addInduct_const_lookup hWpWFB.wf).2.1 0
      (by simp [vNativeBinWpDeclK, vNativeBinWpDecl])
      0 (by simp [vNativeBinWpDeclK, vNativeBinWpDecl])
    change (vNativeBinWpDeclK.addInduct envKissat6).constants vNameNativeBinWpCtorW = _
    rw [show vNameNativeBinWpCtorW =
        ((vNativeBinWpDeclK.types[0]'(by simp [vNativeBinWpDeclK, vNativeBinWpDecl])).ctors[0]'(by
          simp [vNativeBinWpDeclK, vNativeBinWpDecl])).name from rfl, h0]
    rfl
  have hOkWp7 : budKissat7.okConst vNameNativeBinWpW [] := by
    dsimp only [budKissat7, addInductBudget]
    simp [VInductDecl.indNames, vNativeBinWpDeclK, vNativeBinWpDecl]
  have hOkWpC7 : budKissat7.okConst vNameNativeBinWpCtorW [] := by
    dsimp only [budKissat7, addInductBudget]
    simp [VInductDecl.indNames, vNativeBinWpDeclK, vNativeBinWpDecl]
  have hOkU64Df7 : budKissat7.okDefEq vUInt64DfW [] := by
    obtain ⟨ha, hb⟩ := const_lhs_not_in_induct_defeqs (df := vUInt64DfW) rfl vNativeBinWpDeclK
    dsimp only [budKissat7, addInductBudget]
    rw [ite_eq_right ha, ite_eq_right hb]; exact hOkU64Df6
  -- Step 8: `evalNativeBinRc` (`defn`)
  have hEvFresh : envKissat7.constants vNameEvalNativeBinRcW = none := by
    rw [envKissat7, vNativeBinWpDeclK, addInduct_lookup_not_mem_wh
      (not_mem_decl_of_root_wh (nm := vNameEvalNativeBinRcW) (ra := "evalNativeBinRc") rfl
        (root_wp_wh _ _ _ _) (by decide))]
    exact envKissat6_fresh_of_root_wh (r := "evalNativeBinRc") rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hEvHooks : RespectsStdHooks
      (.defn vNameEvalNativeBinRcW 0 vEvalNativeBinRcTy (vEvalNativeBinRcVal 20)) :=
    respectsStdHooks_of_root_w (r := "evalNativeBinRc")
      (fun nm hm => by simp [declDeclaredNames] at hm; subst hm; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hEvTB7 : HasTypeB InBound7 budKissat7 envKissat7 0 (fun _ => 0) []
      (vEvalNativeBinRcVal 20) vEvalNativeBinRcTy :=
    vEvalNativeBinRc_hasTypeB inBoundWf_le7
      (hLe67.1 _ _ hStr6) (hLe67.1 _ _ hBA6) (hLe67.1 _ _ hU64_6) (hLe67.2 _ hU64Df6) hOkU64Df7
      (hLe67.1 _ _ hZ6) (hLe67.1 _ _ hS6) hWp7
      (hBud7Old (r := "String") rfl (by decide) hOkStr6)
      (hBud7Old (r := "ByteArray") rfl (by decide) hOkBA6)
      (hBud7Old (r := "UInt64") rfl (by decide) hOkU64_6)
      (hBud7Old (r := "Nat") rfl (by decide) hOkZ6)
      (hBud7Old (r := "Nat") rfl (by decide) hOkS6) hOkWp7 20
  have hEvT8 : HasTypeCastB InBound8 budKissat7 envKissat7 ocKissat6 0 (fun _ => 0) []
      (vEvalNativeBinRcVal 20) vEvalNativeBinRcTy :=
    isDefEqB_to_castB (isDefEqB_mono_inBound_wh (fun _ => inBound7_to_inBound8) hEvTB7)
  have hEvTyH7 : vEvalNativeBinRcTy.hasConst
      (fun n => (envKissat7.constants n).isNone) = false := by
    simp [vEvalNativeBinRcTy, VExpr.hasConst, hLe67.1 _ _ hStr6, hLe67.1 _ _ hBA6,
      hLe67.1 _ _ hU64_6, hWp7]
  have hEvValH7 : (vEvalNativeBinRcVal 20).hasConst
      (fun n => (envKissat7.constants n).isNone) = false := by
    have hZ7 : (envKissat7.constants vNameNatZero).isNone = false := by rw [hLe67.1 _ _ hZ6]; rfl
    have hS7 : (envKissat7.constants vNameNatSucc).isNone = false := by rw [hLe67.1 _ _ hS6]; rfl
    simp [vEvalNativeBinRcVal, VExpr.hasConst, hLe67.1 _ _ hStr6, hLe67.1 _ _ hBA6,
      hLe67.1 _ _ hU64_6, hWp7,
      trNatLit_hasConst_false (fun n => (envKissat7.constants n).isNone) hZ7 hS7]
  have hWF8 : WFStd3CastB7 budKissat8 budKissat8 envKissat8 ocKissat6 := by
    have hstep : AddDeclCastB7 budKissat7 budKissat7 envKissat7 ocKissat6
        (.defn vNameEvalNativeBinRcW 0 vEvalNativeBinRcTy (vEvalNativeBinRcVal 20))
        budKissat8 budKissat8 envKissat8 :=
      .defn hEvFresh hEvHooks
        ⟨by simp [vEvalNativeBinRcTy, VExpr.LevelWF], by simp [vEvalNativeBinRcTy, VExpr.ClosedN]⟩
        ⟨by simp [vEvalNativeBinRcVal, VExpr.LevelWF, (trNatLit_wf 0 0 20).1],
         by simp [vEvalNativeBinRcVal, VExpr.ClosedN,
              VExpr.closedN_mono (Nat.zero_le 5) (trNatLit_wf 0 0 20).2]⟩
        hEvTyH7 hEvValH7
        rfl (fun _ _ h => h)
        (fun c us hc hok => by
          dsimp only [budKissat8, budAddDefn] at hok; rw [ite_eq_right hc] at hok; exact hok)
        (fun df us hd hok => by
          change df ≠ vEvalNativeBinRcDfK at hd
          dsimp only [budKissat8, budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
        (fun df us hd hok => by
          change df ≠ vEvalNativeBinRcDfK at hd
          dsimp only [budKissat8, budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
        (fun us hl _ => by
          have hn := List.eq_nil_of_length_eq_zero hl; subst hn; exact hEvT8)
        (fun us hl _ => by
          have hn := List.eq_nil_of_length_eq_zero hl; subst hn; exact hEvTB7)
    have hoc : (fun I np ni nf nrecs curIdx =>
        ocKissat6 I np ni nf nrecs curIdx ∨
          DeclOneCtorField (.defn vNameEvalNativeBinRcW 0 vEvalNativeBinRcTy
            (vEvalNativeBinRcVal 20)) I np ni nf nrecs curIdx) = ocKissat6 := by
      funext _ _ _ _ _ _; simp [DeclOneCtorField]
    exact hoc ▸ .decl hWF7 hstep
  -- Step 9: `bvSolveRc` (`defn`)
  have hLe78 : envKissat7.LE envKissat8 :=
    Spec.VEnv.le_trans (Spec.VEnv.le_addConstRaw hEvFresh) (Spec.VEnv.le_addDefEq _ _)
  have hBud78 : budKissat7.LE budKissat8 :=
    ⟨fun c us h => by
       dsimp only [budKissat8, budAddDefn]; split; exact trivial; exact h,
     fun df us h => by
       dsimp only [budKissat8, budAddDefn]; split; exact trivial; exact h⟩
  have hBvFresh : envKissat8.constants vNameBvSolveRcW = none := by
    have hne8 : vNameBvSolveRcW ≠ vNameEvalNativeBinRcW :=
      vName_ne_of_root_w (ra := "bvSolveRc") (rb := "evalNativeBinRc") rfl rfl (by decide)
    simp only [envKissat8, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne8, ↓reduceIte]
    rw [envKissat7, vNativeBinWpDeclK, addInduct_lookup_not_mem_wh
      (not_mem_decl_of_root_wh (nm := vNameBvSolveRcW) (ra := "bvSolveRc") rfl
        (root_wp_wh _ _ _ _) (by decide))]
    exact envKissat6_fresh_of_root_wh (r := "bvSolveRc") rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hBvHooks : RespectsStdHooks (.defn vNameBvSolveRcW 0 (vBvSolveRcTy eSymK)
      (vBvSolveRcVal eSymK)) :=
    respectsStdHooks_of_root_w (r := "bvSolveRc")
      (fun nm hm => by simp [declDeclaredNames] at hm; subst hm; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hEv8 : envKissat8.constants vNameEvalNativeBinRcW = some ⟨0, vEvalNativeBinRcTy⟩ := by
    simp [envKissat8, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw]
  have hOkEv8 : budKissat8.okConst vNameEvalNativeBinRcW [] := by simp [budKissat8, budAddDefn]
  have hSymTB8 : HasTypeB InBound7 budKissat8 envKissat8 0 (fun _ => 0) [] eSymK
      (.const vNameString []) := by
    simpa [HasTypeB, eSymK, VExpr.instL, VExpr.inst] using
      IsDefEqB.appDF (.constDF (hLe78.1 _ _ (hLe67.1 _ _ hStrMk6)) rfl rfl (by simp) (by simp)
        .nil (hBud78.1 _ _ (hBud7Old (r := "String") rfl (by decide) hOkStrMk6)))
        (trNatLit_hasTypeB (hLe78.1 _ _ (hLe67.1 _ _ hZ6)) (hLe78.1 _ _ (hLe67.1 _ _ hS6))
          (hBud78.1 _ _ (hBud7Old (r := "Nat") rfl (by decide) hOkZ6))
          (hBud78.1 _ _ (hBud7Old (r := "Nat") rfl (by decide) hOkS6)) kissatSymNat)
  have hBvTB8 : HasTypeB InBound7 budKissat8 envKissat8 0 (fun _ => 0) []
      (vBvSolveRcVal eSymK) (vBvSolveRcTy eSymK) :=
    vBvSolveRc_hasTypeB inBoundWf_le7 hWF8.closed
      (hLe78.1 _ _ (hLe67.1 _ _ hBA6)) (hLe78.1 _ _ (hLe67.1 _ _ hU64_6))
      (hLe78.1 _ _ hWp7) hEv8
      (hBud78.1 _ _ (hBud7Old (r := "ByteArray") rfl (by decide) hOkBA6))
      (hBud78.1 _ _ (hBud7Old (r := "UInt64") rfl (by decide) hOkU64_6))
      (hBud78.1 _ _ hOkWp7) hOkEv8 hSymWf hSymTB8
  have hBvT8 : HasTypeCastB InBound8 budKissat8 envKissat8 ocKissat6 0 (fun _ => 0) []
      (vBvSolveRcVal eSymK) (vBvSolveRcTy eSymK) :=
    isDefEqB_to_castB (isDefEqB_mono_inBound_wh (fun _ => inBound7_to_inBound8) hBvTB8)
  have hSymCl : ∀ k, eSymK.ClosedN k := fun k => VExpr.closedN_mono (Nat.zero_le k) hSymWf.2
  have hSymHas8 : eSymK.hasConst (fun n => (envKissat8.constants n).isNone) = false := by
    have hZ8 : (envKissat8.constants vNameNatZero).isNone = false := by
      rw [hLe78.1 _ _ (hLe67.1 _ _ hZ6)]; rfl
    have hS8 : (envKissat8.constants vNameNatSucc).isNone = false := by
      rw [hLe78.1 _ _ (hLe67.1 _ _ hS6)]; rfl
    simp [eSymK, VExpr.hasConst, hLe78.1 _ _ (hLe67.1 _ _ hStrMk6),
      trNatLit_hasConst_false (fun n => (envKissat8.constants n).isNone) hZ8 hS8]
  have hBvTyH8 : (vBvSolveRcTy eSymK).hasConst
      (fun n => (envKissat8.constants n).isNone) = false := by
    simp [vBvSolveRcTy, VExpr.hasConst, hLe78.1 _ _ (hLe67.1 _ _ hBA6),
      hLe78.1 _ _ (hLe67.1 _ _ hU64_6), hLe78.1 _ _ hWp7, hSymHas8]
  have hBvValH8 : (vBvSolveRcVal eSymK).hasConst
      (fun n => (envKissat8.constants n).isNone) = false := by
    simp [vBvSolveRcVal, VExpr.hasConst, hLe78.1 _ _ (hLe67.1 _ _ hBA6),
      hLe78.1 _ _ (hLe67.1 _ _ hU64_6), hLe78.1 _ _ hWp7, hEv8, hSymHas8]
  have hWF9 : WFStd3CastB7 budKissat9 budKissat9 envKissat9 ocKissat6 := by
    have hstep : AddDeclCastB7 budKissat8 budKissat8 envKissat8 ocKissat6
        (.defn vNameBvSolveRcW 0 (vBvSolveRcTy eSymK) (vBvSolveRcVal eSymK))
        budKissat9 budKissat9 envKissat9 :=
      .defn hBvFresh hBvHooks
        ⟨by simp [vBvSolveRcTy, VExpr.LevelWF, hSymWf.1],
         by simp [vBvSolveRcTy, VExpr.ClosedN, hSymCl]⟩
        ⟨by simp [vBvSolveRcVal, VExpr.LevelWF, hSymWf.1],
         by simp [vBvSolveRcVal, VExpr.ClosedN, hSymCl]⟩
        hBvTyH8 hBvValH8
        rfl (fun _ _ h => h)
        (fun c us hc hok => by
          dsimp only [budKissat9, budAddDefn] at hok; rw [ite_eq_right hc] at hok; exact hok)
        (fun df us hd hok => by
          change df ≠ vBvSolveRcDfK at hd
          dsimp only [budKissat9, budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
        (fun df us hd hok => by
          change df ≠ vBvSolveRcDfK at hd
          dsimp only [budKissat9, budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
        (fun us hl _ => by
          have hn := List.eq_nil_of_length_eq_zero hl; subst hn; exact hBvT8)
        (fun us hl _ => by
          have hn := List.eq_nil_of_length_eq_zero hl; subst hn; exact hBvTB8)
    have hoc : (fun I np ni nf nrecs curIdx =>
        ocKissat6 I np ni nf nrecs curIdx ∨
          DeclOneCtorField (.defn vNameBvSolveRcW 0 (vBvSolveRcTy eSymK)
            (vBvSolveRcVal eSymK)) I np ni nf nrecs curIdx) = ocKissat6 := by
      funext _ _ _ _ _ _; simp [DeclOneCtorField]
    exact hoc ▸ .decl hWF8 hstep
  -- Step 10: `kissat_unsat_ok` (`thm`!)
  have hLe89 : envKissat8.LE envKissat9 :=
    Spec.VEnv.le_trans (Spec.VEnv.le_addConstRaw hBvFresh) (Spec.VEnv.le_addDefEq _ _)
  have hBud89 : budKissat8.LE budKissat9 :=
    ⟨fun c us h => by dsimp only [budKissat9, budAddDefn]; split; exact trivial; exact h,
     fun df us h => by dsimp only [budKissat9, budAddDefn]; split; exact trivial; exact h⟩
  have hLe69 : envKissat6.LE envKissat9 := Spec.VEnv.le_trans hLe67 (Spec.VEnv.le_trans hLe78 hLe89)
  have hLe79 : envKissat7.LE envKissat9 := Spec.VEnv.le_trans hLe78 hLe89
  have hBud79 : budKissat7.LE budKissat9 :=
    ⟨fun c us h => hBud89.1 c us (hBud78.1 c us h),
     fun df us h => hBud89.2 df us (hBud78.2 df us h)⟩
  have hOkFresh : envKissat9.constants vNameKissatUnsatOkW = none := by
    have hne9 : vNameKissatUnsatOkW ≠ vNameBvSolveRcW :=
      vName_ne_of_root_w (ra := "kissat_unsat_ok") (rb := "bvSolveRc") rfl rfl (by decide)
    have hne8 : vNameKissatUnsatOkW ≠ vNameEvalNativeBinRcW :=
      vName_ne_of_root_w (ra := "kissat_unsat_ok") (rb := "evalNativeBinRc") rfl rfl (by decide)
    simp only [envKissat9, envKissat8, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne9, hne8,
      ↓reduceIte]
    rw [envKissat7, vNativeBinWpDeclK, addInduct_lookup_not_mem_wh
      (not_mem_decl_of_root_wh (nm := vNameKissatUnsatOkW) (ra := "kissat_unsat_ok") rfl
        (root_wp_wh _ _ _ _) (by decide))]
    exact envKissat6_fresh_of_root_wh (r := "kissat_unsat_ok") rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hOkHooks : RespectsStdHooks (.thm vNameKissatUnsatOkW 0
      (vKissatUnsatOkTy eSymK eB0K eB1K eWorkK 20) (vKissatUnsatOkVal 20)) :=
    respectsStdHooks_of_root_w (r := "kissat_unsat_ok")
      (fun nm hm => by simp [declDeclaredNames] at hm; subst hm; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hBud69 : ∀ {nm : VName} {r : String} {us : List Nat},
      vNameRoot nm = some r.toUTF8.toList → r ≠ "NativeBinWp" →
      budKissat6.okConst nm us → budKissat9.okConst nm us := fun hrt hne h =>
    hBud79.1 _ _ (hBud7Old hrt hne h)
  have hSymT9 : HasTypeCastB InBound8 budKissat9 envKissat9 ocKissat6 0 (fun _ => 0) [] eSymK
      (.const vNameString []) :=
    isDefEqB_to_castB (isDefEqB_mono_inBound_wh (fun _ => inBound7_to_inBound8)
      (hSymTB8.mono_env hBud89 hLe89))
  have hB0T9 : HasTypeCastB InBound8 budKissat9 envKissat9 ocKissat6 0 (fun _ => 0) [] eB0K
      (.const vNameByteArrayW []) := by
    have h0 : HasTypeB InBound7 budKissat9 envKissat9 0 (fun _ => 0) [] eB0K
        (.const vNameByteArrayW []) := by
      simpa [HasTypeB, eB0K, VExpr.instL, VExpr.inst] using
        IsDefEqB.appDF (.constDF (hLe69.1 _ _ hBAMk6) rfl rfl (by simp) (by simp) .nil
          (hBud69 (r := "ByteArray") rfl (by decide) hOkBAMk6))
          (trNatLit_hasTypeB (hLe69.1 _ _ hZ6) (hLe69.1 _ _ hS6)
            (hBud69 (r := "Nat") rfl (by decide) hOkZ6)
            (hBud69 (r := "Nat") rfl (by decide) hOkS6) kissatUnsatProgNat)
    exact isDefEqB_to_castB (isDefEqB_mono_inBound_wh (fun _ => inBound7_to_inBound8) h0)
  have hB1T9 : HasTypeCastB InBound8 budKissat9 envKissat9 ocKissat6 0 (fun _ => 0) [] eB1K
      (.const vNameByteArrayW []) := by
    have h0 : HasTypeB InBound7 budKissat9 envKissat9 0 (fun _ => 0) [] eB1K
        (.const vNameByteArrayW []) := by
      simpa [HasTypeB, eB1K, VExpr.instL, VExpr.inst] using
        IsDefEqB.appDF (.constDF (hLe69.1 _ _ hBAMk6) rfl rfl (by simp) (by simp) .nil
          (hBud69 (r := "ByteArray") rfl (by decide) hOkBAMk6))
          (trNatLit_hasTypeB (hLe69.1 _ _ hZ6) (hLe69.1 _ _ hS6)
            (hBud69 (r := "Nat") rfl (by decide) hOkZ6)
            (hBud69 (r := "Nat") rfl (by decide) hOkS6) kissatFuelNat)
    exact isDefEqB_to_castB (isDefEqB_mono_inBound_wh (fun _ => inBound7_to_inBound8) h0)
  have hWorkT9 : HasTypeCastB InBound8 budKissat9 envKissat9 ocKissat6 0 (fun _ => 0) [] eWorkK
      (.const vNameUInt64W []) := by
    have hEqU : IsDefEqCastB InBound8 budKissat9 envKissat9 ocKissat6 0 (fun _ => 0) []
        (.const vNameNat []) (.const vNameUInt64W []) (.sort (.succ .zero)) := .symm (by
      simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using
        IsDefEqCastB.extra (InBound := InBound8) (bud := budKissat9) (env := envKissat9)
          (oneCtor := ocKissat6) (U := 0) (v := fun _ => 0) (Γ := []) (ls := [])
          (hLe69.2 _ hU64Df6) rfl (by simp) (hBud79.2 _ _ hOkU64Df7))
    exact .defeq (show InBound8 (VLevel.eval (fun _ => 0) (.succ .zero)) from by show 1 ≤ 8; omega)
      hEqU (isDefEqB_to_castB (trNatLit_hasTypeB (hLe69.1 _ _ hZ6)
      (hLe69.1 _ _ hS6) (hBud69 (r := "Nat") rfl (by decide) hOkZ6)
      (hBud69 (r := "Nat") rfl (by decide) hOkS6) kissatWorkCap))
  have hEvDf9 : envKissat9.defeqs vEvalNativeBinRcDfK := hLe89.2 _ (Or.inr rfl)
  have hOkEvDf9 : budKissat9.okDefEq vEvalNativeBinRcDfK [] :=
    hBud89.2 _ _ (by simp [budKissat8, budAddDefn])
  have hThmT9 : HasTypeCastB InBound8 budKissat9 envKissat9 ocKissat6 0 (fun _ => 0) []
      (vKissatUnsatOkVal 20) (vKissatUnsatOkTy eSymK eB0K eB1K eWorkK 20) :=
    vKissatUnsatOk_hasTypeCastB inBoundWf_le8 hWF9.closed hWF9.curIdx_lt
      (hLe69.1 _ _ hStr6) (hLe69.1 _ _ hBA6) (hLe69.1 _ _ hU64_6) (hLe69.2 _ hU64Df6)
      (hBud79.2 _ _ hOkU64Df7) (hLe69.1 _ _ hZ6) (hLe69.1 _ _ hS6) (hLe69.1 _ _ hEq6)
      (hLe69.1 _ _ hEqR6) (hLe79.1 _ _ hWp7) (hLe79.1 _ _ hWpC7)
      (hBud69 (r := "String") rfl (by decide) hOkStr6)
      (hBud69 (r := "ByteArray") rfl (by decide) hOkBA6)
      (hBud69 (r := "UInt64") rfl (by decide) hOkU64_6)
      (hBud69 (r := "Nat") rfl (by decide) hOkZ6)
      (hBud69 (r := "Nat") rfl (by decide) hOkS6)
      (hBud69 (r := "Eq") rfl (by decide) hOkEq6)
      (hBud69 (r := "Eq") rfl (by decide) hOkEqR6)
      (hBud79.1 _ _ hOkWp7) (hBud79.1 _ _ hOkWpC7)
      hEvDf9 hOkEvDf9 hSymWf hB0Wf hB1Wf hWorkWf hSymT9 hB0T9 hB1T9 hWorkT9
  have hZ9 : (envKissat9.constants vNameNatZero).isNone = false := by rw [hLe69.1 _ _ hZ6]; rfl
  have hS9 : (envKissat9.constants vNameNatSucc).isNone = false := by rw [hLe69.1 _ _ hS6]; rfl
  have hB0Has9 : eB0K.hasConst (fun n => (envKissat9.constants n).isNone) = false := by
    simp [eB0K, VExpr.hasConst, hLe69.1 _ _ hBAMk6,
      trNatLit_hasConst_false (fun n => (envKissat9.constants n).isNone) hZ9 hS9]
  have hB1Has9 : eB1K.hasConst (fun n => (envKissat9.constants n).isNone) = false := by
    simp [eB1K, VExpr.hasConst, hLe69.1 _ _ hBAMk6,
      trNatLit_hasConst_false (fun n => (envKissat9.constants n).isNone) hZ9 hS9]
  have hWorkHas9 : eWorkK.hasConst (fun n => (envKissat9.constants n).isNone) = false :=
    trNatLit_hasConst_false (fun n => (envKissat9.constants n).isNone) hZ9 hS9 kissatWorkCap
  have hSymHas9 : eSymK.hasConst (fun n => (envKissat9.constants n).isNone) = false := by
    simp [eSymK, VExpr.hasConst, hLe69.1 _ _ hStrMk6,
      trNatLit_hasConst_false (fun n => (envKissat9.constants n).isNone) hZ9 hS9]
  have hOkTyH9 : (vKissatUnsatOkTy eSymK eB0K eB1K eWorkK 20).hasConst
      (fun n => (envKissat9.constants n).isNone) = false := by
    simp [vKissatUnsatOkTy, VExpr.hasConst, hLe69.1 _ _ hEq6, hLe69.1 _ _ hU64_6,
      hLe89.1 _ _ hEv8, hLe79.1 _ _ hWpC7, hSymHas9, hB0Has9, hB1Has9, hWorkHas9,
      trNatLit_hasConst_false (fun n => (envKissat9.constants n).isNone) hZ9 hS9]
  have hWF10 : WFStd3CastB7 budKissat10 budKissat10 envKissat10 ocKissat6 := by
    have hstep : AddDeclCastB7 budKissat9 budKissat9 envKissat9 ocKissat6
        (.thm vNameKissatUnsatOkW 0 (vKissatUnsatOkTy eSymK eB0K eB1K eWorkK 20)
          (vKissatUnsatOkVal 20)) budKissat10 budKissat10 envKissat10 :=
      .thm hOkFresh hOkHooks
        ⟨by simp [vKissatUnsatOkTy, VExpr.LevelWF, VLevel.WF, hSymWf.1, hB0Wf.1, hB1Wf.1,
              hWorkWf.1, (trNatLit_wf 0 0 20).1],
         by simp [vKissatUnsatOkTy, VExpr.ClosedN, hSymWf.2, hB0Wf.2, hB1Wf.2, hWorkWf.2,
              (trNatLit_wf 0 0 20).2]⟩
        ⟨by simp [vKissatUnsatOkVal, VExpr.LevelWF, VLevel.WF, (trNatLit_wf 0 0 20).1],
         by simp [vKissatUnsatOkVal, VExpr.ClosedN, (trNatLit_wf 0 0 20).2]⟩
        hOkTyH9
        (by simp [vKissatUnsatOkVal, VExpr.hasConst, hLe69.1 _ _ hEqR6, hLe69.1 _ _ hU64_6,
          trNatLit_hasConst_false (fun n => (envKissat9.constants n).isNone) hZ9 hS9])
        rfl (fun _ _ h => h)
        (fun c us hc hok => by
          dsimp only [budKissat10, budAddConst] at hok; rw [ite_eq_right hc] at hok; exact hok)
        (fun _ _ h => h) (fun _ _ h => h)
        (fun us hl _ => by
          have hn := List.eq_nil_of_length_eq_zero hl; subst hn; exact hThmT9)
    have hoc : (fun I np ni nf nrecs curIdx =>
        ocKissat6 I np ni nf nrecs curIdx ∨
          DeclOneCtorField (.thm vNameKissatUnsatOkW 0
            (vKissatUnsatOkTy eSymK eB0K eB1K eWorkK 20) (vKissatUnsatOkVal 20))
            I np ni nf nrecs curIdx) = ocKissat6 := by
      funext _ _ _ _ _ _; simp [DeclOneCtorField]
    exact hoc ▸ .decl hWF9 hstep
  have hLe910 : envKissat9.LE envKissat10 := Spec.VEnv.le_addConstRaw hOkFresh
  exact ⟨hWF7, hWF8, hWF9, hWF10, hWpWFB, hLe910.1 _ _ (hLe69.1 _ _ hF6),
    by simp [envKissat10, Spec.VEnv.addConstRaw], by simp [budKissat10, budAddConst],
    ⟨hEvFresh, hEvTyH7, hEvValH7, hEvT8⟩, ⟨hBvFresh, hBvTyH8, hBvValH8, hBvT8⟩,
    ⟨hOkFresh, hOkTyH9, hThmT9⟩⟩

private theorem nonRec1Field_inductWFB_w
    {env0 : Spec.VEnv} {bud0 : VBudget} {nm cnm : VName} {r : String}
    (hnr : r ≠ "Nat") (hr1 : vNameRoot nm = some r.toUTF8.toList)
    (hr2 : vNameRoot cnm = some r.toUTF8.toList)
    (hne1 : nm ≠ cnm) (hne2 : nm ≠ nm.mkRec) (hne3 : cnm ≠ nm.mkRec)
    (hN : env0.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩)
    (hOkN : bud0.okConst vNameNat [])
    (hf1 : env0.constants nm = none) (hf2 : env0.constants cnm = none)
    (hf3 : env0.constants nm.mkRec = none) :
    InductWFB InBound7 bud0 env0
      { uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
        types := [{ name := nm, indices := []
                    ctors := [{ name := cnm, fields := [.const vNameNat []],
                                fieldSorts := [.succ .zero], indices := [] }] }] }
      (fun _ => True) := by
  let d0 : VInductDecl :=
    { uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
      types := [{ name := nm, indices := []
                  ctors := [{ name := cnm, fields := [.const vNameNat []],
                              fieldSorts := [.succ .zero], indices := [] }] }] }
  have hNS : vNameNat ≠ nm := vName_ne_of_root_w (ra := "Nat") (rb := r) rfl hr1 hnr.symm
  have hwf0 : d0.WF env0 :=
    { nonempty := by simp [d0]
    , level_wf := trivial
    , names_nodup := by
        simp only [VInductDecl.allDeclaredNames, d0, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
          List.nodup_nil, and_true]
        exact ⟨⟨hne1, hne2⟩, hne3⟩
    , names_fresh := fun x hx => by
        simp only [VInductDecl.allDeclaredNames, d0, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact hf1
        · exact hf2
        · exact hf3
    , params_wf := .nil
    , indices_wf := fun it hit => by simp [d0] at hit; subst hit; exact .nil
    , ctors_wf := fun it hit c hc => by
        simp only [d0, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        refine ⟨.cons trivial (Or.inl fun _ => Nat.le_refl _) ?_ ?_ .nil,
          (fun _ h => by cases h), .nil⟩
        · have hNI : (d0.addIndTypes env0).constants vNameNat =
              some ⟨0, .sort (.succ .zero)⟩ := by
            simp [VInductDecl.addIndTypes, d0, Spec.VEnv.addConstRaw, hNS, hN]
          exact .constDF hNI rfl rfl (by simp) (by simp) .nil
        · left; simp [VInductDecl.hasIndOcc, VInductDecl.indNames, d0, VExpr.hasConst, hNS]
    , largeElim_iff := ⟨fun _ => Or.inl (fun _ => Nat.zero_lt_succ 0), fun _ => rfl⟩
    , isK_iff := ⟨(fun h => by cases h),
        fun ⟨hz, _⟩ => absurd (hz (fun _ => 0)) (by simp [d0, VLevel.eval])⟩
    , synth_closed := by
        apply VInductDecl.synthClosed_of_bool
        simp [VInductDecl.synthClosedBool, VInductDecl.indTypeExpr, VInductDecl.ctorTypeExpr,
          VInductDecl.recTypeExpr, VInductDecl.allDefEqs, VInductDecl.iotaDefEqs,
          VInductDecl.iotaDefEqs.go, VInductDecl.mkIotaDefEq, VInductDecl.mkRecCall,
          VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.motiveTele,
          VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.minorBase,
          VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.recUvars,
          VInductDecl.elimLevel, VInductDecl.isRec, VInductDecl.isNonRecStruct,
          VInductDecl.isUnitStruct, VInductDecl.kDefEq?, VInductDecl.structEtaDefEq?,
          VInductDecl.unitEqDefEq?, VInductDecl.projRedDefEqs, mkStructProjs, mkStructProj,
          VInductDecl.hasIndOcc, VInductDecl.indNames, VInductDecl.shiftRec,
          VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams,
          VInductDecl.ihBase, VExpr.hasConst, VExpr.wfBool, VExpr.levelWFBool, VExpr.closedNBool,
          VLevel.wfBool, VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN,
          VExpr.instL, VExpr.instList, VLevel.params, VLevel.inst, d0, hNS] }
  refine ⟨hwf0, fun us hl _ => ?_⟩
  have hn := List.eq_nil_of_length_eq_zero hl; subst hn
  refine ⟨by simp [VLevel.eval, InBound7], .nil,
    fun it hit => by simp at hit; subst hit; exact .nil, fun it hit c hc => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
  refine ⟨.cons trivial (Or.inl fun _ => Nat.le_refl _) (by simp [VLevel.eval, InBound7])
    ?_ ?_ .nil, .nil⟩
  · have hNI : (d0.addIndTypes env0).constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := by
      simp [VInductDecl.addIndTypes, d0, Spec.VEnv.addConstRaw, hNS, hN]
    have hOkNI : (addIndTypesBudget bud0 d0 (fun _ => True)).okConst vNameNat [] := by
      dsimp only [addIndTypesBudget, VInductDecl.indNames, d0]
      simp [hNS, hOkN]
    exact .constDF hNI rfl rfl (by simp) (by simp) .nil hOkNI
  · left; simp [VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst, hNS]

/-- Helper certificate building the 6-declaration `DepthModel` + `DOneCtorProjSem` +
`DStructDepth0` (`String`, `ByteArray`) + `Nat` iota defeqs on `envKissat6`. -/
private theorem envKissat6_model_w :
    ∃ M6 : VName → List Nat → boundedHierarchy8.Val,
      DEnvModel boundedHierarchy8 budKissat6 envKissat6 M6 ∧
      DOneCtorProjSem boundedHierarchy8 M6 ocKissat6 ∧
      DStructDepth0 boundedHierarchy8 M6 vNameString ∧
      DStructDepth0 boundedHierarchy8 M6 vNameByteArrayW ∧
      envKissat6.constants vNameString.mkRec ≠ none ∧
      envKissat6.constants vNameByteArrayW.mkRec ≠ none ∧
      (∀ df ∈ vNatDecl.iotaDefEqs, envKissat6.defeqs df ∧ budKissat6.okDefEq df [2]) := by
  -- Step 1..6: build `M6` with explicit `DStructDepth0` on `String` AND `ByteArray`!
  have hM0 : DEnvModel boundedHierarchy8 VBudget.empty Spec.VEnv.empty
      (fun _ _ => dDefault boundedHierarchy8) := dEnvModel_empty boundedHierarchy8 VBudget.empty
  have hFalseWf : vFalseDecl.WF Spec.VEnv.empty :=
    { nonempty := vFalseDecl_wf.nonempty, level_wf := vFalseDecl_wf.level_wf
    , names_nodup := vFalseDecl_wf.names_nodup, names_fresh := fun _ _ => rfl
    , params_wf := .nil
    , indices_wf := fun it hit => (by simp [vFalseDecl] at hit; subst hit; exact .nil)
    , ctors_wf := fun it hit c hc => (by simp [vFalseDecl] at hit; subst hit; cases hc)
    , largeElim_iff := vFalseDecl_wf.largeElim_iff, isK_iff := vFalseDecl_wf.isK_iff
    , synth_closed := vFalseDecl_wf.synth_closed }
  obtain ⟨M1, hD1, _⟩ := dEnvModel_addFalse_dp boundedHierarchy8 envUsesOnlyDeclared_empty hM0
    hFalseWf (okInd := fun _ => True) (InBoundInd := InBound7)
  have hUses1 : EnvUsesOnlyDeclared envKissat1 := by
    have h1 : WFStd3CastB7 budKissat1 budKissat1 envKissat1 (fun _ _ _ _ _ _ => False) := by
      have hoc : (fun I np ni nf nrecs curIdx =>
          False ∨ DeclOneCtorField (.induct vFalseDecl) I np ni nf nrecs curIdx) =
          (fun _ _ _ _ _ _ => False) := by
        funext _ _ _ _ _ _; simp only [false_or, eq_iff_iff, iff_false]
        rintro ⟨_, _, hts, hcs, _⟩; simp [vFalseDecl] at hts; subst hts; simp at hcs
      exact hoc ▸ .decl (.empty rfl (fun _ _ h => h))
        (.induct (vFalseDecl_inductWFB_gen_w inBoundWf_le7 hFalseWf) respectsStdHooks_false_w)
    exact h1.usesOnlyDeclared
  have hNatFresh1 : envKissat1.constants vNameNat = none ∧
      envKissat1.constants vNameNatZero = none ∧ envKissat1.constants vNameNatSucc = none ∧
      envKissat1.constants vNameNat.mkRec = none := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact addInduct_lookup_not_mem_wh
      (not_mem_decl_of_root_wh (ra := "Nat") rfl root_false_wh (by decide))
  obtain ⟨M2, hD2_8, _⟩ := dEnvModel_addNat boundedHierarchy8 hUses1 hD1
    hNatFresh1.1 hNatFresh1.2.1 hNatFresh1.2.2.1 hNatFresh1.2.2.2 (okInd := fun _ => True)
  have hD2 : DEnvModel boundedHierarchy8 budKissat2 envKissat2 M2 :=
    dEnvModel_mono_bud boundedHierarchy8
      (fun c us h => by
        dsimp only [budKissat2, addInductBudget] at h ⊢
        split at h
        · next h1 => rw [ite_eq_left h1]; exact h
        · next h1 =>
          rw [ite_eq_right h1]; split at h
          · next h2 => rw [ite_eq_left h2]; exact ⟨h.1, inBound7_to_inBound8 h.2⟩
          · next h2 => rw [ite_eq_right h2]; exact h)
      (fun df us h => by
        dsimp only [budKissat2, addInductBudget] at h ⊢
        split at h
        · next h1 => rw [ite_eq_left h1]; exact ⟨h.1, inBound7_to_inBound8 h.2⟩
        · next h1 => rw [ite_eq_right h1]; exact h)
      hD2_8
  have hNatWf1 : vNatDecl.WF envKissat1 :=
    { nonempty := vNatDecl_wf.nonempty, level_wf := vNatDecl_wf.level_wf
    , names_nodup := vNatDecl_wf.names_nodup
    , names_fresh := fun nm hnm =>
        addInduct_lookup_not_mem_wh
          (not_mem_decl_of_root_wh (root_nat_wh nm hnm) root_false_wh (by decide))
    , params_wf := .nil
    , indices_wf := fun it hit => (by simp [vNatDecl] at hit; subst hit; exact .nil)
    , ctors_wf := fun it hit c hc => (by
        simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact ⟨.nil, (fun _ h => by cases h), .nil⟩
        · refine ⟨.cons trivial (Or.inl fun _ => Nat.le_refl _) ?_ ?_ .nil,
            (fun _ h => by cases h), .nil⟩
          · have hNatT : (vNatDecl.addIndTypes envKissat1).constants vNameNat =
                some ⟨0, .sort (.succ .zero)⟩ := by
              simp [VInductDecl.addIndTypes, Spec.VEnv.addConstRaw, VInductDecl.indTypeExpr,
                VExpr.foralls, vNatDecl]
            exact .constDF hNatT rfl rfl (by simp) (by simp) .nil
          · right; simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
              VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
              VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.getAppFn,
              VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vNatDecl])
    , largeElim_iff := vNatDecl_wf.largeElim_iff, isK_iff := vNatDecl_wf.isK_iff
    , synth_closed := vNatDecl_wf.synth_closed }
  have hWF2 : WFStd3CastB7 budKissat2 budKissat2 envKissat2 (fun _ _ _ _ _ _ => False) := by
    have hWF1 : WFStd3CastB7 budKissat1 budKissat1 envKissat1 (fun _ _ _ _ _ _ => False) := by
      have hoc : (fun I np ni nf nrecs curIdx =>
          False ∨ DeclOneCtorField (.induct vFalseDecl) I np ni nf nrecs curIdx) =
          (fun _ _ _ _ _ _ => False) := by
        funext _ _ _ _ _ _; simp only [false_or, eq_iff_iff, iff_false]
        rintro ⟨_, _, hts, hcs, _⟩; simp [vFalseDecl] at hts; subst hts; simp at hcs
      exact hoc ▸ .decl (.empty rfl (fun _ _ h => h))
        (.induct (vFalseDecl_inductWFB_gen_w inBoundWf_le7 hFalseWf) respectsStdHooks_false_w)
    have hoc : (fun I np ni nf nrecs curIdx =>
        False ∨ DeclOneCtorField (.induct vNatDecl) I np ni nf nrecs curIdx) =
        (fun _ _ _ _ _ _ => False) := by
      funext _ _ _ _ _ _; simp only [false_or, eq_iff_iff, iff_false]
      rintro ⟨_, _, hts, hcs, _⟩; simp [vNatDecl] at hts; subst hts; simp at hcs
    exact hoc ▸ .decl hWF1 (.induct (vNatDecl_inductWFB_gen_w inBoundWf_le7 hNatWf1)
      respectsStdHooks_nat_w)
  have hNatIn2 : envKissat2.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ :=
    (addInduct_const_lookup hNatWf1).1 0 (by decide)
  have hOkNat2 : budKissat2.okConst vNameNat [] := by
    simp [budKissat2, addInductBudget, VInductDecl.indNames, vNatDecl]
  have hStrFresh2 : envKissat2.constants vNameString = none ∧
      envKissat2.constants vNameStringMkW = none ∧
      envKissat2.constants vNameString.mkRec = none := by
    refine ⟨?_, ?_, ?_⟩ <;> (
      rw [envKissat2, addInduct_lookup_not_mem_wh
        (not_mem_decl_of_root_wh (ra := "String") rfl root_nat_wh (by decide))]
      exact addInduct_lookup_not_mem_wh
        (not_mem_decl_of_root_wh (ra := "String") rfl root_false_wh (by decide)))
  obtain ⟨M3, hD3, h1c3_0, hDepthStr3, hag23⟩ :=
    dEnvModel_addInduct_nonRec1FieldType_depth0 boundedHierarchy8 (I := vNameString)
      (C := vNameStringMkW) (F := .const vNameNat []) hWF2.usesOnlyDeclared hD2
      (dOneCtorProjSem_false boundedHierarchy8 M2) (fun h => False.elim h)
      (by simp [VExpr.hasConst, hNatIn2]) ⟨by simp [VExpr.LevelWF], trivial⟩
      (by
        have hm := hD2.consts_ok vNameNat _ [] hNatIn2 rfl hOkNat2
        simpa [dEval, VLevel.eval,
          dSort_pos boundedHierarchy8 boundedHierarchy8.inBound_one] using hm)
      hStrFresh2.1 hStrFresh2.2.1 hStrFresh2.2.2
      (VName.mkStr1_ne_mkStr2 "String" "String" "mk")
      (VName.mkStr1_ne_mkStr2 "String" "String" "rec")
      (VName.mkStr2_ne_of_snd_ne (by decide)) (okInd := fun _ => True) (InBoundInd := InBound7)
  have h1c3 : DOneCtorProjSem boundedHierarchy8 M3
      (fun I np ni nf nrecs curIdx =>
        DeclOneCtorField (.induct vStringDeclKw) I np ni nf nrecs curIdx) :=
    fun h => h1c3_0 (Or.inr h)
  -- Step 4 (`UInt64 := Nat`)
  have hU64Fresh3 : envKissat3.constants vNameUInt64W = none := by
    rw [envKissat3, addInduct_lookup_not_mem_wh
      (not_mem_decl_of_root_wh (ra := "UInt64") rfl root_str_wh (by decide))]
    rw [envKissat2, addInduct_lookup_not_mem_wh
      (not_mem_decl_of_root_wh (ra := "UInt64") rfl root_nat_wh (by decide))]
    exact addInduct_lookup_not_mem_wh
      (not_mem_decl_of_root_wh (ra := "UInt64") rfl root_false_wh (by decide))
  have hNatIn3 : envKissat3.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := by
    rw [envKissat3, addInduct_lookup_not_mem_wh
      (not_mem_decl_of_root_wh (ra := "Nat") rfl root_str_wh (by decide))]; exact hNatIn2
  have hOkNat3 : budKissat3.okConst vNameNat [] :=
    (addInductBudget_okConst_other_wh
      (not_mem_decl_of_root_wh (ra := "Nat") rfl root_str_wh (by decide))).mpr hOkNat2
  have hStrIn3 : envKissat3.constants vNameString = some ⟨0, .sort (.succ .zero)⟩ := by
    have h1 : vNameString ≠ vNameString.mkRec := VName.mkStr1_ne_mkStr2 "String" "String" "rec"
    have h2 : vNameString ≠ VName.mkStr2 "String" "mk" :=
      VName.mkStr1_ne_mkStr2 "String" "String" "mk"
    simp [envKissat3, VInductDecl.addInduct, Spec.VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vStringDeclKw,
      Spec.VEnv.addConstRaw, VInductDecl.indTypeExpr, VExpr.foralls, h1, h2]
  have hStrRecIn3 : envKissat3.constants vNameString.mkRec ≠ none := by
    simp [envKissat3, VInductDecl.addInduct, Spec.VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, Spec.VEnv.addConstRaw, vStringDeclKw]
  have hStrWFB : InductWFB InBound7 budKissat2 envKissat2 vStringDeclKw (fun _ => True) :=
    nonRec1Field_inductWFB_w (r := "String") (by decide) rfl rfl
      (VName.mkStr1_ne_mkStr2 "String" "String" "mk")
      (VName.mkStr1_ne_mkStr2 "String" "String" "rec") (VName.mkStr2_ne_of_snd_ne (by decide))
      hNatIn2 hOkNat2 hStrFresh2.1 hStrFresh2.2.1 hStrFresh2.2.2
  have hWF3 : WFStd3CastB7 budKissat3 budKissat3 envKissat3
      (fun I np ni nf nrecs curIdx =>
        DeclOneCtorField (.induct vStringDeclKw) I np ni nf nrecs curIdx) := by
    have hoc : (fun I np ni nf nrecs curIdx =>
        False ∨ DeclOneCtorField (.induct vStringDeclKw) I np ni nf nrecs curIdx) =
        (fun I np ni nf nrecs curIdx =>
          DeclOneCtorField (.induct vStringDeclKw) I np ni nf nrecs curIdx) := by
      funext _ _ _ _ _ _; simp
    exact hoc ▸ .decl hWF2 (.induct hStrWFB (respectsStdHooks_of_root_w (r := "String")
      (fun nm hm => root_str_wh nm hm) (by decide) (by decide) (by decide) (by decide) (by decide)))
  have hU64Val3 : HasTypeCastB InBound8 budKissat3 envKissat3
      (fun I np ni nf nrecs curIdx =>
        DeclOneCtorField (.induct vStringDeclKw) I np ni nf nrecs curIdx)
      0 (fun _ => 0) [] (.const vNameNat []) (.sort (.succ .zero)) :=
    .constDF hNatIn3 rfl rfl (by simp) (by simp) .nil hOkNat3
  let M4 : VName → List Nat → boundedHierarchy8.Val := fun c us =>
    if c = vNameUInt64W then
      dEval boundedHierarchy8 M3 (fun i => us.getD i 0) [] (.const vNameNat [])
    else M3 c us
  have hD4 : DEnvModel boundedHierarchy8 budKissat4 envKissat4 M4 :=
    dEnvModel_addDefn_oc boundedHierarchy8 (bud' := budKissat4)
      (nm := vNameUInt64W) (uvars := 0) (ty := .sort (.succ .zero)) (val := .const vNameNat [])
      hWF3.closed hWF3.usesOnlyDeclared hD3 h1c3 hU64Fresh3
      (by simp [VExpr.hasConst]) (by simp [VExpr.hasConst, hNatIn3])
      (fun c us hc hok => by
        dsimp only [budKissat4, budAddDefn] at hok; rw [ite_eq_right hc] at hok; exact hok)
      (fun df us hd hok => by
        change df ≠ vUInt64DfW at hd
        dsimp only [budKissat4, budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
      (fun us hl _ => by have hn := List.eq_nil_of_length_eq_zero hl; subst hn; exact hU64Val3)
  have hag34 : ∀ nm us, (envKissat3.constants nm).isNone = false → M4 nm us = M3 nm us :=
    fun nm us hc => by
      have hne : nm ≠ vNameUInt64W := fun h => by rw [h, hU64Fresh3] at hc; cases hc
      simp [M4, hne]
  have h1c4 : DOneCtorProjSem boundedHierarchy8 M4
      (fun I np ni nf nrecs curIdx =>
        DeclOneCtorField (.induct vStringDeclKw) I np ni nf nrecs curIdx) :=
    dOneCtorProjSem_mono_M boundedHierarchy8 h1c3 (fun {I0 _ _ _ _ _} h => by
      obtain ⟨_, _, hts, _, rfl, _⟩ := h; simp [vStringDeclKw] at hts; subst hts
      exact ⟨fun us => hag34 vNameString us (by simp [hStrIn3]),
             fun us => hag34 vNameString.mkRec us
               (Option.isNone_eq_false_iff.mpr (Option.isSome_iff_ne_none.mpr hStrRecIn3))⟩)
  have hDepthStr4 : DStructDepth0 boundedHierarchy8 M4 vNameString :=
    dStructDepth0_mono_M boundedHierarchy8 hDepthStr3
      (fun us => hag34 vNameString us (by simp [hStrIn3]))
  have hWF4 : WFStd3CastB7 budKissat4 budKissat4 envKissat4
      (fun I np ni nf nrecs curIdx =>
        DeclOneCtorField (.induct vStringDeclKw) I np ni nf nrecs curIdx) := by
    have hstep : AddDeclCastB7 budKissat3 budKissat3 envKissat3
        (fun I np ni nf nrecs curIdx =>
          DeclOneCtorField (.induct vStringDeclKw) I np ni nf nrecs curIdx)
        (.defn vNameUInt64W 0 (.sort (.succ .zero)) (.const vNameNat []))
        budKissat4 budKissat4 envKissat4 :=
      .defn hU64Fresh3
        (respectsStdHooks_of_root_w (r := "UInt64")
          (fun nm hm => by simp [declDeclaredNames] at hm; subst hm; rfl)
          (by decide) (by decide) (by decide) (by decide) (by decide))
        ⟨trivial, trivial⟩ ⟨by simp [VExpr.LevelWF], trivial⟩ rfl
        (by simp [VExpr.hasConst, hNatIn3])
        rfl (fun _ _ h => h)
        (fun c us hc hok => by
        dsimp only [budKissat4, budAddDefn] at hok; rw [ite_eq_right hc] at hok; exact hok)
        (fun df us hd hok => by
          change df ≠ vUInt64DfW at hd
          dsimp only [budKissat4, budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
        (fun df us hd hok => by
          change df ≠ vUInt64DfW at hd
          dsimp only [budKissat4, budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
        (fun us hl _ => by have hn := List.eq_nil_of_length_eq_zero hl; subst hn; exact hU64Val3)
        (fun us hl _ => by
          have hn := List.eq_nil_of_length_eq_zero hl; subst hn
          exact .constDF hNatIn3 rfl rfl (by simp) (by simp) .nil hOkNat3)
    have hoc : (fun I np ni nf nrecs curIdx =>
        DeclOneCtorField (.induct vStringDeclKw) I np ni nf nrecs curIdx ∨
          DeclOneCtorField (.defn vNameUInt64W 0 (.sort (.succ .zero)) (.const vNameNat []))
            I np ni nf nrecs curIdx) =
        (fun I np ni nf nrecs curIdx =>
          DeclOneCtorField (.induct vStringDeclKw) I np ni nf nrecs curIdx) := by
      funext _ _ _ _ _ _; simp [DeclOneCtorField]
    exact hoc ▸ .decl hWF3 hstep
  -- Step 5 (`ByteArray`, with explicit `DStructDepth0`!)
  have hStrRecIn3 : envKissat3.constants vNameString.mkRec ≠ none := by
    simp [envKissat3, VInductDecl.addInduct, Spec.VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, Spec.VEnv.addConstRaw, vStringDeclKw]
  have hNatIn4 : envKissat4.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := by
    have hne : vNameNat ≠ vNameUInt64W :=
      vName_ne_of_root_w (ra := "Nat") (rb := "UInt64") rfl rfl (by decide)
    simp [envKissat4, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne, hNatIn3]
  have hOkNat4 : budKissat4.okConst vNameNat [] := by
    have hne : vNameNat ≠ vNameUInt64W :=
      vName_ne_of_root_w (ra := "Nat") (rb := "UInt64") rfl rfl (by decide)
    dsimp only [budKissat4, budAddDefn]; rw [ite_eq_right hne]; exact hOkNat3
  have hStrIn4 : envKissat4.constants vNameString = some ⟨0, .sort (.succ .zero)⟩ := by
    have hne : vNameString ≠ vNameUInt64W :=
      vName_ne_of_root_w (ra := "String") (rb := "UInt64") rfl rfl (by decide)
    simp [envKissat4, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne, hStrIn3]
  have hStrRecIn4 : envKissat4.constants vNameString.mkRec ≠ none := by
    have hne : vNameString.mkRec ≠ vNameUInt64W :=
      vName_ne_of_root_w (ra := "String") (rb := "UInt64") rfl rfl (by decide)
    simp [envKissat4, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne, hStrRecIn3]
  have hBAFresh_root : ∀ nm : VName, vNameRoot nm = some "ByteArray".toUTF8.toList →
      envKissat4.constants nm = none := fun nm hrt => by
    have hne4 : nm ≠ vNameUInt64W :=
      vName_ne_of_root_w (ra := "ByteArray") (rb := "UInt64") hrt rfl (by decide)
    simp only [envKissat4, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne4, ↓reduceIte]
    rw [envKissat3, addInduct_lookup_not_mem_wh
      (not_mem_decl_of_root_wh hrt root_str_wh (by decide))]
    rw [envKissat2, addInduct_lookup_not_mem_wh
      (not_mem_decl_of_root_wh hrt root_nat_wh (by decide))]
    exact addInduct_lookup_not_mem_wh (not_mem_decl_of_root_wh hrt root_false_wh (by decide))
  have hBAFresh4 : envKissat4.constants vNameByteArrayW = none ∧
      envKissat4.constants vNameByteArrayMkW = none ∧
      envKissat4.constants vNameByteArrayW.mkRec = none :=
    ⟨hBAFresh_root _ rfl, hBAFresh_root _ rfl, hBAFresh_root _ rfl⟩
  obtain ⟨M5, hD5, h1c5, hDepthBA5, hag45⟩ :=
    dEnvModel_addInduct_nonRec1FieldType_depth0 boundedHierarchy8 (I := vNameByteArrayW)
      (C := vNameByteArrayMkW) (F := .const vNameNat []) hWF4.usesOnlyDeclared hD4 h1c4
      (fun {I0 _ _ _ _ _} h => by
        obtain ⟨_, _, hts, _, rfl, _⟩ := h; simp [vStringDeclKw] at hts; subst hts
        exact ⟨by simp [hStrIn4], hStrRecIn4⟩)
      (by simp [VExpr.hasConst, hNatIn4]) ⟨by simp [VExpr.LevelWF], trivial⟩
      (by
        have hm := hD4.consts_ok vNameNat _ [] hNatIn4 rfl hOkNat4
        simpa [dEval, VLevel.eval,
          dSort_pos boundedHierarchy8 boundedHierarchy8.inBound_one] using hm)
      hBAFresh4.1 hBAFresh4.2.1 hBAFresh4.2.2
      (VName.mkStr1_ne_mkStr2 "ByteArray" "ByteArray" "mk")
      (VName.mkStr1_ne_mkStr2 "ByteArray" "ByteArray" "rec")
      (VName.mkStr2_ne_of_snd_ne (by decide)) (okInd := fun _ => True) (InBoundInd := InBound7)
  have hDepthStr5 : DStructDepth0 boundedHierarchy8 M5 vNameString :=
    dStructDepth0_mono_M boundedHierarchy8 hDepthStr4
      (fun us => hag45 vNameString us (by simp [hStrIn4]))
  have hBAWFB : InductWFB InBound7 budKissat4 envKissat4 vByteArrayDeclKw (fun _ => True) :=
    nonRec1Field_inductWFB_w (r := "ByteArray") (by decide) rfl rfl
      (VName.mkStr1_ne_mkStr2 "ByteArray" "ByteArray" "mk")
      (VName.mkStr1_ne_mkStr2 "ByteArray" "ByteArray" "rec") (VName.mkStr2_ne_of_snd_ne (by decide))
      hNatIn4 hOkNat4 hBAFresh4.1 hBAFresh4.2.1 hBAFresh4.2.2
  have hWF5 : WFStd3CastB7 budKissat5 budKissat5 envKissat5 ocKissat6 :=
    .decl hWF4 (.induct hBAWFB (respectsStdHooks_of_root_w (r := "ByteArray")
      (fun nm hm => root_ba_wh nm hm) (by decide) (by decide) (by decide) (by decide) (by decide)))
  -- Step 6 (`Eq.{u}`)
  have hLeEmpty5 : Spec.VEnv.empty.LE envKissat5 :=
    ⟨(fun _ _ h => nomatch h), (fun _ h => False.elim h)⟩
  have hEqWFB : InductWFB InBound7 budKissat5 envKissat5 vEqDecl okLe5 :=
    vEqDecl_inductWFB_gen_w inBoundWf_le7
      { nonempty := vEqDecl_wf.nonempty, level_wf := vEqDecl_wf.level_wf
      , names_nodup := vEqDecl_wf.names_nodup
      , names_fresh := fun nm hnm => by
          have hrt := root_eq_wh nm hnm
          rw [envKissat5, addInduct_lookup_not_mem_wh
            (not_mem_decl_of_root_wh hrt root_ba_wh (by decide))]
          have hne4 : nm ≠ vNameUInt64W :=
            vName_ne_of_root_w (ra := "Eq") (rb := "UInt64") hrt rfl (by decide)
          simp only [envKissat4, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne4, ↓reduceIte]
          rw [envKissat3, addInduct_lookup_not_mem_wh
            (not_mem_decl_of_root_wh hrt root_str_wh (by decide))]
          rw [envKissat2, addInduct_lookup_not_mem_wh
            (not_mem_decl_of_root_wh hrt root_nat_wh (by decide))]
          exact addInduct_lookup_not_mem_wh (not_mem_decl_of_root_wh hrt root_false_wh (by decide))
      , params_wf := vEqDecl_wf.params_wf.mono_env hLeEmpty5
      , indices_wf := fun it hit => (vEqDecl_wf.indices_wf it hit).mono_env hLeEmpty5
      , ctors_wf := fun it hit c hc => (by
          simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
          exact ⟨.nil, fun idx hidx => (by simp at hidx; subst hidx; rfl),
            .cons (.bvar .zero) .nil⟩)
      , largeElim_iff := vEqDecl_wf.largeElim_iff
      , isK_iff := vEqDecl_wf.isK_iff, synth_closed := vEqDecl_wf.synth_closed }
      (fun u hu => by have := hu u List.mem_cons_self; show u + 1 ≤ 7; omega)
  obtain ⟨M6, hD6, hag56⟩ := dEnvModel_addEq_dp boundedHierarchy8 (fun _ => inBound7_to_inBound8)
    hWF5.closed hWF5.usesOnlyDeclared hD5 hEqWFB
  have h1c6 : DOneCtorProjSem boundedHierarchy8 M6 ocKissat6 :=
    dOneCtorProjSem_mono_M boundedHierarchy8 h1c5 (fun {I0 _ _ _ _ _} h => by
      rcases h with h | h <;> (
        obtain ⟨_, _, hts, _, rfl, _⟩ := h
        simp [vStringDeclKw, vByteArrayDeclKw] at hts; subst hts)
      · exact ⟨fun us => hag56 _ us
                 (not_mem_decl_of_root_wh (ra := "String") rfl root_eq_wh (by decide)),
               fun us => hag56 _ us
                 (not_mem_decl_of_root_wh (ra := "String") rfl root_eq_wh (by decide))⟩
      · exact ⟨fun us => hag56 _ us
                 (not_mem_decl_of_root_wh (ra := "ByteArray") rfl root_eq_wh (by decide)),
               fun us => hag56 _ us
                 (not_mem_decl_of_root_wh (ra := "ByteArray") rfl root_eq_wh (by decide))⟩)
  have hDepthStr6 : DStructDepth0 boundedHierarchy8 M6 vNameString :=
    dStructDepth0_mono_M boundedHierarchy8 hDepthStr5
      (fun us => hag56 _ us (not_mem_decl_of_root_wh (ra := "String") rfl root_eq_wh (by decide)))
  have hDepthBA6 : DStructDepth0 boundedHierarchy8 M6 vNameByteArrayW :=
    dStructDepth0_mono_M boundedHierarchy8 hDepthBA5
      (fun us => hag56 _ us
        (not_mem_decl_of_root_wh (ra := "ByteArray") rfl root_eq_wh (by decide)))
  have hStrRecIn6 : envKissat6.constants vNameString.mkRec ≠ none := by
    have h0 : envKissat6.constants vNameString.mkRec =
        some (Option.ne_none_iff_exists'.mp hStrRecIn4).choose :=
      (VInductDecl.le_addInduct hEqWFB.wf).1 _ _
        ((VInductDecl.le_addInduct hBAWFB.wf).1 _ _
          (Option.ne_none_iff_exists'.mp hStrRecIn4).choose_spec)
    rw [h0]; simp
  have hBARecIn6 : envKissat6.constants vNameByteArrayW.mkRec ≠ none := by
    have h5 : envKissat5.constants vNameByteArrayW.mkRec ≠ none := by
      simp [envKissat5, VInductDecl.addInduct, Spec.VEnv.addDefEqList, VInductDecl.addRecs,
        VInductDecl.addRecs.go, Spec.VEnv.addConstRaw, vByteArrayDeclKw, vNameByteArrayW]
    have h0 : envKissat6.constants vNameByteArrayW.mkRec =
        some (Option.ne_none_iff_exists'.mp h5).choose :=
      (VInductDecl.le_addInduct hEqWFB.wf).1 _ _ (Option.ne_none_iff_exists'.mp h5).choose_spec
    rw [h0]; simp
  have hNatIota6 : ∀ df ∈ vNatDecl.iotaDefEqs,
      envKissat6.defeqs df ∧ budKissat6.okDefEq df [2] := by
    intro df hdf
    have hIota2 : envKissat2.defeqs df := Or.inr (by simp [VInductDecl.allDefEqs, hdf])
    have hOkIota2 : budKissat2.okDefEq df [2] := by
      dsimp only [budKissat2, addInductBudget]
      rw [ite_eq_left (Or.inl hdf)]
      exact ⟨trivial, by simp [elimUnivOfRec, vNatDecl, InBound7]⟩
    have hOld : ∀ {envA : Spec.VEnv} {budA : VBudget} {dA : VInductDecl} {okA : List Nat → Prop},
        EnvUsesOnlyDeclared envA → dA.WF envA → envA.defeqs df → budA.okDefEq df [2] →
        (addInductBudget (InBound := InBound7) budA dA okA).okDefEq df [2] :=
      fun hU hW hd hb => by
        obtain ⟨_, h1, h2⟩ := dAddInduct_old_defeq_not_mem hU hW hd
        dsimp only [addInductBudget]; rw [ite_eq_right h1, ite_eq_right h2]; exact hb
    have hLe23 : envKissat2.LE envKissat3 := VInductDecl.le_addInduct hStrWFB.wf
    have hLe34 : envKissat3.LE envKissat4 :=
      Spec.VEnv.le_trans (Spec.VEnv.le_addConstRaw hU64Fresh3) (Spec.VEnv.le_addDefEq _ _)
    have hLe45 : envKissat4.LE envKissat5 := VInductDecl.le_addInduct hBAWFB.wf
    have hLe56 : envKissat5.LE envKissat6 := VInductDecl.le_addInduct hEqWFB.wf
    have h3 : budKissat3.okDefEq df [2] := hOld hWF2.usesOnlyDeclared hStrWFB.wf hIota2 hOkIota2
    have h4 : budKissat4.okDefEq df [2] := by
      dsimp only [budKissat4, budAddDefn]; by_cases h : df = vUInt64DfW
      · rw [ite_eq_left h]; exact trivial
      · rw [ite_eq_right h]; exact h3
    have h5 : budKissat5.okDefEq df [2] :=
      hOld hWF4.usesOnlyDeclared hBAWFB.wf (hLe34.2 _ (hLe23.2 _ hIota2)) h4
    have h6 : budKissat6.okDefEq df [2] :=
      hOld hWF5.usesOnlyDeclared hEqWFB.wf (hLe45.2 _ (hLe34.2 _ (hLe23.2 _ hIota2))) h5
    exact ⟨hLe56.2 _ (hLe45.2 _ (hLe34.2 _ (hLe23.2 _ hIota2))), h6⟩
  exact ⟨M6, hD6, h1c6, hDepthStr6, hDepthBA6, hStrRecIn6, hBARecIn6, hNatIota6⟩

/-- **Complete 10-Declaration `DepthModel` + `DOneCtorProjSem` + `DStructDepth0` (`String` &
`ByteArray`) + `Nat` Separation (`0 ≠ succ 0`) on `envKissat10` (`<= std3`, `0` CR!)** -/
theorem envKissat10_model_cert :
    ∃ M10 : VName → List Nat → boundedHierarchy8.Val,
      DEnvModel boundedHierarchy8 budKissat10 envKissat10 M10 ∧
      DOneCtorProjSem boundedHierarchy8 M10 ocKissat6 ∧
      DStructDepth0 boundedHierarchy8 M10 vNameString ∧
      DStructDepth0 boundedHierarchy8 M10 vNameByteArrayW ∧
      M10 vNameNatZero [] ≠
        dApp boundedHierarchy8 (M10 vNameNatSucc []) (M10 vNameNatZero []) := by
  obtain ⟨hWF7, hWF8, hWF9, hWF10, hWpWFB, _, _, _, ⟨hEvFr, hEvTyH, hEvValH, hEvT8⟩,
    ⟨hBvFr, hBvTyH, hBvValH, hBvT8⟩, ⟨hOkFr, hOkTyH, hOkT10⟩⟩ := envKissat10_wf7_cert
  obtain ⟨hWF6, _, hN6, hZ6, hS6, hStr6, _, _, _, hBA6, _, _, _, hOkN6, hOkZ6, hOkS6, _⟩ :=
    envKissat6_prefix_cert
  obtain ⟨M6, hD6, h1c6, hDepthStr6, hDepthBA6, hStrRecIn6, hBARecIn6, hNatIota6⟩ :=
    envKissat6_model_w
  -- Step 7 (`NativeBinWp` via `dEnvModel_addInduct_propK`!)
  obtain ⟨M7, hD7, hag67⟩ := dEnvModel_addInduct_propK boundedHierarchy8
    (fun _ => inBound7_to_inBound8) hWF6.closed hWF6.usesOnlyDeclared hD6 hWpWFB
    rfl rfl rfl rfl rfl rfl
  have h1c7 : DOneCtorProjSem boundedHierarchy8 M7 ocKissat6 :=
    dOneCtorProjSem_mono_M boundedHierarchy8 h1c6 (fun {I0 _ _ _ _ _} h => by
      rcases h with h | h <;> (
        obtain ⟨_, _, hts, _, rfl, _⟩ := h
        simp [vStringDeclKw, vByteArrayDeclKw] at hts; subst hts)
      · exact ⟨fun us => hag67 _ us
                 (not_mem_decl_of_root_wh (ra := "String") rfl (root_wp_wh _ _ _ _) (by decide)),
               fun us => hag67 _ us
                 (not_mem_decl_of_root_wh (ra := "String") rfl (root_wp_wh _ _ _ _) (by decide))⟩
      · exact ⟨fun us => hag67 _ us
                 (not_mem_decl_of_root_wh (ra := "ByteArray") rfl
                   (root_wp_wh _ _ _ _) (by decide)),
               fun us => hag67 _ us
                 (not_mem_decl_of_root_wh (ra := "ByteArray") rfl
                   (root_wp_wh _ _ _ _) (by decide))⟩)
  have hDepthStr7 : DStructDepth0 boundedHierarchy8 M7 vNameString :=
    dStructDepth0_mono_M boundedHierarchy8 hDepthStr6
      (fun us => hag67 _ us
        (not_mem_decl_of_root_wh (ra := "String") rfl (root_wp_wh _ _ _ _) (by decide)))
  have hDepthBA7 : DStructDepth0 boundedHierarchy8 M7 vNameByteArrayW :=
    dStructDepth0_mono_M boundedHierarchy8 hDepthBA6
      (fun us => hag67 _ us
        (not_mem_decl_of_root_wh (ra := "ByteArray") rfl (root_wp_wh _ _ _ _) (by decide)))
  -- Steps 8, 9, 10 (`evalNativeBinRc`, `bvSolveRc`, `kissat_unsat_ok`)!
  let M8 : VName → List Nat → boundedHierarchy8.Val := fun c us =>
    if c = vNameEvalNativeBinRcW then
      dEval boundedHierarchy8 M7 (fun i => us.getD i 0) [] (vEvalNativeBinRcVal 20)
    else M7 c us
  have hD8m : DEnvModel boundedHierarchy8 budKissat8 envKissat8 M8 :=
    dEnvModel_addDefn_oc boundedHierarchy8 hWF7.closed
      hWF7.usesOnlyDeclared hD7 h1c7 hEvFr hEvTyH hEvValH
      (fun c us hc hok => by
        dsimp only [budKissat8, budAddDefn] at hok; rw [ite_eq_right hc] at hok; exact hok)
      (fun df us hd hok => by
        change df ≠ vEvalNativeBinRcDfK at hd
        dsimp only [budKissat8, budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
      (fun us hl _ => by have hn := List.eq_nil_of_length_eq_zero hl; subst hn; exact hEvT8)
  have hag78 : ∀ nm us, (envKissat7.constants nm).isNone = false → M8 nm us = M7 nm us :=
    fun nm us hc => by
      have hne : nm ≠ vNameEvalNativeBinRcW := fun h => by rw [h, hEvFr] at hc; cases hc
      simp [M8, hne]
  have hStrIn7 : envKissat7.constants vNameString ≠ none := by
    have h0 : envKissat7.constants vNameString = some ⟨0, .sort (.succ .zero)⟩ :=
      (VInductDecl.le_addInduct hWpWFB.wf).1 _ _ hStr6
    rw [h0]; simp
  have hBAIn7 : envKissat7.constants vNameByteArrayW ≠ none := by
    have h0 : envKissat7.constants vNameByteArrayW = some ⟨0, .sort (.succ .zero)⟩ :=
      (VInductDecl.le_addInduct hWpWFB.wf).1 _ _ hBA6
    rw [h0]; simp
  have hStrRecIn7 : envKissat7.constants vNameString.mkRec ≠ none := by
    have h0 : envKissat7.constants vNameString.mkRec =
        some (Option.ne_none_iff_exists'.mp hStrRecIn6).choose :=
      (VInductDecl.le_addInduct hWpWFB.wf).1 _ _
        (Option.ne_none_iff_exists'.mp hStrRecIn6).choose_spec
    rw [h0]; simp
  have hBARecIn7 : envKissat7.constants vNameByteArrayW.mkRec ≠ none := by
    have h0 : envKissat7.constants vNameByteArrayW.mkRec =
        some (Option.ne_none_iff_exists'.mp hBARecIn6).choose :=
      (VInductDecl.le_addInduct hWpWFB.wf).1 _ _
        (Option.ne_none_iff_exists'.mp hBARecIn6).choose_spec
    rw [h0]; simp
  have h1c8 : DOneCtorProjSem boundedHierarchy8 M8 ocKissat6 :=
    dOneCtorProjSem_mono_M boundedHierarchy8 h1c7 (fun {I0 _ _ _ _ _} h => by
      rcases h with h | h <;> (
        obtain ⟨_, _, hts, _, rfl, _⟩ := h
        simp [vStringDeclKw, vByteArrayDeclKw] at hts; subst hts)
      · exact ⟨fun us => hag78 _ us (isNone_false_of_ne_none_w hStrIn7),
               fun us => hag78 _ us (isNone_false_of_ne_none_w hStrRecIn7)⟩
      · exact ⟨fun us => hag78 _ us (isNone_false_of_ne_none_w hBAIn7),
               fun us => hag78 _ us (isNone_false_of_ne_none_w hBARecIn7)⟩)
  have hDepthStr8 : DStructDepth0 boundedHierarchy8 M8 vNameString :=
    dStructDepth0_mono_M boundedHierarchy8 hDepthStr7
      (fun us => hag78 _ us (isNone_false_of_ne_none_w hStrIn7))
  have hDepthBA8 : DStructDepth0 boundedHierarchy8 M8 vNameByteArrayW :=
    dStructDepth0_mono_M boundedHierarchy8 hDepthBA7
      (fun us => hag78 _ us (isNone_false_of_ne_none_w hBAIn7))
  let M9 : VName → List Nat → boundedHierarchy8.Val := fun c us =>
    if c = vNameBvSolveRcW then
      dEval boundedHierarchy8 M8 (fun i => us.getD i 0) [] (vBvSolveRcVal eSymK)
    else M8 c us
  have hD9m : DEnvModel boundedHierarchy8 budKissat9 envKissat9 M9 :=
    dEnvModel_addDefn_oc boundedHierarchy8 hWF8.closed
      hWF8.usesOnlyDeclared hD8m h1c8 hBvFr hBvTyH hBvValH
      (fun c us hc hok => by
        dsimp only [budKissat9, budAddDefn] at hok; rw [ite_eq_right hc] at hok; exact hok)
      (fun df us hd hok => by
        change df ≠ vBvSolveRcDfK at hd
        dsimp only [budKissat9, budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
      (fun us hl _ => by have hn := List.eq_nil_of_length_eq_zero hl; subst hn; exact hBvT8)
  have hag89 : ∀ nm us, (envKissat8.constants nm).isNone = false → M9 nm us = M8 nm us :=
    fun nm us hc => by
      have hne : nm ≠ vNameBvSolveRcW := fun h => by rw [h, hBvFr] at hc; cases hc
      simp [M9, hne]
  have hLe78 : envKissat7.LE envKissat8 :=
    Spec.VEnv.le_trans (Spec.VEnv.le_addConstRaw hEvFr) (Spec.VEnv.le_addDefEq _ _)
  have hStrIn8 : envKissat8.constants vNameString ≠ none := by
    have h0 := hLe78.1 _ _ (Option.ne_none_iff_exists'.mp hStrIn7).choose_spec; simp [h0]
  have hBAIn8 : envKissat8.constants vNameByteArrayW ≠ none := by
    have h0 := hLe78.1 _ _ (Option.ne_none_iff_exists'.mp hBAIn7).choose_spec; simp [h0]
  have hStrRecIn8 : envKissat8.constants vNameString.mkRec ≠ none := by
    have h0 := hLe78.1 _ _ (Option.ne_none_iff_exists'.mp hStrRecIn7).choose_spec; simp [h0]
  have hBARecIn8 : envKissat8.constants vNameByteArrayW.mkRec ≠ none := by
    have h0 := hLe78.1 _ _ (Option.ne_none_iff_exists'.mp hBARecIn7).choose_spec; simp [h0]
  have h1c9 : DOneCtorProjSem boundedHierarchy8 M9 ocKissat6 :=
    dOneCtorProjSem_mono_M boundedHierarchy8 h1c8 (fun {I0 _ _ _ _ _} h => by
      rcases h with h | h <;> (
        obtain ⟨_, _, hts, _, rfl, _⟩ := h
        simp [vStringDeclKw, vByteArrayDeclKw] at hts; subst hts)
      · exact ⟨fun us => hag89 _ us (isNone_false_of_ne_none_w hStrIn8),
               fun us => hag89 _ us (isNone_false_of_ne_none_w hStrRecIn8)⟩
      · exact ⟨fun us => hag89 _ us (isNone_false_of_ne_none_w hBAIn8),
               fun us => hag89 _ us (isNone_false_of_ne_none_w hBARecIn8)⟩)
  have hDepthStr9 : DStructDepth0 boundedHierarchy8 M9 vNameString :=
    dStructDepth0_mono_M boundedHierarchy8 hDepthStr8
      (fun us => hag89 _ us (isNone_false_of_ne_none_w hStrIn8))
  have hDepthBA9 : DStructDepth0 boundedHierarchy8 M9 vNameByteArrayW :=
    dStructDepth0_mono_M boundedHierarchy8 hDepthBA8
      (fun us => hag89 _ us (isNone_false_of_ne_none_w hBAIn8))
  -- Step 10 (`kissat_unsat_ok` `thm`: `addConstRaw`, `defeqs` unchanged!)
  let M10 : VName → List Nat → boundedHierarchy8.Val := fun nm us =>
    if nm = vNameKissatUnsatOkW then
      dEval boundedHierarchy8 M9 (fun i => us.getD i 0) [] (vKissatUnsatOkVal 20)
    else M9 nm us
  have hag910 : ∀ nm us, (envKissat9.constants nm).isNone = false → M10 nm us = M9 nm us :=
    fun nm us hc => by
      have hne : nm ≠ vNameKissatUnsatOkW := fun h => by rw [h, hOkFr] at hc; cases hc
      simp [M10, hne]
  have hEvOld910 : ∀ (e : VExpr), e.hasConst (fun n => (envKissat9.constants n).isNone) = false →
      ∀ v0 ρ0, dEval boundedHierarchy8 M10 v0 ρ0 e = dEval boundedHierarchy8 M9 v0 ρ0 e := by
    intro e; induction e with
    | bvar _ | sort _ => intro _ _ _; rfl
    | const n _ =>
      intro hc v0 _; simp only [VExpr.hasConst] at hc; simp only [dEval]; exact hag910 n _ hc
    | app _ _ ih1 ih2 =>
      intro hc v0 ρ0; simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hc
      simp only [dEval, ih1 hc.1, ih2 hc.2]
    | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
      intro hc v0 ρ0; simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hc
      simp only [dEval, ih1 hc.1]; congr 1; funext x; exact ih2 hc.2 v0 (x :: ρ0)
  have hD10 : DEnvModel boundedHierarchy8 budKissat10 envKissat10 M10 := by
    refine ⟨fun c ci us hc hl hok => ?_, fun df us hd hl hok => ?_⟩
    · simp only [envKissat10, Spec.VEnv.addConstRaw] at hc
      by_cases hEq : c = vNameKissatUnsatOkW
      · subst hEq; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
        have hn := List.eq_nil_of_length_eq_zero hl; subst hn
        have hM10c : M10 vNameKissatUnsatOkW [] =
            dEval boundedHierarchy8 M9 (fun _ => 0) [] (vKissatUnsatOkVal 20) := by
          simp [M10]
        rw [hM10c, hEvOld910 _ hOkTyH]
        exact (dEval_sound_oc boundedHierarchy8 hWF9.closed hD9m h1c9 hOkT10 .nil).2
      · simp only [hEq, ↓reduceIte] at hc
        rw [hag910 c us (by simp [hc]), hEvOld910 _ (hWF9.usesOnlyDeclared.1 c ci hc)]
        have hok9 : budKissat9.okConst c us := by
          dsimp only [budKissat10, budAddConst] at hok; rw [ite_eq_right hEq] at hok; exact hok
        exact hD9m.consts_ok c ci us hc hl hok9
    · have hu := hWF9.usesOnlyDeclared.2 df hd
      dsimp only
      rw [hEvOld910 _ hu.1, hEvOld910 _ hu.2.1, hEvOld910 _ hu.2.2]
      exact hD9m.defeqs_ok df us hd hl hok
  have hLe89 : envKissat8.LE envKissat9 :=
    Spec.VEnv.le_trans (Spec.VEnv.le_addConstRaw hBvFr) (Spec.VEnv.le_addDefEq _ _)
  have hStrIn9 : envKissat9.constants vNameString ≠ none := by
    have h0 := hLe89.1 _ _ (Option.ne_none_iff_exists'.mp hStrIn8).choose_spec; simp [h0]
  have hBAIn9 : envKissat9.constants vNameByteArrayW ≠ none := by
    have h0 := hLe89.1 _ _ (Option.ne_none_iff_exists'.mp hBAIn8).choose_spec; simp [h0]
  have hStrRecIn9 : envKissat9.constants vNameString.mkRec ≠ none := by
    have h0 := hLe89.1 _ _ (Option.ne_none_iff_exists'.mp hStrRecIn8).choose_spec; simp [h0]
  have hBARecIn9 : envKissat9.constants vNameByteArrayW.mkRec ≠ none := by
    have h0 := hLe89.1 _ _ (Option.ne_none_iff_exists'.mp hBARecIn8).choose_spec; simp [h0]
  have h1c10 : DOneCtorProjSem boundedHierarchy8 M10 ocKissat6 :=
    dOneCtorProjSem_mono_M boundedHierarchy8 h1c9 (fun {I0 _ _ _ _ _} h => by
      rcases h with h | h <;> (
        obtain ⟨_, _, hts, _, rfl, _⟩ := h
        simp [vStringDeclKw, vByteArrayDeclKw] at hts; subst hts)
      · exact ⟨fun us => hag910 _ us (isNone_false_of_ne_none_w hStrIn9),
               fun us => hag910 _ us (isNone_false_of_ne_none_w hStrRecIn9)⟩
      · exact ⟨fun us => hag910 _ us (isNone_false_of_ne_none_w hBAIn9),
               fun us => hag910 _ us (isNone_false_of_ne_none_w hBARecIn9)⟩)
  have hDepthStr10 : DStructDepth0 boundedHierarchy8 M10 vNameString :=
    dStructDepth0_mono_M boundedHierarchy8 hDepthStr9
      (fun us => hag910 _ us (isNone_false_of_ne_none_w hStrIn9))
  have hDepthBA10 : DStructDepth0 boundedHierarchy8 M10 vNameByteArrayW :=
    dStructDepth0_mono_M boundedHierarchy8 hDepthBA9
      (fun us => hag910 _ us (isNone_false_of_ne_none_w hBAIn9))
  -- Prove `Nat` separation (`0 ≠ succ 0`) via `dEnvModel_nat_zero_ne_succ0`!
  have hLe610 : envKissat6.LE envKissat10 :=
    Spec.VEnv.le_trans (VInductDecl.le_addInduct hWpWFB.wf)
      (Spec.VEnv.le_trans hLe78 (Spec.VEnv.le_trans hLe89 (Spec.VEnv.le_addConstRaw hOkFr)))
  have hNatSep10 : M10 vNameNatZero [] ≠
      dApp boundedHierarchy8 (M10 vNameNatSucc []) (M10 vNameNatZero []) := by
    have hBud610_df : ∀ {df : VDefEq}, df ∈ vNatDecl.iotaDefEqs → budKissat10.okDefEq df [2] :=
      fun {df} hdf => by
        obtain ⟨hd6, hb6⟩ := hNatIota6 df hdf
        obtain ⟨_, h1, h2⟩ := dAddInduct_old_defeq_not_mem hWF6.usesOnlyDeclared hWpWFB.wf hd6
        have h7 : budKissat7.okDefEq df [2] := by
          dsimp only [budKissat7, addInductBudget]; rw [ite_eq_right h1, ite_eq_right h2]; exact hb6
        have h8 : budKissat8.okDefEq df [2] := by
          dsimp only [budKissat8, budAddDefn]; by_cases h : df = vEvalNativeBinRcDfK
          · rw [ite_eq_left h]; exact trivial
          · rw [ite_eq_right h]; exact h7
        have h9 : budKissat9.okDefEq df [2] := by
          dsimp only [budKissat9, budAddDefn]; by_cases h : df = vBvSolveRcDfK
          · rw [ite_eq_left h]; exact trivial
          · rw [ite_eq_right h]; exact h8
        exact h9
    have hBud610 : ∀ {nm : VName} {r : String}, vNameRoot nm = some r.toUTF8.toList →
        r ≠ "NativeBinWp" → budKissat6.okConst nm [] → budKissat10.okConst nm [] :=
      fun {nm r} hrt hne h => by
        have h7 : budKissat7.okConst nm [] :=
          (addInductBudget_okConst_other_wh
            (not_mem_decl_of_root_wh hrt (root_wp_wh _ _ _ _) hne)).mpr h
        have h8 : budKissat8.okConst nm [] := by
          dsimp only [budKissat8, budAddDefn]; by_cases h0 : nm = vNameEvalNativeBinRcW
          · rw [ite_eq_left h0]; exact trivial
          · rw [ite_eq_right h0]; exact h7
        have h9 : budKissat9.okConst nm [] := by
          dsimp only [budKissat9, budAddDefn]; by_cases h0 : nm = vNameBvSolveRcW
          · rw [ite_eq_left h0]; exact trivial
          · rw [ite_eq_right h0]; exact h8
        dsimp only [budKissat10, budAddConst]; by_cases h0 : nm = vNameKissatUnsatOkW
        · rw [ite_eq_left h0]; exact trivial
        · rw [ite_eq_right h0]; exact h9
    exact dEnvModel_nat_zero_ne_succ0 boundedHierarchy8 (show InBound8 2 from by show 2 ≤ 8; omega)
      hD10 (hLe610.1 _ _ hN6) (hLe610.1 _ _ hZ6) (hLe610.1 _ _ hS6)
      (hBud610 (r := "Nat") rfl (by decide) hOkN6)
      (hBud610 (r := "Nat") rfl (by decide) hOkZ6)
      (hBud610 (r := "Nat") rfl (by decide) hOkS6)
      (fun df hdf => hLe610.2 _ (hNatIota6 df hdf).1)
      (fun df hdf => hBud610_df hdf)
  exact ⟨M10, hD10, h1c10, hDepthStr10, hDepthBA10, hNatSep10⟩

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 kissatSymNat
#assert_std3 eSymK
#assert_std3 eB0K
#assert_std3 eB1K
#assert_std3 eWorkK
#assert_std3 vNativeBinWpDeclK
#assert_std3 vEvalNativeBinRcDfK
#assert_std3 vBvSolveRcDfK
#assert_std3 envKissat7
#assert_std3 envKissat8
#assert_std3 envKissat9
#assert_std3 envKissat10
#assert_std3 budKissat7
#assert_std3 budKissat8
#assert_std3 budKissat9
#assert_std3 budKissat10
#assert_std3 lkenvKissat10
#assert_std3 envKissat6_prefix_cert
#assert_std3 const_lhs_not_in_induct_defeqs
#assert_std3 envKissat10_wf7_cert
#assert_std3 envKissat10_model_cert

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaWitnessHelpers
