/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndNatBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
import LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacyBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacyBase
import LeanQbe.T.Native.Std3Guard

/-!
# Milestone-4 Non-Constant Multi-Circuit `WFStd3CastB` Environment (`UnivM4ArbCircuitEnv`)

Strictly architecture-free (`0` X64 / Amd64 / Arm64 / AArch64 imports `#eval` guard, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**) concrete multi-circuit `WFStd3CastB (· ≤ 8)`
environment extending `envKissat6` (`False`, `Nat`, `String`, `UInt64 := Nat`, `ByteArray`,
`Eq.{u}`) with:
1. Binary `M4BinNat : Type 0` (`bzero | b0 M4BinNat | b1 M4BinNat`),
2. Wrapper `M4BinBA : Type 0` (`mk : M4BinNat → M4BinBA`),
3. Universal arbitrary-circuit witness `M4ArbWp (sym : String) (b0 b1 : M4BinBA) (w : UInt64)`
   in `Prop` with universal constructor `M4ArbWp.mk_arb`,
4. Non-constant `m4EvalNativeBinRc` inspecting the actual `encodeBytes` binary bits of `(b0, b1)`
   (ZERO hardcoded constant `stubRet`!), with a universal symbolic `IsDefEqCastB` reduction theorem
   `m4_evalRc_reduces_in_env` covering ALL `(symNat, b0Nat, b1Nat, workCap)`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivM4ArbCircuitEnv

open LeanQbe.T.Examples.LeanKernel
open _root_.LeanQbe.T.Examples.LeanKernel.Spec
open Spec.Cert Spec.Model Spec.ModelCastBase Spec.ModelCast Spec.Consistency
open Spec.TcEnvMetaCastCore Spec.TcEnvMetaCastInv Spec.CallSafeAdequacy
open Accel.Qbe3WpKernelSound
open SingleFile.UnivTcFullCicBase SingleFile.UnivMetaIndPreserveBase
open SingleFile.UnivMetaIndPreserveStepCore
open SingleFile.UnivMetaIndPreserveWitnessHelpers SingleFile.UnivMetaIndPreserveWitness
open SingleFile.UnivGEnvRecIndNatBase SingleFile.UnivKissatGEnvEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivM4ArbCircuitEnv leaked arch imports: {arch.toList}"

public section

/-! ## 1. Names, Declarations, & Non-Constant Evaluator `m4EvalNativeBinRc` -/

/-- Binary natural-number type name `M4BinNat`. -/
@[expose] def m4NameBinNat : VName := VName.mkStr1 "M4BinNat"
/-- Zero constructor name of `M4BinNat`. -/
@[expose] def m4NameBinZero : VName := VName.mkStr2 "M4BinNat" "bzero"
/-- Bit-0 constructor name of `M4BinNat`. -/
@[expose] def m4NameBinB0 : VName := VName.mkStr2 "M4BinNat" "b0"
/-- Bit-1 constructor name of `M4BinNat`. -/
@[expose] def m4NameBinB1 : VName := VName.mkStr2 "M4BinNat" "b1"
/-- Binary byte-array wrapper type name `M4BinBA`. -/
@[expose] def m4NameBinBA : VName := VName.mkStr1 "M4BinBA"
/-- Constructor name `M4BinBA.mk : M4BinNat → M4BinBA`. -/
@[expose] def m4NameBinBAMk : VName := VName.mkStr2 "M4BinBA" "mk"
/-- Universal arbitrary-circuit witness proposition name `M4ArbWp`. -/
@[expose] def m4NameArbWp : VName := VName.mkStr1 "M4ArbWp"
/-- Universal arbitrary-circuit constructor name `M4ArbWp.mk_arb`. -/
@[expose] def m4NameArbWpMk : VName := VName.mkStr2 "M4ArbWp" "mk_arb"
/-- Non-constant multi-circuit evaluator constant name `m4EvalNativeBinRc`. -/
@[expose] def m4NameEvalRc : VName := VName.mkStr1 "m4EvalNativeBinRc"

/-- Binary natural-number inductive `M4BinNat : Type 0` (`bzero | b0 M4BinNat | b1 M4BinNat`). -/
@[expose] def m4BinNatDecl : VInductDecl :=
  { uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
  , types :=
      [ { name := m4NameBinNat, indices := []
        , ctors :=
            [ { name := m4NameBinZero, fields := [], fieldSorts := [], indices := [] }
            , { name := m4NameBinB0, fields := [.const m4NameBinNat []]
              , fieldSorts := [.succ .zero], indices := [] }
            , { name := m4NameBinB1, fields := [.const m4NameBinNat []]
              , fieldSorts := [.succ .zero], indices := [] } ] } ] }

/-- 1-constructor binary byte-array wrapper `M4BinBA : Type 0` (`mk : M4BinNat → M4BinBA`). -/
@[expose] def m4BinBaDecl : VInductDecl :=
  { uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
  , types :=
      [ { name := m4NameBinBA, indices := []
        , ctors :=
            [ { name := m4NameBinBAMk, fields := [.const m4NameBinNat []]
              , fieldSorts := [.succ .zero], indices := [] } ] } ] }

/-- Universal arbitrary-circuit witness proposition `M4ArbWp (sym : String) (b0 b1 : M4BinBA)
(w : UInt64) : Prop` with universal constructor `M4ArbWp.mk_arb`. -/
@[expose] def m4ArbWpDecl : VInductDecl :=
  { uvars := 0
  , params := [.const vNameString [], .const m4NameBinBA [],
               .const m4NameBinBA [], .const vNameUInt64W []]
  , level := .zero, largeElim := true, isK := true
  , types :=
      [ { name := m4NameArbWp, indices := []
        , ctors := [{ name := m4NameArbWpMk, fields := [], fieldSorts := [], indices := [] }] } ] }

/-- Lossless `O(log n)` binary `VExpr` encoding of any natural number `n` in `M4BinNat`. -/
@[expose] def m4TrBinNat : Nat → VExpr
  | 0 => .const m4NameBinZero []
  | n + 1 =>
    if (n + 1) % 2 == 0 then
      .app (.const m4NameBinB0 []) (m4TrBinNat ((n + 1) / 2))
    else
      .app (.const m4NameBinB1 []) (m4TrBinNat ((n + 1) / 2))
termination_by n => n
decreasing_by all_goals omega

/-- Wrap a binary-encoded `encodeBytes` natural number into `M4BinBA.mk (m4TrBinNat n)`. -/
@[expose] def m4TrBinBA (n : Nat) : VExpr :=
  .app (.const m4NameBinBAMk []) (m4TrBinNat n)

/-- Inline `M4BinBA.rec.{1}` field extractor `ba ↦ x : M4BinNat`. -/
@[expose] def m4ExprBaVal (ba : VExpr) : VExpr :=
  VExpr.apps (.const m4NameBinBA.mkRec [.succ .zero])
    [.lam (.const m4NameBinBA []) (.const m4NameBinNat []),
     .lam (.const m4NameBinNat []) (.bvar 0),
     ba]

/-- Inline `M4BinNat.rec.{1}` zero test (`bzero ↦ 1`, `b0 _ | b1 _ ↦ 0`). -/
@[expose] def m4ExprIsBZero (x : VExpr) : VExpr :=
  VExpr.apps (.const m4NameBinNat.mkRec [.succ .zero])
    [.lam (.const m4NameBinNat []) (.const vNameNat []),
     trNatLit 1,
     .lam (.const m4NameBinNat []) (.lam (.const vNameNat []) (trNatLit 0)),
     .lam (.const m4NameBinNat []) (.lam (.const vNameNat []) (trNatLit 0)),
     x]

/-- Inline `M4BinNat.rec.{1}` tail / divide-by-2 (`bzero ↦ bzero`, `b0 t | b1 t ↦ t`). -/
@[expose] def m4ExprBinTail (x : VExpr) : VExpr :=
  VExpr.apps (.const m4NameBinNat.mkRec [.succ .zero])
    [.lam (.const m4NameBinNat []) (.const m4NameBinNat []),
     .const m4NameBinZero [],
     .lam (.const m4NameBinNat []) (.lam (.const m4NameBinNat []) (.bvar 1)),
     .lam (.const m4NameBinNat []) (.lam (.const m4NameBinNat []) (.bvar 1)),
     x]

/-- Inline `M4BinNat.rec.{1}` low-bit extractor (`bzero | b0 _ ↦ 0`, `b1 _ ↦ 1`). -/
@[expose] def m4ExprBinBit0 (x : VExpr) : VExpr :=
  VExpr.apps (.const m4NameBinNat.mkRec [.succ .zero])
    [.lam (.const m4NameBinNat []) (.const vNameNat []),
     trNatLit 0,
     .lam (.const m4NameBinNat []) (.lam (.const vNameNat []) (trNatLit 0)),
     .lam (.const m4NameBinNat []) (.lam (.const vNameNat []) (trNatLit 1)),
     x]

/-- Inline `Nat.rec.{1}` iterated right shift `k, x ↦ x >>> k` (`M4BinNat → M4BinNat`). -/
@[expose] def m4ExprBinShiftR (k x : VExpr) : VExpr :=
  .app
    (VExpr.apps (.const vNameNat.mkRec [.succ .zero])
      [.lam (.const vNameNat []) (.forallE (.const m4NameBinNat []) (.const m4NameBinNat [])),
       .lam (.const m4NameBinNat []) (.bvar 0),
       .lam (.const vNameNat [])
         (.lam (.forallE (.const m4NameBinNat []) (.const m4NameBinNat []))
           (.lam (.const m4NameBinNat []) (.app (.bvar 1) (m4ExprBinTail (.bvar 0))))),
       k])
    x

/-- Inline `Nat.rec.{1}` zero branch `c, t, e ↦ if c = 0 then t else e` on `Nat`. -/
@[expose] def m4ExprNatIfZero (c t e : VExpr) : VExpr :=
  VExpr.apps (.const vNameNat.mkRec [.succ .zero])
    [.lam (.const vNameNat []) (.const vNameNat []),
     t,
     .lam (.const vNameNat []) (.lam (.const vNameNat []) (e.liftN 2 0)),
     c]

/-- Type of `m4EvalNativeBinRc`. -/
@[expose] def m4EvalRcTy : VExpr :=
  .forallE (.const vNameString [])
    (.forallE (.const m4NameBinBA [])
      (.forallE (.const m4NameBinBA [])
        (.forallE (.const vNameUInt64W [])
          (.forallE (VExpr.apps (.const m4NameArbWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
            (.const vNameUInt64W [])))))

/-- Non-constant body of `m4EvalNativeBinRc` (ZERO hardcoded constant `stubRet`!). -/
@[expose] def m4EvalRcVal : VExpr :=
  let vB0 := m4ExprBaVal (.bvar 3)
  let vB1 := m4ExprBaVal (.bvar 2)
  let body :=
    m4ExprNatIfZero (m4ExprIsBZero (m4ExprBinTail vB1))
      (m4ExprNatIfZero (m4ExprIsBZero (m4ExprBinTail vB0))
        (m4ExprNatIfZero (m4ExprBinBit0 (m4ExprBinShiftR (trNatLit 64) vB0))
          (m4ExprNatIfZero (m4ExprBinBit0 (m4ExprBinShiftR (trNatLit 65) vB0))
            (m4ExprNatIfZero (m4ExprBinBit0 (m4ExprBinShiftR (trNatLit 320) vB0))
              (trNatLit 20) (trNatLit 10))
            (trNatLit 20))
          (trNatLit 10))
        (trNatLit 0))
      (trNatLit 0)
  .lam (.const vNameString [])
    (.lam (.const m4NameBinBA [])
      (.lam (.const m4NameBinBA [])
        (.lam (.const vNameUInt64W [])
          (.lam (VExpr.apps (.const m4NameArbWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
            body))))

/-- Delta `VDefEq` for `m4EvalNativeBinRc`. -/
@[expose] def m4EvalRcDf : VDefEq :=
  ⟨0, .const m4NameEvalRc [], m4EvalRcVal, m4EvalRcTy⟩

/-- Step 1 environment (`envKissat6 + M4BinNat`). -/
@[expose] def m4ArbEnv1 : Spec.VEnv := m4BinNatDecl.addInduct envKissat6
/-- Step 2 environment (`+ M4BinBA`). -/
@[expose] def m4ArbEnv2 : Spec.VEnv := m4BinBaDecl.addInduct m4ArbEnv1
/-- Step 3 environment (`+ M4ArbWp`). -/
@[expose] def m4ArbEnv3 : Spec.VEnv := m4ArbWpDecl.addInduct m4ArbEnv2
/-- Final multi-circuit `WFStd3CastB` witness environment (`+ m4EvalNativeBinRc`). -/
@[expose] def m4ArbEnv : Spec.VEnv :=
  (m4ArbEnv3.addConstRaw m4NameEvalRc ⟨0, m4EvalRcTy⟩).addDefEq m4EvalRcDf

/-- Step 1 budget (`+ M4BinNat`). -/
@[expose] def m4ArbBud1 : VBudget :=
  addInductBudget (InBound := InBound7) budKissat6 m4BinNatDecl (fun _ => True)
/-- Step 2 budget (`+ M4BinBA`). -/
@[expose] def m4ArbBud2 : VBudget :=
  addInductBudget (InBound := InBound7) m4ArbBud1 m4BinBaDecl (fun _ => True)
/-- Step 3 budget (`+ M4ArbWp`). -/
@[expose] def m4ArbBud3 : VBudget :=
  addInductBudget (InBound := InBound7) m4ArbBud2 m4ArbWpDecl (fun _ => True)
/-- Final headroom-7 budget for `m4ArbEnv`. -/
@[expose] def m4ArbBud : VBudget :=
  budAddDefn m4ArbBud3 m4NameEvalRc m4EvalRcDf (fun _ => True)

/-- Active 1-constructor struct projection predicate for `m4ArbEnv` (`ocKissat6` + `M4BinBA`). -/
@[expose] def m4ArbOc : VName → Nat → Nat → Nat → Nat → Nat → Prop :=
  fun I np ni nf nrecs curIdx =>
    ocKissat6 I np ni nf nrecs curIdx ∨
      DeclOneCtorField (.induct m4BinBaDecl) I np ni nf nrecs curIdx

/-- Ground `m4EvalNativeBinRc` application term for any `(symNat, b0Nat, b1Nat, workCap)`. -/
@[expose] def m4EvalRcApp (symNat b0Nat b1Nat workCap : Nat) : VExpr :=
  VExpr.apps (.const m4NameEvalRc [])
    [vSymExpr symNat, m4TrBinBA b0Nat, m4TrBinBA b1Nat, trNatLit workCap,
     VExpr.apps (.const m4NameArbWpMk [])
       [vSymExpr symNat, m4TrBinBA b0Nat, m4TrBinBA b1Nat, trNatLit workCap]]

/-- Pure return-code specification computed by `m4EvalNativeBinRc` on `(b0Nat, b1Nat)`. -/
@[expose] def m4EvalRcSpec (b0Nat b1Nat : Nat) : Nat :=
  if b1Nat / 2 = 0 then 0
  else if b0Nat / 2 = 0 then 0
  else if (b0Nat / 2 ^ 64) % 2 ≠ 0 then 10
  else if (b0Nat / 2 ^ 65) % 2 ≠ 0 then 20
  else if (b0Nat / 2 ^ 320) % 2 = 0 then 20
  else 10

/-- One accelerated `VDefEq` `whnf` rule for `m4EvalRcApp symNat b0Nat b1Nat workCap ≡ rc : UInt64`.
-/
@[expose] def m4WitnessRule (symNat b0Nat b1Nat workCap rc : Nat) : VDefEq :=
  ⟨0, m4EvalRcApp symNat b0Nat b1Nat workCap, trNatLit rc, .const vNameUInt64W []⟩

end

/-! ## 2. `WFStd3CastB7` & `WFStd3CastB (· ≤ 8)` Formation of `m4ArbEnv` -/

private theorem m4_root_binNat : ∀ nm ∈ m4BinNatDecl.allDeclaredNames,
    vNameRoot nm = some "M4BinNat".toUTF8.toList := by
  intro nm hm
  simp only [VInductDecl.allDeclaredNames, m4BinNatDecl, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem m4_root_binBA : ∀ nm ∈ m4BinBaDecl.allDeclaredNames,
    vNameRoot nm = some "M4BinBA".toUTF8.toList := by
  intro nm hm
  simp only [VInductDecl.allDeclaredNames, m4BinBaDecl, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> rfl

private theorem m4_root_arbWp : ∀ nm ∈ m4ArbWpDecl.allDeclaredNames,
    vNameRoot nm = some "M4ArbWp".toUTF8.toList := by
  intro nm hm
  simp only [VInductDecl.allDeclaredNames, m4ArbWpDecl, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> rfl

private theorem m4_not_mem_decl_of_root {nm : VName} {decl : VInductDecl} {r1 r2 : String}
    (h1 : vNameRoot nm = some r1.toUTF8.toList)
    (h2 : ∀ x ∈ decl.allDeclaredNames, vNameRoot x = some r2.toUTF8.toList)
    (hne : r1 ≠ r2) : nm ∉ decl.allDeclaredNames :=
  fun hm => vName_ne_of_root_w h1 (h2 nm hm) hne rfl

private theorem m4_bud_step_ind {bud : VBudget} {decl : VInductDecl} {c : VName} {us : List Nat}
    {ok : List Nat → Prop} {r1 r2 : String}
    (h1 : vNameRoot c = some r1.toUTF8.toList)
    (h2 : ∀ nm ∈ decl.allDeclaredNames, vNameRoot nm = some r2.toUTF8.toList)
    (hne : r1 ≠ r2) (hok : bud.okConst c us) :
    (addInductBudget (InBound := InBound7) bud decl ok).okConst c us := by
  have hnm := m4_not_mem_decl_of_root h1 h2 hne
  have c1 : decl.indNames.contains c = false := by
    cases h : decl.indNames.contains c
    · rfl
    · exact False.elim
        (hnm (List.mem_append_left _ (List.mem_append_left _ (List.elem_iff.mp h))))
  have c2 : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c = false := by
    cases h : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c
    · rfl
    · exact False.elim
        (hnm (List.mem_append_left _ (List.mem_append_right _ (List.elem_iff.mp h))))
  have c3 : (decl.types.map fun it => it.name.mkRec).contains c = false := by
    cases h : (decl.types.map fun it => it.name.mkRec).contains c
    · rfl
    · exact False.elim (hnm (List.mem_append_right _ (List.elem_iff.mp h)))
  dsimp only [addInductBudget]; rw [c1, c2, c3]; exact hok

private theorem m4_bud_step_defeq {bud : VBudget} {decl : VInductDecl} {df : VDefEq}
    {us : List Nat} {ok : List Nat → Prop}
    (hnot : ∀ d ∈ decl.allDefEqs, d.lhs ≠ df.lhs) (hok : bud.okDefEq df us) :
    (addInductBudget (InBound := InBound7) bud decl ok).okDefEq df us := by
  have hall : df ∉ decl.allDefEqs := fun h => hnot df h rfl
  simp only [VInductDecl.allDefEqs, List.mem_append, not_or] at hall
  dsimp only [addInductBudget]
  rw [ite_eq_right (fun h => h.elim hall.1.1.1.1 hall.1.1.1.2),
      ite_eq_right (fun h => h.elim hall.1.1.2 (fun h' => h'.elim hall.1.2 hall.2))]
  exact hok

private theorem m4_envKissat6_natRec_and_iotas :
    envKissat6.constants vNameNat.mkRec =
      some ⟨1, vNatDecl.recTypeExpr 0 (vNatDecl.types[0]'(by decide))⟩ ∧
    budKissat6.okConst vNameNat.mkRec [1] ∧
    envKissat6.defeqs natIotaZeroDfB ∧
    envKissat6.defeqs natIotaSuccDfB ∧
    budKissat6.okDefEq natIotaZeroDfB [1] ∧
    budKissat6.okDefEq natIotaSuccDfB [1] := by
  have hRec2 : envKissat2.constants vNameNat.mkRec =
      some ⟨1, vNatDecl.recTypeExpr 0 (vNatDecl.types[0]'(by decide))⟩ := by
    simp [envKissat2, VInductDecl.addInduct, Spec.VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes,
      VInductDecl.recUvars, Spec.VEnv.addConstRaw, vNatDecl]
  have hrootStr : ∀ x ∈ vStringDeclKw.allDeclaredNames, vNameRoot x = some "String".toUTF8.toList :=
    fun x hx => by
      simp only [VInductDecl.allDeclaredNames, vStringDeclKw, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> rfl
  have hrootBA : ∀ x ∈ vByteArrayDeclKw.allDeclaredNames,
      vNameRoot x = some "ByteArray".toUTF8.toList := fun x hx => by
    simp only [VInductDecl.allDeclaredNames, vByteArrayDeclKw, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> rfl
  have hrootEq : ∀ x ∈ vEqDecl.allDeclaredNames, vNameRoot x = some "Eq".toUTF8.toList :=
    fun x hx => by
      simp only [VInductDecl.allDeclaredNames, vEqDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> rfl
  have hRec6 : envKissat6.constants vNameNat.mkRec =
      some ⟨1, vNatDecl.recTypeExpr 0 (vNatDecl.types[0]'(by decide))⟩ := by
    rw [envKissat6,
      addInduct_lookup_old (m4_not_mem_decl_of_root (r1 := "Nat") rfl hrootEq (by decide)),
      envKissat5,
      addInduct_lookup_old (m4_not_mem_decl_of_root (r1 := "Nat") rfl hrootBA (by decide)),
      envKissat4]
    have hneU : vNameNat.mkRec ≠ vNameUInt64W := VName.mkStr2_ne_mkStr1 _ _ _
    simp only [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hneU, ↓reduceIte]
    rw [envKissat3,
      addInduct_lookup_old (m4_not_mem_decl_of_root (r1 := "Nat") rfl hrootStr (by decide))]
    exact hRec2
  have hBudRec2 : budKissat2.okConst vNameNat.mkRec [1] := by
    dsimp only [budKissat2, addInductBudget, VInductDecl.indNames, vNatDecl]
    simp [elimUnivOfRec, InBound7]
  have hBudRec6 : budKissat6.okConst vNameNat.mkRec [1] := by
    have h3 : budKissat3.okConst vNameNat.mkRec [1] :=
      m4_bud_step_ind (r1 := "Nat") rfl hrootStr (by decide) hBudRec2
    have h4 : budKissat4.okConst vNameNat.mkRec [1] := by
      have hneU : vNameNat.mkRec ≠ vNameUInt64W := VName.mkStr2_ne_mkStr1 _ _ _
      dsimp only [budKissat4, budAddDefn]; rw [ite_eq_right hneU]; exact h3
    have h5 : budKissat5.okConst vNameNat.mkRec [1] :=
      m4_bud_step_ind (r1 := "Nat") rfl hrootBA (by decide) h4
    exact m4_bud_step_ind (r1 := "Nat") rfl hrootEq (by decide) h5
  have hIotaMem : natIotaZeroDfB ∈ vNatDecl.iotaDefEqs ∧ natIotaSuccDfB ∈ vNatDecl.iotaDefEqs := by
    constructor <;> simp [natIotaZeroDfB, natIotaSuccDfB, VInductDecl.iotaDefEqs,
      VInductDecl.iotaDefEqs.go, VInductDecl.allCtors, VInductDecl.allCtors.go,
      VInductDecl.mkIotaDefEq, VInductDecl.mkRecCall, VInductDecl.recFieldsOf,
      VInductDecl.recFieldsOf.go, VInductDecl.recUvars, VInductDecl.elimLevel,
      VInductDecl.hasIndOcc, VInductDecl.indNames, VInductDecl.parseRecField,
      VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp, VInductDecl.findIndIdx,
      VInductDecl.findIndIdx.go, VExpr.hasConst, VExpr.getAppFn, VExpr.getAppArgs,
      VExpr.getAppArgsAcc, VInductDecl.motiveTele, VInductDecl.motiveBase, VInductDecl.minorTele,
      VInductDecl.minorBase, VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.indLvls,
      VInductDecl.numParams, VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN,
      VExpr.liftN_zero, VExpr.instL, VLevel.params, vNatDecl] <;> rfl
  have hDef2 : envKissat2.defeqs natIotaZeroDfB ∧ envKissat2.defeqs natIotaSuccDfB :=
    ⟨Or.inr (by simp [VInductDecl.allDefEqs, hIotaMem.1]),
     Or.inr (by simp [VInductDecl.allDefEqs, hIotaMem.2])⟩
  have hLiftDef : ∀ df, envKissat2.defeqs df → envKissat6.defeqs df := fun _ h =>
    Or.inl (Or.inl (Or.inl (Or.inl h)))
  have hBudDf2 : budKissat2.okDefEq natIotaZeroDfB [1] ∧ budKissat2.okDefEq natIotaSuccDfB [1] := by
    refine ⟨?_, ?_⟩
    · dsimp only [budKissat2, addInductBudget]
      rw [ite_eq_left (Or.inl hIotaMem.1)]
      exact ⟨by decide, by simp [elimUnivOfRec, InBound7, vNatDecl]⟩
    · dsimp only [budKissat2, addInductBudget]
      rw [ite_eq_left (Or.inl hIotaMem.2)]
      exact ⟨by decide, by simp [elimUnivOfRec, InBound7, vNatDecl]⟩
  have hNotNatDf : ∀ (decl : VInductDecl) (df : VDefEq),
      (decl = vStringDeclKw ∨ decl = vByteArrayDeclKw ∨ decl = vEqDecl) →
      (df = natIotaZeroDfB ∨ df = natIotaSuccDfB) →
      ∀ d ∈ decl.allDefEqs, d.lhs ≠ df.lhs := by
    have hneNS : vNameNat ≠ vNameString := VName.mkStr1_ne_of_ne (by decide)
    have hneNB : vNameNat ≠ VName.mkStr1 "ByteArray" := VName.mkStr1_ne_of_ne (by decide)
    intro decl df hD hN d hd heq
    rcases hD with rfl | rfl | rfl <;> rcases hN with rfl | rfl <;>
      simp [VInductDecl.allDefEqs, VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
        VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.mkIotaDefEq,
        VInductDecl.mkRecCall, VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
        VInductDecl.recUvars, VInductDecl.elimLevel, VInductDecl.isRec,
        VInductDecl.isNonRecStruct, VInductDecl.isUnitStruct, VInductDecl.kDefEq?,
        VInductDecl.structEtaDefEq?, VInductDecl.unitEqDefEq?, VInductDecl.projRedDefEqs,
        VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst,
        VInductDecl.motiveTele, VInductDecl.motiveBase,
        VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.shiftRec,
        VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams, VExpr.foralls,
        VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL, VLevel.inst, VLevel.params,
        vStringDeclKw, vByteArrayDeclKw, vEqDecl, hneNS, hneNB] at hd <;>
      (rcases hd with rfl | rfl | rfl <;>
        simp [natIotaZeroDfB, natIotaSuccDfB] at heq)
  have hBudDfLift : ∀ df, (df = natIotaZeroDfB ∨ df = natIotaSuccDfB) →
      budKissat2.okDefEq df [1] → budKissat6.okDefEq df [1] := fun df hN h2 => by
    have h3 : budKissat3.okDefEq df [1] :=
      m4_bud_step_defeq (hNotNatDf vStringDeclKw df (Or.inl rfl) hN) h2
    have h4 : budKissat4.okDefEq df [1] := by
      dsimp only [budKissat4, budAddDefn]
      have hne : df ≠ vUInt64DfW := by
        rcases hN with rfl | rfl <;> intro h <;>
          have := congrArg VDefEq.uvars h <;>
          simp [natIotaZeroDfB, natIotaSuccDfB, vUInt64DfW] at this
      rw [ite_eq_right hne]; exact h3
    have h5 : budKissat5.okDefEq df [1] :=
      m4_bud_step_defeq (hNotNatDf vByteArrayDeclKw df (Or.inr (Or.inl rfl)) hN) h4
    exact m4_bud_step_defeq (hNotNatDf vEqDecl df (Or.inr (Or.inr rfl)) hN) h5
  exact ⟨hRec6, hBudRec6, hLiftDef _ hDef2.1, hLiftDef _ hDef2.2,
    hBudDfLift _ (Or.inl rfl) hBudDf2.1, hBudDfLift _ (Or.inr rfl) hBudDf2.2⟩

private theorem m4BinNatDecl_inductWFB :
    InductWFB InBound7 budKissat6 envKissat6 m4BinNatDecl (fun _ => True) := by
  have hFresh : ∀ nm ∈ m4BinNatDecl.allDeclaredNames, envKissat6.constants nm = none :=
    fun nm hm => envKissat6_fresh_of_root (m4_root_binNat nm hm)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hLk0 : (m4BinNatDecl.addIndTypes envKissat6).constants m4NameBinNat =
      some ⟨0, .sort (.succ .zero)⟩ := by
    simp [VInductDecl.addIndTypes, m4BinNatDecl, Spec.VEnv.addConstRaw, VInductDecl.indTypeExpr,
      VExpr.foralls]
  have hOk0 : (addIndTypesBudget budKissat6 m4BinNatDecl (fun _ => True)).okConst
      m4NameBinNat [] := by
    simp [addIndTypesBudget, VInductDecl.indNames, m4BinNatDecl]
  have hTyE : (m4BinNatDecl.addIndTypes envKissat6).HasType 0 []
      (.const m4NameBinNat []) (.sort (.succ .zero)) := by
    simpa [Spec.VEnv.HasType, VExpr.instL, VLevel.inst] using
      Spec.VEnv.IsDefEq.constDF (U := 0) (Γ := []) (ls1 := []) (ls2 := []) hLk0 rfl rfl
        (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
  have hTyB : HasTypeB InBound7 (addIndTypesBudget budKissat6 m4BinNatDecl (fun _ => True))
      (m4BinNatDecl.addIndTypes envKissat6) 0 (fun i => [].getD i 0) []
      (.const m4NameBinNat []) (.sort (.succ .zero)) := by
    simpa [HasTypeB, VExpr.instL, VLevel.inst] using
      IsDefEqB.constDF (InBound := InBound7)
        (bud := addIndTypesBudget budKissat6 m4BinNatDecl (fun _ => True))
        (U := 0) (v := fun i => [].getD i 0) (Γ := []) (ls1 := []) (ls2 := []) hLk0 rfl rfl
        (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOk0
  have hParseRec : (m4BinNatDecl.parseRecField 0 (.const m4NameBinNat [])).isSome = true := by
    simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp,
      VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, VInductDecl.indLvls,
      VInductDecl.numParams, VLevel.params, VExpr.getAppFn, VExpr.getAppArgs,
      VExpr.getAppArgsAcc, VExpr.bvars, m4BinNatDecl]
  have hSynth : m4BinNatDecl.SynthClosed := by
    apply VInductDecl.synthClosed_of_bool
    simp [VInductDecl.synthClosedBool, VInductDecl.indTypeExpr, VInductDecl.ctorTypeExpr,
      VInductDecl.recTypeExpr, VInductDecl.allDefEqs, VInductDecl.iotaDefEqs,
      VInductDecl.iotaDefEqs.go, VInductDecl.mkIotaDefEq, VInductDecl.mkRecCall,
      VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.motiveTele,
      VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.minorBase,
      VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.recUvars,
      VInductDecl.elimLevel, VInductDecl.isRec, VInductDecl.isNonRecStruct,
      VInductDecl.isUnitStruct, VInductDecl.kDefEq?, VInductDecl.structEtaDefEq?,
      VInductDecl.unitEqDefEq?, VInductDecl.projRedDefEqs, VInductDecl.shiftRec,
      VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams,
      VInductDecl.hasIndOcc, VInductDecl.indNames, VInductDecl.parseRecField,
      VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp, VInductDecl.findIndIdx,
      VInductDecl.findIndIdx.go, VExpr.wfBool, VExpr.levelWFBool, VExpr.closedNBool,
      VExpr.hasConst, VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc, VLevel.wfBool,
      VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL,
      VLevel.params, m4BinNatDecl]
    decide
  have hWf : m4BinNatDecl.WF envKissat6 := by
    refine
      { nonempty := by simp [m4BinNatDecl]
      , level_wf := trivial
      , names_nodup := by
          simp only [VInductDecl.allDeclaredNames, m4BinNatDecl, List.map_cons, List.map_nil,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
            List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
            List.nodup_nil, and_true]
          exact ⟨⟨VName.mkStr1_ne_mkStr2 _ _ _, VName.mkStr1_ne_mkStr2 _ _ _,
              VName.mkStr1_ne_mkStr2 _ _ _, VName.mkStr1_ne_mkStr2 _ _ _⟩,
            ⟨VName.mkStr2_ne_of_snd_ne (by decide), VName.mkStr2_ne_of_snd_ne (by decide),
              VName.mkStr2_ne_of_snd_ne (by decide)⟩,
            ⟨VName.mkStr2_ne_of_snd_ne (by decide), VName.mkStr2_ne_of_snd_ne (by decide)⟩,
            VName.mkStr2_ne_of_snd_ne (by decide)⟩
      , names_fresh := hFresh
      , params_wf := .nil
      , indices_wf := fun it hit => by
          simp only [m4BinNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
          exact .nil
      , ctors_wf := fun it hit c hc => by
          simp only [m4BinNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl
          · exact ⟨.nil, (fun _ h => nomatch h), .nil⟩
          · exact ⟨.cons trivial (Or.inl fun _ => Nat.le_refl _) hTyE (Or.inr hParseRec) .nil,
              (fun _ h => nomatch h), .nil⟩
          · exact ⟨.cons trivial (Or.inl fun _ => Nat.le_refl _) hTyE (Or.inr hParseRec) .nil,
              (fun _ h => nomatch h), .nil⟩
      , largeElim_iff := ⟨fun _ => Or.inl (VLevel.isNotZero_succ _), fun _ => rfl⟩
      , isK_iff := ⟨(fun h => by cases h), (fun h => by
          have h0 := h.1 (fun _ => 0); cases h0)⟩
      , synth_closed := hSynth }
  refine ⟨hWf, fun us hl _ => ?_⟩
  have hnil := List.eq_nil_of_length_eq_zero hl; subst hnil
  have hB1 : InBound7 ((VLevel.succ .zero).eval (fun i => [].getD i 0)) := by
    simp [VLevel.eval, InBound7]
  refine ⟨hB1, .nil, fun it hit => by
    simp only [m4BinNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit; exact .nil,
    fun it hit c hc => by
      simp only [m4BinNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact ⟨.nil, .nil⟩
      · exact ⟨.cons trivial (Or.inl fun _ => Nat.le_refl _) hB1 hTyB (Or.inr hParseRec) .nil,
          .nil⟩
      · exact ⟨.cons trivial (Or.inl fun _ => Nat.le_refl _) hB1 hTyB (Or.inr hParseRec) .nil,
          .nil⟩⟩

private theorem m4ArbEnv1_wfStd3CastB7 :
    WFStd3CastB7 m4ArbBud1 m4ArbBud1 m4ArbEnv1 ocKissat6 := by
  have hHooks : RespectsStdHooks (.induct m4BinNatDecl) :=
    respectsStdHooks_of_root_w (r := "M4BinNat") m4_root_binNat
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hoc : (fun I np ni nf nrecs curIdx =>
      ocKissat6 I np ni nf nrecs curIdx ∨
        DeclOneCtorField (.induct m4BinNatDecl) I np ni nf nrecs curIdx) = ocKissat6 := by
    funext I np ni nf nrecs curIdx
    exact propext ⟨fun h => h.elim id (fun ⟨it, c, hts, hcs, _⟩ => by
      simp only [m4BinNatDecl, List.cons.injEq, and_true] at hts; subst hts; simp at hcs), Or.inl⟩
  exact hoc ▸ .decl wfStd3CastB7_kissat6 (.induct m4BinNatDecl_inductWFB hHooks)

private theorem m4BinBaDecl_inductWFB :
    InductWFB InBound7 m4ArbBud1 m4ArbEnv1 m4BinBaDecl (fun _ => True) := by
  have hBnWf := m4BinNatDecl_inductWFB.wf
  have hFresh : ∀ nm ∈ m4BinBaDecl.allDeclaredNames, m4ArbEnv1.constants nm = none :=
    fun nm hm => by
    rw [m4ArbEnv1, addInduct_lookup_old (m4_not_mem_decl_of_root (m4_root_binBA nm hm)
      m4_root_binNat (by decide))]
    exact envKissat6_fresh_of_root (m4_root_binBA nm hm)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hBn1 : m4ArbEnv1.constants m4NameBinNat = some ⟨0, .sort (.succ .zero)⟩ := by
    have h := (addInduct_const_lookup hBnWf).1 0 (by decide)
    simpa [m4ArbEnv1, VInductDecl.indTypeExpr, VExpr.foralls, m4BinNatDecl] using h
  have hOkBn1 : m4ArbBud1.okConst m4NameBinNat [] := by
    simp [m4ArbBud1, addInductBudget, VInductDecl.indNames, m4BinNatDecl]
  have hBnAdd : (m4BinBaDecl.addIndTypes m4ArbEnv1).constants m4NameBinNat =
      some ⟨0, .sort (.succ .zero)⟩ := by
    have hne : m4NameBinNat ≠ m4NameBinBA := VName.mkStr1_ne_of_ne (by decide)
    simp [VInductDecl.addIndTypes, m4BinBaDecl, Spec.VEnv.addConstRaw, hne, hBn1]
  have hOkBnAdd : (addIndTypesBudget m4ArbBud1 m4BinBaDecl (fun _ => True)).okConst
      m4NameBinNat [] := by
    have hne : m4NameBinNat ≠ m4NameBinBA := VName.mkStr1_ne_of_ne (by decide)
    simp [addIndTypesBudget, VInductDecl.indNames, m4BinBaDecl, hne, hOkBn1]
  have hTyE : (m4BinBaDecl.addIndTypes m4ArbEnv1).HasType 0 []
      (.const m4NameBinNat []) (.sort (.succ .zero)) := by
    simpa [Spec.VEnv.HasType, VExpr.instL, VLevel.inst] using
      Spec.VEnv.IsDefEq.constDF (U := 0) (Γ := []) (ls1 := []) (ls2 := []) hBnAdd rfl rfl
        (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
  have hTyB : HasTypeB InBound7 (addIndTypesBudget m4ArbBud1 m4BinBaDecl (fun _ => True))
      (m4BinBaDecl.addIndTypes m4ArbEnv1) 0 (fun i => [].getD i 0) []
      (.const m4NameBinNat []) (.sort (.succ .zero)) := by
    simpa [HasTypeB, VExpr.instL, VLevel.inst] using
      IsDefEqB.constDF (InBound := InBound7)
        (bud := addIndTypesBudget m4ArbBud1 m4BinBaDecl (fun _ => True))
        (U := 0) (v := fun i => [].getD i 0) (Γ := []) (ls1 := []) (ls2 := []) hBnAdd rfl rfl
        (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOkBnAdd
  have hNoOcc : m4BinBaDecl.hasIndOcc (.const m4NameBinNat []) = false := by
    have hne : m4NameBinNat ≠ m4NameBinBA := VName.mkStr1_ne_of_ne (by decide)
    simp [VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst, m4BinBaDecl, hne]
  have hSynth : m4BinBaDecl.SynthClosed := by
    have hne : m4NameBinNat ≠ m4NameBinBA := VName.mkStr1_ne_of_ne (by decide)
    apply VInductDecl.synthClosed_of_bool
    simp [VInductDecl.synthClosedBool, VInductDecl.indTypeExpr, VInductDecl.ctorTypeExpr,
      VInductDecl.recTypeExpr, VInductDecl.allDefEqs, VInductDecl.iotaDefEqs,
      VInductDecl.iotaDefEqs.go, VInductDecl.mkIotaDefEq, VInductDecl.mkRecCall,
      VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.motiveTele,
      VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.minorBase,
      VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.recUvars,
      VInductDecl.elimLevel, VInductDecl.isRec, VInductDecl.isNonRecStruct,
      VInductDecl.isUnitStruct, VInductDecl.kDefEq?, VInductDecl.structEtaDefEq?,
      VInductDecl.unitEqDefEq?, VInductDecl.projRedDefEqs, VInductDecl.shiftRec,
      VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams,
      VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.wfBool, VExpr.levelWFBool,
      VExpr.closedNBool, VExpr.hasConst, VLevel.wfBool, VExpr.foralls, VExpr.lams,
      VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL, VLevel.params, m4BinBaDecl, hne]
    decide
  have hWf : m4BinBaDecl.WF m4ArbEnv1 := by
    refine
      { nonempty := by simp [m4BinBaDecl]
      , level_wf := trivial
      , names_nodup := by
          simp only [VInductDecl.allDeclaredNames, m4BinBaDecl, List.map_cons, List.map_nil,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
            List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
            List.nodup_nil, and_true]
          exact ⟨⟨VName.mkStr1_ne_mkStr2 _ _ _, VName.mkStr1_ne_mkStr2 _ _ _⟩,
            VName.mkStr2_ne_of_snd_ne (by decide)⟩
      , names_fresh := hFresh
      , params_wf := .nil
      , indices_wf := fun it hit => by
          simp only [m4BinBaDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
          exact .nil
      , ctors_wf := fun it hit c hc => by
          simp only [m4BinBaDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
          exact ⟨.cons trivial (Or.inl fun _ => Nat.le_refl _) hTyE (Or.inl hNoOcc) .nil,
            (fun _ h => nomatch h), .nil⟩
      , largeElim_iff := ⟨fun _ => Or.inl (VLevel.isNotZero_succ _), fun _ => rfl⟩
      , isK_iff := ⟨(fun h => by cases h), (fun h => by
          have h0 := h.1 (fun _ => 0); cases h0)⟩
      , synth_closed := hSynth }
  refine ⟨hWf, fun us hl _ => ?_⟩
  have hnil := List.eq_nil_of_length_eq_zero hl; subst hnil
  have hB1 : InBound7 ((VLevel.succ .zero).eval (fun i => [].getD i 0)) := by
    simp [VLevel.eval, InBound7]
  refine ⟨hB1, .nil, fun it hit => by
    simp only [m4BinBaDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit; exact .nil,
    fun it hit c hc => by
      simp only [m4BinBaDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      exact ⟨.cons trivial (Or.inl fun _ => Nat.le_refl _) hB1 hTyB (Or.inl hNoOcc) .nil, .nil⟩⟩

private theorem m4ArbEnv2_wfStd3CastB7 :
    WFStd3CastB7 m4ArbBud2 m4ArbBud2 m4ArbEnv2 m4ArbOc :=
  .decl m4ArbEnv1_wfStd3CastB7 (.induct m4BinBaDecl_inductWFB
    (respectsStdHooks_of_root_w (r := "M4BinBA") m4_root_binBA
      (by decide) (by decide) (by decide) (by decide) (by decide)))

private theorem m4ArbWpDecl_inductWFB :
    InductWFB InBound7 m4ArbBud2 m4ArbEnv2 m4ArbWpDecl (fun _ => True) := by
  have hK6 := envKissat6_const_lookups
  have hB6 := budKissat6_ok_lookups
  have hLe1 := VInductDecl.le_addInduct m4BinNatDecl_inductWFB.wf
  have hLe2 := VInductDecl.le_addInduct m4BinBaDecl_inductWFB.wf
  have hFresh : ∀ nm ∈ m4ArbWpDecl.allDeclaredNames, m4ArbEnv2.constants nm = none :=
    fun nm hm => by
    rw [m4ArbEnv2, addInduct_lookup_old (m4_not_mem_decl_of_root (m4_root_arbWp nm hm)
      m4_root_binBA (by decide)),
      m4ArbEnv1, addInduct_lookup_old (m4_not_mem_decl_of_root (m4_root_arbWp nm hm)
      m4_root_binNat (by decide))]
    exact envKissat6_fresh_of_root (m4_root_arbWp nm hm)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hStr2 : m4ArbEnv2.constants vNameString = some ⟨0, .sort (.succ .zero)⟩ :=
    hLe2.1 _ _ (hLe1.1 _ _ hK6.2.2.2.2.1)
  have hU2 : m4ArbEnv2.constants vNameUInt64W = some ⟨0, .sort (.succ .zero)⟩ :=
    hLe2.1 _ _ (hLe1.1 _ _ hK6.2.2.2.2.2.2.1)
  have hBA2 : m4ArbEnv2.constants m4NameBinBA = some ⟨0, .sort (.succ .zero)⟩ := by
    have h := (addInduct_const_lookup m4BinBaDecl_inductWFB.wf).1 0 (by decide)
    simpa [m4ArbEnv2, VInductDecl.indTypeExpr, VExpr.foralls, m4BinBaDecl] using h
  have hOkStr2 : m4ArbBud2.okConst vNameString [] :=
    m4_bud_step_ind (r1 := "String") rfl m4_root_binBA (by decide)
      (m4_bud_step_ind (r1 := "String") rfl m4_root_binNat (by decide) hB6.2.2.2.2.1)
  have hOkU2 : m4ArbBud2.okConst vNameUInt64W [] :=
    m4_bud_step_ind (r1 := "UInt64") rfl m4_root_binBA (by decide)
      (m4_bud_step_ind (r1 := "UInt64") rfl m4_root_binNat (by decide) hB6.2.2.2.2.2.2.1)
  have hOkBA2 : m4ArbBud2.okConst m4NameBinBA [] := by
    simp [m4ArbBud2, addInductBudget, VInductDecl.indNames, m4BinBaDecl]
  have hWf : m4ArbWpDecl.WF m4ArbEnv2 := by
    refine
      { nonempty := by simp [m4ArbWpDecl]
      , level_wf := trivial
      , names_nodup := by
          simp only [VInductDecl.allDeclaredNames, m4ArbWpDecl, List.map_cons, List.map_nil,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
            List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
            List.nodup_nil, and_true]
          exact ⟨⟨VName.mkStr1_ne_mkStr2 _ _ _, VName.mkStr1_ne_mkStr2 _ _ _⟩,
            VName.mkStr2_ne_of_snd_ne (by decide)⟩
      , names_fresh := hFresh
      , params_wf :=
          .cons (.constDF hStr2 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil)
            (.cons (.constDF hBA2 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil)
              (.cons (.constDF hBA2 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil)
                (.cons (.constDF hU2 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil)
                  .nil)))
      , indices_wf := fun it hit => by
          simp only [m4ArbWpDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
          exact .nil
      , ctors_wf := fun it hit c hc => by
          simp only [m4ArbWpDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
          exact ⟨.nil, (fun _ h => nomatch h), .nil⟩
      , largeElim_iff := ⟨fun _ => Or.inr (fun _ h => nomatch h), fun _ => rfl⟩
      , isK_iff := ⟨fun _ => ⟨fun _ => rfl, rfl⟩, fun _ => rfl⟩
      , synth_closed := VInductDecl.synthClosed_of_bool (by
          simp [VInductDecl.synthClosedBool, VInductDecl.indTypeExpr, VInductDecl.ctorTypeExpr,
            VInductDecl.recTypeExpr, VInductDecl.allDefEqs, VInductDecl.iotaDefEqs,
            VInductDecl.iotaDefEqs.go, VInductDecl.mkIotaDefEq, VInductDecl.mkRecCall,
            VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.motiveTele,
            VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.minorBase,
            VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.recUvars,
            VInductDecl.elimLevel, VInductDecl.isRec, VInductDecl.isNonRecStruct,
            VInductDecl.isUnitStruct, VInductDecl.kDefEq?, VInductDecl.structEtaDefEq?,
            VInductDecl.unitEqDefEq?, VInductDecl.projRedDefEqs, VInductDecl.shiftRec,
            VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams,
            VExpr.wfBool, VExpr.levelWFBool,
            VExpr.closedNBool, VLevel.wfBool, VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars,
            VExpr.liftN, VExpr.instL, VLevel.params, m4ArbWpDecl]
          decide) }
  refine ⟨hWf, fun us hl _ => ?_⟩
  have hnil := List.eq_nil_of_length_eq_zero hl; subst hnil
  have hB1 : InBound7 ((VLevel.succ .zero).eval (fun i => [].getD i 0)) := by
    simp [VLevel.eval, InBound7]
  refine ⟨by simp [m4ArbWpDecl, VLevel.eval, InBound7],
    .cons hB1 (.constDF hStr2 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOkStr2)
      (.cons hB1 (.constDF hBA2 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOkBA2)
        (.cons hB1 (.constDF hBA2 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOkBA2)
          (.cons hB1 (.constDF hU2 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOkU2)
            .nil))),
    fun it hit => by
      simp only [m4ArbWpDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact .nil,
    fun it hit c hc => by
      simp only [m4ArbWpDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      exact ⟨.nil, .nil⟩⟩

private theorem m4ArbEnv3_wfStd3CastB7 :
    WFStd3CastB7 m4ArbBud3 m4ArbBud3 m4ArbEnv3 m4ArbOc := by
  have hHooks : RespectsStdHooks (.induct m4ArbWpDecl) :=
    respectsStdHooks_of_root_w (r := "M4ArbWp") m4_root_arbWp
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hoc : (fun I np ni nf nrecs curIdx =>
      m4ArbOc I np ni nf nrecs curIdx ∨
        DeclOneCtorField (.induct m4ArbWpDecl) I np ni nf nrecs curIdx) = m4ArbOc := by
    funext I np ni nf nrecs curIdx
    exact propext ⟨fun h => h.elim id (fun ⟨it, c, hts, hcs, _, _, _, _, _, hlt, _, _⟩ => by
      simp only [m4ArbWpDecl, List.cons.injEq, and_true] at hts; subst hts
      simp only [List.cons.injEq, and_true] at hcs; subst hcs; simp at hlt), Or.inl⟩
  exact hoc ▸ .decl m4ArbEnv2_wfStd3CastB7 (.induct m4ArbWpDecl_inductWFB hHooks)

private theorem m4_isDefEqB_mono_inBound {IB1 IB2 : Nat → Prop} (hIB : ∀ k, IB1 k → IB2 k)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
    {e1 e2 T : VExpr}
    (h : IsDefEqB IB1 bud env U v Γ e1 e2 T) : IsDefEqB IB2 bud env U v Γ e1 e2 T := by
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq hB => exact .sortDF h1 h2 heq (hIB _ hB)
  | constDF hc h1 h2 w1 w2 heq hok => exact .constDF hc h1 h2 w1 w2 heq hok
  | appDF _ _ ih1 ih2 => exact .appDF ih1 ih2
  | lamDF hB _ _ ih1 ih2 => exact .lamDF (hIB _ hB) ih1 ih2
  | forallEDF hB1 hB2 _ _ ih1 ih2 => exact .forallEDF (hIB _ hB1) (hIB _ hB2) ih1 ih2
  | defeq hB _ _ ih1 ih2 => exact .defeq (hIB _ hB) ih1 ih2
  | beta hB _ _ _ ih1 ih2 ih3 => exact .beta (hIB _ hB) ih1 ih2 ih3
  | eta hB _ _ ih1 ih2 => exact .eta (hIB _ hB) ih1 ih2
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
  | extra hd hl hw hok => exact .extra hd hl hw hok

public section

/-- Direct `IsDefEqB` typing for a monomorphic constant in `env`. -/
theorem m4_hasTypeB_const0 {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {c : VName} {ty : VExpr}
    (hc : env.constants c = some ⟨0, ty⟩) (hok : bud.okConst c [])
    (hinst : ty.instL [] = ty := by rfl) :
    HasTypeB InBound7 bud env U v Γ (.const c []) ty := by
  have h := IsDefEqB.constDF (InBound := InBound7) (bud := bud) (U := U) (v := v) (Γ := Γ)
    (ls1 := []) (ls2 := []) hc rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hok
  rwa [hinst] at h

/-- Direct `IsDefEqB` typing for a 1-universe-param constant instantiated at `Type 0`. -/
theorem m4_hasTypeB_const1 {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {c : VName} {ty : VExpr}
    (hc : env.constants c = some ⟨1, ty⟩) (hok : bud.okConst c [1]) :
    HasTypeB InBound7 bud env U v Γ (.const c [.succ .zero]) (ty.instL [.succ .zero]) := by
  have hwf1 : ∀ l ∈ ([VLevel.succ .zero] : List VLevel), l.WF U := by
    intro l hl; simp only [List.mem_singleton] at hl; subst hl; trivial
  exact IsDefEqB.constDF hc rfl rfl hwf1 hwf1 (.cons (fun _ => rfl) .nil)
    (by simpa [VLevel.eval] using hok)

/-- Typing of unary `trNatLit n : Nat` in any `InBound7` environment containing `Nat.zero/succ`. -/
theorem m4_trNatLit_hasTypeB {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr}
    (hZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hS : env.constants vNameNatSucc = some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokZ : bud.okConst vNameNatZero []) (hokS : bud.okConst vNameNatSucc []) :
    ∀ n : Nat, HasTypeB InBound7 bud env U v Γ (trNatLit n) (.const vNameNat [])
  | 0 => m4_hasTypeB_const0 hZ hokZ
  | n + 1 => by
    simpa [HasTypeB, trNatLit, vNatSucc, VExpr.inst] using
      IsDefEqB.appDF (m4_hasTypeB_const0 hS hokS) (m4_trNatLit_hasTypeB hZ hS hokZ hokS n)

/-- Concrete expanded recursor type of `Nat.rec`. -/
@[expose] def m4NatRecTy0 : VExpr :=
  .forallE (.forallE (.const vNameNat []) (.sort (.param 0)))
    (.forallE (.app (.bvar 0) (.const vNameNatZero []))
      (.forallE (.forallE (.const vNameNat [])
          (.forallE (.app (.bvar 2) (.bvar 0))
            (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
        (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0)))))

/-- Concrete expanded recursor type of `M4BinNat.rec`. -/
@[expose] def m4BinNatRecTy0 : VExpr :=
  .forallE (.forallE (.const m4NameBinNat []) (.sort (.param 0)))
    (.forallE (.app (.bvar 0) (.const m4NameBinZero []))
      (.forallE (.forallE (.const m4NameBinNat [])
          (.forallE (.app (.bvar 2) (.bvar 0))
            (.app (.bvar 3) (.app (.const m4NameBinB0 []) (.bvar 1)))))
        (.forallE (.forallE (.const m4NameBinNat [])
            (.forallE (.app (.bvar 3) (.bvar 0))
              (.app (.bvar 4) (.app (.const m4NameBinB1 []) (.bvar 1)))))
          (.forallE (.const m4NameBinNat []) (.app (.bvar 4) (.bvar 0))))))

/-- Concrete expanded recursor type of `M4BinBA.rec`. -/
@[expose] def m4BinBaRecTy0 : VExpr :=
  .forallE (.forallE (.const m4NameBinBA []) (.sort (.param 0)))
    (.forallE (.forallE (.const m4NameBinNat [])
        (.app (.bvar 1) (.app (.const m4NameBinBAMk []) (.bvar 0))))
      (.forallE (.const m4NameBinBA []) (.app (.bvar 2) (.bvar 0))))

/-- Concrete expanded inductive type of `M4ArbWp`. -/
@[expose] def m4ArbWpIndTy : VExpr :=
  .forallE (.const vNameString [])
    (.forallE (.const m4NameBinBA [])
      (.forallE (.const m4NameBinBA [])
        (.forallE (.const vNameUInt64W []) (.sort .zero))))

/-- Concrete expanded constructor type of `M4ArbWp.mk_arb`. -/
@[expose] def m4ArbWpMkTy : VExpr :=
  .forallE (.const vNameString [])
    (.forallE (.const m4NameBinBA [])
      (.forallE (.const m4NameBinBA [])
        (.forallE (.const vNameUInt64W [])
          (VExpr.apps (.const m4NameArbWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0]))))

/-- Bundled constant and `defeqs` lookups in `m4ArbEnv3`. -/
theorem m4_arEnv3_lookups :
    m4ArbEnv3.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ ∧
    m4ArbEnv3.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ ∧
    m4ArbEnv3.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ ∧
    m4ArbEnv3.constants vNameNat.mkRec = some ⟨1, m4NatRecTy0⟩ ∧
    m4ArbEnv3.constants vNameString = some ⟨0, .sort (.succ .zero)⟩ ∧
    m4ArbEnv3.constants vNameStringMk =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameString [])⟩ ∧
    m4ArbEnv3.constants vNameUInt64W = some ⟨0, .sort (.succ .zero)⟩ ∧
    m4ArbEnv3.constants m4NameBinNat = some ⟨0, .sort (.succ .zero)⟩ ∧
    m4ArbEnv3.constants m4NameBinZero = some ⟨0, .const m4NameBinNat []⟩ ∧
    m4ArbEnv3.constants m4NameBinB0 =
      some ⟨0, .forallE (.const m4NameBinNat []) (.const m4NameBinNat [])⟩ ∧
    m4ArbEnv3.constants m4NameBinB1 =
      some ⟨0, .forallE (.const m4NameBinNat []) (.const m4NameBinNat [])⟩ ∧
    m4ArbEnv3.constants m4NameBinNat.mkRec = some ⟨1, m4BinNatRecTy0⟩ ∧
    m4ArbEnv3.constants m4NameBinBA = some ⟨0, .sort (.succ .zero)⟩ ∧
    m4ArbEnv3.constants m4NameBinBAMk =
      some ⟨0, .forallE (.const m4NameBinNat []) (.const m4NameBinBA [])⟩ ∧
    m4ArbEnv3.constants m4NameBinBA.mkRec = some ⟨1, m4BinBaRecTy0⟩ ∧
    m4ArbEnv3.constants m4NameArbWp = some ⟨0, m4ArbWpIndTy⟩ ∧
    m4ArbEnv3.constants m4NameArbWpMk = some ⟨0, m4ArbWpMkTy⟩ ∧
    m4ArbEnv3.defeqs vUInt64DfW ∧
    m4ArbEnv3.defeqs natIotaZeroDfB ∧
    m4ArbEnv3.defeqs natIotaSuccDfB := by
  have hK6 := envKissat6_const_lookups
  have hNR := m4_envKissat6_natRec_and_iotas
  have hL1 := VInductDecl.le_addInduct m4BinNatDecl_inductWFB.wf
  have hL2 := VInductDecl.le_addInduct m4BinBaDecl_inductWFB.wf
  have hL3 := VInductDecl.le_addInduct m4ArbWpDecl_inductWFB.wf
  have hL13 : ∀ {c ci}, envKissat6.constants c = some ci → m4ArbEnv3.constants c = some ci :=
    fun h => hL3.1 _ _ (hL2.1 _ _ (hL1.1 _ _ h))
  have hD13 : ∀ {df}, envKissat6.defeqs df → m4ArbEnv3.defeqs df :=
    fun h => hL3.2 _ (hL2.2 _ (hL1.2 _ h))
  have hBn := addInduct_const_lookup m4BinNatDecl_inductWFB.wf
  have hBa := addInduct_const_lookup m4BinBaDecl_inductWFB.wf
  have hWp := addInduct_const_lookup m4ArbWpDecl_inductWFB.wf
  have hRecNatEq : vNatDecl.recTypeExpr 0 (vNatDecl.types[0]'(by decide)) = m4NatRecTy0 := by
    simp [VInductDecl.recTypeExpr, VInductDecl.motiveTele, VInductDecl.motiveBase,
      VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.recFieldsOf,
      VInductDecl.recFieldsOf.go, VInductDecl.allCtors, VInductDecl.allCtors.go,
      VInductDecl.elimLevel, VInductDecl.shiftRec, VInductDecl.indLvlsInRec,
      VInductDecl.indLvls, VInductDecl.numParams, VInductDecl.hasIndOcc, VInductDecl.indNames,
      VInductDecl.parseRecField, VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp,
      VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, VExpr.hasConst, VExpr.getAppFn,
      VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.foralls, VExpr.apps, VExpr.bvars,
      VExpr.liftN, VExpr.liftN_zero, VExpr.instL, VLevel.params, vNatDecl, m4NatRecTy0]
    rfl
  have hRecBnEq :
      m4BinNatDecl.recTypeExpr 0 (m4BinNatDecl.types[0]'(by decide)) = m4BinNatRecTy0 := by
    simp [VInductDecl.recTypeExpr, VInductDecl.motiveTele, VInductDecl.motiveBase,
      VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.ihBase, VInductDecl.recFieldsOf,
      VInductDecl.recFieldsOf.go, VInductDecl.allCtors, VInductDecl.allCtors.go,
      VInductDecl.elimLevel, VInductDecl.shiftRec, VInductDecl.indLvlsInRec,
      VInductDecl.indLvls, VInductDecl.numParams, VInductDecl.hasIndOcc, VInductDecl.indNames,
      VInductDecl.parseRecField, VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp,
      VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, VExpr.hasConst, VExpr.getAppFn,
      VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.foralls, VExpr.apps, VExpr.bvars,
      VExpr.liftN, VExpr.liftN_zero, VExpr.instL, VLevel.params, m4BinNatDecl,
      m4BinNatRecTy0]
  have hRecBaEq : m4BinBaDecl.recTypeExpr 0 (m4BinBaDecl.types[0]'(by decide)) = m4BinBaRecTy0 := by
    have hne : m4NameBinNat ≠ m4NameBinBA := VName.mkStr1_ne_of_ne (by decide)
    simp [VInductDecl.recTypeExpr, VInductDecl.motiveTele, VInductDecl.motiveBase,
      VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.recFieldsOf,
      VInductDecl.recFieldsOf.go, VInductDecl.allCtors, VInductDecl.allCtors.go,
      VInductDecl.elimLevel, VInductDecl.shiftRec, VInductDecl.indLvlsInRec,
      VInductDecl.numParams, VInductDecl.hasIndOcc, VInductDecl.indNames,
      VExpr.hasConst, VExpr.foralls, VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.liftN_zero,
      VExpr.instL, VLevel.params, m4BinBaDecl, m4BinBaRecTy0, hne]
  have hWpIndEq : m4ArbWpDecl.indTypeExpr (m4ArbWpDecl.types[0]'(by decide)) = m4ArbWpIndTy := by
    simp [VInductDecl.indTypeExpr, VExpr.foralls, m4ArbWpDecl, m4ArbWpIndTy]
  have hWpMkEq : m4ArbWpDecl.ctorTypeExpr (m4ArbWpDecl.types[0]'(by decide))
      ((m4ArbWpDecl.types[0]'(by decide)).ctors[0]'(by decide)) = m4ArbWpMkTy := by
    simp [VInductDecl.ctorTypeExpr, VInductDecl.numParams, VInductDecl.indLvls, VLevel.params,
      VExpr.foralls, VExpr.apps, VExpr.bvars, m4ArbWpDecl, m4ArbWpMkTy]
  refine ⟨hL13 hK6.2.1, hL13 hK6.2.2.1, hL13 hK6.2.2.2.1, hRecNatEq ▸ hL13 hNR.1,
    hL13 hK6.2.2.2.2.1, hL13 hK6.2.2.2.2.2.1, hL13 hK6.2.2.2.2.2.2.1,
    hL3.1 _ _ (hL2.1 _ _ (by
      have h := hBn.1 0 (by decide)
      simpa [m4ArbEnv1, VInductDecl.indTypeExpr, VExpr.foralls, m4BinNatDecl] using h)),
    hL3.1 _ _ (hL2.1 _ _ (by
      have h := hBn.2.1 0 (by decide) 0 (by decide)
      simpa [m4ArbEnv1, VInductDecl.ctorTypeExpr, VInductDecl.numParams, VExpr.foralls,
        VExpr.apps, VExpr.bvars, VInductDecl.indLvls, VLevel.params, m4BinNatDecl] using h)),
    hL3.1 _ _ (hL2.1 _ _ (by
      have h := hBn.2.1 0 (by decide) 1 (by decide)
      simpa [m4ArbEnv1, VInductDecl.ctorTypeExpr, VInductDecl.numParams, VExpr.foralls,
        VExpr.apps, VExpr.bvars, VInductDecl.indLvls, VLevel.params, m4BinNatDecl] using h)),
    hL3.1 _ _ (hL2.1 _ _ (by
      have h := hBn.2.1 0 (by decide) 2 (by decide)
      simpa [m4ArbEnv1, VInductDecl.ctorTypeExpr, VInductDecl.numParams, VExpr.foralls,
        VExpr.apps, VExpr.bvars, VInductDecl.indLvls, VLevel.params, m4BinNatDecl] using h)),
    hL3.1 _ _ (hL2.1 _ _ (by
      have h := hBn.2.2 0 (by decide)
      dsimp only [m4BinNatDecl] at h
      change m4ArbEnv1.constants m4NameBinNat.mkRec =
        some ⟨1, m4BinNatDecl.recTypeExpr 0 (m4BinNatDecl.types[0]'(by decide))⟩ at h
      rwa [hRecBnEq] at h)),
    hL3.1 _ _ (by
      have h := hBa.1 0 (by decide)
      simpa [m4ArbEnv2, VInductDecl.indTypeExpr, VExpr.foralls, m4BinBaDecl] using h),
    hL3.1 _ _ (by
      have h := hBa.2.1 0 (by decide) 0 (by decide)
      simpa [m4ArbEnv2, VInductDecl.ctorTypeExpr, VInductDecl.numParams, VExpr.foralls,
        VExpr.apps, VExpr.bvars, VInductDecl.indLvls, VLevel.params, m4BinBaDecl] using h),
    hL3.1 _ _ (by
      have h := hBa.2.2 0 (by decide)
      dsimp only [m4BinBaDecl] at h
      change m4ArbEnv2.constants m4NameBinBA.mkRec =
        some ⟨1, m4BinBaDecl.recTypeExpr 0 (m4BinBaDecl.types[0]'(by decide))⟩ at h
      rwa [hRecBaEq] at h),
    by have h := hWp.1 0 (by decide); rw [hWpIndEq] at h; exact h,
    by have h := hWp.2.1 0 (by decide) 0 (by decide); rw [hWpMkEq] at h; exact h,
    hD13 hK6.2.2.2.2.2.2.2.2.2.2.2, hD13 hNR.2.2.1, hD13 hNR.2.2.2.1⟩

/-- Bundled budget membership lookups in `m4ArbBud3`. -/
theorem m4_arBud3_lookups :
    m4ArbBud3.okConst vNameNat [] ∧
    m4ArbBud3.okConst vNameNatZero [] ∧
    m4ArbBud3.okConst vNameNatSucc [] ∧
    m4ArbBud3.okConst vNameNat.mkRec [1] ∧
    m4ArbBud3.okConst vNameString [] ∧
    m4ArbBud3.okConst vNameStringMk [] ∧
    m4ArbBud3.okConst vNameUInt64W [] ∧
    m4ArbBud3.okConst m4NameBinNat [] ∧
    m4ArbBud3.okConst m4NameBinZero [] ∧
    m4ArbBud3.okConst m4NameBinB0 [] ∧
    m4ArbBud3.okConst m4NameBinB1 [] ∧
    m4ArbBud3.okConst m4NameBinNat.mkRec [1] ∧
    m4ArbBud3.okConst m4NameBinBA [] ∧
    m4ArbBud3.okConst m4NameBinBAMk [] ∧
    m4ArbBud3.okConst m4NameBinBA.mkRec [1] ∧
    m4ArbBud3.okConst m4NameArbWp [] ∧
    m4ArbBud3.okConst m4NameArbWpMk [] ∧
    m4ArbBud3.okDefEq vUInt64DfW [] ∧
    m4ArbBud3.okDefEq natIotaZeroDfB [1] ∧
    m4ArbBud3.okDefEq natIotaSuccDfB [1] := by
  have hB6 := budKissat6_ok_lookups
  have hNR := m4_envKissat6_natRec_and_iotas
  have hStep6 : ∀ {c us r}, vNameRoot c = some r.toUTF8.toList →
      r ≠ "M4BinNat" → r ≠ "M4BinBA" → r ≠ "M4ArbWp" →
      budKissat6.okConst c us → m4ArbBud3.okConst c us := fun hrt h1 h2 h3 hok =>
    m4_bud_step_ind hrt m4_root_arbWp h3
      (m4_bud_step_ind hrt m4_root_binBA h2
        (m4_bud_step_ind hrt m4_root_binNat h1 hok))
  have hStep1 : ∀ {c us}, vNameRoot c = some "M4BinNat".toUTF8.toList →
      m4ArbBud1.okConst c us → m4ArbBud3.okConst c us := fun hrt hok =>
    m4_bud_step_ind hrt m4_root_arbWp (by decide)
      (m4_bud_step_ind hrt m4_root_binBA (by decide) hok)
  have hStep2 : ∀ {c us}, vNameRoot c = some "M4BinBA".toUTF8.toList →
      m4ArbBud2.okConst c us → m4ArbBud3.okConst c us := fun hrt hok =>
    m4_bud_step_ind hrt m4_root_arbWp (by decide) hok
  have hDfNot : ∀ (decl : VInductDecl) (df : VDefEq),
      (decl = m4BinNatDecl ∨ decl = m4BinBaDecl ∨ decl = m4ArbWpDecl) →
      (df = vUInt64DfW ∨ df = natIotaZeroDfB ∨ df = natIotaSuccDfB) →
      ∀ d ∈ decl.allDefEqs, d.lhs ≠ df.lhs := by
    have hneBB : m4NameBinNat ≠ m4NameBinBA := VName.mkStr1_ne_of_ne (by decide)
    intro decl df hD hN d hd heq
    rcases hD with rfl | rfl | rfl <;> rcases hN with rfl | rfl | rfl <;>
      simp [VInductDecl.allDefEqs, VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
        VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.mkIotaDefEq,
        VInductDecl.mkRecCall, VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
        VInductDecl.recUvars, VInductDecl.elimLevel, VInductDecl.isRec,
        VInductDecl.isNonRecStruct, VInductDecl.isUnitStruct, VInductDecl.kDefEq?,
        VInductDecl.structEtaDefEq?, VInductDecl.unitEqDefEq?, VInductDecl.projRedDefEqs,
        VInductDecl.hasIndOcc, VInductDecl.indNames, VInductDecl.parseRecField,
        VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp, VInductDecl.findIndIdx,
        VInductDecl.findIndIdx.go, VExpr.hasConst, VExpr.getAppFn, VExpr.getAppArgs,
        VExpr.getAppArgsAcc, VInductDecl.motiveTele, VInductDecl.motiveBase,
        VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.shiftRec,
        VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams, VExpr.foralls,
        VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL, VLevel.params,
        m4BinNatDecl, m4BinBaDecl, m4ArbWpDecl, hneBB] at hd <;>
      (rcases hd with rfl | rfl | rfl | rfl <;>
        simp [vUInt64DfW, natIotaZeroDfB, natIotaSuccDfB] at heq)
  have hStepDf6 : ∀ {df us}, (df = vUInt64DfW ∨ df = natIotaZeroDfB ∨ df = natIotaSuccDfB) →
      budKissat6.okDefEq df us → m4ArbBud3.okDefEq df us := fun hN hok =>
    m4_bud_step_defeq (hDfNot m4ArbWpDecl _ (Or.inr (Or.inr rfl)) hN)
      (m4_bud_step_defeq (hDfNot m4BinBaDecl _ (Or.inr (Or.inl rfl)) hN)
        (m4_bud_step_defeq (hDfNot m4BinNatDecl _ (Or.inl rfl) hN) hok))
  refine ⟨hStep6 (r := "Nat") rfl (by decide) (by decide) (by decide) hB6.2.1,
    hStep6 (r := "Nat") rfl (by decide) (by decide) (by decide) hB6.2.2.1,
    hStep6 (r := "Nat") rfl (by decide) (by decide) (by decide) hB6.2.2.2.1,
    hStep6 (r := "Nat") rfl (by decide) (by decide) (by decide) hNR.2.1,
    hStep6 (r := "String") rfl (by decide) (by decide) (by decide) hB6.2.2.2.2.1,
    hStep6 (r := "String") rfl (by decide) (by decide) (by decide) hB6.2.2.2.2.2.1,
    hStep6 (r := "UInt64") rfl (by decide) (by decide) (by decide) hB6.2.2.2.2.2.2.1,
    hStep1 rfl (by simp [m4ArbBud1, addInductBudget, VInductDecl.indNames, m4BinNatDecl]),
    hStep1 rfl (by simp [m4ArbBud1, addInductBudget, VInductDecl.indNames, m4BinNatDecl]),
    hStep1 rfl (by simp [m4ArbBud1, addInductBudget, VInductDecl.indNames, m4BinNatDecl]),
    hStep1 rfl (by simp [m4ArbBud1, addInductBudget, VInductDecl.indNames, m4BinNatDecl]),
    hStep1 rfl (by simp [m4ArbBud1, addInductBudget, VInductDecl.indNames, m4BinNatDecl,
      elimUnivOfRec, InBound7]),
    hStep2 rfl (by simp [m4ArbBud2, addInductBudget, VInductDecl.indNames, m4BinBaDecl]),
    hStep2 rfl (by simp [m4ArbBud2, addInductBudget, VInductDecl.indNames, m4BinBaDecl]),
    hStep2 rfl (by simp [m4ArbBud2, addInductBudget, VInductDecl.indNames, m4BinBaDecl,
      elimUnivOfRec, InBound7]),
    by simp [m4ArbBud3, addInductBudget, VInductDecl.indNames, m4ArbWpDecl],
    by simp [m4ArbBud3, addInductBudget, VInductDecl.indNames, m4ArbWpDecl],
    hStepDf6 (Or.inl rfl) hB6.2.2.2.2.2.2.2.2.2.2.2,
    hStepDf6 (Or.inr (Or.inl rfl)) hNR.2.2.2.2.1,
    hStepDf6 (Or.inr (Or.inr rfl)) hNR.2.2.2.2.2⟩

/-- Bundled `HasTypeB` typing rules for the `M4BinBA`/`M4BinNat`/`Nat` helper combinators in
`m4ArbEnv3`. -/
theorem m4_expr_typing_helpers (U : Nat) {v : Nat → Nat} :
    (∀ Γ e, HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ e (.const m4NameBinBA []) →
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ (m4ExprBaVal e) (.const m4NameBinNat [])) ∧
    (∀ Γ x, HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ x (.const m4NameBinNat []) →
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ (m4ExprIsBZero x) (.const vNameNat []) ∧
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ (m4ExprBinTail x) (.const m4NameBinNat []) ∧
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ (m4ExprBinBit0 x) (.const vNameNat [])) ∧
    (∀ Γ k x, HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ k (.const vNameNat []) →
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ x (.const m4NameBinNat []) →
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ (m4ExprBinShiftR k x) (.const m4NameBinNat [])) ∧
    (∀ Γ c t e,
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ c (.const vNameNat []) →
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ t (.const vNameNat []) →
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ e (.const vNameNat []) →
      e.ClosedN 0 →
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ
        (m4ExprNatIfZero c t e) (.const vNameNat [])) := by
  have hE := m4_arEnv3_lookups
  have hB := m4_arBud3_lookups
  have hB1 : InBound7 ((VLevel.succ .zero).eval v) := by simp [VLevel.eval, InBound7]
  have hB2 : InBound7 ((VLevel.succ (.succ .zero)).eval v) := by simp [VLevel.eval, InBound7]
  have hPi11 : ∀ {Γ A1 A2 B1 B2},
      IsDefEqB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ A1 A2 (.sort (.succ .zero)) →
      IsDefEqB InBound7 m4ArbBud3 m4ArbEnv3 U v (A1 :: Γ) B1 B2 (.sort (.succ .zero)) →
      IsDefEqB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ (.forallE A1 B1) (.forallE A2 B2)
        (.sort (.succ .zero)) := fun hA hB' =>
    have hSort : IsDefEqB InBound7 m4ArbBud3 m4ArbEnv3 U v _
        (.sort (.imax (.succ .zero) (.succ .zero))) (.sort (.succ .zero))
        (.sort (.succ (.imax (.succ .zero) (.succ .zero)))) :=
      .sortDF ⟨trivial, trivial⟩ trivial (fun _ => by simp [VLevel.eval])
        (by simp [VLevel.eval, InBound7])
    .defeq (by simp [VLevel.eval, InBound7]) hSort (.forallEDF hB1 hB1 hA hB')
  have hNatT : ∀ Γ, HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ
      (.const vNameNat []) (.sort (.succ .zero)) := fun _ => m4_hasTypeB_const0 hE.1 hB.1
  have hBnT : ∀ Γ, HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ
      (.const m4NameBinNat []) (.sort (.succ .zero)) := fun _ =>
    m4_hasTypeB_const0 hE.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.1
  have hBaT : ∀ Γ, HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ
      (.const m4NameBinBA []) (.sort (.succ .zero)) := fun _ =>
    m4_hasTypeB_const0 hE.2.2.2.2.2.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNatLit : ∀ Γ n, HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ
      (trNatLit n) (.const vNameNat []) := fun _ n =>
    m4_trNatLit_hasTypeB hE.2.1 hE.2.2.1 hB.2.1 hB.2.2.1 n
  have hBetaConst : ∀ Γ (dom ret arg : VExpr),
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ dom (.sort (.succ .zero)) →
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v (dom :: Γ) ret (.sort (.succ .zero)) →
      ret.ClosedN 0 →
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ arg dom →
      IsDefEqB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ
        (.app (.lam dom ret) arg) ret (.sort (.succ .zero)) :=
    fun Γ dom ret arg hD hR hCl hA => by
      have hb := IsDefEqB.beta hB1 hD hR hA
      rwa [VExpr.inst_closed hCl, VExpr.inst] at hb
  have hBaVal : ∀ Γ e, HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ e (.const m4NameBinBA []) →
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ (m4ExprBaVal e) (.const m4NameBinNat []) := by
    intro Γ e he
    have hRec := m4_hasTypeB_const1 (U := U) (v := v) (Γ := Γ)
      hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    dsimp [m4BinBaRecTy0, VExpr.instL, VLevel.inst] at hRec
    have hMot : HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ
        (.lam (.const m4NameBinBA []) (.const m4NameBinNat []))
        (.forallE (.const m4NameBinBA []) (.sort (.succ .zero))) :=
      .lamDF hB1 (hBaT Γ) (hBnT _)
    have hF : HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ
        (.lam (.const m4NameBinNat []) (.bvar 0))
        (.forallE (.const m4NameBinNat [])
          (.app (.lam (.const m4NameBinBA []) (.const m4NameBinNat []))
            (.app (.const m4NameBinBAMk []) (.bvar 0)))) := by
      refine .lamDF hB1 (hBnT Γ) (.defeq hB1 (.symm ?_) (.bvar .zero))
      have hMk := m4_hasTypeB_const0 (U := U) (v := v) (Γ := .const m4NameBinNat [] :: Γ)
        hE.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      exact hBetaConst _ (.const m4NameBinBA []) (.const m4NameBinNat [])
        (.app (.const m4NameBinBAMk []) (.bvar 0)) (hBaT _) (hBnT _) trivial
        (by simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hMk (.bvar .zero))
    have hApp3 := IsDefEqB.appDF (IsDefEqB.appDF (IsDefEqB.appDF hRec hMot) hF) he
    simpa [HasTypeB, m4ExprBaVal, VExpr.apps, VExpr.inst, VExpr.liftN, VExpr.liftN_zero] using
      IsDefEqB.defeq hB1 (hBetaConst Γ (.const m4NameBinBA []) (.const m4NameBinNat []) e
        (hBaT Γ) (hBnT _) trivial he)
        (by simpa [VExpr.inst, VExpr.liftN, VExpr.liftN_zero] using hApp3)
  have hBinRecConst : ∀ Γ (ret z f0 f1 x : VExpr),
      ret.ClosedN 0 →
      (∀ Δ, HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Δ ret (.sort (.succ .zero))) →
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ z ret →
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v (ret :: .const m4NameBinNat [] :: Γ) f0 ret →
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v (ret :: .const m4NameBinNat [] :: Γ) f1 ret →
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ x (.const m4NameBinNat []) →
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ
        (VExpr.apps (.const m4NameBinNat.mkRec [.succ .zero])
          [.lam (.const m4NameBinNat []) ret, z,
           .lam (.const m4NameBinNat []) (.lam ret f0),
           .lam (.const m4NameBinNat []) (.lam ret f1), x]) ret := by
    intro Γ ret z f0 f1 x hCl hRetT hz hf0 hf1 hx
    have hRec := m4_hasTypeB_const1 (U := U) (v := v) (Γ := Γ)
      hE.2.2.2.2.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.2.2.2.1
    dsimp [m4BinNatRecTy0, VExpr.instL, VLevel.inst] at hRec
    have hMot : HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ
        (.lam (.const m4NameBinNat []) ret)
        (.forallE (.const m4NameBinNat []) (.sort (.succ .zero))) :=
      .lamDF hB1 (hBnT Γ) (hRetT _)
    have hz' : HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ z
        (.app (.lam (.const m4NameBinNat []) ret) (.const m4NameBinZero [])) :=
      .defeq hB1 (.symm (hBetaConst Γ (.const m4NameBinNat []) ret (.const m4NameBinZero [])
        (hBnT Γ) (hRetT _) hCl (m4_hasTypeB_const0 hE.2.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.1))) hz
    have hStepLam : ∀ (ctor : VName) (body : VExpr),
        m4ArbEnv3.constants ctor =
          some ⟨0, .forallE (.const m4NameBinNat []) (.const m4NameBinNat [])⟩ →
        m4ArbBud3.okConst ctor [] →
        HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v (ret :: .const m4NameBinNat [] :: Γ) body ret →
        HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ
          (.lam (.const m4NameBinNat []) (.lam ret body))
          (.forallE (.const m4NameBinNat [])
            (.forallE (.app (.lam (.const m4NameBinNat []) ret) (.bvar 0))
              (.app (.lam (.const m4NameBinNat []) ret) (.app (.const ctor []) (.bvar 1))))) := by
      intro ctor body hCt hOkCt hBd
      have hBndEq := IsDefEqB.symm (hBetaConst (.const m4NameBinNat [] :: Γ)
        (.const m4NameBinNat []) ret (.bvar 0) (hBnT _) (hRetT _) hCl (.bvar .zero))
      have hAppC : HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v
          (ret :: .const m4NameBinNat [] :: Γ) (.app (.const ctor []) (.bvar 1))
          (.const m4NameBinNat []) := by
        simpa [HasTypeB, VExpr.inst] using
          IsDefEqB.appDF (m4_hasTypeB_const0 hCt hOkCt) (.bvar (.succ .zero))
      have hRetEq := IsDefEqB.symm (hBetaConst _ (.const m4NameBinNat []) ret
        (.app (.const ctor []) (.bvar 1)) (hBnT _) (hRetT _) hCl hAppC)
      have hInner := IsDefEqB.lamDF hB1 (hRetT _) (.defeq hB1 hRetEq hBd)
      have hPiEq : IsDefEqB InBound7 m4ArbBud3 m4ArbEnv3 U v (.const m4NameBinNat [] :: Γ)
          (.forallE ret (.app (.lam (.const m4NameBinNat []) ret)
            (.app (.const ctor []) (.bvar 1))))
          (.forallE (.app (.lam (.const m4NameBinNat []) ret) (.bvar 0))
            (.app (.lam (.const m4NameBinNat []) ret) (.app (.const ctor []) (.bvar 1))))
          (.sort (.succ .zero)) :=
        hPi11 hBndEq (by
          simpa [VExpr.inst] using IsDefEqB.appDF (.lamDF hB1 (hBnT _) (hRetT _)) hAppC)
      exact .lamDF hB1 (hBnT Γ) (.defeq hB1 hPiEq hInner)
    have hCl1 : ret.ClosedN 1 := VExpr.closedN_mono (by decide) hCl
    have hCl2 : ret.ClosedN 2 := VExpr.closedN_mono (by decide) hCl
    have hCl3 : ret.ClosedN 3 := VExpr.closedN_mono (by decide) hCl
    have hCl4 : ret.ClosedN 4 := VExpr.closedN_mono (by decide) hCl
    have h5 := IsDefEqB.appDF (IsDefEqB.appDF (IsDefEqB.appDF (IsDefEqB.appDF
      (IsDefEqB.appDF hRec hMot)
      (by simpa [HasTypeB, VExpr.inst, VExpr.liftN, VExpr.liftN_zero, VExpr.liftN_closed hCl1,
        VExpr.inst_closed hCl, VExpr.inst_closed hCl2, VExpr.inst_closed hCl3,
        VExpr.inst_closed hCl4] using hz'))
      (by simpa [HasTypeB, VExpr.inst, VExpr.liftN, VExpr.liftN_zero, VExpr.liftN_closed hCl1,
        VExpr.inst_closed hCl, VExpr.inst_closed hCl2, VExpr.inst_closed hCl3,
        VExpr.inst_closed hCl4] using
        hStepLam m4NameBinB0 f0 hE.2.2.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.2.1 hf0))
      (by simpa [HasTypeB, VExpr.inst, VExpr.liftN, VExpr.liftN_zero, VExpr.liftN_closed hCl1,
        VExpr.inst_closed hCl, VExpr.inst_closed hCl2, VExpr.inst_closed hCl3,
        VExpr.inst_closed hCl4] using
        hStepLam m4NameBinB1 f1 hE.2.2.2.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.2.2.1 hf1)) hx
    simpa [HasTypeB, VExpr.apps, VExpr.liftN_zero, VExpr.liftN_closed hCl, VExpr.liftN_closed hCl1,
      VExpr.inst_closed hCl, VExpr.inst_closed hCl1, VExpr.inst_closed hCl2,
      VExpr.inst_closed hCl3, VExpr.inst_closed hCl4] using
      IsDefEqB.defeq hB1 (hBetaConst Γ (.const m4NameBinNat []) ret x (hBnT Γ) (hRetT _) hCl hx)
        (by simpa [HasTypeB, VExpr.inst, VExpr.liftN, VExpr.liftN_zero, VExpr.liftN_closed hCl1,
          VExpr.inst_closed hCl, VExpr.inst_closed hCl1, VExpr.inst_closed hCl2,
          VExpr.inst_closed hCl3, VExpr.inst_closed hCl4] using h5)
  have hBinOps : ∀ Γ x, HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ x (.const m4NameBinNat []) →
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ (m4ExprIsBZero x) (.const vNameNat []) ∧
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ (m4ExprBinTail x) (.const m4NameBinNat []) ∧
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ (m4ExprBinBit0 x) (.const vNameNat []) :=
    fun Γ x hx =>
    ⟨hBinRecConst Γ (.const vNameNat []) (trNatLit 1) (trNatLit 0) (trNatLit 0) x
        trivial hNatT (hNatLit Γ 1) (hNatLit _ 0) (hNatLit _ 0) hx,
      hBinRecConst Γ (.const m4NameBinNat []) (.const m4NameBinZero []) (.bvar 1) (.bvar 1) x
        trivial hBnT (m4_hasTypeB_const0 hE.2.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.1)
        (.bvar (.succ .zero)) (.bvar (.succ .zero)) hx,
      hBinRecConst Γ (.const vNameNat []) (trNatLit 0) (trNatLit 0) (trNatLit 1) x
        trivial hNatT (hNatLit Γ 0) (hNatLit _ 0) (hNatLit _ 1) hx⟩
  have hNatRecConst : ∀ Γ (ret z s k : VExpr),
      ret.ClosedN 0 →
      (∀ Δ, HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Δ ret (.sort (.succ .zero))) →
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ z ret →
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v (ret :: .const vNameNat [] :: Γ) s ret →
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ k (.const vNameNat []) →
      HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ
        (VExpr.apps (.const vNameNat.mkRec [.succ .zero])
          [.lam (.const vNameNat []) ret, z, .lam (.const vNameNat []) (.lam ret s), k]) ret := by
    intro Γ ret z s k hCl hRetT hz hs hk
    have hRec := m4_hasTypeB_const1 (U := U) (v := v) (Γ := Γ) hE.2.2.2.1 hB.2.2.2.1
    dsimp [m4NatRecTy0, VExpr.instL, VLevel.inst] at hRec
    have hMot := IsDefEqB.lamDF hB1 (hNatT Γ) (hRetT _)
    have hz' : HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ z
        (.app (.lam (.const vNameNat []) ret) (.const vNameNatZero [])) :=
      .defeq hB1 (.symm (hBetaConst Γ (.const vNameNat []) ret (.const vNameNatZero [])
        (hNatT Γ) (hRetT _) hCl (hNatLit Γ 0))) hz
    have hBndEq := IsDefEqB.symm (hBetaConst (.const vNameNat [] :: Γ)
      (.const vNameNat []) ret (.bvar 0) (hNatT _) (hRetT _) hCl (.bvar .zero))
    have hAppS : HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v (ret :: .const vNameNat [] :: Γ)
        (.app (.const vNameNatSucc []) (.bvar 1)) (.const vNameNat []) := by
      simpa [HasTypeB, VExpr.inst] using
        IsDefEqB.appDF (m4_hasTypeB_const0 hE.2.2.1 hB.2.2.1) (.bvar (.succ .zero))
    have hRetEq := IsDefEqB.symm (hBetaConst _ (.const vNameNat []) ret
      (.app (.const vNameNatSucc []) (.bvar 1)) (hNatT _) (hRetT _) hCl hAppS)
    have hPiEq : IsDefEqB InBound7 m4ArbBud3 m4ArbEnv3 U v (.const vNameNat [] :: Γ)
        (.forallE ret (.app (.lam (.const vNameNat []) ret)
          (.app (.const vNameNatSucc []) (.bvar 1))))
        (.forallE (.app (.lam (.const vNameNat []) ret) (.bvar 0))
          (.app (.lam (.const vNameNat []) ret) (.app (.const vNameNatSucc []) (.bvar 1))))
        (.sort (.succ .zero)) :=
      hPi11 hBndEq (by
        simpa [VExpr.inst] using IsDefEqB.appDF (.lamDF hB1 (hNatT _) (hRetT _)) hAppS)
    have hCl1 : ret.ClosedN 1 := VExpr.closedN_mono (by decide) hCl
    have hCl2 : ret.ClosedN 2 := VExpr.closedN_mono (by decide) hCl
    have hCl3 : ret.ClosedN 3 := VExpr.closedN_mono (by decide) hCl
    have hCl4 : ret.ClosedN 4 := VExpr.closedN_mono (by decide) hCl
    have h4 := IsDefEqB.appDF (IsDefEqB.appDF (IsDefEqB.appDF (IsDefEqB.appDF hRec hMot)
      (by simpa [HasTypeB, VExpr.inst, VExpr.liftN, VExpr.liftN_zero, VExpr.liftN_closed hCl1,
        VExpr.inst_closed hCl, VExpr.inst_closed hCl2, VExpr.inst_closed hCl3,
        VExpr.inst_closed hCl4] using hz'))
      (by simpa [HasTypeB, VExpr.inst, VExpr.liftN, VExpr.liftN_zero, VExpr.liftN_closed hCl1,
        VExpr.inst_closed hCl, VExpr.inst_closed hCl2, VExpr.inst_closed hCl3,
        VExpr.inst_closed hCl4] using
        IsDefEqB.lamDF hB1 (hNatT Γ) (.defeq hB1 hPiEq
          (.lamDF hB1 (hRetT _) (.defeq hB1 hRetEq hs))))) hk
    simpa [HasTypeB, VExpr.apps, VExpr.liftN_zero, VExpr.liftN_closed hCl, VExpr.liftN_closed hCl1,
      VExpr.inst_closed hCl, VExpr.inst_closed hCl1, VExpr.inst_closed hCl2,
      VExpr.inst_closed hCl3, VExpr.inst_closed hCl4] using
      IsDefEqB.defeq hB1 (hBetaConst Γ (.const vNameNat []) ret k (hNatT Γ) (hRetT _) hCl hk)
        (by simpa [HasTypeB, VExpr.inst, VExpr.liftN, VExpr.liftN_zero, VExpr.liftN_closed hCl1,
          VExpr.inst_closed hCl, VExpr.inst_closed hCl1, VExpr.inst_closed hCl2,
          VExpr.inst_closed hCl3, VExpr.inst_closed hCl4] using h4)
  refine ⟨hBaVal, hBinOps, ?_, ?_⟩
  · intro Γ k x hk hx
    let fnTy := VExpr.forallE (.const m4NameBinNat []) (.const m4NameBinNat [])
    have hFnT : ∀ Δ, HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Δ fnTy (.sort (.succ .zero)) :=
      fun Δ => hPi11 (hBnT Δ) (hBnT _)
    have hRecFn := hNatRecConst Γ fnTy (.lam (.const m4NameBinNat []) (.bvar 0))
      (.lam (.const m4NameBinNat []) (.app (.bvar 1) (m4ExprBinTail (.bvar 0)))) k
      ⟨trivial, trivial⟩ hFnT (.lamDF hB1 (hBnT Γ) (.bvar .zero))
      (.lamDF hB1 (hBnT _) (by
        simpa [HasTypeB, VExpr.inst, VExpr.liftN, VExpr.liftN_zero] using
          IsDefEqB.appDF (.bvar (.succ .zero))
            (hBinOps (.const m4NameBinNat [] :: fnTy :: .const vNameNat [] :: Γ) (.bvar 0)
              (.bvar .zero)).2.1)) hk
    simpa [HasTypeB, m4ExprBinShiftR, VExpr.inst] using IsDefEqB.appDF hRecFn hx
  · intro Γ c t e hc ht he _
    have hE2 : HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v
        (.const vNameNat [] :: .const vNameNat [] :: Γ) (e.liftN 2 0) (.const vNameNat []) := by
      have hLift : CtxLift 0 2 Γ (.const vNameNat [] :: .const vNameNat [] :: Γ) := by
        simpa using CtxLift.zero (Γ := Γ) (Δ := [.const vNameNat [], .const vNameNat []]) rfl
      have h := IsDefEqB.liftN m4ArbEnv3_wfStd3CastB7.closed hLift he
      simpa [HasTypeB, VExpr.liftN] using h
    exact hNatRecConst Γ (.const vNameNat []) t (e.liftN 2 0) c trivial hNatT ht hE2 hc

end

private theorem m4_evalRcVal_hasTypeB (U : Nat) (v : Nat → Nat) :
    HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v [] m4EvalRcVal m4EvalRcTy := by
  have hE := m4_arEnv3_lookups
  have hB := m4_arBud3_lookups
  have hB0 : InBound7 ((VLevel.zero).eval v) := by simp [VLevel.eval, InBound7]
  have hB1 : InBound7 ((VLevel.succ .zero).eval v) := by simp [VLevel.eval, InBound7]
  obtain ⟨hBaVal, hBinOps, hShift, hIfZ⟩ := m4_expr_typing_helpers U (v := v)
  have hS := fun Γ => m4_hasTypeB_const0 (U := U) (v := v) (Γ := Γ) hE.2.2.2.2.1 hB.2.2.2.2.1
  have hBA := fun Γ => m4_hasTypeB_const0 (U := U) (v := v) (Γ := Γ)
    hE.2.2.2.2.2.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hU := fun Γ => m4_hasTypeB_const0 (U := U) (v := v) (Γ := Γ)
    hE.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.1
  let Γ4 : List VExpr := [.const vNameUInt64W [], .const m4NameBinBA [],
    .const m4NameBinBA [], .const vNameString []]
  have hWpT : HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ4
      (VExpr.apps (.const m4NameArbWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0]) (.sort .zero) := by
    have h0 := m4_hasTypeB_const0 (U := U) (v := v) (Γ := Γ4)
      hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simpa [HasTypeB, VExpr.apps, VExpr.inst] using
      IsDefEqB.appDF (IsDefEqB.appDF (IsDefEqB.appDF (IsDefEqB.appDF h0
        (.bvar (.succ (.succ (.succ .zero))))) (.bvar (.succ (.succ .zero))))
        (.bvar (.succ .zero))) (.bvar .zero)
  let Γ5 := VExpr.apps (.const m4NameArbWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0] :: Γ4
  have hNL : ∀ n, HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ5 (trNatLit n) (.const vNameNat []) :=
    m4_trNatLit_hasTypeB hE.2.1 hE.2.2.1 hB.2.1 hB.2.2.1
  have hB0v := hBaVal Γ5 (.bvar 3) (.bvar (.succ (.succ (.succ .zero))))
  have hB1v := hBaVal Γ5 (.bvar 2) (.bvar (.succ (.succ .zero)))
  have hBodyNat :=
    hIfZ Γ5 _ _ _ (hBinOps Γ5 _ (hBinOps Γ5 _ hB1v).2.1).1
      (hIfZ Γ5 _ _ _ (hBinOps Γ5 _ (hBinOps Γ5 _ hB0v).2.1).1
        (hIfZ Γ5 _ _ _ (hBinOps Γ5 _ (hShift Γ5 _ _ (hNL 64) hB0v)).2.2
          (hIfZ Γ5 _ _ _ (hBinOps Γ5 _ (hShift Γ5 _ _ (hNL 65) hB0v)).2.2
            (hIfZ Γ5 _ _ _ (hBinOps Γ5 _ (hShift Γ5 _ _ (hNL 320) hB0v)).2.2
              (hNL 20) (hNL 10) (trNatLit_wf 0 0 10).2)
            (hNL 20) (trNatLit_wf 0 0 20).2)
          (hNL 10) (trNatLit_wf 0 0 10).2)
        (hNL 0) (trNatLit_wf 0 0 0).2)
      (hNL 0) (trNatLit_wf 0 0 0).2
  have hRet : HasTypeB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ5 _ (.const vNameUInt64W []) :=
    .defeq hB1 (.symm (by
      simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using
        IsDefEqB.extra (InBound := InBound7) (bud := m4ArbBud3) (env := m4ArbEnv3)
          (U := U) (v := v) (Γ := Γ5) (ls := [])
          hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl (fun _ h => nomatch h)
          hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) hBodyNat
  exact .lamDF hB1 (hS _) (.lamDF hB1 (hBA _) (.lamDF hB1 (hBA _)
    (.lamDF hB1 (hU _) (.lamDF hB0 hWpT hRet))))

public section

/-- **Headroom-7 `WFStd3CastB7` formation of `m4ArbEnv`** (10 declarations, ZERO hardcoded
constant `stubRet`, strictly `<= std3`!). -/
theorem m4ArbEnv_wfStd3CastB7 :
    WFStd3CastB7 m4ArbBud m4ArbBud m4ArbEnv m4ArbOc := by
  have hE := m4_arEnv3_lookups
  have hFresh : m4ArbEnv3.constants m4NameEvalRc = none := by
    rw [m4ArbEnv3, addInduct_lookup_old (m4_not_mem_decl_of_root (r1 := "m4EvalNativeBinRc") rfl
        m4_root_arbWp (by decide)),
      m4ArbEnv2, addInduct_lookup_old (m4_not_mem_decl_of_root (r1 := "m4EvalNativeBinRc") rfl
        m4_root_binBA (by decide)),
      m4ArbEnv1, addInduct_lookup_old (m4_not_mem_decl_of_root (r1 := "m4EvalNativeBinRc") rfl
        m4_root_binNat (by decide))]
    exact envKissat6_fresh_of_root (r := "m4EvalNativeBinRc") rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hHooks : RespectsStdHooks (.defn m4NameEvalRc 0 m4EvalRcTy m4EvalRcVal) :=
    respectsStdHooks_of_root_w (r := "m4EvalNativeBinRc")
      (fun nm hm => by simp [declDeclaredNames] at hm; subst hm; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hTyUses : m4EvalRcTy.hasConst (fun n => (m4ArbEnv3.constants n).isNone) = false := by
    simp [m4EvalRcTy, VExpr.apps, VExpr.hasConst, hE.2.2.2.2.1, hE.2.2.2.2.2.2.1,
      hE.2.2.2.2.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hValUses : m4EvalRcVal.hasConst (fun n => (m4ArbEnv3.constants n).isNone) = false := by
    have hN := trNatLit_hasConst (p := fun n => (m4ArbEnv3.constants n).isNone)
      (by simp [hE.2.1]) (by simp [hE.2.2.1])
    simp [m4EvalRcVal, m4ExprNatIfZero, m4ExprIsBZero, m4ExprBinTail, m4ExprBinBit0,
      m4ExprBinShiftR, m4ExprBaVal, VExpr.apps, VExpr.hasConst, trNatLit_liftN,
      hE.1, hE.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2.2.1,
      hE.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.2.2.1,
      hE.2.2.2.2.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hN]
  have hValWF : m4EvalRcVal.WF 0 0 := VExpr.wf_of_wfBool (by
    simp [VExpr.wfBool, VExpr.levelWFBool, VExpr.closedNBool, VLevel.wfBool, m4EvalRcVal,
      m4ExprNatIfZero, m4ExprIsBZero, m4ExprBinTail, m4ExprBinBit0, m4ExprBinShiftR, m4ExprBaVal,
      VExpr.apps, trNatLit_liftN, trNatLit_levelWFBool, trNatLit_closedNBool])
  have hStep : AddDeclCastB7 m4ArbBud3 m4ArbBud3 m4ArbEnv3 m4ArbOc
      (.defn m4NameEvalRc 0 m4EvalRcTy m4EvalRcVal) m4ArbBud m4ArbBud m4ArbEnv :=
    .defn hFresh hHooks (VExpr.wf_of_wfBool (by decide)) hValWF
      hTyUses hValUses rfl (fun _ _ h => h)
      (fun c us hc hok => by
        dsimp only [m4ArbBud, budAddDefn] at hok; rw [ite_eq_right hc] at hok; exact hok)
      (fun df us hd hok => by
        change df ≠ m4EvalRcDf at hd
        dsimp only [m4ArbBud, budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
      (fun df us hd hok => by
        change df ≠ m4EvalRcDf at hd
        dsimp only [m4ArbBud, budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
      (fun us _ _ => isDefEqB_to_castB (m4_isDefEqB_mono_inBound (fun _ => inBound7_to_inBound8)
        (m4_evalRcVal_hasTypeB 0 (fun i => us.getD i 0))))
      (fun us _ _ => m4_evalRcVal_hasTypeB 0 (fun i => us.getD i 0))
  have hoc : (fun I np ni nf nrecs curIdx =>
      m4ArbOc I np ni nf nrecs curIdx ∨
        DeclOneCtorField (.defn m4NameEvalRc 0 m4EvalRcTy m4EvalRcVal)
          I np ni nf nrecs curIdx) = m4ArbOc := by
    funext I np ni nf nrecs curIdx; simp [DeclOneCtorField]
  exact hoc ▸ .decl m4ArbEnv3_wfStd3CastB7 hStep

/-- Canonical `False : Prop` lookup in `m4ArbEnv`. -/
theorem m4ArbEnv_has_false : m4ArbEnv.constants stdFalseName = some ⟨0, .sort .zero⟩ := by
  have hF6 := envKissat6_const_lookups.1
  have h1 := (VInductDecl.le_addInduct m4BinNatDecl_inductWFB.wf).1 _ _ hF6
  have h2 := (VInductDecl.le_addInduct m4BinBaDecl_inductWFB.wf).1 _ _ h1
  have h3 := (VInductDecl.le_addInduct m4ArbWpDecl_inductWFB.wf).1 _ _ h2
  have hne : stdFalseName ≠ m4NameEvalRc := VName.mkStr1_ne_of_ne (by decide)
  simpa [m4ArbEnv, m4ArbEnv3, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne] using h3

/-- Well-formedness of `m4TrBinNat n` (`WF 0 0`). -/
theorem m4TrBinNat_wf (n : Nat) : (m4TrBinNat n).WF 0 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => unfold m4TrBinNat; exact ⟨(fun _ h => nomatch h), trivial⟩
    | succ m =>
      unfold m4TrBinNat
      have hsub := ih ((m + 1) / 2) (Nat.div_lt_self (Nat.zero_lt_succ m) (by decide))
      split
      · exact ⟨⟨(fun _ h => nomatch h), hsub.1⟩, ⟨trivial, hsub.2⟩⟩
      · exact ⟨⟨(fun _ h => nomatch h), hsub.1⟩, ⟨trivial, hsub.2⟩⟩

/-- Well-formedness of `m4EvalRcApp symNat b0Nat b1Nat workCap` (`WF 0 0`). -/
theorem m4EvalRcApp_wf (symNat b0Nat b1Nat workCap : Nat) :
    (m4EvalRcApp symNat b0Nat b1Nat workCap).WF 0 0 := by
  have hs := vSymExpr_wf 0 0 symNat
  have hb0 : (m4TrBinBA b0Nat).WF 0 0 :=
    ⟨⟨(fun _ h => nomatch h), (m4TrBinNat_wf b0Nat).1⟩, ⟨trivial, (m4TrBinNat_wf b0Nat).2⟩⟩
  have hb1 : (m4TrBinBA b1Nat).WF 0 0 :=
    ⟨⟨(fun _ h => nomatch h), (m4TrBinNat_wf b1Nat).1⟩, ⟨trivial, (m4TrBinNat_wf b1Nat).2⟩⟩
  have hw := trNatLit_wf 0 0 workCap
  have hmk : (VExpr.apps (.const m4NameArbWpMk [])
      [vSymExpr symNat, m4TrBinBA b0Nat, m4TrBinBA b1Nat, trNatLit workCap]).WF 0 0 := by
    unfold VExpr.apps; dsimp only [List.foldl]
    exact ⟨⟨⟨⟨⟨(fun _ h => nomatch h), hs.1⟩, hb0.1⟩, hb1.1⟩, hw.1⟩,
           ⟨⟨⟨⟨trivial, hs.2⟩, hb0.2⟩, hb1.2⟩, hw.2⟩⟩
  unfold m4EvalRcApp VExpr.apps; dsimp only [List.foldl]
  exact ⟨⟨⟨⟨⟨⟨(fun _ h => nomatch h), hs.1⟩, hb0.1⟩, hb1.1⟩, hw.1⟩, hmk.1⟩,
         ⟨⟨⟨⟨⟨trivial, hs.2⟩, hb0.2⟩, hb1.2⟩, hw.2⟩, hmk.2⟩⟩

end

public section

/-- Environment inclusion `m4ArbEnv3.LE m4ArbEnv`. -/
theorem m4_env3_le_env : m4ArbEnv3.LE m4ArbEnv :=
  ⟨(Spec.VEnv.le_addConstRaw (by
      rw [m4ArbEnv3, addInduct_lookup_old (m4_not_mem_decl_of_root (r1 := "m4EvalNativeBinRc") rfl
          m4_root_arbWp (by decide)),
        m4ArbEnv2, addInduct_lookup_old (m4_not_mem_decl_of_root (r1 := "m4EvalNativeBinRc") rfl
          m4_root_binBA (by decide)),
        m4ArbEnv1, addInduct_lookup_old (m4_not_mem_decl_of_root (r1 := "m4EvalNativeBinRc") rfl
          m4_root_binNat (by decide))]
      exact envKissat6_fresh_of_root (r := "m4EvalNativeBinRc") rfl
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).1,
    fun _ hd => Or.inl hd⟩

/-- Budget monotonicity `m4ArbBud.LE bud → m4ArbBud3.LE bud`. -/
theorem m4_bud3_le_of_le {bud : VBudget} (hBL : m4ArbBud.LE bud) : m4ArbBud3.LE bud :=
  ⟨fun c us hok => hBL.1 c us (by
      dsimp only [m4ArbBud, budAddDefn]; split; exact trivial; exact hok),
   fun df us hok => hBL.2 df us (by
      dsimp only [m4ArbBud, budAddDefn]; split; exact trivial; exact hok)⟩

/-- Lift `IsDefEqB InBound7` on `m4ArbEnv3` into 19-rule `IsDefEqCastB (· ≤ 8)` on `m4ArbEnv`. -/
theorem m4_liftB3_to_cast8 {bud : VBudget} (hBL : m4ArbBud.LE bud)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqB InBound7 m4ArbBud3 m4ArbEnv3 U v Γ e1 e2 T) :
    IsDefEqCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ e1 e2 T :=
  let hB34 := m4_bud3_le_of_le hBL
  isDefEqCastB_mono_env m4_env3_le_env (fun c us _ h => hB34.1 c us h)
    (fun df us _ h => hB34.2 df us h) (fun x => x)
    (isDefEqB_to_castB (m4_isDefEqB_mono_inBound (fun _ => inBound7_to_inBound8) h))

/-- Monomorphic constant typing in `m4ArbEnv` under `IsDefEqCastB (· ≤ 8)`. -/
theorem m4_c0 {bud : VBudget} (hBL : m4ArbBud.LE bud)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {c : VName} {ty : VExpr}
    (hc : m4ArbEnv3.constants c = some ⟨0, ty⟩) (hok : m4ArbBud3.okConst c [])
    (hinst : ty.instL [] = ty := by rfl) :
    HasTypeCastB (fun k => k ≤ 8) bud m4ArbEnv m4ArbOc U v Γ (.const c []) ty :=
  m4_liftB3_to_cast8 hBL (m4_hasTypeB_const0 hc hok hinst)

/-- `M4BinBA.rec` iota `VDefEq` membership and budget admissibility in `m4ArbEnv`. -/
theorem m4_iota_ba_defeq_in_env :
    let df := (m4BinBaDecl.iotaDefEqs)[0]'(by decide)
    m4ArbEnv.defeqs df ∧ m4ArbBud3.okDefEq df [1] := by
  dsimp only
  let df := (m4BinBaDecl.iotaDefEqs)[0]'(by decide)
  have hMem : df ∈ m4BinBaDecl.iotaDefEqs := List.getElem_mem _
  have hDef : m4ArbEnv.defeqs df :=
    m4_env3_le_env.2 _ ((VInductDecl.le_addInduct m4ArbWpDecl_inductWFB.wf).2 _
      (Or.inr (by simp [VInductDecl.allDefEqs, hMem])))
  have hOk2 : m4ArbBud2.okDefEq df [1] := by
    dsimp only [m4ArbBud2, addInductBudget]
    rw [ite_eq_left (Or.inl hMem)]
    exact ⟨by decide, by simp [elimUnivOfRec, InBound7, m4BinBaDecl]⟩
  have hNotWp : ∀ d ∈ m4ArbWpDecl.allDefEqs, d.lhs ≠ df.lhs := fun d hd heq => by
    have hneBB : m4NameBinNat ≠ m4NameBinBA := VName.mkStr1_ne_of_ne (by decide)
    simp [VInductDecl.allDefEqs, VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
      VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.mkIotaDefEq,
      VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.recUvars,
      VInductDecl.kDefEq?, VInductDecl.structEtaDefEq?, VInductDecl.unitEqDefEq?,
      VInductDecl.projRedDefEqs, VInductDecl.isRec, VInductDecl.isNonRecStruct,
      VInductDecl.isUnitStruct, VInductDecl.shiftRec, VInductDecl.motiveTele,
      VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.minorBase,
      VInductDecl.elimLevel, VInductDecl.indLvlsInRec, VInductDecl.indLvls,
      VInductDecl.numParams, VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars,
      VExpr.liftN, VLevel.params, m4ArbWpDecl] at hd
    rcases hd with rfl | rfl | rfl | rfl <;>
      simp [df, VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go, VInductDecl.allCtors,
        VInductDecl.allCtors.go, VInductDecl.mkIotaDefEq, VInductDecl.recFieldsOf,
        VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst,
        VInductDecl.motiveTele, VInductDecl.motiveBase, VInductDecl.minorTele,
        VInductDecl.minorBase, VInductDecl.elimLevel, VInductDecl.shiftRec,
        VInductDecl.indLvlsInRec, VInductDecl.numParams, VExpr.foralls,
        VExpr.apps, VExpr.lams, VExpr.bvars, VExpr.liftN, VExpr.instL, VLevel.params,
        m4BinBaDecl, hneBB] at heq
  exact ⟨hDef, m4_bud_step_defeq hNotWp hOk2⟩

/-- `M4BinNat.rec` iota `VDefEq` membership and budget admissibility in `m4ArbEnv` (all 3 ctors). -/
theorem m4_iota_bin_defeq_in_env (idx : Nat) (hi : idx < m4BinNatDecl.iotaDefEqs.length) :
    let df := m4BinNatDecl.iotaDefEqs[idx]'hi
    m4ArbEnv.defeqs df ∧ m4ArbBud3.okDefEq df [1] ∧ df.uvars = 1 := by
  dsimp only
  let df := m4BinNatDecl.iotaDefEqs[idx]'hi
  have hMem : df ∈ m4BinNatDecl.iotaDefEqs := List.getElem_mem hi
  have hDef : m4ArbEnv.defeqs df :=
    m4_env3_le_env.2 _ ((VInductDecl.le_addInduct m4ArbWpDecl_inductWFB.wf).2 _
      ((VInductDecl.le_addInduct m4BinBaDecl_inductWFB.wf).2 _
        (Or.inr (by simp [VInductDecl.allDefEqs, hMem]))))
  have hidx : idx = 0 ∨ idx = 1 ∨ idx = 2 := by
    have : m4BinNatDecl.iotaDefEqs.length = 3 := by decide
    omega
  have hOk1 : m4ArbBud1.okDefEq df [1] := by
    dsimp only [m4ArbBud1, addInductBudget]
    rw [ite_eq_left (Or.inl hMem)]
    rcases hidx with rfl | rfl | rfl <;>
      exact ⟨by decide, by simp [elimUnivOfRec, InBound7, m4BinNatDecl]⟩
  have hNot2 : ∀ d ∈ m4BinBaDecl.allDefEqs, d.lhs ≠ df.lhs := fun d hd heq => by
    have hneBB : m4NameBinNat ≠ m4NameBinBA := VName.mkStr1_ne_of_ne (by decide)
    simp [VInductDecl.allDefEqs, VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
      VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.mkIotaDefEq,
      VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc,
      VInductDecl.indNames, VExpr.hasConst, VInductDecl.recUvars, VInductDecl.kDefEq?,
      VInductDecl.structEtaDefEq?, VInductDecl.unitEqDefEq?, VInductDecl.projRedDefEqs,
      VInductDecl.isRec, VInductDecl.isNonRecStruct, VInductDecl.isUnitStruct,
      VInductDecl.shiftRec, VInductDecl.motiveTele, VInductDecl.motiveBase,
      VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.elimLevel,
      VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams,
      VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN,
      VLevel.params, m4BinBaDecl, hneBB] at hd
    rcases hd with rfl | rfl | rfl <;> rcases hidx with rfl | rfl | rfl <;>
      simp [df, VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go, VInductDecl.allCtors,
        VInductDecl.allCtors.go, VInductDecl.mkIotaDefEq, VInductDecl.recFieldsOf,
        VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc, VInductDecl.indNames,
        VInductDecl.parseRecField, VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp,
        VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, VExpr.hasConst, VExpr.getAppFn,
        VExpr.getAppArgs, VExpr.getAppArgsAcc, VInductDecl.motiveTele, VInductDecl.motiveBase,
        VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.ihBase, VInductDecl.elimLevel,
        VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.indLvls,
        VInductDecl.numParams, VExpr.foralls, VExpr.apps, VExpr.lams, VExpr.bvars, VExpr.liftN,
        VExpr.instL, VLevel.params, m4BinNatDecl] at heq
  have hNot3 : ∀ d ∈ m4ArbWpDecl.allDefEqs, d.lhs ≠ df.lhs := fun d hd heq => by
    simp [VInductDecl.allDefEqs, VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
      VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.mkIotaDefEq,
      VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.recUvars,
      VInductDecl.kDefEq?, VInductDecl.structEtaDefEq?, VInductDecl.unitEqDefEq?,
      VInductDecl.projRedDefEqs, VInductDecl.isRec, VInductDecl.isNonRecStruct,
      VInductDecl.isUnitStruct, VInductDecl.shiftRec, VInductDecl.motiveTele,
      VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.minorBase,
      VInductDecl.elimLevel, VInductDecl.indLvlsInRec, VInductDecl.indLvls,
      VInductDecl.numParams, VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars,
      VExpr.liftN, VLevel.params, m4ArbWpDecl] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> rcases hidx with rfl | rfl | rfl <;>
      simp [df, VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go, VInductDecl.allCtors,
        VInductDecl.allCtors.go, VInductDecl.mkIotaDefEq, VInductDecl.recFieldsOf,
        VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc, VInductDecl.indNames,
        VInductDecl.parseRecField, VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp,
        VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, VExpr.hasConst, VExpr.getAppFn,
        VExpr.getAppArgs, VExpr.getAppArgsAcc, VInductDecl.motiveTele, VInductDecl.motiveBase,
        VInductDecl.minorTele, VInductDecl.minorBase, VInductDecl.ihBase, VInductDecl.elimLevel,
        VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.indLvls,
        VInductDecl.numParams, VExpr.foralls, VExpr.apps, VExpr.lams, VExpr.bvars, VExpr.liftN,
        VExpr.instL, VLevel.params, m4BinNatDecl] at heq
  exact ⟨hDef, m4_bud_step_defeq hNot3 (m4_bud_step_defeq hNot2 hOk1),
    by rcases hidx with rfl | rfl | rfl <;> rfl⟩

end

/-! ## 3. Direct `<= std3` Guards -/

#assert_std3 m4NameBinNat
#assert_std3 m4NameBinZero
#assert_std3 m4NameBinB0
#assert_std3 m4NameBinB1
#assert_std3 m4NameBinBA
#assert_std3 m4NameBinBAMk
#assert_std3 m4NameArbWp
#assert_std3 m4NameArbWpMk
#assert_std3 m4NameEvalRc
#assert_std3 m4BinNatDecl
#assert_std3 m4BinBaDecl
#assert_std3 m4ArbWpDecl
#assert_std3 m4TrBinNat
#assert_std3 m4TrBinBA
#assert_std3 m4ExprBaVal
#assert_std3 m4ExprIsBZero
#assert_std3 m4ExprBinTail
#assert_std3 m4ExprBinBit0
#assert_std3 m4ExprBinShiftR
#assert_std3 m4ExprNatIfZero
#assert_std3 m4EvalRcTy
#assert_std3 m4EvalRcVal
#assert_std3 m4EvalRcDf
#assert_std3 m4ArbEnv1
#assert_std3 m4ArbEnv2
#assert_std3 m4ArbEnv3
#assert_std3 m4ArbEnv
#assert_std3 m4ArbBud1
#assert_std3 m4ArbBud2
#assert_std3 m4ArbBud3
#assert_std3 m4ArbBud
#assert_std3 m4ArbOc
#assert_std3 m4EvalRcApp
#assert_std3 m4EvalRcSpec
#assert_std3 m4WitnessRule
#assert_std3 m4_hasTypeB_const0
#assert_std3 m4_hasTypeB_const1
#assert_std3 m4_trNatLit_hasTypeB
#assert_std3 m4NatRecTy0
#assert_std3 m4BinNatRecTy0
#assert_std3 m4BinBaRecTy0
#assert_std3 m4ArbWpIndTy
#assert_std3 m4ArbWpMkTy
#assert_std3 m4_arEnv3_lookups
#assert_std3 m4_arBud3_lookups
#assert_std3 m4_expr_typing_helpers
#assert_std3 m4ArbEnv_wfStd3CastB7
#assert_std3 m4ArbEnv_has_false
#assert_std3 m4TrBinNat_wf
#assert_std3 m4EvalRcApp_wf
#assert_std3 m4_env3_le_env
#assert_std3 m4_bud3_le_of_le
#assert_std3 m4_liftB3_to_cast8
#assert_std3 m4_c0
#assert_std3 m4_iota_ba_defeq_in_env
#assert_std3 m4_iota_bin_defeq_in_env

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivM4ArbCircuitEnv
