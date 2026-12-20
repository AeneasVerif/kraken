/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Concrete 10-Declaration `bs_kissat` Environment (`SingleFile/UnivKissatGEnvEnv`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) exact 10-declaration environment
construction matching `sfDecodeFilePure bs_kissat` / `sfDecodeFilePure bs_kissat_cic`:

1. `False : Prop` (empty Prop inductive, `envKissat1`),
2. `Nat : Type 0` (`zero`, `succ`, `Nat.rec`, `envKissat2`),
3. `String : Type 0` (`String.mk : Nat → String`, 1-field non-rec struct, `oc ≠ False`,
   `envKissat3`),
4. `def UInt64 : Type 0 := Nat` (monomorphic defn, `envKissat4`),
5. `ByteArray : Type 0` (`ByteArray.mk : Nat → ByteArray`, 1-field non-rec struct, `oc ≠ False`,
   `envKissat5`),
6. `Eq.{u} : {α : Sort u} → α → α → Prop` (Prop K-target inductive, `envKissat6`),
7. `NativeBinWp : String → ByteArray → ByteArray → UInt64 → Prop` (4-index Prop K-target inductive,
   `envKissat7Param`),
8. `def evalNativeBinRc` (`envKissat8Param`),
9. `def bvSolveRc` (`envKissat9Param`, instantiated at `stubRet = 0` for `bs_kissat_prelude` and
   `stubRet = 20` for `bs_kissat_cic`),
10. `thm kissat_unsat_ok` (`envKissat10Param`, instantiated at `stubRet = 20` for `bs_kissat_cic`).

Proves symbolically (zero big-nat unfolding on `kissatUnsatProgNat ≈ 2^1344`!):
- `wfStd3CastB7_kissat7..10` (`WFStd3CastB7`, `<= std3`, `0` `OmegaInaccessible`!),
- `wfStd3CastB7_kissat10_consistent` (`¬ ∃ t, HasTypeCastB ... False`),
- `envKissat10_closed`, exact `constants` / `defeqs` characterizations,
- `envFreshAligned_kissat10` (exact 1-to-1 constant alignment with `bs_kissat_decls`),
- Honest obstruction `obstruct_trEnvCastB_raw_strLit_without_char` (proving raw `.lit (.strVal _)`
  cannot satisfy `TrEnvCastB` when `env.constants vNameChar = none`; companion `UnivKissatGEnvTrEnv`
  builds `lkenvKissat10Mk` + `trEnvCastB_kissat6` + `trEnvCastB_kissat10Mk`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvEnv

open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase (wfStd3CastB_model_exists_cast)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitnessHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissatGEnvEnv leaked arch imports: {arch.toList}"

public section

/-! ## 1. Names, Symbolic Terms, & Exact 10-Decl Parameterized Environment -/

@[expose] def vNameStringMk : VName := VName.mkStr2 "String" "mk"
@[expose] def vNameByteArray : VName := VName.mkStr1 "ByteArray"
@[expose] def vNameByteArrayMk : VName := VName.mkStr2 "ByteArray" "mk"
@[expose] def vNameNativeBinWp : VName := VName.mkStr1 "NativeBinWp"
@[expose] def vNameNativeBinWpCtor : VName := VName.mkStr2 "NativeBinWp" "mk_bv_unsat"
@[expose] def vNameEvalNativeBinRc : VName := VName.mkStr1 "evalNativeBinRc"
@[expose] def vNameBvSolveRc : VName := VName.mkStr1 "bvSolveRc"
@[expose] def vNameKissatUnsatOk : VName := VName.mkStr1 "kissat_unsat_ok"

/-- Symbolic `String.mk (trNatLit n)` value encoding a symbol name in `envKissat10`. -/
@[expose] def vSymExpr (symNat : Nat) : VExpr :=
  .app (.const vNameStringMk []) (trNatLit symNat)

/-- Symbolic `ByteArray.mk (trNatLit n)` value matching `bs_kissat`'s `ByteArray` payloads. -/
@[expose] def vBAExpr (n : Nat) : VExpr :=
  .app (.const vNameByteArrayMk []) (trNatLit n)

/-- Canonical `Nat` encoding of `"bv_solve_bytes_buf"` (never unfolded in symbolic proofs!). -/
@[expose] def kissatSymNat : Nat :=
  natOfBytes "bv_solve_bytes_buf".toUTF8.toList

/-- Exact 4-index Prop K-target inductive `NativeBinWp` (`decl #7`). -/
@[expose] def vWpDeclParam (symNat b0Nat b1Nat workCap : Nat) : VInductDecl :=
  { uvars := 0
  , params := []
  , level := .zero
  , largeElim := true
  , isK := true
  , types :=
      [ { name := vNameNativeBinWp
        , indices := [.const vNameString [], .const vNameByteArray [],
                      .const vNameByteArray [], .const vNameUInt64W []]
        , ctors :=
            [ { name := vNameNativeBinWpCtor
              , fields := []
              , fieldSorts := []
              , indices := [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat,
                            trNatLit workCap] } ] } ] }

/-- Type of `evalNativeBinRc` (`decl #8`). -/
@[expose] def vEvalBinTy : VExpr :=
  .forallE (.const vNameString [])
    (.forallE (.const vNameByteArray [])
      (.forallE (.const vNameByteArray [])
        (.forallE (.const vNameUInt64W [])
          (.forallE (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
            (.const vNameUInt64W [])))))

/-- Body of `evalNativeBinRc` (`decl #8`, returning `trNatLit stubRet`). -/
@[expose] def vEvalBinVal (stubRet : Nat) : VExpr :=
  .lam (.const vNameString [])
    (.lam (.const vNameByteArray [])
      (.lam (.const vNameByteArray [])
        (.lam (.const vNameUInt64W [])
          (.lam (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
            (trNatLit stubRet)))))

/-- Delta `VDefEq` of `evalNativeBinRc` (`decl #8`). -/
@[expose] def vEvalBinDf (stubRet : Nat) : VDefEq :=
  ⟨0, .const vNameEvalNativeBinRc [], vEvalBinVal stubRet, vEvalBinTy⟩

/-- Type of `bvSolveRc` (`decl #9`). -/
@[expose] def vBvSolveTy (symNat : Nat) : VExpr :=
  .forallE (.const vNameByteArray [])
    (.forallE (.const vNameByteArray [])
      (.forallE (.const vNameUInt64W [])
        (.forallE (VExpr.apps (.const vNameNativeBinWp [])
          [vSymExpr symNat, .bvar 2, .bvar 1, .bvar 0])
          (.const vNameUInt64W []))))

/-- Body of `bvSolveRc` (`decl #9`). -/
@[expose] def vBvSolveVal (symNat : Nat) : VExpr :=
  .lam (.const vNameByteArray [])
    (.lam (.const vNameByteArray [])
      (.lam (.const vNameUInt64W [])
        (.lam (VExpr.apps (.const vNameNativeBinWp [])
          [vSymExpr symNat, .bvar 2, .bvar 1, .bvar 0])
          (VExpr.apps (.const vNameEvalNativeBinRc [])
            [vSymExpr symNat, .bvar 3, .bvar 2, .bvar 1, .bvar 0]))))

/-- Delta `VDefEq` of `bvSolveRc` (`decl #9`). -/
@[expose] def vBvSolveDf (symNat : Nat) : VDefEq :=
  ⟨0, .const vNameBvSolveRc [], vBvSolveVal symNat, vBvSolveTy symNat⟩

/-- Type of `kissat_unsat_ok` (`decl #10`). -/
@[expose] def vThmTy (symNat b0Nat b1Nat workCap claimRet : Nat) : VExpr :=
  VExpr.apps (.const vNameEq [.succ .zero])
    [.const vNameUInt64W [],
     VExpr.apps (.const vNameEvalNativeBinRc [])
       [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
        .const vNameNativeBinWpCtor []],
     trNatLit claimRet]

/-- Proof term of `kissat_unsat_ok` (`decl #10`: `Eq.refl.{1} UInt64 claimRet`). -/
@[expose] def vThmVal (claimRet : Nat) : VExpr :=
  VExpr.apps (.const vNameEqRefl [.succ .zero]) [.const vNameUInt64W [], trNatLit claimRet]

/-- Cumulative environments `envKissat7Param .. envKissat10Param` extending `envKissat6`. -/
@[expose] def envKissat7Param (symNat b0Nat b1Nat workCap : Nat) : Spec.VEnv :=
  (vWpDeclParam symNat b0Nat b1Nat workCap).addInduct envKissat6

@[expose] def envKissat8Param (symNat b0Nat b1Nat workCap stubRet : Nat) : Spec.VEnv :=
  ((envKissat7Param symNat b0Nat b1Nat workCap).addConstRaw vNameEvalNativeBinRc
    ⟨0, vEvalBinTy⟩).addDefEq (vEvalBinDf stubRet)

@[expose] def envKissat9Param (symNat b0Nat b1Nat workCap stubRet : Nat) : Spec.VEnv :=
  ((envKissat8Param symNat b0Nat b1Nat workCap stubRet).addConstRaw vNameBvSolveRc
    ⟨0, vBvSolveTy symNat⟩).addDefEq (vBvSolveDf symNat)

@[expose] def envKissat10Param (symNat b0Nat b1Nat workCap stubRet claimRet : Nat) : Spec.VEnv :=
  (envKissat9Param symNat b0Nat b1Nat workCap stubRet).addConstRaw vNameKissatUnsatOk
    ⟨0, vThmTy symNat b0Nat b1Nat workCap claimRet⟩

/-- Headroom-7 budgets `budKissat7Param .. budKissat10Param` extending `budKissat6`. -/
@[expose] def budKissat7Param (symNat b0Nat b1Nat workCap : Nat) : VBudget :=
  addInductBudget (InBound := InBound7) budKissat6
    (vWpDeclParam symNat b0Nat b1Nat workCap) (fun _ => True)

@[expose] def budKissat8Param (symNat b0Nat b1Nat workCap stubRet : Nat) : VBudget :=
  budAddDefn (budKissat7Param symNat b0Nat b1Nat workCap)
    vNameEvalNativeBinRc (vEvalBinDf stubRet) (fun _ => True)

@[expose] def budKissat9Param (symNat b0Nat b1Nat workCap stubRet : Nat) : VBudget :=
  budAddDefn (budKissat8Param symNat b0Nat b1Nat workCap stubRet)
    vNameBvSolveRc (vBvSolveDf symNat) (fun _ => True)

@[expose] def budKissat10Param (symNat b0Nat b1Nat workCap stubRet : Nat) : VBudget :=
  budAddConst (budKissat9Param symNat b0Nat b1Nat workCap stubRet)
    vNameKissatUnsatOk (fun _ => True)

/-- Active 1-constructor struct projection predicate for all 10 declarations (`String` &
`ByteArray`, strictly `≠ False`!). -/
@[expose] def ocKissat10 : VName → Nat → Nat → Nat → Nat → Nat → Prop := ocKissat6

/-- Concrete Kissat `NativeBinWp` declaration and cumulative 10-decl environment/budget
(`bs_kissat_cic`: `stubRet = 20, claimRet = 20`) plus Mode-V 9-decl prelude (`stubRet = 0`). -/
@[expose] def vWpDeclKissat : VInductDecl :=
  vWpDeclParam kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap

@[expose] def envKissat7 : Spec.VEnv :=
  envKissat7Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap

@[expose] def envKissat8 : Spec.VEnv :=
  envKissat8Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20

@[expose] def envKissat9 : Spec.VEnv :=
  envKissat9Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20

@[expose] def envKissat10 : Spec.VEnv :=
  envKissat10Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20 20

@[expose] def envKissat8ModeV : Spec.VEnv :=
  envKissat8Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 0

@[expose] def envKissat9ModeV : Spec.VEnv :=
  envKissat9Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 0

@[expose] def budKissat7 : VBudget :=
  budKissat7Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap

@[expose] def budKissat8 : VBudget :=
  budKissat8Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20

@[expose] def budKissat9 : VBudget :=
  budKissat9Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20

@[expose] def budKissat10 : VBudget :=
  budKissat10Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20

@[expose] def budKissat8ModeV : VBudget :=
  budKissat8Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 0

@[expose] def budKissat9ModeV : VBudget :=
  budKissat9Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 0

/-! ## 2. Fast Symbolic `trNatLit` / `VExpr` / `envKissat6` Helpers (Zero Big-Nat Unfolding!) -/

theorem trNatLit_liftN (k : Nat) : ∀ n m, (trNatLit n).liftN m k = trNatLit n
  | 0, _ => rfl
  | n + 1, m => by simp [trNatLit, vNatSucc, VExpr.liftN, trNatLit_liftN k n m]

theorem trNatLit_inst (a : VExpr) (k : Nat) : ∀ n, (trNatLit n).inst a k = trNatLit n
  | 0 => rfl
  | n + 1 => by simp [trNatLit, vNatSucc, VExpr.inst, trNatLit_inst a k n]

theorem trNatLit_instL (ls : List VLevel) : ∀ n, (trNatLit n).instL ls = trNatLit n
  | 0 => rfl
  | n + 1 => by simp [trNatLit, vNatSucc, VExpr.instL, trNatLit_instL ls n]

theorem trNatLit_hasConst {p : VName → Bool} (hZ : p vNameNatZero = false)
    (hS : p vNameNatSucc = false) : ∀ n, (trNatLit n).hasConst p = false
  | 0 => by simp [trNatLit, vNatZero, VExpr.hasConst, hZ]
  | n + 1 => by simp [trNatLit, vNatSucc, VExpr.hasConst, hS, trNatLit_hasConst hZ hS n]

theorem trNatLit_wfBool (U k : Nat) : ∀ n : Nat, (trNatLit n).wfBool U k = true
  | 0 => rfl
  | n + 1 => by
    have ih := trNatLit_wfBool U k n
    simp only [trNatLit, vNatSucc, VExpr.wfBool, VExpr.levelWFBool, VExpr.closedNBool,
      Bool.and_eq_true] at ih ⊢
    exact ⟨⟨by simp, ih.1⟩, ⟨trivial, ih.2⟩⟩

theorem trNatLit_levelWFBool (U : Nat) : ∀ n : Nat, (trNatLit n).levelWFBool U = true
  | 0 => rfl
  | n + 1 => by simp [trNatLit, vNatSucc, VExpr.levelWFBool, trNatLit_levelWFBool U n]

theorem trNatLit_closedNBool (k : Nat) : ∀ n : Nat, (trNatLit n).closedNBool k = true
  | 0 => rfl
  | n + 1 => by simp [trNatLit, vNatSucc, VExpr.closedNBool, trNatLit_closedNBool k n]

theorem vSymExpr_wf (U k symNat : Nat) : (vSymExpr symNat).WF U k := by
  unfold vSymExpr VExpr.WF VExpr.LevelWF VExpr.ClosedN
  exact ⟨⟨(fun _ h => nomatch h), (trNatLit_wf U k symNat).1⟩,
    ⟨trivial, (trNatLit_wf U k symNat).2⟩⟩

theorem vBAExpr_wf (U k n : Nat) : (vBAExpr n).WF U k := by
  unfold vBAExpr VExpr.WF VExpr.LevelWF VExpr.ClosedN
  exact ⟨⟨(fun _ h => nomatch h), (trNatLit_wf U k n).1⟩, ⟨trivial, (trNatLit_wf U k n).2⟩⟩

theorem vSymExpr_liftN (symNat m k : Nat) : (vSymExpr symNat).liftN m k = vSymExpr symNat := by
  simp [vSymExpr, VExpr.liftN, trNatLit_liftN]

theorem vBAExpr_liftN (n m k : Nat) : (vBAExpr n).liftN m k = vBAExpr n := by
  simp [vBAExpr, VExpr.liftN, trNatLit_liftN]

theorem vSymExpr_inst (symNat : Nat) (a : VExpr) (k : Nat) :
    (vSymExpr symNat).inst a k = vSymExpr symNat := by
  simp [vSymExpr, VExpr.inst, trNatLit_inst]

theorem vBAExpr_inst (n : Nat) (a : VExpr) (k : Nat) :
    (vBAExpr n).inst a k = vBAExpr n := by
  simp [vBAExpr, VExpr.inst, trNatLit_inst]

theorem vSymExpr_instL (symNat : Nat) (ls : List VLevel) :
    (vSymExpr symNat).instL ls = vSymExpr symNat := by
  simp [vSymExpr, VExpr.instL, trNatLit_instL]

theorem vBAExpr_instL (n : Nat) (ls : List VLevel) :
    (vBAExpr n).instL ls = vBAExpr n := by
  simp [vBAExpr, VExpr.instL, trNatLit_instL]

private theorem vName_ne_root {a b : VName} {ra rb : String}
    (ha : vNameRoot a = some ra.toUTF8.toList)
    (hb : vNameRoot b = some rb.toUTF8.toList)
    (hne : ra ≠ rb) : a ≠ b :=
  vName_ne_of_root_w ha hb hne

private theorem not_mem_decl_of_root {nm : VName} {decl : VInductDecl} {r1 r2 : String}
    (h1 : vNameRoot nm = some r1.toUTF8.toList)
    (h2 : ∀ x ∈ decl.allDeclaredNames, vNameRoot x = some r2.toUTF8.toList)
    (hne : r1 ≠ r2) : nm ∉ decl.allDeclaredNames :=
  fun hm => vName_ne_root h1 (h2 nm hm) hne rfl

private theorem root_vFalse : ∀ nm ∈ vFalseDecl.allDeclaredNames,
    vNameRoot nm = some "False".toUTF8.toList := by
  intro nm hm
  simp only [VInductDecl.allDeclaredNames, vFalseDecl, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> rfl

private theorem root_vNat : ∀ nm ∈ vNatDecl.allDeclaredNames,
    vNameRoot nm = some "Nat".toUTF8.toList := by
  intro nm hm
  simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> rfl

private theorem root_vString : ∀ nm ∈ vStringDeclKw.allDeclaredNames,
    vNameRoot nm = some "String".toUTF8.toList := by
  intro nm hm
  simp only [VInductDecl.allDeclaredNames, vStringDeclKw, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> rfl

private theorem root_vBA : ∀ nm ∈ vByteArrayDeclKw.allDeclaredNames,
    vNameRoot nm = some "ByteArray".toUTF8.toList := by
  intro nm hm
  simp only [VInductDecl.allDeclaredNames, vByteArrayDeclKw, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> rfl

private theorem root_vEq : ∀ nm ∈ vEqDecl.allDeclaredNames,
    vNameRoot nm = some "Eq".toUTF8.toList := by
  intro nm hm
  simp only [VInductDecl.allDeclaredNames, vEqDecl, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> rfl

private theorem root_vWp (symNat b0Nat b1Nat workCap : Nat) :
    ∀ nm ∈ (vWpDeclParam symNat b0Nat b1Nat workCap).allDeclaredNames,
      vNameRoot nm = some "NativeBinWp".toUTF8.toList := by
  intro nm hm
  simp only [VInductDecl.allDeclaredNames, vWpDeclParam, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> rfl

theorem envKissat6_fresh_of_root {nm : VName} {r : String}
    (hrt : vNameRoot nm = some r.toUTF8.toList)
    (hF : r ≠ "False") (hN : r ≠ "Nat") (hS : r ≠ "String")
    (hU : r ≠ "UInt64") (hB : r ≠ "ByteArray") (hE : r ≠ "Eq") :
    envKissat6.constants nm = none := by
  rw [envKissat6, addInduct_lookup_old (not_mem_decl_of_root hrt root_vEq hE)]
  rw [envKissat5, addInduct_lookup_old (not_mem_decl_of_root hrt root_vBA hB)]
  have hneU : nm ≠ vNameUInt64W := vName_ne_root hrt rfl hU
  simp only [envKissat4, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hneU, ↓reduceIte]
  rw [envKissat3, addInduct_lookup_old (not_mem_decl_of_root hrt root_vString hS)]
  rw [envKissat2, addInduct_lookup_old (not_mem_decl_of_root hrt root_vNat hN)]
  rw [envKissat1, addInduct_lookup_old (not_mem_decl_of_root hrt root_vFalse hF)]
  rfl

theorem wfStd3CastB7_kissat6 : WFStd3CastB7 budKissat6 budKissat6 envKissat6 ocKissat6 :=
  nv_indPreserve_bs_kissat_audit_and_chain_zero_hyp.{0}.2.2.2.2.2.2.1.1

private theorem addDefEqList_constants (env : Spec.VEnv) (dfs : List VDefEq) :
    (env.addDefEqList dfs).constants = env.constants := by
  induction dfs generalizing env with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem addInduct_addDefEqList_mem (decl : VInductDecl) (env : Spec.VEnv) (df : VDefEq)
    (h : env.defeqs df) : (decl.addInduct env).defeqs df := by
  have h1 : (decl.addRecs (decl.addCtors (decl.addIndTypes env))).defeqs df := by
    have hR : ∀ (d : Nat) (acc : Spec.VEnv) (ts : List VInductType),
        (VInductDecl.addRecs.go decl d acc ts).defeqs = acc.defeqs := by
      intro d acc ts
      induction ts generalizing d acc with | nil => rfl | cons _ _ ih => exact ih _ _
    have hC : ∀ (acc : Spec.VEnv) (ts : List VInductType),
        (ts.foldl (fun acc' it => it.ctors.foldl (fun a c =>
          a.addConstRaw c.name ⟨decl.uvars, decl.ctorTypeExpr it c⟩) acc') acc).defeqs =
          acc.defeqs := by
      intro acc ts; induction ts generalizing acc with
      | nil => rfl
      | cons it _ ih =>
        rw [List.foldl_cons, ih]
        generalize it.ctors = cs
        induction cs generalizing acc with | nil => rfl | cons _ _ ihc => exact ihc _
    have hI : ∀ (acc : Spec.VEnv) (ts : List VInductType),
        (ts.foldl (fun acc' it =>
          acc'.addConstRaw it.name ⟨decl.uvars, decl.indTypeExpr it⟩) acc).defeqs =
          acc.defeqs := by
      intro acc ts; induction ts generalizing acc with | nil => rfl | cons _ _ ih => exact ih _
    unfold VInductDecl.addRecs VInductDecl.addCtors VInductDecl.addIndTypes
    rw [hR, hC, hI]; exact h
  exact (Spec.VEnv.le_addDefEqList _ _).2 df h1

theorem envKissat6_const_lookups :
    envKissat6.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
    envKissat6.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ ∧
    envKissat6.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ ∧
    envKissat6.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ ∧
    envKissat6.constants vNameString = some ⟨0, .sort (.succ .zero)⟩ ∧
    envKissat6.constants vNameStringMk =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameString [])⟩ ∧
    envKissat6.constants vNameUInt64W = some ⟨0, .sort (.succ .zero)⟩ ∧
    envKissat6.constants vNameByteArray = some ⟨0, .sort (.succ .zero)⟩ ∧
    envKissat6.constants vNameByteArrayMk =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameByteArray [])⟩ ∧
    envKissat6.constants vNameEq =
      some ⟨1, vEqDecl.indTypeExpr (vEqDecl.types[0]'(by decide))⟩ ∧
    envKissat6.constants vNameEqRefl =
      some ⟨1, vEqDecl.ctorTypeExpr (vEqDecl.types[0]'(by decide))
        ((vEqDecl.types[0]'(by decide)).ctors[0]'(by decide))⟩ ∧
    envKissat6.defeqs vUInt64DfW := by
  have hL6 : ∀ (nm : VName) (r : String), vNameRoot nm = some r.toUTF8.toList →
      r ≠ "Eq" → envKissat6.constants nm = envKissat5.constants nm := fun nm r hrt hr => by
    rw [envKissat6, addInduct_lookup_old (not_mem_decl_of_root hrt root_vEq hr)]
  have hL5 : ∀ (nm : VName) (r : String), vNameRoot nm = some r.toUTF8.toList →
      r ≠ "ByteArray" → envKissat5.constants nm = envKissat4.constants nm := fun nm r hrt hr => by
    rw [envKissat5, addInduct_lookup_old (not_mem_decl_of_root hrt root_vBA hr)]
  have hL4 : ∀ (nm : VName) (r : String), vNameRoot nm = some r.toUTF8.toList →
      r ≠ "UInt64" → envKissat4.constants nm = envKissat3.constants nm := fun nm r hrt hr => by
    have hne : nm ≠ vNameUInt64W := vName_ne_root (rb := "UInt64") hrt rfl hr
    simp [envKissat4, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne]
  have hL3 : ∀ (nm : VName) (r : String), vNameRoot nm = some r.toUTF8.toList →
      r ≠ "String" → envKissat3.constants nm = envKissat2.constants nm := fun nm r hrt hr => by
    rw [envKissat3, addInduct_lookup_old (not_mem_decl_of_root hrt root_vString hr)]
  have hL2 : ∀ (nm : VName) (r : String), vNameRoot nm = some r.toUTF8.toList →
      r ≠ "Nat" → envKissat2.constants nm = envKissat1.constants nm := fun nm r hrt hr => by
    rw [envKissat2, addInduct_lookup_old (not_mem_decl_of_root hrt root_vNat hr)]
  have hFalse1 : envKissat1.constants stdFalseName = some ⟨0, .sort .zero⟩ := by
    have hne : vNameFalse ≠ vNameFalse.mkRec := VName.mkStr1_ne_mkStr2 "False" "False" "rec"
    rw [envKissat1, VInductDecl.addInduct, addDefEqList_constants]
    change (VInductDecl.addRecs vFalseDecl (VInductDecl.addCtors vFalseDecl
      (VInductDecl.addIndTypes vFalseDecl Spec.VEnv.empty))).constants vNameFalse = _
    simp [VInductDecl.addRecs, VInductDecl.addRecs.go, VInductDecl.addCtors,
      VInductDecl.addIndTypes, Spec.VEnv.addConstRaw, VInductDecl.indTypeExpr, VExpr.foralls,
      vFalseDecl, hne]
  have hNat2 : envKissat2.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ ∧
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
      (rw [envKissat2, VInductDecl.addInduct, addDefEqList_constants];
       simp [VInductDecl.addRecs, VInductDecl.addRecs.go, VInductDecl.addCtors,
         VInductDecl.addIndTypes, Spec.VEnv.addConstRaw, VInductDecl.indTypeExpr,
         VInductDecl.ctorTypeExpr, VInductDecl.numParams, VExpr.foralls, VExpr.apps, VExpr.bvars,
         VInductDecl.indLvls, VLevel.params, vNatDecl, h1, h2, h3, h4, h5, h6])
  have hStr3 : envKissat3.constants vNameString = some ⟨0, .sort (.succ .zero)⟩ ∧
      envKissat3.constants vNameStringMk =
        some ⟨0, .forallE (.const vNameNat []) (.const vNameString [])⟩ := by
    have h1 : vNameString ≠ vNameString.mkRec := VName.mkStr1_ne_mkStr2 "String" "String" "rec"
    have h2 : vNameString ≠ vNameStringMk := VName.mkStr1_ne_mkStr2 "String" "String" "mk"
    have h3 : vNameStringMk ≠ vNameString.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
    refine ⟨?_, ?_⟩ <;>
      (rw [envKissat3, VInductDecl.addInduct, addDefEqList_constants];
       simp [VInductDecl.addRecs, VInductDecl.addRecs.go, VInductDecl.addCtors,
         VInductDecl.addIndTypes, Spec.VEnv.addConstRaw, VInductDecl.indTypeExpr,
         VInductDecl.ctorTypeExpr, VInductDecl.numParams, VExpr.foralls, VExpr.apps, VExpr.bvars,
         VInductDecl.indLvls, VLevel.params, vStringDeclKw, h1, h2, h3,
         show VName.mkStr2 "String" "mk" = vNameStringMk from rfl])
  have hU4 : envKissat4.constants vNameUInt64W = some ⟨0, .sort (.succ .zero)⟩ := by
    simp [envKissat4, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw]
  have hBA5 : envKissat5.constants vNameByteArray = some ⟨0, .sort (.succ .zero)⟩ ∧
      envKissat5.constants vNameByteArrayMk =
        some ⟨0, .forallE (.const vNameNat []) (.const vNameByteArray [])⟩ := by
    have h1 : vNameByteArray ≠ vNameByteArray.mkRec :=
      VName.mkStr1_ne_mkStr2 "ByteArray" "ByteArray" "rec"
    have h2 : vNameByteArray ≠ vNameByteArrayMk :=
      VName.mkStr1_ne_mkStr2 "ByteArray" "ByteArray" "mk"
    have h3 : vNameByteArrayMk ≠ vNameByteArray.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
    refine ⟨?_, ?_⟩ <;>
      (rw [envKissat5, VInductDecl.addInduct, addDefEqList_constants];
       simp [VInductDecl.addRecs, VInductDecl.addRecs.go, VInductDecl.addCtors,
         VInductDecl.addIndTypes, Spec.VEnv.addConstRaw, VInductDecl.indTypeExpr,
         VInductDecl.ctorTypeExpr, VInductDecl.numParams, VExpr.foralls, VExpr.apps, VExpr.bvars,
         VInductDecl.indLvls, VLevel.params, vByteArrayDeclKw, h1, h2, h3,
         show VName.mkStr1 "ByteArray" = vNameByteArray from rfl,
         show VName.mkStr2 "ByteArray" "mk" = vNameByteArrayMk from rfl])
  have hEq6 : envKissat6.constants vNameEq =
        some ⟨1, vEqDecl.indTypeExpr (vEqDecl.types[0]'(by decide))⟩ ∧
      envKissat6.constants vNameEqRefl =
        some ⟨1, vEqDecl.ctorTypeExpr (vEqDecl.types[0]'(by decide))
          ((vEqDecl.types[0]'(by decide)).ctors[0]'(by decide))⟩ := by
    have h1 : vNameEq ≠ vNameEq.mkRec := VName.mkStr1_ne_mkStr2 "Eq" "Eq" "rec"
    have h2 : vNameEq ≠ vNameEqRefl := VName.mkStr1_ne_mkStr2 "Eq" "Eq" "refl"
    have h3 : vNameEqRefl ≠ vNameEq.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
    refine ⟨?_, ?_⟩ <;>
      (rw [envKissat6, VInductDecl.addInduct, addDefEqList_constants];
       simp [VInductDecl.addRecs, VInductDecl.addRecs.go, VInductDecl.addCtors,
         VInductDecl.addIndTypes, Spec.VEnv.addConstRaw, vEqDecl, h1, h2, h3])
  have hUdf : envKissat6.defeqs vUInt64DfW :=
    addInduct_addDefEqList_mem vEqDecl envKissat5 vUInt64DfW
      (addInduct_addDefEqList_mem vByteArrayDeclKw envKissat4 vUInt64DfW (Or.inr rfl))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hEq6.1, hEq6.2, hUdf⟩
  · rw [hL6 _ "False" rfl (by decide), hL5 _ "False" rfl (by decide),
      hL4 _ "False" rfl (by decide), hL3 _ "False" rfl (by decide),
      hL2 _ "False" rfl (by decide)]; exact hFalse1
  · rw [hL6 _ "Nat" rfl (by decide), hL5 _ "Nat" rfl (by decide),
      hL4 _ "Nat" rfl (by decide), hL3 _ "Nat" rfl (by decide)]; exact hNat2.1
  · rw [hL6 _ "Nat" rfl (by decide), hL5 _ "Nat" rfl (by decide),
      hL4 _ "Nat" rfl (by decide), hL3 _ "Nat" rfl (by decide)]; exact hNat2.2.1
  · rw [hL6 _ "Nat" rfl (by decide), hL5 _ "Nat" rfl (by decide),
      hL4 _ "Nat" rfl (by decide), hL3 _ "Nat" rfl (by decide)]; exact hNat2.2.2
  · rw [hL6 _ "String" rfl (by decide), hL5 _ "String" rfl (by decide),
      hL4 _ "String" rfl (by decide)]; exact hStr3.1
  · rw [hL6 _ "String" rfl (by decide), hL5 _ "String" rfl (by decide),
      hL4 _ "String" rfl (by decide)]; exact hStr3.2
  · rw [hL6 _ "UInt64" rfl (by decide), hL5 _ "UInt64" rfl (by decide)]; exact hU4
  · rw [hL6 _ "ByteArray" rfl (by decide)]; exact hBA5.1
  · rw [hL6 _ "ByteArray" rfl (by decide)]; exact hBA5.2

theorem budKissat6_ok_lookups :
    budKissat6.okConst stdFalseName [] ∧
    budKissat6.okConst vNameNat [] ∧
    budKissat6.okConst vNameNatZero [] ∧
    budKissat6.okConst vNameNatSucc [] ∧
    budKissat6.okConst vNameString [] ∧
    budKissat6.okConst vNameStringMk [] ∧
    budKissat6.okConst vNameUInt64W [] ∧
    budKissat6.okConst vNameByteArray [] ∧
    budKissat6.okConst vNameByteArrayMk [] ∧
    budKissat6.okConst vNameEq [1] ∧
    budKissat6.okConst vNameEqRefl [1] ∧
    budKissat6.okDefEq vUInt64DfW [] := by
  have hNotIn : ∀ (decl : VInductDecl) (c : VName) (r1 r2 : String),
      vNameRoot c = some r1.toUTF8.toList →
      (∀ x ∈ decl.allDeclaredNames, vNameRoot x = some r2.toUTF8.toList) →
      r1 ≠ r2 →
      decl.indNames.contains c = false ∧
      (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c = false ∧
      (decl.types.map fun it => it.name.mkRec).contains c = false := by
    intro decl c r1 r2 h1 h2 hne
    have hnm := not_mem_decl_of_root h1 h2 hne
    refine ⟨?_, ?_, ?_⟩
    · cases h : decl.indNames.contains c
      · rfl
      · exact False.elim
          (hnm (List.mem_append_left _ (List.mem_append_left _ (List.elem_iff.mp h))))
    · cases h : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c
      · rfl
      · exact False.elim
          (hnm (List.mem_append_left _ (List.mem_append_right _ (List.elem_iff.mp h))))
    · cases h : (decl.types.map fun it => it.name.mkRec).contains c
      · rfl
      · exact False.elim (hnm (List.mem_append_right _ (List.elem_iff.mp h)))
  have hStep : ∀ {bud : VBudget} {decl : VInductDecl} {okI : List Nat → Prop} {c : VName}
      {us : List Nat} {r1 r2 : String},
      vNameRoot c = some r1.toUTF8.toList →
      (∀ x ∈ decl.allDeclaredNames, vNameRoot x = some r2.toUTF8.toList) →
      r1 ≠ r2 → bud.okConst c us →
      (addInductBudget (InBound := InBound7) bud decl okI).okConst c us := by
    intro bud decl okI c us r1 r2 h1 h2 hne hok
    obtain ⟨c1, c2, c3⟩ := hNotIn decl c r1 r2 h1 h2 hne
    dsimp only [addInductBudget]; rw [c1, c2, c3]; exact hok
  have hU : ∀ {c : VName} {us : List Nat} {r : String},
      vNameRoot c = some r.toUTF8.toList → r ≠ "UInt64" →
      budKissat3.okConst c us → budKissat4.okConst c us := fun hrt hne hok => by
    dsimp only [budKissat4, budAddDefn]
    rw [ite_eq_right (vName_ne_root (rb := "UInt64") hrt rfl hne)]; exact hok
  have hF1 : budKissat1.okConst stdFalseName [] := by
    dsimp only [budKissat1, addInductBudget, VInductDecl.indNames, vFalseDecl]
    simp [stdFalseName, vNameFalse]
  have hN2 : budKissat2.okConst vNameNat [] ∧ budKissat2.okConst vNameNatZero [] ∧
      budKissat2.okConst vNameNatSucc [] := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [budKissat2, addInductBudget, VInductDecl.indNames, vNatDecl]
  have hS3 : budKissat3.okConst vNameString [] ∧ budKissat3.okConst vNameStringMk [] := by
    refine ⟨?_, ?_⟩ <;>
      simp [budKissat3, addInductBudget, VInductDecl.indNames, vStringDeclKw, vNameStringMk]
  have hU4 : budKissat4.okConst vNameUInt64W [] := by simp [budKissat4, budAddDefn]
  have hB5 : budKissat5.okConst vNameByteArray [] ∧ budKissat5.okConst vNameByteArrayMk [] := by
    refine ⟨?_, ?_⟩ <;>
      simp [budKissat5, addInductBudget, VInductDecl.indNames, vByteArrayDeclKw,
        vNameByteArray, vNameByteArrayMk]
  have hE6 : budKissat6.okConst vNameEq [1] ∧ budKissat6.okConst vNameEqRefl [1] := by
    refine ⟨?_, ?_⟩ <;>
      simp [budKissat6, addInductBudget, VInductDecl.indNames, vEqDecl, okLe5]
  have hUdf6 : budKissat6.okDefEq vUInt64DfW [] := by
    have h4 : budKissat4.okDefEq vUInt64DfW [] := by simp [budKissat4, budAddDefn]
    have hNot5 : ∀ df, df ∈ vByteArrayDeclKw.iotaDefEqs ∨ df ∈ vByteArrayDeclKw.kDefEq?.toList ∨
        df ∈ vByteArrayDeclKw.structEtaDefEq?.toList ∨ df ∈ vByteArrayDeclKw.projRedDefEqs ∨
        df ∈ vByteArrayDeclKw.unitEqDefEq?.toList → df ≠ vUInt64DfW := by
      intro df hdf heq; subst heq
      have hneNB : vNameNat ≠ vNameByteArray :=
        vName_ne_root (ra := "Nat") (rb := "ByteArray") rfl rfl (by decide)
      have hocc : vByteArrayDeclKw.hasIndOcc (.const vNameNat []) = false := by
        simp [VInductDecl.hasIndOcc, VInductDecl.indNames, vByteArrayDeclKw, VExpr.hasConst,
          List.contains_eq_mem, show vNameNat ≠ VName.mkStr1 "ByteArray" from hneNB]
      have hrec : vByteArrayDeclKw.isRec = false := by
        unfold VInductDecl.isRec; dsimp only [vByteArrayDeclKw]
        simp only [List.any_cons, List.any_nil, Bool.or_false]; exact hocc
      have hnrs : vByteArrayDeclKw.isNonRecStruct = true := by
        unfold VInductDecl.isNonRecStruct; rw [hrec]; rfl
      have hunit : vByteArrayDeclKw.isUnitStruct = false := by
        unfold VInductDecl.isUnitStruct; rw [hrec]; rfl
      rcases hdf with h | h | h | h | h
      · simp [VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go, VInductDecl.allCtors,
          VInductDecl.allCtors.go, VInductDecl.mkIotaDefEq, VInductDecl.recUvars,
          vByteArrayDeclKw, vUInt64DfW] at h
      · simp [VInductDecl.kDefEq?, vByteArrayDeclKw] at h
      · unfold VInductDecl.structEtaDefEq? at h; rw [hnrs] at h
        simp [vByteArrayDeclKw, VExpr.lams, vUInt64DfW] at h
      · unfold VInductDecl.projRedDefEqs at h; rw [hnrs] at h
        simp [vByteArrayDeclKw, VExpr.lams, vUInt64DfW] at h
      · unfold VInductDecl.unitEqDefEq? at h; rw [hunit] at h; simp at h
    have h5 : budKissat5.okDefEq vUInt64DfW [] := by
      dsimp only [budKissat5, addInductBudget]
      split
      · next h1 => exact False.elim (hNot5 _ (h1.elim Or.inl (Or.inr ∘ Or.inl)) rfl)
      · split
        · next h2 => exact False.elim (hNot5 _ (Or.inr (Or.inr h2)) rfl)
        · exact h4
    have hNot6 : ∀ df, df ∈ vEqDecl.iotaDefEqs ∨ df ∈ vEqDecl.kDefEq?.toList ∨
        df ∈ vEqDecl.structEtaDefEq?.toList ∨ df ∈ vEqDecl.projRedDefEqs ∨
        df ∈ vEqDecl.unitEqDefEq?.toList → df ≠ vUInt64DfW := by
      intro df hdf heq; subst heq
      rcases hdf with h | h | h | h | h
      · simp [VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go, VInductDecl.allCtors,
          VInductDecl.allCtors.go, VInductDecl.mkIotaDefEq, VInductDecl.recUvars,
          vEqDecl, vUInt64DfW] at h
      · simp [VInductDecl.kDefEq?, VInductDecl.recUvars, vEqDecl, vUInt64DfW] at h
      · simp [VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, vEqDecl] at h
      · simp [VInductDecl.projRedDefEqs, VInductDecl.isNonRecStruct, vEqDecl] at h
      · simp [VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct, vEqDecl] at h
    dsimp only [budKissat6, addInductBudget]
    split
    · next h1 => exact False.elim (hNot6 _ (h1.elim Or.inl (Or.inr ∘ Or.inl)) rfl)
    · split
      · next h2 => exact False.elim (hNot6 _ (Or.inr (Or.inr h2)) rfl)
      · exact h5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hE6.1, hE6.2, hUdf6⟩
  · exact hStep rfl root_vEq (by decide) (hStep rfl root_vBA (by decide)
      (hU rfl (by decide) (hStep rfl root_vString (by decide)
        (hStep rfl root_vNat (by decide) hF1))))
  · exact hStep rfl root_vEq (by decide) (hStep rfl root_vBA (by decide)
      (hU rfl (by decide) (hStep rfl root_vString (by decide) hN2.1)))
  · exact hStep rfl root_vEq (by decide) (hStep rfl root_vBA (by decide)
      (hU rfl (by decide) (hStep rfl root_vString (by decide) hN2.2.1)))
  · exact hStep rfl root_vEq (by decide) (hStep rfl root_vBA (by decide)
      (hU rfl (by decide) (hStep rfl root_vString (by decide) hN2.2.2)))
  · exact hStep rfl root_vEq (by decide) (hStep rfl root_vBA (by decide) (hU rfl (by decide) hS3.1))
  · exact hStep rfl root_vEq (by decide) (hStep rfl root_vBA (by decide) (hU rfl (by decide) hS3.2))
  · exact hStep rfl root_vEq (by decide) (hStep rfl root_vBA (by decide) hU4)
  · exact hStep rfl root_vEq (by decide) hB5.1
  · exact hStep rfl root_vEq (by decide) hB5.2

/-! ## 3. Symbolic `WFStd3CastB7` for Decls 7..10 (`NativeBinWp`, `evalNativeBinRc`, `bvSolveRc`,
`kissat_unsat_ok`) -/

private theorem trNatLit_hasType_gen {env : Spec.VEnv} {U : Nat} {Γ : List VExpr}
    (hZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩) :
    ∀ n : Nat, env.HasType U Γ (trNatLit n) (.const vNameNat [])
  | 0 => .constDF hZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
  | n + 1 => by
    have hS' : env.HasType U Γ vNatSucc (.forallE (.const vNameNat []) (.const vNameNat [])) :=
      .constDF hS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
    simpa [Spec.VEnv.HasType, trNatLit, VExpr.inst] using
      Spec.VEnv.IsDefEq.appDF hS' (trNatLit_hasType_gen hZ hS n)

private theorem trNatLit_hasTypeB_gen {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
    (hZ : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hS : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hokZ : bud.okConst vNameNatZero []) (hokS : bud.okConst vNameNatSucc []) :
    ∀ n : Nat, HasTypeB InBound bud env U v Γ (trNatLit n) (.const vNameNat [])
  | 0 => .constDF hZ rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokZ
  | n + 1 => by
    have hS' : HasTypeB InBound bud env U v Γ vNatSucc
        (.forallE (.const vNameNat []) (.const vNameNat [])) :=
      .constDF hS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokS
    simpa [HasTypeB, trNatLit, VExpr.inst] using
      IsDefEqB.appDF hS' (trNatLit_hasTypeB_gen hZ hS hokZ hokS n)

theorem vWpDeclParam_wf (symNat b0Nat b1Nat workCap : Nat) :
    (vWpDeclParam symNat b0Nat b1Nat workCap).WF envKissat6 := by
  let d := vWpDeclParam symNat b0Nat b1Nat workCap
  have hK6 := envKissat6_const_lookups
  have hNeWp : ∀ (nm : VName) (r : String), vNameRoot nm = some r.toUTF8.toList →
      r ≠ "NativeBinWp" → nm ≠ vNameNativeBinWp := fun nm r hrt hr =>
    vName_ne_root hrt rfl hr
  have hAddInd : ∀ (nm : VName) (r : String), vNameRoot nm = some r.toUTF8.toList →
      r ≠ "NativeBinWp" → (d.addIndTypes envKissat6).constants nm = envKissat6.constants nm :=
    fun nm r hrt hr => by
      simp [VInductDecl.addIndTypes, d, vWpDeclParam, Spec.VEnv.addConstRaw, hNeWp nm r hrt hr]
  have hDefU : (d.addIndTypes envKissat6).defeqs vUInt64DfW := by
    simpa [VInductDecl.addIndTypes, d, vWpDeclParam, Spec.VEnv.addConstRaw] using
      hK6.2.2.2.2.2.2.2.2.2.2.2
  have hSynth : d.SynthClosed := by
    apply VInductDecl.synthClosed_of_bool
    simp [VInductDecl.synthClosedBool, VInductDecl.indTypeExpr, VInductDecl.ctorTypeExpr,
      VInductDecl.recTypeExpr, VInductDecl.allDefEqs, VInductDecl.iotaDefEqs,
      VInductDecl.iotaDefEqs.go, VInductDecl.mkIotaDefEq, VInductDecl.mkRecCall,
      VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.motiveTele,
      VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.minorBase,
      VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.recUvars,
      VInductDecl.elimLevel, VInductDecl.isRec, VInductDecl.isNonRecStruct,
      VInductDecl.isUnitStruct, VInductDecl.kDefEq?, VInductDecl.structEtaDefEq?,
      VInductDecl.unitEqDefEq?, VInductDecl.projRedDefEqs,
      VInductDecl.shiftRec, VInductDecl.indLvlsInRec,
      VInductDecl.indLvls, VInductDecl.numParams, VExpr.wfBool, VExpr.levelWFBool,
      VExpr.closedNBool, VLevel.wfBool, VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars,
      VExpr.liftN, VExpr.instL, VLevel.params, d, vWpDeclParam,
      vSymExpr, vBAExpr, trNatLit_instL, trNatLit_liftN, trNatLit_levelWFBool, trNatLit_closedNBool]
  refine
    { nonempty := by simp [vWpDeclParam]
    , level_wf := trivial
    , names_nodup := ?_
    , names_fresh := fun nm hnm =>
        envKissat6_fresh_of_root (root_vWp symNat b0Nat b1Nat workCap nm hnm)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    , params_wf := .nil
    , indices_wf := ?_
    , ctors_wf := ?_
    , largeElim_iff := ⟨fun _ => Or.inr (fun _ h => nomatch h), fun _ => rfl⟩
    , isK_iff := ⟨fun _ => ⟨fun _ => rfl, rfl⟩, fun _ => rfl⟩
    , synth_closed := hSynth }
  · simp only [VInductDecl.allDeclaredNames, vWpDeclParam, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨VName.mkStr1_ne_mkStr2 "NativeBinWp" "NativeBinWp" "mk_bv_unsat",
        VName.mkStr1_ne_mkStr2 "NativeBinWp" "NativeBinWp" "rec"⟩,
      VName.mkStr2_ne_of_snd_ne (by decide)⟩
  · intro it hit
    simp only [vWpDeclParam, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    exact .cons (.constDF hK6.2.2.2.2.1 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil)
      (.cons (.constDF hK6.2.2.2.2.2.2.2.1 rfl rfl (fun _ h => nomatch h)
          (fun _ h => nomatch h) .nil)
        (.cons (.constDF hK6.2.2.2.2.2.2.2.1 rfl rfl (fun _ h => nomatch h)
            (fun _ h => nomatch h) .nil)
          (.cons (.constDF hK6.2.2.2.2.2.2.1 rfl rfl (fun _ h => nomatch h)
              (fun _ h => nomatch h) .nil) .nil)))
  · intro it hit c hc
    simp only [vWpDeclParam, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
    have hZ : (d.addIndTypes envKissat6).constants vNameNatZero = some ⟨0, .const vNameNat []⟩ := by
      rw [hAddInd _ "Nat" rfl (by decide)]; exact hK6.2.2.1
    have hS : (d.addIndTypes envKissat6).constants vNameNatSucc =
        some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ := by
      rw [hAddInd _ "Nat" rfl (by decide)]; exact hK6.2.2.2.1
    have hSMk : (d.addIndTypes envKissat6).constants vNameStringMk =
        some ⟨0, .forallE (.const vNameNat []) (.const vNameString [])⟩ := by
      rw [hAddInd _ "String" rfl (by decide)]; exact hK6.2.2.2.2.2.1
    have hBMk : (d.addIndTypes envKissat6).constants vNameByteArrayMk =
        some ⟨0, .forallE (.const vNameNat []) (.const vNameByteArray [])⟩ := by
      rw [hAddInd _ "ByteArray" rfl (by decide)]; exact hK6.2.2.2.2.2.2.2.2.1
    have hSymT : (d.addIndTypes envKissat6).HasType 0 [] (vSymExpr symNat)
        (.const vNameString []) := by
      have hC : (d.addIndTypes envKissat6).HasType 0 [] (.const vNameStringMk [])
          (.forallE (.const vNameNat []) (.const vNameString [])) := by
        simpa [Spec.VEnv.HasType, VExpr.instL] using
          Spec.VEnv.IsDefEq.constDF (U := 0) (Γ := []) (ls1 := []) (ls2 := []) hSMk rfl rfl
            (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      simpa [Spec.VEnv.HasType, vSymExpr, VExpr.inst] using
        Spec.VEnv.IsDefEq.appDF hC (trNatLit_hasType_gen hZ hS symNat)
    have hBAT : ∀ n, (d.addIndTypes envKissat6).HasType 0 [] (vBAExpr n)
        (.const vNameByteArray []) :=
      fun n => by
        have hC : (d.addIndTypes envKissat6).HasType 0 [] (.const vNameByteArrayMk [])
            (.forallE (.const vNameNat []) (.const vNameByteArray [])) := by
          simpa [Spec.VEnv.HasType, VExpr.instL] using
            Spec.VEnv.IsDefEq.constDF (U := 0) (Γ := []) (ls1 := []) (ls2 := []) hBMk rfl rfl
              (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
        simpa [Spec.VEnv.HasType, vBAExpr, VExpr.inst] using
          Spec.VEnv.IsDefEq.appDF hC (trNatLit_hasType_gen hZ hS n)
    have hWorkT : (d.addIndTypes envKissat6).HasType 0 [] (trNatLit workCap)
        (.const vNameUInt64W []) :=
      .defeq (.symm (by
        simpa [vUInt64DfW, VExpr.instL] using
          Spec.VEnv.IsDefEq.extra (U := 0) (Γ := []) (ls := []) hDefU rfl (fun _ h => nomatch h)))
        (trNatLit_hasType_gen hZ hS workCap)
    have hNoInd : ∀ idx ∈ [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap],
        d.hasIndOcc idx = false := by
      have hIndEq : d.indNames = [vNameNativeBinWp] := rfl
      have hpZ : ([vNameNativeBinWp].contains vNameNatZero) = false := by
        simp [List.contains_eq_mem, hNeWp vNameNatZero "Nat" rfl (by decide)]
      have hpS : ([vNameNativeBinWp].contains vNameNatSucc) = false := by
        simp [List.contains_eq_mem, hNeWp vNameNatSucc "Nat" rfl (by decide)]
      have hpSMk : ([vNameNativeBinWp].contains vNameStringMk) = false := by
        simp [List.contains_eq_mem, hNeWp vNameStringMk "String" rfl (by decide)]
      have hpBMk : ([vNameNativeBinWp].contains vNameByteArrayMk) = false := by
        simp [List.contains_eq_mem, hNeWp vNameByteArrayMk "ByteArray" rfl (by decide)]
      intro idx hidx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hidx
      unfold VInductDecl.hasIndOcc; rw [hIndEq]
      rcases hidx with rfl | rfl | rfl | rfl
      · unfold vSymExpr; simp only [VExpr.hasConst, hpSMk, trNatLit_hasConst hpZ hpS]; rfl
      · unfold vBAExpr; simp only [VExpr.hasConst, hpBMk, trNatLit_hasConst hpZ hpS]; rfl
      · unfold vBAExpr; simp only [VExpr.hasConst, hpBMk, trNatLit_hasConst hpZ hpS]; rfl
      · exact trNatLit_hasConst hpZ hpS workCap
    exact ⟨.nil, hNoInd, .cons hSymT (.cons (hBAT b0Nat) (.cons (hBAT b1Nat) (.cons hWorkT .nil)))⟩

theorem vWpDeclParam_inductWFB (symNat b0Nat b1Nat workCap : Nat) :
    InductWFB InBound7 budKissat6 envKissat6 (vWpDeclParam symNat b0Nat b1Nat workCap)
      (fun _ => True) := by
  let d := vWpDeclParam symNat b0Nat b1Nat workCap
  have hK6 := envKissat6_const_lookups
  have hB6 := budKissat6_ok_lookups
  have hNeWp : ∀ (nm : VName) (r : String), vNameRoot nm = some r.toUTF8.toList →
      r ≠ "NativeBinWp" → nm ≠ vNameNativeBinWp := fun nm r hrt hr => vName_ne_root hrt rfl hr
  have hAddInd : ∀ (nm : VName) (r : String), vNameRoot nm = some r.toUTF8.toList →
      r ≠ "NativeBinWp" → (d.addIndTypes envKissat6).constants nm = envKissat6.constants nm :=
    fun nm r hrt hr => by
      simp [VInductDecl.addIndTypes, d, vWpDeclParam, Spec.VEnv.addConstRaw, hNeWp nm r hrt hr]
  have hBudInd : ∀ (nm : VName) (r : String) (us : List Nat),
      vNameRoot nm = some r.toUTF8.toList → r ≠ "NativeBinWp" →
      (addIndTypesBudget budKissat6 d (fun _ => True)).okConst nm us = budKissat6.okConst nm us :=
    fun nm r us hrt hr => by
      dsimp only [addIndTypesBudget, VInductDecl.indNames, d, vWpDeclParam]
      simp [List.contains_eq_mem, hNeWp nm r hrt hr]
  have hDefU : (d.addIndTypes envKissat6).defeqs vUInt64DfW := by
    simpa [VInductDecl.addIndTypes, d, vWpDeclParam, Spec.VEnv.addConstRaw] using
      hK6.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨vWpDeclParam_wf symNat b0Nat b1Nat workCap, fun us hl _ => ?_⟩
  have hnil := List.eq_nil_of_length_eq_zero hl; subst hnil
  refine ⟨by simp [vWpDeclParam, VLevel.eval, InBound7], .nil, ?_, ?_⟩
  · intro it hit
    simp only [vWpDeclParam, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    have hB1 : InBound7 ((VLevel.succ .zero).eval (fun i => [].getD i 0)) := by
      simp [VLevel.eval, InBound7]
    exact .cons hB1 (.constDF hK6.2.2.2.2.1 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
        .nil hB6.2.2.2.2.1)
      (.cons hB1 (.constDF hK6.2.2.2.2.2.2.2.1 rfl rfl (fun _ h => nomatch h)
          (fun _ h => nomatch h) .nil hB6.2.2.2.2.2.2.2.1)
        (.cons hB1 (.constDF hK6.2.2.2.2.2.2.2.1 rfl rfl (fun _ h => nomatch h)
            (fun _ h => nomatch h) .nil hB6.2.2.2.2.2.2.2.1)
          (.cons hB1 (.constDF hK6.2.2.2.2.2.2.1 rfl rfl (fun _ h => nomatch h)
              (fun _ h => nomatch h) .nil hB6.2.2.2.2.2.2.1) .nil)))
  · intro it hit c hc
    simp only [vWpDeclParam, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
    have hZ : (d.addIndTypes envKissat6).constants vNameNatZero = some ⟨0, .const vNameNat []⟩ := by
      rw [hAddInd _ "Nat" rfl (by decide)]; exact hK6.2.2.1
    have hS : (d.addIndTypes envKissat6).constants vNameNatSucc =
        some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ := by
      rw [hAddInd _ "Nat" rfl (by decide)]; exact hK6.2.2.2.1
    have hSMk : (d.addIndTypes envKissat6).constants vNameStringMk =
        some ⟨0, .forallE (.const vNameNat []) (.const vNameString [])⟩ := by
      rw [hAddInd _ "String" rfl (by decide)]; exact hK6.2.2.2.2.2.1
    have hBMk : (d.addIndTypes envKissat6).constants vNameByteArrayMk =
        some ⟨0, .forallE (.const vNameNat []) (.const vNameByteArray [])⟩ := by
      rw [hAddInd _ "ByteArray" rfl (by decide)]; exact hK6.2.2.2.2.2.2.2.2.1
    have hokZ : (addIndTypesBudget budKissat6 d (fun _ => True)).okConst vNameNatZero [] := by
      rw [hBudInd _ "Nat" [] rfl (by decide)]; exact hB6.2.2.1
    have hokS : (addIndTypesBudget budKissat6 d (fun _ => True)).okConst vNameNatSucc [] := by
      rw [hBudInd _ "Nat" [] rfl (by decide)]; exact hB6.2.2.2.1
    have hokSMk : (addIndTypesBudget budKissat6 d (fun _ => True)).okConst vNameStringMk [] := by
      rw [hBudInd _ "String" [] rfl (by decide)]; exact hB6.2.2.2.2.2.1
    have hokBMk : (addIndTypesBudget budKissat6 d (fun _ => True)).okConst vNameByteArrayMk [] := by
      rw [hBudInd _ "ByteArray" [] rfl (by decide)]; exact hB6.2.2.2.2.2.2.2.2.1
    have hSymT : HasTypeB InBound7 (addIndTypesBudget budKissat6 d (fun _ => True))
        (d.addIndTypes envKissat6) 0 (fun i => [].getD i 0) [] (vSymExpr symNat)
        (.const vNameString []) := by
      have hC : HasTypeB InBound7 (addIndTypesBudget budKissat6 d (fun _ => True))
          (d.addIndTypes envKissat6) 0 (fun i => [].getD i 0) [] (.const vNameStringMk [])
          (.forallE (.const vNameNat []) (.const vNameString [])) := by
        simpa [HasTypeB, VExpr.instL] using
          IsDefEqB.constDF (InBound := InBound7)
            (bud := addIndTypesBudget budKissat6 d (fun _ => True))
            (U := 0) (v := fun i => [].getD i 0) (Γ := []) (ls1 := []) (ls2 := [])
            hSMk rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokSMk
      simpa [HasTypeB, vSymExpr, VExpr.inst] using
        IsDefEqB.appDF hC (trNatLit_hasTypeB_gen hZ hS hokZ hokS symNat)
    have hBAT : ∀ n, HasTypeB InBound7 (addIndTypesBudget budKissat6 d (fun _ => True))
        (d.addIndTypes envKissat6) 0 (fun i => [].getD i 0) [] (vBAExpr n)
        (.const vNameByteArray []) := fun n => by
      have hC : HasTypeB InBound7 (addIndTypesBudget budKissat6 d (fun _ => True))
          (d.addIndTypes envKissat6) 0 (fun i => [].getD i 0) [] (.const vNameByteArrayMk [])
          (.forallE (.const vNameNat []) (.const vNameByteArray [])) := by
        simpa [HasTypeB, VExpr.instL] using
          IsDefEqB.constDF (InBound := InBound7)
            (bud := addIndTypesBudget budKissat6 d (fun _ => True))
            (U := 0) (v := fun i => [].getD i 0) (Γ := []) (ls1 := []) (ls2 := [])
            hBMk rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokBMk
      simpa [HasTypeB, vBAExpr, VExpr.inst] using
        IsDefEqB.appDF hC (trNatLit_hasTypeB_gen hZ hS hokZ hokS n)
    have hWorkT : HasTypeB InBound7 (addIndTypesBudget budKissat6 d (fun _ => True))
        (d.addIndTypes envKissat6) 0 (fun i => [].getD i 0) [] (trNatLit workCap)
        (.const vNameUInt64W []) :=
      .defeq (u := .succ .zero) (by simp [VLevel.eval, InBound7])
        (.symm (by
          have hokU : (addIndTypesBudget budKissat6 d (fun _ => True)).okDefEq vUInt64DfW [] :=
            hB6.2.2.2.2.2.2.2.2.2.2.2
          simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using
            IsDefEqB.extra (InBound := InBound7)
              (bud := addIndTypesBudget budKissat6 d (fun _ => True))
              (U := 0) (v := fun i => [].getD i 0) (Γ := []) (ls := [])
              hDefU rfl (fun _ h => nomatch h) hokU))
        (trNatLit_hasTypeB_gen hZ hS hokZ hokS workCap)
    exact ⟨.nil, .cons hSymT (.cons (hBAT b0Nat) (.cons (hBAT b1Nat) (.cons hWorkT .nil)))⟩

theorem wfStd3CastB7_kissat7Param (symNat b0Nat b1Nat workCap : Nat) :
    WFStd3CastB7 (budKissat7Param symNat b0Nat b1Nat workCap)
      (budKissat7Param symNat b0Nat b1Nat workCap)
      (envKissat7Param symNat b0Nat b1Nat workCap) ocKissat10 := by
  have hHooks : RespectsStdHooks (.induct (vWpDeclParam symNat b0Nat b1Nat workCap)) :=
    respectsStdHooks_of_root_w (r := "NativeBinWp") (root_vWp symNat b0Nat b1Nat workCap)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hoc : (fun I np ni nf nrecs curIdx =>
      ocKissat6 I np ni nf nrecs curIdx ∨
        DeclOneCtorField (.induct (vWpDeclParam symNat b0Nat b1Nat workCap))
          I np ni nf nrecs curIdx) = ocKissat10 := by
    funext I np ni nf nrecs curIdx
    exact propext ⟨fun h => h.elim id (fun ⟨it, c, hts, hcs, _, _, _, _, _, hlt, _, _⟩ => by
      simp only [vWpDeclParam, List.cons.injEq, and_true] at hts; subst hts
      simp only [List.cons.injEq, and_true] at hcs; subst hcs; simp at hlt), Or.inl⟩
  exact hoc ▸ .decl wfStd3CastB7_kissat6
    (.induct (vWpDeclParam_inductWFB symNat b0Nat b1Nat workCap) hHooks)

private theorem isDefEqB_mono_inBound {IB1 IB2 : Nat → Prop} (hIB : ∀ k, IB1 k → IB2 k)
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

theorem wfStd3CastB7_kissat8Param (symNat b0Nat b1Nat workCap stubRet : Nat) :
    WFStd3CastB7 (budKissat8Param symNat b0Nat b1Nat workCap stubRet)
      (budKissat8Param symNat b0Nat b1Nat workCap stubRet)
      (envKissat8Param symNat b0Nat b1Nat workCap stubRet) ocKissat10 := by
  let d := vWpDeclParam symNat b0Nat b1Nat workCap
  let e7 := envKissat7Param symNat b0Nat b1Nat workCap
  let b7 := budKissat7Param symNat b0Nat b1Nat workCap
  let b8 := budKissat8Param symNat b0Nat b1Nat workCap stubRet
  have hWF7 := wfStd3CastB7_kissat7Param symNat b0Nat b1Nat workCap
  have hWpWf := vWpDeclParam_wf symNat b0Nat b1Nat workCap
  have hLe67 := VInductDecl.le_addInduct hWpWf
  have hK6 := envKissat6_const_lookups
  have hB6 := budKissat6_ok_lookups
  have hStepB7 : ∀ {c : VName} {us : List Nat} {r : String},
      vNameRoot c = some r.toUTF8.toList → r ≠ "NativeBinWp" →
      budKissat6.okConst c us → b7.okConst c us := by
    intro c us r hrt hr hok
    have hnm := not_mem_decl_of_root hrt (root_vWp symNat b0Nat b1Nat workCap) hr
    have c1 : d.indNames.contains c = false := by
      cases h : d.indNames.contains c
      · rfl
      · exact False.elim
          (hnm (List.mem_append_left _ (List.mem_append_left _ (List.elem_iff.mp h))))
    have c2 : (d.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c = false := by
      cases h : (d.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c
      · rfl
      · exact False.elim
          (hnm (List.mem_append_left _ (List.mem_append_right _ (List.elem_iff.mp h))))
    have c3 : (d.types.map fun it => it.name.mkRec).contains c = false := by
      cases h : (d.types.map fun it => it.name.mkRec).contains c
      · rfl
      · exact False.elim (hnm (List.mem_append_right _ (List.elem_iff.mp h)))
    dsimp only [b7, budKissat7Param, addInductBudget]; rw [c1, c2, c3]; exact hok
  have hFresh8 : e7.constants vNameEvalNativeBinRc = none := by
    rw [show e7 = d.addInduct envKissat6 from rfl,
      addInduct_lookup_old (not_mem_decl_of_root (r1 := "evalNativeBinRc") rfl
        (root_vWp symNat b0Nat b1Nat workCap) (by decide))]
    exact envKissat6_fresh_of_root (r := "evalNativeBinRc") rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hHooks8 : RespectsStdHooks (.defn vNameEvalNativeBinRc 0 vEvalBinTy (vEvalBinVal stubRet)) :=
    respectsStdHooks_of_root_w (r := "evalNativeBinRc")
      (fun nm hm => by simp [declDeclaredNames] at hm; subst hm; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hWp7 : e7.constants vNameNativeBinWp =
      some ⟨0, d.indTypeExpr (d.types[0]'(by simp [d, vWpDeclParam]))⟩ :=
    (addInduct_const_lookup hWpWf).1 0 (by simp [vWpDeclParam])
  have hokWp7 : b7.okConst vNameNativeBinWp [] := by
    simp [b7, budKissat7Param, addInductBudget, VInductDecl.indNames, vWpDeclParam]
  have hUdf7 : b7.okDefEq vUInt64DfW [] := by
    dsimp only [b7, budKissat7Param, addInductBudget]
    have hNot7 : ∀ df, df ∈ d.iotaDefEqs ∨ df ∈ d.kDefEq?.toList ∨
        df ∈ d.structEtaDefEq?.toList ∨ df ∈ d.projRedDefEqs ∨
        df ∈ d.unitEqDefEq?.toList → df ≠ vUInt64DfW := by
      intro df hdf heq; subst heq
      rcases hdf with h | h | h | h | h
      · simp [VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go, VInductDecl.allCtors,
          VInductDecl.allCtors.go, VInductDecl.mkIotaDefEq, VInductDecl.recUvars,
          d, vWpDeclParam, vUInt64DfW] at h
      · simp [VInductDecl.kDefEq?, VInductDecl.recUvars, d, vWpDeclParam, vUInt64DfW] at h
      · simp [VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, d, vWpDeclParam] at h
      · simp [VInductDecl.projRedDefEqs, VInductDecl.isNonRecStruct, d, vWpDeclParam] at h
      · simp [VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct, d, vWpDeclParam] at h
    split
    · next h1 => exact False.elim (hNot7 _ (h1.elim Or.inl (Or.inr ∘ Or.inl)) rfl)
    · split
      · next h2 => exact False.elim (hNot7 _ (Or.inr (Or.inr h2)) rfl)
      · exact hB6.2.2.2.2.2.2.2.2.2.2.2
  have hTyUses : vEvalBinTy.hasConst (fun n => (e7.constants n).isNone) = false := by
    simp [vEvalBinTy, VExpr.apps, VExpr.hasConst,
      show e7.constants vNameString = some ⟨0, .sort (.succ .zero)⟩ from hLe67.1 _ _ hK6.2.2.2.2.1,
      show e7.constants vNameByteArray = some ⟨0, .sort (.succ .zero)⟩ from
        hLe67.1 _ _ hK6.2.2.2.2.2.2.2.1,
      show e7.constants vNameUInt64W = some ⟨0, .sort (.succ .zero)⟩ from
        hLe67.1 _ _ hK6.2.2.2.2.2.2.1,
      hWp7]
  have hValUses : (vEvalBinVal stubRet).hasConst (fun n => (e7.constants n).isNone) = false := by
    have hZ7 : e7.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ := hLe67.1 _ _ hK6.2.2.1
    have hS7 : e7.constants vNameNatSucc =
        some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ := hLe67.1 _ _ hK6.2.2.2.1
    have hN := trNatLit_hasConst (p := fun n => (e7.constants n).isNone)
      (by simp [hZ7]) (by simp [hS7]) stubRet
    simp [vEvalBinVal, VExpr.apps, VExpr.hasConst,
      show e7.constants vNameString = some ⟨0, .sort (.succ .zero)⟩ from hLe67.1 _ _ hK6.2.2.2.2.1,
      show e7.constants vNameByteArray = some ⟨0, .sort (.succ .zero)⟩ from
        hLe67.1 _ _ hK6.2.2.2.2.2.2.2.1,
      show e7.constants vNameUInt64W = some ⟨0, .sort (.succ .zero)⟩ from
        hLe67.1 _ _ hK6.2.2.2.2.2.2.1,
      hWp7, hN]
  have hVal7 : ∀ v, HasTypeB InBound7 b7 e7 0 v [] (vEvalBinVal stubRet) vEvalBinTy := by
    intro v
    have hB1 : InBound7 ((VLevel.succ .zero).eval v) := by simp [VLevel.eval, InBound7]
    have hB0 : InBound7 (VLevel.zero.eval v) := by simp [VLevel.eval, InBound7]
    have hS : ∀ Γ, HasTypeB InBound7 b7 e7 0 v Γ (.const vNameString []) (.sort (.succ .zero)) :=
      fun _ => .constDF (hLe67.1 _ _ hK6.2.2.2.2.1) rfl rfl (fun _ h => nomatch h)
        (fun _ h => nomatch h) .nil (hStepB7 rfl (by decide) hB6.2.2.2.2.1)
    have hBA : ∀ Γ, HasTypeB InBound7 b7 e7 0 v Γ (.const vNameByteArray [])
        (.sort (.succ .zero)) :=
      fun _ => .constDF (hLe67.1 _ _ hK6.2.2.2.2.2.2.2.1) rfl rfl (fun _ h => nomatch h)
        (fun _ h => nomatch h) .nil (hStepB7 rfl (by decide) hB6.2.2.2.2.2.2.2.1)
    have hU : ∀ Γ, HasTypeB InBound7 b7 e7 0 v Γ (.const vNameUInt64W []) (.sort (.succ .zero)) :=
      fun _ => .constDF (hLe67.1 _ _ hK6.2.2.2.2.2.2.1) rfl rfl (fun _ h => nomatch h)
        (fun _ h => nomatch h) .nil (hStepB7 rfl (by decide) hB6.2.2.2.2.2.2.1)
    let Γ4 : List VExpr := [.const vNameUInt64W [], .const vNameByteArray [],
      .const vNameByteArray [], .const vNameString []]
    have hWpT : HasTypeB InBound7 b7 e7 0 v Γ4
        (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
        (.sort .zero) := by
      have h0 : HasTypeB InBound7 b7 e7 0 v Γ4 (.const vNameNativeBinWp [])
          (.forallE (.const vNameString []) (.forallE (.const vNameByteArray [])
            (.forallE (.const vNameByteArray [])
              (.forallE (.const vNameUInt64W []) (.sort .zero))))) := by
        simpa [HasTypeB, VInductDecl.indTypeExpr, VExpr.foralls, VExpr.instL, VLevel.inst,
          d, vWpDeclParam] using
          IsDefEqB.constDF (InBound := InBound7) (bud := b7) (env := e7) (U := 0) (v := v) (Γ := Γ4)
            (ls1 := []) (ls2 := []) hWp7 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
            .nil hokWp7
      have h1 := IsDefEqB.appDF h0 (.bvar (.succ (.succ (.succ .zero))))
      simp only [VExpr.inst] at h1
      have h2 := IsDefEqB.appDF h1 (.bvar (.succ (.succ .zero)))
      simp only [VExpr.inst] at h2
      have h3 := IsDefEqB.appDF h2 (.bvar (.succ .zero))
      simp only [VExpr.inst] at h3
      have h4 := IsDefEqB.appDF h3 (.bvar .zero)
      simpa [HasTypeB, VExpr.apps, VExpr.inst] using h4
    have hRet : HasTypeB InBound7 b7 e7 0 v
        (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0] :: Γ4)
        (trNatLit stubRet) (.const vNameUInt64W []) :=
      .defeq hB1 (.symm (by
        simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using
          IsDefEqB.extra (InBound := InBound7) (bud := b7) (env := e7) (U := 0) (v := v)
            (Γ := VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0]
              :: Γ4)
            (ls := []) (hLe67.2 _ hK6.2.2.2.2.2.2.2.2.2.2.2) rfl (fun _ h => nomatch h) hUdf7))
        (trNatLit_hasTypeB_gen (hLe67.1 _ _ hK6.2.2.1) (hLe67.1 _ _ hK6.2.2.2.1)
          (hStepB7 rfl (by decide) hB6.2.2.1) (hStepB7 rfl (by decide) hB6.2.2.2.1) stubRet)
    exact .lamDF hB1 (hS _) (.lamDF hB1 (hBA _) (.lamDF hB1 (hBA _)
      (.lamDF hB1 (hU _) (.lamDF hB0 hWpT hRet))))
  have hstep : AddDeclCastB7 b7 b7 e7 ocKissat10
      (.defn vNameEvalNativeBinRc 0 vEvalBinTy (vEvalBinVal stubRet)) b8 b8
      (envKissat8Param symNat b0Nat b1Nat workCap stubRet) :=
    .defn hFresh8 hHooks8
      ⟨by simp [vEvalBinTy, VExpr.apps, VExpr.LevelWF],
       by simp [vEvalBinTy, VExpr.apps, VExpr.ClosedN]⟩
      ⟨⟨by simp [VExpr.LevelWF], by simp [VExpr.LevelWF], by simp [VExpr.LevelWF],
        by simp [VExpr.LevelWF], by simp [VExpr.apps, VExpr.LevelWF],
        (trNatLit_wf 0 5 stubRet).1⟩,
       ⟨trivial, trivial, trivial, trivial, by simp [VExpr.apps, VExpr.ClosedN],
        (trNatLit_wf 0 5 stubRet).2⟩⟩
      hTyUses hValUses rfl (fun _ _ h => h)
      (fun c us hc hok => by
        dsimp only [b8, budKissat8Param, budAddDefn] at hok; rw [ite_eq_right hc] at hok; exact hok)
      (fun df us hd hok => by
        change df ≠ vEvalBinDf stubRet at hd
        dsimp only [b8, budKissat8Param, budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
      (fun df us hd hok => by
        change df ≠ vEvalBinDf stubRet at hd
        dsimp only [b8, budKissat8Param, budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
      (fun us _ _ => isDefEqB_to_castB (isDefEqB_mono_inBound (fun _ => inBound7_to_inBound8)
        (hVal7 (fun i => us.getD i 0))))
      (fun us _ _ => hVal7 (fun i => us.getD i 0))
  have hoc : (fun I np ni nf nrecs curIdx =>
      ocKissat10 I np ni nf nrecs curIdx ∨
        DeclOneCtorField (.defn vNameEvalNativeBinRc 0 vEvalBinTy (vEvalBinVal stubRet))
          I np ni nf nrecs curIdx) = ocKissat10 := by
    funext I np ni nf nrecs curIdx; simp [DeclOneCtorField]
  exact hoc ▸ .decl hWF7 hstep

theorem wfStd3CastB7_kissat9Param (symNat b0Nat b1Nat workCap stubRet : Nat) :
    WFStd3CastB7 (budKissat9Param symNat b0Nat b1Nat workCap stubRet)
      (budKissat9Param symNat b0Nat b1Nat workCap stubRet)
      (envKissat9Param symNat b0Nat b1Nat workCap stubRet) ocKissat10 := by
  let d := vWpDeclParam symNat b0Nat b1Nat workCap
  let e8 := envKissat8Param symNat b0Nat b1Nat workCap stubRet
  let b8 := budKissat8Param symNat b0Nat b1Nat workCap stubRet
  let b9 := budKissat9Param symNat b0Nat b1Nat workCap stubRet
  have hWF8 := wfStd3CastB7_kissat8Param symNat b0Nat b1Nat workCap stubRet
  have hWpWf := vWpDeclParam_wf symNat b0Nat b1Nat workCap
  have hLe67 := VInductDecl.le_addInduct hWpWf
  have hK6 := envKissat6_const_lookups
  have hB6 := budKissat6_ok_lookups
  have hL78 : ∀ {nm : VName} {r : String}, vNameRoot nm = some r.toUTF8.toList →
      r ≠ "evalNativeBinRc" →
      e8.constants nm = (envKissat7Param symNat b0Nat b1Nat workCap).constants nm :=
    fun hrt hr => by
      simp [e8, envKissat8Param, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw,
        vName_ne_root (b := vNameEvalNativeBinRc) (rb := "evalNativeBinRc") hrt rfl hr]
  have hB78 : ∀ {c : VName} {us : List Nat} {r : String},
      vNameRoot c = some r.toUTF8.toList → r ≠ "evalNativeBinRc" →
      (budKissat7Param symNat b0Nat b1Nat workCap).okConst c us → b8.okConst c us :=
    fun hrt hr hok => by
      dsimp only [b8, budKissat8Param, budAddDefn]
      rw [ite_eq_right (vName_ne_root (b := vNameEvalNativeBinRc) (rb := "evalNativeBinRc")
        hrt rfl hr)]
      exact hok
  have hStepB7 : ∀ {c : VName} {us : List Nat} {r : String},
      vNameRoot c = some r.toUTF8.toList → r ≠ "NativeBinWp" →
      budKissat6.okConst c us → (budKissat7Param symNat b0Nat b1Nat workCap).okConst c us := by
    intro c us r hrt hr hok
    have hnm := not_mem_decl_of_root hrt (root_vWp symNat b0Nat b1Nat workCap) hr
    have c1 : d.indNames.contains c = false := by
      cases h : d.indNames.contains c
      · rfl
      · exact False.elim
          (hnm (List.mem_append_left _ (List.mem_append_left _ (List.elem_iff.mp h))))
    have c2 : (d.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c = false := by
      cases h : (d.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c
      · rfl
      · exact False.elim
          (hnm (List.mem_append_left _ (List.mem_append_right _ (List.elem_iff.mp h))))
    have c3 : (d.types.map fun it => it.name.mkRec).contains c = false := by
      cases h : (d.types.map fun it => it.name.mkRec).contains c
      · rfl
      · exact False.elim (hnm (List.mem_append_right _ (List.elem_iff.mp h)))
    dsimp only [budKissat7Param, addInductBudget]; rw [c1, c2, c3]; exact hok
  have hFresh9 : e8.constants vNameBvSolveRc = none := by
    rw [hL78 (r := "bvSolveRc") rfl (by decide),
      envKissat7Param, addInduct_lookup_old (not_mem_decl_of_root (r1 := "bvSolveRc") rfl
        (root_vWp symNat b0Nat b1Nat workCap) (by decide))]
    exact envKissat6_fresh_of_root (r := "bvSolveRc") rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hHooks9 :
      RespectsStdHooks (.defn vNameBvSolveRc 0 (vBvSolveTy symNat) (vBvSolveVal symNat)) :=
    respectsStdHooks_of_root_w (r := "bvSolveRc")
      (fun nm hm => by simp [declDeclaredNames] at hm; subst hm; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hEv8 : e8.constants vNameEvalNativeBinRc = some ⟨0, vEvalBinTy⟩ := by
    simp [e8, envKissat8Param, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw]
  have hokEv8 : b8.okConst vNameEvalNativeBinRc [] := by
    simp [b8, budKissat8Param, budAddDefn]
  have hWp8 : e8.constants vNameNativeBinWp =
      some ⟨0, d.indTypeExpr (d.types[0]'(by simp [d, vWpDeclParam]))⟩ := by
    rw [hL78 (r := "NativeBinWp") rfl (by decide)]
    exact (addInduct_const_lookup hWpWf).1 0 (by simp [vWpDeclParam])
  have hokWp8 : b8.okConst vNameNativeBinWp [] :=
    hB78 (r := "NativeBinWp") rfl (by decide) (by
      simp [budKissat7Param, addInductBudget, VInductDecl.indNames, vWpDeclParam])
  have hZ8 : e8.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ := by
    rw [hL78 (r := "Nat") rfl (by decide)]; exact hLe67.1 _ _ hK6.2.2.1
  have hS8 : e8.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ := by
    rw [hL78 (r := "Nat") rfl (by decide)]; exact hLe67.1 _ _ hK6.2.2.2.1
  have hSMk8 : e8.constants vNameStringMk =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameString [])⟩ := by
    rw [hL78 (r := "String") rfl (by decide)]; exact hLe67.1 _ _ hK6.2.2.2.2.2.1
  have hBA8 : e8.constants vNameByteArray = some ⟨0, .sort (.succ .zero)⟩ := by
    rw [hL78 (r := "ByteArray") rfl (by decide)]; exact hLe67.1 _ _ hK6.2.2.2.2.2.2.2.1
  have hU8 : e8.constants vNameUInt64W = some ⟨0, .sort (.succ .zero)⟩ := by
    rw [hL78 (r := "UInt64") rfl (by decide)]; exact hLe67.1 _ _ hK6.2.2.2.2.2.2.1
  have hSymUses : (vSymExpr symNat).hasConst (fun n => (e8.constants n).isNone) = false := by
    simp [vSymExpr, VExpr.hasConst, hSMk8,
      trNatLit_hasConst (p := fun n => (e8.constants n).isNone) (by simp [hZ8]) (by simp [hS8])]
  have hTyUses : (vBvSolveTy symNat).hasConst (fun n => (e8.constants n).isNone) = false := by
    simp [vBvSolveTy, VExpr.apps, VExpr.hasConst, hBA8, hU8, hWp8, hSymUses]
  have hValUses : (vBvSolveVal symNat).hasConst (fun n => (e8.constants n).isNone) = false := by
    simp [vBvSolveVal, VExpr.apps, VExpr.hasConst, hBA8, hU8, hWp8, hEv8, hSymUses]
  have hVal8 : ∀ v, HasTypeB InBound7 b8 e8 0 v [] (vBvSolveVal symNat) (vBvSolveTy symNat) := by
    intro v
    have hB1 : InBound7 ((VLevel.succ .zero).eval v) := by simp [VLevel.eval, InBound7]
    have hB0 : InBound7 (VLevel.zero.eval v) := by simp [VLevel.eval, InBound7]
    have hokZ8 : b8.okConst vNameNatZero [] :=
      hB78 (r := "Nat") rfl (by decide) (hStepB7 rfl (by decide) hB6.2.2.1)
    have hokS8 : b8.okConst vNameNatSucc [] :=
      hB78 (r := "Nat") rfl (by decide) (hStepB7 rfl (by decide) hB6.2.2.2.1)
    have hokSMk8 : b8.okConst vNameStringMk [] :=
      hB78 (r := "String") rfl (by decide) (hStepB7 rfl (by decide) hB6.2.2.2.2.2.1)
    have hokBA8 : b8.okConst vNameByteArray [] :=
      hB78 (r := "ByteArray") rfl (by decide) (hStepB7 rfl (by decide) hB6.2.2.2.2.2.2.2.1)
    have hokU8 : b8.okConst vNameUInt64W [] :=
      hB78 (r := "UInt64") rfl (by decide) (hStepB7 rfl (by decide) hB6.2.2.2.2.2.2.1)
    have hSymT : ∀ Γ, HasTypeB InBound7 b8 e8 0 v Γ (vSymExpr symNat) (.const vNameString []) :=
      fun Γ => by
        have hC : HasTypeB InBound7 b8 e8 0 v Γ (.const vNameStringMk [])
            (.forallE (.const vNameNat []) (.const vNameString [])) := by
          simpa [HasTypeB, VExpr.instL] using
            IsDefEqB.constDF (InBound := InBound7) (bud := b8) (env := e8) (U := 0) (v := v)
              (Γ := Γ) (ls1 := []) (ls2 := []) hSMk8 rfl rfl (fun _ h => nomatch h)
              (fun _ h => nomatch h) .nil hokSMk8
        simpa [HasTypeB, vSymExpr, VExpr.inst] using
          IsDefEqB.appDF hC (trNatLit_hasTypeB_gen hZ8 hS8 hokZ8 hokS8 symNat)
    let Γ3 : List VExpr :=
      [.const vNameUInt64W [], .const vNameByteArray [], .const vNameByteArray []]
    have hWpT : HasTypeB InBound7 b8 e8 0 v Γ3
        (VExpr.apps (.const vNameNativeBinWp []) [vSymExpr symNat, .bvar 2, .bvar 1, .bvar 0])
        (.sort .zero) := by
      have h0 : HasTypeB InBound7 b8 e8 0 v Γ3 (.const vNameNativeBinWp [])
          (.forallE (.const vNameString []) (.forallE (.const vNameByteArray [])
            (.forallE (.const vNameByteArray [])
              (.forallE (.const vNameUInt64W []) (.sort .zero))))) := by
        simpa [HasTypeB, VInductDecl.indTypeExpr, VExpr.foralls, VExpr.instL, VLevel.inst,
          d, vWpDeclParam] using
          IsDefEqB.constDF (InBound := InBound7) (bud := b8) (env := e8) (U := 0) (v := v) (Γ := Γ3)
            (ls1 := []) (ls2 := []) hWp8 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
            .nil hokWp8
      have h1 := IsDefEqB.appDF h0 (hSymT Γ3)
      simp only [VExpr.inst] at h1
      have h2 := IsDefEqB.appDF h1 (.bvar (.succ (.succ .zero)))
      simp only [VExpr.inst] at h2
      have h3 := IsDefEqB.appDF h2 (.bvar (.succ .zero))
      simp only [VExpr.inst] at h3
      have h4 := IsDefEqB.appDF h3 (.bvar .zero)
      simpa [HasTypeB, VExpr.apps, VExpr.inst] using h4
    let Γ4 : List VExpr :=
      VExpr.apps (.const vNameNativeBinWp []) [vSymExpr symNat, .bvar 2, .bvar 1, .bvar 0] :: Γ3
    have hBody : HasTypeB InBound7 b8 e8 0 v Γ4
        (VExpr.apps (.const vNameEvalNativeBinRc [])
          [vSymExpr symNat, .bvar 3, .bvar 2, .bvar 1, .bvar 0]) (.const vNameUInt64W []) := by
      have h0 : HasTypeB InBound7 b8 e8 0 v Γ4 (.const vNameEvalNativeBinRc []) vEvalBinTy := by
        simpa [HasTypeB, vEvalBinTy, VExpr.apps, VExpr.instL] using
          IsDefEqB.constDF (InBound := InBound7) (bud := b8) (env := e8) (U := 0) (v := v) (Γ := Γ4)
            (ls1 := []) (ls2 := []) hEv8 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
            .nil hokEv8
      have h1 := IsDefEqB.appDF h0 (hSymT Γ4)
      simp [VExpr.apps, VExpr.inst, vSymExpr_liftN] at h1
      have h2 := IsDefEqB.appDF h1 (.bvar (.succ (.succ (.succ .zero))))
      simp [VExpr.inst, VExpr.liftN, vSymExpr_inst] at h2
      have h3 := IsDefEqB.appDF h2 (.bvar (.succ (.succ .zero)))
      simp [VExpr.inst, VExpr.liftN, vSymExpr_inst] at h3
      have h4 := IsDefEqB.appDF h3 (.bvar (.succ .zero))
      simp [VExpr.inst, VExpr.liftN, vSymExpr_inst] at h4
      have h5 := IsDefEqB.appDF h4 (by
        have hbv : HasTypeB InBound7 b8 e8 0 v Γ4 (.bvar 0)
            ((VExpr.apps (.const vNameNativeBinWp [])
              [vSymExpr symNat, .bvar 2, .bvar 1, .bvar 0]).liftN 1 0) := .bvar .zero
        simpa [HasTypeB, VExpr.apps, VExpr.liftN, vSymExpr_liftN] using hbv)
      simpa [HasTypeB, VExpr.apps, VExpr.inst] using h5
    have hBA : ∀ Γ, HasTypeB InBound7 b8 e8 0 v Γ (.const vNameByteArray [])
        (.sort (.succ .zero)) :=
      fun _ => .constDF hBA8 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokBA8
    have hU : ∀ Γ, HasTypeB InBound7 b8 e8 0 v Γ (.const vNameUInt64W []) (.sort (.succ .zero)) :=
      fun _ => .constDF hU8 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokU8
    exact .lamDF hB1 (hBA _) (.lamDF hB1 (hBA _) (.lamDF hB1 (hU _) (.lamDF hB0 hWpT hBody)))
  have hTyWF : (vBvSolveTy symNat).WF 0 0 :=
    VExpr.wf_of_wfBool (by
      simp [vBvSolveTy, VExpr.apps, vSymExpr, VExpr.wfBool, VExpr.levelWFBool, VExpr.closedNBool,
        trNatLit_levelWFBool, trNatLit_closedNBool])
  have hValWF : (vBvSolveVal symNat).WF 0 0 :=
    VExpr.wf_of_wfBool (by
      simp [vBvSolveVal, VExpr.apps, vSymExpr, VExpr.wfBool, VExpr.levelWFBool, VExpr.closedNBool,
        trNatLit_levelWFBool, trNatLit_closedNBool])
  have hstep : AddDeclCastB7 b8 b8 e8 ocKissat10
      (.defn vNameBvSolveRc 0 (vBvSolveTy symNat) (vBvSolveVal symNat)) b9 b9
      (envKissat9Param symNat b0Nat b1Nat workCap stubRet) :=
    .defn hFresh9 hHooks9 hTyWF hValWF hTyUses hValUses rfl (fun _ _ h => h)
      (fun c us hc hok => by
        dsimp only [b9, budKissat9Param, budAddDefn] at hok; rw [ite_eq_right hc] at hok; exact hok)
      (fun df us hd hok => by
        change df ≠ vBvSolveDf symNat at hd
        dsimp only [b9, budKissat9Param, budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
      (fun df us hd hok => by
        change df ≠ vBvSolveDf symNat at hd
        dsimp only [b9, budKissat9Param, budAddDefn] at hok; rw [ite_eq_right hd] at hok; exact hok)
      (fun us _ _ => isDefEqB_to_castB (isDefEqB_mono_inBound (fun _ => inBound7_to_inBound8)
        (hVal8 (fun i => us.getD i 0))))
      (fun us _ _ => hVal8 (fun i => us.getD i 0))
  have hoc : (fun I np ni nf nrecs curIdx =>
      ocKissat10 I np ni nf nrecs curIdx ∨
        DeclOneCtorField (.defn vNameBvSolveRc 0 (vBvSolveTy symNat) (vBvSolveVal symNat))
          I np ni nf nrecs curIdx) = ocKissat10 := by
    funext I np ni nf nrecs curIdx; simp [DeclOneCtorField]
  exact hoc ▸ .decl hWF8 hstep

theorem wfStd3CastB7_kissat10Param (symNat b0Nat b1Nat workCap ret : Nat) :
    WFStd3CastB7 (budKissat10Param symNat b0Nat b1Nat workCap ret)
      (budKissat10Param symNat b0Nat b1Nat workCap ret)
      (envKissat10Param symNat b0Nat b1Nat workCap ret ret) ocKissat10 := by
  let d := vWpDeclParam symNat b0Nat b1Nat workCap
  let e9 := envKissat9Param symNat b0Nat b1Nat workCap ret
  let b9 := budKissat9Param symNat b0Nat b1Nat workCap ret
  let b10 := budKissat10Param symNat b0Nat b1Nat workCap ret
  have hWF9 := wfStd3CastB7_kissat9Param symNat b0Nat b1Nat workCap ret
  have hWpWf := vWpDeclParam_wf symNat b0Nat b1Nat workCap
  have hLe67 := VInductDecl.le_addInduct hWpWf
  have hK6 := envKissat6_const_lookups
  have hB6 := budKissat6_ok_lookups
  have hL89 : ∀ {nm : VName} {r : String}, vNameRoot nm = some r.toUTF8.toList →
      r ≠ "bvSolveRc" → e9.constants nm =
        (envKissat8Param symNat b0Nat b1Nat workCap ret).constants nm :=
    fun hrt hr => by
      simp [e9, envKissat9Param, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw,
        vName_ne_root (b := vNameBvSolveRc) (rb := "bvSolveRc") hrt rfl hr]
  have hL78 : ∀ {nm : VName} {r : String}, vNameRoot nm = some r.toUTF8.toList →
      r ≠ "evalNativeBinRc" →
      (envKissat8Param symNat b0Nat b1Nat workCap ret).constants nm =
        (envKissat7Param symNat b0Nat b1Nat workCap).constants nm :=
    fun hrt hr => by
      simp [envKissat8Param, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw,
        vName_ne_root (b := vNameEvalNativeBinRc) (rb := "evalNativeBinRc") hrt rfl hr]
  have hB89 : ∀ {c : VName} {us : List Nat} {r : String},
      vNameRoot c = some r.toUTF8.toList → r ≠ "bvSolveRc" →
      (budKissat8Param symNat b0Nat b1Nat workCap ret).okConst c us → b9.okConst c us :=
    fun hrt hr hok => by
      dsimp only [b9, budKissat9Param, budAddDefn]
      rw [ite_eq_right (vName_ne_root (b := vNameBvSolveRc) (rb := "bvSolveRc") hrt rfl hr)]
      exact hok
  have hB78 : ∀ {c : VName} {us : List Nat} {r : String},
      vNameRoot c = some r.toUTF8.toList → r ≠ "evalNativeBinRc" →
      (budKissat7Param symNat b0Nat b1Nat workCap).okConst c us →
      (budKissat8Param symNat b0Nat b1Nat workCap ret).okConst c us :=
    fun hrt hr hok => by
      dsimp only [budKissat8Param, budAddDefn]
      rw [ite_eq_right (vName_ne_root (b := vNameEvalNativeBinRc) (rb := "evalNativeBinRc")
        hrt rfl hr)]
      exact hok
  have hStepB7 : ∀ {c : VName} {us : List Nat} {r : String},
      vNameRoot c = some r.toUTF8.toList → r ≠ "NativeBinWp" →
      budKissat6.okConst c us → (budKissat7Param symNat b0Nat b1Nat workCap).okConst c us := by
    intro c us r hrt hr hok
    have hnm := not_mem_decl_of_root hrt (root_vWp symNat b0Nat b1Nat workCap) hr
    have c1 : d.indNames.contains c = false := by
      cases h : d.indNames.contains c
      · rfl
      · exact False.elim
          (hnm (List.mem_append_left _ (List.mem_append_left _ (List.elem_iff.mp h))))
    have c2 : (d.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c = false := by
      cases h : (d.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c
      · rfl
      · exact False.elim
          (hnm (List.mem_append_left _ (List.mem_append_right _ (List.elem_iff.mp h))))
    have c3 : (d.types.map fun it => it.name.mkRec).contains c = false := by
      cases h : (d.types.map fun it => it.name.mkRec).contains c
      · rfl
      · exact False.elim (hnm (List.mem_append_right _ (List.elem_iff.mp h)))
    dsimp only [budKissat7Param, addInductBudget]; rw [c1, c2, c3]; exact hok
  have hFresh10 : e9.constants vNameKissatUnsatOk = none := by
    rw [hL89 (r := "kissat_unsat_ok") rfl (by decide),
      hL78 (r := "kissat_unsat_ok") rfl (by decide),
      envKissat7Param, addInduct_lookup_old (not_mem_decl_of_root (r1 := "kissat_unsat_ok") rfl
        (root_vWp symNat b0Nat b1Nat workCap) (by decide))]
    exact envKissat6_fresh_of_root (r := "kissat_unsat_ok") rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hHooks10 : RespectsStdHooks
      (.thm vNameKissatUnsatOk 0 (vThmTy symNat b0Nat b1Nat workCap ret) (vThmVal ret)) :=
    respectsStdHooks_of_root_w (r := "kissat_unsat_ok")
      (fun nm hm => by simp [declDeclaredNames] at hm; subst hm; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hZ9 : e9.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ := by
    rw [hL89 (r := "Nat") rfl (by decide), hL78 (r := "Nat") rfl (by decide)]
    exact hLe67.1 _ _ hK6.2.2.1
  have hS9 : e9.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ := by
    rw [hL89 (r := "Nat") rfl (by decide), hL78 (r := "Nat") rfl (by decide)]
    exact hLe67.1 _ _ hK6.2.2.2.1
  have hStr9 : e9.constants vNameString = some ⟨0, .sort (.succ .zero)⟩ := by
    rw [hL89 (r := "String") rfl (by decide), hL78 (r := "String") rfl (by decide)]
    exact hLe67.1 _ _ hK6.2.2.2.2.1
  have hSMk9 : e9.constants vNameStringMk =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameString [])⟩ := by
    rw [hL89 (r := "String") rfl (by decide), hL78 (r := "String") rfl (by decide)]
    exact hLe67.1 _ _ hK6.2.2.2.2.2.1
  have hU9 : e9.constants vNameUInt64W = some ⟨0, .sort (.succ .zero)⟩ := by
    rw [hL89 (r := "UInt64") rfl (by decide), hL78 (r := "UInt64") rfl (by decide)]
    exact hLe67.1 _ _ hK6.2.2.2.2.2.2.1
  have hBA9 : e9.constants vNameByteArray = some ⟨0, .sort (.succ .zero)⟩ := by
    rw [hL89 (r := "ByteArray") rfl (by decide), hL78 (r := "ByteArray") rfl (by decide)]
    exact hLe67.1 _ _ hK6.2.2.2.2.2.2.2.1
  have hBMk9 : e9.constants vNameByteArrayMk =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameByteArray [])⟩ := by
    rw [hL89 (r := "ByteArray") rfl (by decide), hL78 (r := "ByteArray") rfl (by decide)]
    exact hLe67.1 _ _ hK6.2.2.2.2.2.2.2.2.1
  have hEq9 : e9.constants vNameEq =
      some ⟨1, vEqDecl.indTypeExpr (vEqDecl.types[0]'(by decide))⟩ := by
    rw [hL89 (r := "Eq") rfl (by decide), hL78 (r := "Eq") rfl (by decide)]
    exact hLe67.1 _ _ hK6.2.2.2.2.2.2.2.2.2.1
  have hRefl9 : e9.constants vNameEqRefl =
      some ⟨1, vEqDecl.ctorTypeExpr (vEqDecl.types[0]'(by decide))
        ((vEqDecl.types[0]'(by decide)).ctors[0]'(by decide))⟩ := by
    rw [hL89 (r := "Eq") rfl (by decide), hL78 (r := "Eq") rfl (by decide)]
    exact hLe67.1 _ _ hK6.2.2.2.2.2.2.2.2.2.2.1
  have hWp9 : e9.constants vNameNativeBinWp =
      some ⟨0, d.indTypeExpr (d.types[0]'(by simp [d, vWpDeclParam]))⟩ := by
    rw [hL89 (r := "NativeBinWp") rfl (by decide), hL78 (r := "NativeBinWp") rfl (by decide)]
    exact (addInduct_const_lookup hWpWf).1 0 (by simp [vWpDeclParam])
  have hWpCtor9 : e9.constants vNameNativeBinWpCtor =
      some ⟨0, d.ctorTypeExpr (d.types[0]'(by simp [d, vWpDeclParam]))
        ((d.types[0]'(by simp [d, vWpDeclParam])).ctors[0]'(by simp [d, vWpDeclParam]))⟩ := by
    rw [hL89 (r := "NativeBinWp") rfl (by decide), hL78 (r := "NativeBinWp") rfl (by decide)]
    exact (addInduct_const_lookup hWpWf).2.1 0 (by simp [vWpDeclParam]) 0
      (by simp [vWpDeclParam])
  have hEv9 : e9.constants vNameEvalNativeBinRc = some ⟨0, vEvalBinTy⟩ := by
    rw [hL89 (r := "evalNativeBinRc") rfl (by decide)]
    simp [envKissat8Param, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw]
  have hEvDf9 : e9.defeqs (vEvalBinDf ret) := Or.inl (Or.inr rfl)
  have hUdf9 : e9.defeqs vUInt64DfW := Or.inl (Or.inl (hLe67.2 _ hK6.2.2.2.2.2.2.2.2.2.2.2))
  have hokEvDf9 : b9.okDefEq (vEvalBinDf ret) [] := by
    have hne : vEvalBinDf ret ≠ vBvSolveDf symNat := fun h => by
      have h1 := (VDefEq.mk.inj h).2.1
      simp only [VExpr.const.injEq] at h1
      exact vName_ne_root (ra := "evalNativeBinRc") (rb := "bvSolveRc") rfl rfl (by decide) h1.1
    dsimp only [b9, budKissat9Param, budAddDefn]; rw [ite_eq_right hne]
    simp [budKissat8Param, budAddDefn]
  have hokUdf9 : b9.okDefEq vUInt64DfW [] := by
    have hne9 : vUInt64DfW ≠ vBvSolveDf symNat := fun h => by
      have h1 := (VDefEq.mk.inj h).2.1
      simp only [VExpr.const.injEq] at h1
      exact vName_ne_root (ra := "UInt64") (rb := "bvSolveRc") rfl rfl (by decide) h1.1
    have hne8 : vUInt64DfW ≠ vEvalBinDf ret := fun h => by
      have h1 := (VDefEq.mk.inj h).2.1
      simp only [VExpr.const.injEq] at h1
      exact vName_ne_root (ra := "UInt64") (rb := "evalNativeBinRc") rfl rfl (by decide) h1.1
    dsimp only [b9, budKissat9Param, budAddDefn]; rw [ite_eq_right hne9]
    dsimp only [budKissat8Param, budAddDefn]; rw [ite_eq_right hne8]
    dsimp only [budKissat7Param, addInductBudget]
    have hNot7 : ∀ df, df ∈ d.iotaDefEqs ∨ df ∈ d.kDefEq?.toList ∨
        df ∈ d.structEtaDefEq?.toList ∨ df ∈ d.projRedDefEqs ∨
        df ∈ d.unitEqDefEq?.toList → df ≠ vUInt64DfW := by
      intro df hdf heq; subst heq
      rcases hdf with h | h | h | h | h
      · simp [VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go, VInductDecl.allCtors,
          VInductDecl.allCtors.go, VInductDecl.mkIotaDefEq, VInductDecl.recUvars,
          d, vWpDeclParam, vUInt64DfW] at h
      · simp [VInductDecl.kDefEq?, VInductDecl.recUvars, d, vWpDeclParam, vUInt64DfW] at h
      · simp [VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, d, vWpDeclParam] at h
      · simp [VInductDecl.projRedDefEqs, VInductDecl.isNonRecStruct, d, vWpDeclParam] at h
      · simp [VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct, d, vWpDeclParam] at h
    split
    · next h1 => exact False.elim (hNot7 _ (h1.elim Or.inl (Or.inr ∘ Or.inl)) rfl)
    · split
      · next h2 => exact False.elim (hNot7 _ (Or.inr (Or.inr h2)) rfl)
      · exact hB6.2.2.2.2.2.2.2.2.2.2.2
  have hokNat9 : b9.okConst vNameNatZero [] ∧ b9.okConst vNameNatSucc [] ∧
      b9.okConst vNameString [] ∧ b9.okConst vNameStringMk [] ∧
      b9.okConst vNameUInt64W [] ∧ b9.okConst vNameByteArray [] ∧
      b9.okConst vNameByteArrayMk [] ∧ b9.okConst vNameEq [1] ∧
      b9.okConst vNameEqRefl [1] ∧ b9.okConst vNameNativeBinWp [] ∧
      b9.okConst vNameNativeBinWpCtor [] :=
    ⟨hB89 rfl (by decide) (hB78 rfl (by decide) (hStepB7 rfl (by decide) hB6.2.2.1)),
     hB89 rfl (by decide) (hB78 rfl (by decide) (hStepB7 rfl (by decide) hB6.2.2.2.1)),
     hB89 rfl (by decide) (hB78 rfl (by decide) (hStepB7 rfl (by decide) hB6.2.2.2.2.1)),
     hB89 rfl (by decide) (hB78 rfl (by decide) (hStepB7 rfl (by decide) hB6.2.2.2.2.2.1)),
     hB89 rfl (by decide) (hB78 rfl (by decide) (hStepB7 rfl (by decide) hB6.2.2.2.2.2.2.1)),
     hB89 rfl (by decide) (hB78 rfl (by decide) (hStepB7 rfl (by decide) hB6.2.2.2.2.2.2.2.1)),
     hB89 rfl (by decide) (hB78 rfl (by decide) (hStepB7 rfl (by decide) hB6.2.2.2.2.2.2.2.2.1)),
     hB89 rfl (by decide) (hB78 rfl (by decide) (hStepB7 rfl (by decide) hB6.2.2.2.2.2.2.2.2.2.1)),
     hB89 rfl (by decide)
       (hB78 rfl (by decide) (hStepB7 rfl (by decide) hB6.2.2.2.2.2.2.2.2.2.2.1)),
     hB89 rfl (by decide) (hB78 rfl (by decide) (by
       simp [budKissat7Param, addInductBudget, VInductDecl.indNames, vWpDeclParam])),
     hB89 rfl (by decide) (hB78 rfl (by decide) (by
       simp [budKissat7Param, addInductBudget, VInductDecl.indNames, vWpDeclParam]))⟩
  have hProof : ∀ v, HasTypeB InBound8 b9 e9 0 v [] (vThmVal ret)
      (vThmTy symNat b0Nat b1Nat workCap ret) := by
    intro v
    have hB1 : InBound8 ((VLevel.succ .zero).eval v) := by simp [VLevel.eval, InBound8]
    have hB0 : InBound8 (VLevel.zero.eval v) := by simp [VLevel.eval, InBound8]
    have hU : ∀ Γ, HasTypeB InBound8 b9 e9 0 v Γ (.const vNameUInt64W []) (.sort (.succ .zero)) :=
      fun _ => .constDF hU9 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
        hokNat9.2.2.2.2.1
    have hS : ∀ Γ, HasTypeB InBound8 b9 e9 0 v Γ (.const vNameString []) (.sort (.succ .zero)) :=
      fun _ => .constDF hStr9 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
        hokNat9.2.2.1
    have hBA : ∀ Γ, HasTypeB InBound8 b9 e9 0 v Γ (.const vNameByteArray [])
        (.sort (.succ .zero)) :=
      fun _ => .constDF hBA9 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
        hokNat9.2.2.2.2.2.1
    have hNatU : ∀ Γ n, HasTypeB InBound8 b9 e9 0 v Γ (trNatLit n) (.const vNameUInt64W []) :=
      fun Γ n => .defeq hB1 (.symm (by
        simpa [vUInt64DfW, VExpr.instL, VLevel.inst] using
          IsDefEqB.extra (InBound := InBound8) (bud := b9) (env := e9) (U := 0) (v := v)
            (Γ := Γ) (ls := []) hUdf9 rfl (fun _ h => nomatch h) hokUdf9))
        (trNatLit_hasTypeB_gen hZ9 hS9 hokNat9.1 hokNat9.2.1 n)
    have hSymT : ∀ Γ, HasTypeB InBound8 b9 e9 0 v Γ (vSymExpr symNat) (.const vNameString []) :=
      fun Γ => by
        have hC : HasTypeB InBound8 b9 e9 0 v Γ (.const vNameStringMk [])
            (.forallE (.const vNameNat []) (.const vNameString [])) := by
          simpa [HasTypeB, VExpr.instL] using
            IsDefEqB.constDF (InBound := InBound8) (bud := b9) (env := e9) (U := 0) (v := v)
              (Γ := Γ) (ls1 := []) (ls2 := []) hSMk9 rfl rfl (fun _ h => nomatch h)
              (fun _ h => nomatch h) .nil hokNat9.2.2.2.1
        simpa [HasTypeB, vSymExpr, VExpr.inst] using
          IsDefEqB.appDF hC (trNatLit_hasTypeB_gen hZ9 hS9 hokNat9.1 hokNat9.2.1 symNat)
    have hBAT : ∀ Γ n, HasTypeB InBound8 b9 e9 0 v Γ (vBAExpr n) (.const vNameByteArray []) :=
      fun Γ n => by
        have hC : HasTypeB InBound8 b9 e9 0 v Γ (.const vNameByteArrayMk [])
            (.forallE (.const vNameNat []) (.const vNameByteArray [])) := by
          simpa [HasTypeB, VExpr.instL] using
            IsDefEqB.constDF (InBound := InBound8) (bud := b9) (env := e9) (U := 0) (v := v)
              (Γ := Γ) (ls1 := []) (ls2 := []) hBMk9 rfl rfl (fun _ h => nomatch h)
              (fun _ h => nomatch h) .nil hokNat9.2.2.2.2.2.2.1
        simpa [HasTypeB, vBAExpr, VExpr.inst] using
          IsDefEqB.appDF hC (trNatLit_hasTypeB_gen hZ9 hS9 hokNat9.1 hokNat9.2.1 n)
    have hCtorT : HasTypeB InBound8 b9 e9 0 v [] (.const vNameNativeBinWpCtor [])
        (VExpr.apps (.const vNameNativeBinWp [])
          [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap]) := by
      simpa [HasTypeB, VInductDecl.ctorTypeExpr, VInductDecl.numParams, VExpr.foralls, VExpr.apps,
        VExpr.bvars, VExpr.instL, VLevel.inst, VInductDecl.indLvls, VLevel.params, d, vWpDeclParam,
        vSymExpr_instL, vBAExpr_instL, trNatLit_instL] using
        IsDefEqB.constDF (InBound := InBound8) (bud := b9) (env := e9) (U := 0) (v := v) (Γ := [])
          (ls1 := []) (ls2 := []) hWpCtor9 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
          .nil hokNat9.2.2.2.2.2.2.2.2.2.2
    -- Prove `evalNativeBinRc eSym eB0 eB1 eWork mk_bv_unsat ≡ trNatLit ret : UInt64`
    -- via delta + 5 β-steps!
    have hCallEq : IsDefEqB InBound8 b9 e9 0 v []
        (VExpr.apps (.const vNameEvalNativeBinRc [])
          [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, trNatLit workCap,
           .const vNameNativeBinWpCtor []])
        (trNatLit ret) (.const vNameUInt64W []) := by
      have hDelta : IsDefEqB InBound8 b9 e9 0 v [] (.const vNameEvalNativeBinRc [])
          (vEvalBinVal ret) vEvalBinTy := by
        simpa [vEvalBinDf, vEvalBinVal, vEvalBinTy, VExpr.apps, VExpr.instL, trNatLit_instL] using
          IsDefEqB.extra (InBound := InBound8) (bud := b9) (env := e9) (U := 0) (v := v) (Γ := [])
            (ls := []) hEvDf9 rfl (fun _ h => nomatch h) hokEvDf9
      have hApp1 := IsDefEqB.appDF hDelta (hSymT [])
      simp [VExpr.apps, VExpr.inst, vSymExpr_liftN] at hApp1
      have hApp2 := IsDefEqB.appDF hApp1 (hBAT [] b0Nat)
      simp [VExpr.inst, vSymExpr_inst, vBAExpr_liftN] at hApp2
      have hApp3 := IsDefEqB.appDF hApp2 (hBAT [] b1Nat)
      simp [VExpr.inst, vSymExpr_inst, vBAExpr_inst, vBAExpr_liftN] at hApp3
      have hApp4 := IsDefEqB.appDF hApp3 (hNatU [] workCap)
      simp [VExpr.inst, vSymExpr_inst, vBAExpr_inst, trNatLit_liftN] at hApp4
      have hApp5 := IsDefEqB.appDF hApp4 (by simpa [HasTypeB, VExpr.apps] using hCtorT)
      simp [VExpr.inst] at hApp5
      -- Now 5 β-steps on `vEvalBinVal ret`:
      have hWpCtx : ∀ (Γ : List VExpr) {a3 a2 a1 a0 : VExpr},
          HasTypeB InBound8 b9 e9 0 v Γ a3 (.const vNameString []) →
          HasTypeB InBound8 b9 e9 0 v Γ a2 (.const vNameByteArray []) →
          HasTypeB InBound8 b9 e9 0 v Γ a1 (.const vNameByteArray []) →
          HasTypeB InBound8 b9 e9 0 v Γ a0 (.const vNameUInt64W []) →
          HasTypeB InBound8 b9 e9 0 v Γ
            (VExpr.apps (.const vNameNativeBinWp []) [a3, a2, a1, a0]) (.sort .zero) := by
        intro Γ a3 a2 a1 a0 ha3 ha2 ha1 ha0
        have hw0 : HasTypeB InBound8 b9 e9 0 v Γ (.const vNameNativeBinWp [])
            (.forallE (.const vNameString []) (.forallE (.const vNameByteArray [])
              (.forallE (.const vNameByteArray []) (.forallE (.const vNameUInt64W [])
                (.sort .zero))))) := by
          simpa [HasTypeB, VInductDecl.indTypeExpr, VExpr.foralls, VExpr.instL, VLevel.inst,
            d, vWpDeclParam] using
            IsDefEqB.constDF (InBound := InBound8) (bud := b9) (env := e9) (U := 0) (v := v)
              (Γ := Γ) (ls1 := []) (ls2 := []) hWp9 rfl rfl (fun _ h => nomatch h)
              (fun _ h => nomatch h) .nil hokNat9.2.2.2.2.2.2.2.2.2.1
        have hw1 := IsDefEqB.appDF hw0 ha3; simp only [VExpr.inst] at hw1
        have hw2 := IsDefEqB.appDF hw1 ha2; simp only [VExpr.inst] at hw2
        have hw3 := IsDefEqB.appDF hw2 ha1; simp only [VExpr.inst] at hw3
        have hw4 := IsDefEqB.appDF hw3 ha0; simpa [HasTypeB, VExpr.apps, VExpr.inst] using hw4
      have hB1' : HasTypeB InBound8 b9 e9 0 v [.const vNameString []]
          (.lam (.const vNameByteArray []) (.lam (.const vNameByteArray [])
            (.lam (.const vNameUInt64W [])
              (.lam (VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
                (trNatLit ret)))))
          (.forallE (.const vNameByteArray []) (.forallE (.const vNameByteArray [])
            (.forallE (.const vNameUInt64W [])
              (.forallE (VExpr.apps (.const vNameNativeBinWp [])
                [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
                (.const vNameUInt64W []))))) :=
        .lamDF hB1 (hBA _) (.lamDF hB1 (hBA _) (.lamDF hB1 (hU _)
          (.lamDF hB0 (hWpCtx _ (.bvar (.succ (.succ (.succ .zero))))
            (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero)) (.bvar .zero)) (hNatU _ ret))))
      have hBeta1 := IsDefEqB.beta hB1 (hS []) hB1' (hSymT [])
      simp [VExpr.apps, VExpr.inst, vSymExpr_liftN, trNatLit_inst] at hBeta1
      have hS1a := IsDefEqB.appDF hBeta1 (hBAT [] b0Nat)
      simp [VExpr.inst, vSymExpr_inst, vBAExpr_liftN] at hS1a
      have hS1b := IsDefEqB.appDF hS1a (hBAT [] b1Nat)
      simp [VExpr.inst, vSymExpr_inst, vBAExpr_inst, vBAExpr_liftN] at hS1b
      have hS1c := IsDefEqB.appDF hS1b (hNatU [] workCap)
      simp [VExpr.inst, vSymExpr_inst, vBAExpr_inst, trNatLit_liftN] at hS1c
      have hStep1 := IsDefEqB.appDF hS1c (by simpa [HasTypeB, VExpr.apps] using hCtorT)
      simp [VExpr.inst] at hStep1
      have hB2' : HasTypeB InBound8 b9 e9 0 v [.const vNameByteArray []]
          (.lam (.const vNameByteArray []) (.lam (.const vNameUInt64W [])
            (.lam (VExpr.apps (.const vNameNativeBinWp [])
              [vSymExpr symNat, .bvar 2, .bvar 1, .bvar 0]) (trNatLit ret))))
          (.forallE (.const vNameByteArray []) (.forallE (.const vNameUInt64W [])
            (.forallE (VExpr.apps (.const vNameNativeBinWp [])
              [vSymExpr symNat, .bvar 2, .bvar 1, .bvar 0]) (.const vNameUInt64W [])))) :=
        .lamDF hB1 (hBA _) (.lamDF hB1 (hU _)
          (.lamDF hB0 (hWpCtx _ (hSymT _) (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero))
            (.bvar .zero)) (hNatU _ ret)))
      have hBeta2 := IsDefEqB.beta hB1 (hBA []) hB2' (hBAT [] b0Nat)
      simp [VExpr.apps, VExpr.inst, vSymExpr_inst, vBAExpr_liftN, trNatLit_inst] at hBeta2
      have hS2a := IsDefEqB.appDF hBeta2 (hBAT [] b1Nat)
      simp [VExpr.inst, vSymExpr_inst, vBAExpr_inst, vBAExpr_liftN] at hS2a
      have hS2b := IsDefEqB.appDF hS2a (hNatU [] workCap)
      simp [VExpr.inst, vSymExpr_inst, vBAExpr_inst, trNatLit_liftN] at hS2b
      have hStep2 := IsDefEqB.appDF hS2b (by simpa [HasTypeB, VExpr.apps] using hCtorT)
      simp [VExpr.inst] at hStep2
      have hB3' : HasTypeB InBound8 b9 e9 0 v [.const vNameByteArray []]
          (.lam (.const vNameUInt64W [])
            (.lam (VExpr.apps (.const vNameNativeBinWp [])
              [vSymExpr symNat, vBAExpr b0Nat, .bvar 1, .bvar 0]) (trNatLit ret)))
          (.forallE (.const vNameUInt64W [])
            (.forallE (VExpr.apps (.const vNameNativeBinWp [])
              [vSymExpr symNat, vBAExpr b0Nat, .bvar 1, .bvar 0]) (.const vNameUInt64W []))) :=
        .lamDF hB1 (hU _) (.lamDF hB0 (hWpCtx _ (hSymT _) (hBAT _ b0Nat)
          (.bvar (.succ .zero)) (.bvar .zero)) (hNatU _ ret))
      have hBeta3 := IsDefEqB.beta hB1 (hBA []) hB3' (hBAT [] b1Nat)
      simp [VExpr.apps, VExpr.inst, vSymExpr_inst, vBAExpr_inst, vBAExpr_liftN,
        trNatLit_inst] at hBeta3
      have hS3a := IsDefEqB.appDF hBeta3 (hNatU [] workCap)
      simp [VExpr.inst, vSymExpr_inst, vBAExpr_inst, trNatLit_liftN] at hS3a
      have hStep3 := IsDefEqB.appDF hS3a (by simpa [HasTypeB, VExpr.apps] using hCtorT)
      simp [VExpr.inst] at hStep3
      have hB4' : HasTypeB InBound8 b9 e9 0 v [.const vNameUInt64W []]
          (.lam (VExpr.apps (.const vNameNativeBinWp [])
            [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, .bvar 0]) (trNatLit ret))
          (.forallE (VExpr.apps (.const vNameNativeBinWp [])
            [vSymExpr symNat, vBAExpr b0Nat, vBAExpr b1Nat, .bvar 0]) (.const vNameUInt64W [])) :=
        .lamDF hB0 (hWpCtx _ (hSymT _) (hBAT _ b0Nat) (hBAT _ b1Nat) (.bvar .zero)) (hNatU _ ret)
      have hBeta4 := IsDefEqB.beta hB1 (hU []) hB4' (hNatU [] workCap)
      simp [VExpr.apps, VExpr.inst, vSymExpr_inst, vBAExpr_inst, trNatLit_liftN,
        trNatLit_inst] at hBeta4
      have hStep4 := IsDefEqB.appDF hBeta4 (by simpa [HasTypeB, VExpr.apps] using hCtorT)
      simp [VExpr.inst] at hStep4
      have hBeta5 := IsDefEqB.beta hB0
        (hWpCtx [] (hSymT []) (hBAT [] b0Nat) (hBAT [] b1Nat) (hNatU [] workCap))
        (hNatU _ ret) hCtorT
      simp [VExpr.apps, trNatLit_inst] at hBeta5
      have hChain := IsDefEqB.trans hApp5 (.trans hStep1 (.trans hStep2 (.trans hStep3
        (.trans hStep4 hBeta5))))
      simpa [VExpr.apps] using hChain
    have hwf1 : ∀ l ∈ ([VLevel.succ .zero] : List VLevel), l.WF 0 := fun l hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; trivial
    have hEqC : HasTypeB InBound8 b9 e9 0 v [] (.const vNameEq [.succ .zero])
        (.forallE (.sort (.succ .zero)) (.forallE (.bvar 0)
          (.forallE (.bvar 1) (.sort .zero)))) := by
      simpa [HasTypeB, VInductDecl.indTypeExpr, VExpr.foralls, VExpr.instL, VLevel.inst, vEqDecl]
        using IsDefEqB.constDF (InBound := InBound8) (bud := b9) (env := e9) (U := 0) (v := v)
          (Γ := []) hEq9 rfl rfl hwf1 hwf1 (VLevel.listEquiv_refl _) hokNat9.2.2.2.2.2.2.2.1
    have hReflC : HasTypeB InBound8 b9 e9 0 v [] (.const vNameEqRefl [.succ .zero])
        (.forallE (.sort (.succ .zero)) (.forallE (.bvar 0)
          (VExpr.apps (.const vNameEq [.succ .zero]) [.bvar 1, .bvar 0, .bvar 0]))) := by
      simpa [HasTypeB, VInductDecl.ctorTypeExpr, VInductDecl.numParams, VExpr.foralls, VExpr.apps,
        VExpr.bvars, VExpr.instL, VLevel.inst, VInductDecl.indLvls, VLevel.params, vEqDecl] using
        IsDefEqB.constDF (InBound := InBound8) (bud := b9) (env := e9) (U := 0) (v := v) (Γ := [])
          hRefl9 rfl rfl hwf1 hwf1 (VLevel.listEquiv_refl _) hokNat9.2.2.2.2.2.2.2.2.1
    have hReflT : HasTypeB InBound8 b9 e9 0 v [] (vThmVal ret)
        (VExpr.apps (.const vNameEq [.succ .zero])
          [.const vNameUInt64W [], trNatLit ret, trNatLit ret]) := by
      have h1 := IsDefEqB.appDF hReflC (hU [])
      simp [VExpr.apps, VExpr.inst, VExpr.liftN] at h1
      have h2 := IsDefEqB.appDF h1 (hNatU [] ret)
      simpa [HasTypeB, vThmVal, VExpr.apps, VExpr.inst, VExpr.liftN, trNatLit_liftN,
        trNatLit_inst] using h2
    have hTyEq : IsDefEqB InBound8 b9 e9 0 v []
        (VExpr.apps (.const vNameEq [.succ .zero])
          [.const vNameUInt64W [], trNatLit ret, trNatLit ret])
        (vThmTy symNat b0Nat b1Nat workCap ret) (.sort .zero) := by
      have h1 := IsDefEqB.appDF hEqC (hU [])
      simp only [VExpr.inst, VExpr.liftN] at h1
      have h2 := IsDefEqB.appDF h1 (.symm hCallEq)
      simp only [VExpr.inst] at h2
      have h3 := IsDefEqB.appDF h2 (hNatU [] ret)
      simpa [vThmTy, VExpr.apps, VExpr.inst] using h3
    exact .defeq hB0 hTyEq hReflT
  have hTyWF : (vThmTy symNat b0Nat b1Nat workCap ret).WF 0 0 :=
    VExpr.wf_of_wfBool (by
      simp [vThmTy, VExpr.apps, vSymExpr, vBAExpr, VExpr.wfBool, VExpr.levelWFBool,
        VExpr.closedNBool, VLevel.wfBool, trNatLit_levelWFBool, trNatLit_closedNBool])
  have hValWF : (vThmVal ret).WF 0 0 :=
    VExpr.wf_of_wfBool (by
      simp [vThmVal, VExpr.apps, VExpr.wfBool, VExpr.levelWFBool, VExpr.closedNBool,
        VLevel.wfBool, trNatLit_levelWFBool, trNatLit_closedNBool])
  have hNatUses : ∀ n, (trNatLit n).hasConst (fun nm => (e9.constants nm).isNone) = false :=
    trNatLit_hasConst (by simp [hZ9]) (by simp [hS9])
  have hTyUses : (vThmTy symNat b0Nat b1Nat workCap ret).hasConst
      (fun nm => (e9.constants nm).isNone) = false := by
    simp [vThmTy, VExpr.apps, vSymExpr, vBAExpr, VExpr.hasConst, hEq9, hU9, hEv9, hSMk9, hBMk9,
      hWpCtor9, hNatUses]
  have hValUses : (vThmVal ret).hasConst (fun nm => (e9.constants nm).isNone) = false := by
    simp [vThmVal, VExpr.apps, VExpr.hasConst, hRefl9, hU9, hNatUses]
  have hstep : AddDeclCastB7 b9 b9 e9 ocKissat10
      (.thm vNameKissatUnsatOk 0 (vThmTy symNat b0Nat b1Nat workCap ret) (vThmVal ret)) b10 b10
      (envKissat10Param symNat b0Nat b1Nat workCap ret ret) :=
    .thm hFresh10 hHooks10 hTyWF hValWF hTyUses hValUses rfl (fun _ _ h => h)
      (fun c us hc hok => by
        dsimp only [b10, budKissat10Param, budAddConst] at hok; rw [ite_eq_right hc] at hok
        exact hok)
      (fun _ _ h => h) (fun _ _ h => h)
      (fun us _ _ => isDefEqB_to_castB (hProof (fun i => us.getD i 0)))
  have hoc : (fun I np ni nf nrecs curIdx =>
      ocKissat10 I np ni nf nrecs curIdx ∨
        DeclOneCtorField (.thm vNameKissatUnsatOk 0 (vThmTy symNat b0Nat b1Nat workCap ret)
          (vThmVal ret)) I np ni nf nrecs curIdx) = ocKissat10 := by
    funext I np ni nf nrecs curIdx; simp [DeclOneCtorField]
  exact hoc ▸ .decl hWF9 hstep

/-! ## 4. Concrete Kissat 10-Decl `WFStd3CastB7`, `Closed`, & `<= std3` Consistency -/

theorem wfStd3CastB7_kissat7 : WFStd3CastB7 budKissat7 budKissat7 envKissat7 ocKissat10 :=
  wfStd3CastB7_kissat7Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap

theorem wfStd3CastB7_kissat8 : WFStd3CastB7 budKissat8 budKissat8 envKissat8 ocKissat10 :=
  wfStd3CastB7_kissat8Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20

theorem wfStd3CastB7_kissat9 : WFStd3CastB7 budKissat9 budKissat9 envKissat9 ocKissat10 :=
  wfStd3CastB7_kissat9Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20

theorem wfStd3CastB7_kissat10 : WFStd3CastB7 budKissat10 budKissat10 envKissat10 ocKissat10 :=
  wfStd3CastB7_kissat10Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20

theorem wfStd3CastB7_kissat9ModeV :
    WFStd3CastB7 budKissat9ModeV budKissat9ModeV envKissat9ModeV ocKissat10 :=
  wfStd3CastB7_kissat9Param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 0

theorem envKissat10_closed : envKissat10.Closed := wfStd3CastB7_kissat10.closed
theorem envKissat9ModeV_closed : envKissat9ModeV.Closed := wfStd3CastB7_kissat9ModeV.closed

theorem wfStd3CastB7_kissat10_consistent :
    ¬ ∃ t, HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat10 0 (fun _ => 0) [] t
      (.const stdFalseName []) := by
  have hFalse10 : envKissat10.constants stdFalseName = some ⟨0, .sort .zero⟩ := by
    have h6 := envKissat6_const_lookups.1
    have h7 := (VInductDecl.le_addInduct (vWpDeclParam_wf kissatSymNat kissatUnsatProgNat
      kissatFuelNat kissatWorkCap)).1 _ _ h6
    have hne8 : stdFalseName ≠ vNameEvalNativeBinRc :=
      vName_ne_root (ra := "False") (rb := "evalNativeBinRc") rfl rfl (by decide)
    have hne9 : stdFalseName ≠ vNameBvSolveRc :=
      vName_ne_root (ra := "False") (rb := "bvSolveRc") rfl rfl (by decide)
    have hne10 : stdFalseName ≠ vNameKissatUnsatOk :=
      vName_ne_root (ra := "False") (rb := "kissat_unsat_ok") rfl rfl (by decide)
    simpa [envKissat10, envKissat10Param, envKissat9Param, envKissat8Param, envKissat7Param,
      Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne8, hne9, hne10] using h7
  exact wfStd3CastB7_consistent wfStd3CastB7_kissat10 hFalse10

theorem wfStd3CastB7_kissat9ModeV_consistent :
    ¬ ∃ t, HasTypeCastB InBound8 budKissat9ModeV envKissat9ModeV ocKissat10 0 (fun _ => 0) [] t
      (.const stdFalseName []) := by
  have hFalse9 : envKissat9ModeV.constants stdFalseName = some ⟨0, .sort .zero⟩ := by
    have h6 := envKissat6_const_lookups.1
    have h7 := (VInductDecl.le_addInduct (vWpDeclParam_wf kissatSymNat kissatUnsatProgNat
      kissatFuelNat kissatWorkCap)).1 _ _ h6
    have hne8 : stdFalseName ≠ vNameEvalNativeBinRc :=
      vName_ne_root (ra := "False") (rb := "evalNativeBinRc") rfl rfl (by decide)
    have hne9 : stdFalseName ≠ vNameBvSolveRc :=
      vName_ne_root (ra := "False") (rb := "bvSolveRc") rfl rfl (by decide)
    simpa [envKissat9ModeV, envKissat9Param, envKissat8Param, envKissat7Param,
      Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne8, hne9] using h7
  exact wfStd3CastB7_consistent wfStd3CastB7_kissat9ModeV hFalse9

/-! ## 5. Exact `LkEnv` Alignment (`EnvFreshAligned`) & Honest `trStrLit` Obstruction -/

/-- Exact `LkEnv` containing all 22 constants declared by `bs_kissat_decls` (with raw
`.lit (.strVal "bv_solve_bytes_buf")`), aligned 1-to-1 with `envKissat10`. -/
@[expose] def lkKissatDeclaredNames : List LkName :=
  [ lkStrName1 "False", lkStrName2 "False" "rec"
  , lkStrName1 "Nat", lkStrName2 "Nat" "zero", lkStrName2 "Nat" "succ", lkStrName2 "Nat" "rec"
  , lkStrName1 "String", lkStrName2 "String" "mk", lkStrName2 "String" "rec"
  , lkStrName1 "UInt64"
  , lkStrName1 "ByteArray", lkStrName2 "ByteArray" "mk", lkStrName2 "ByteArray" "rec"
  , lkStrName1 "Eq", lkStrName2 "Eq" "refl", lkStrName2 "Eq" "rec"
  , lkStrName1 "NativeBinWp", lkStrName2 "NativeBinWp" "mk_bv_unsat", lkStrName2 "NativeBinWp" "rec"
  , lkStrName1 "evalNativeBinRc", lkStrName1 "bvSolveRc", lkStrName1 "kissat_unsat_ok" ]

/-- Exact 1-to-1 constant freshness alignment: ANY `LkEnv` whose declared names include all 22
constants of `bs_kissat_decls` satisfies `EnvFreshAligned lkenv envKissat10`! -/
theorem envFreshAligned_kissat10 {lkenv : LkEnv}
    (hHas : ∀ nm ∈ lkKissatDeclaredNames, lkenv.find? nm ≠ none) :
    EnvFreshAligned lkenv envKissat10 := by
  intro nm hnone
  have hNotMem : nm ∉ lkKissatDeclaredNames := fun hm => hHas nm hm hnone
  have hNotV : ∀ x ∈ lkKissatDeclaredNames, lkNameToVName nm ≠ lkNameToVName x := fun x hx heq =>
    hNotMem (lkNameToVName_inj heq ▸ hx)
  have hne10 : lkNameToVName nm ≠ vNameKissatUnsatOk :=
    hNotV (lkStrName1 "kissat_unsat_ok") (by simp [lkKissatDeclaredNames])
  have hne9 : lkNameToVName nm ≠ vNameBvSolveRc :=
    hNotV (lkStrName1 "bvSolveRc") (by simp [lkKissatDeclaredNames])
  have hne8 : lkNameToVName nm ≠ vNameEvalNativeBinRc :=
    hNotV (lkStrName1 "evalNativeBinRc") (by simp [lkKissatDeclaredNames])
  simp only [envKissat10, envKissat10Param, envKissat9Param, envKissat8Param, Spec.VEnv.addDefEq,
    Spec.VEnv.addConstRaw, hne10, hne9, hne8, ↓reduceIte]
  rw [envKissat7Param, addInduct_lookup_old (by
    intro hm
    simp only [VInductDecl.allDeclaredNames, vWpDeclParam, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h
    · exact hNotV (lkStrName1 "NativeBinWp") (by simp [lkKissatDeclaredNames]) h
    · exact hNotV (lkStrName2 "NativeBinWp" "mk_bv_unsat") (by simp [lkKissatDeclaredNames]) h
    · exact hNotV (lkStrName2 "NativeBinWp" "rec") (by simp [lkKissatDeclaredNames]) h)]
  rw [envKissat6, addInduct_lookup_old (by
    intro hm
    simp only [VInductDecl.allDeclaredNames, vEqDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h
    · exact hNotV (lkStrName1 "Eq") (by simp [lkKissatDeclaredNames]) h
    · exact hNotV (lkStrName2 "Eq" "refl") (by simp [lkKissatDeclaredNames]) h
    · exact hNotV (lkStrName2 "Eq" "rec") (by simp [lkKissatDeclaredNames]) h)]
  rw [envKissat5, addInduct_lookup_old (by
    intro hm
    simp only [VInductDecl.allDeclaredNames, vByteArrayDeclKw, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h
    · exact hNotV (lkStrName1 "ByteArray") (by simp [lkKissatDeclaredNames]) h
    · exact hNotV (lkStrName2 "ByteArray" "mk") (by simp [lkKissatDeclaredNames]) h
    · exact hNotV (lkStrName2 "ByteArray" "rec") (by simp [lkKissatDeclaredNames]) h)]
  have hne4 : lkNameToVName nm ≠ vNameUInt64W :=
    hNotV (lkStrName1 "UInt64") (by simp [lkKissatDeclaredNames])
  simp only [envKissat4, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hne4, ↓reduceIte]
  rw [envKissat3, addInduct_lookup_old (by
    intro hm
    simp only [VInductDecl.allDeclaredNames, vStringDeclKw, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h
    · exact hNotV (lkStrName1 "String") (by simp [lkKissatDeclaredNames]) h
    · exact hNotV (lkStrName2 "String" "mk") (by simp [lkKissatDeclaredNames]) h
    · exact hNotV (lkStrName2 "String" "rec") (by simp [lkKissatDeclaredNames]) h)]
  rw [envKissat2, addInduct_lookup_old (by
    intro hm
    simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h
    · exact hNotV (lkStrName1 "Nat") (by simp [lkKissatDeclaredNames]) h
    · exact hNotV (lkStrName2 "Nat" "zero") (by simp [lkKissatDeclaredNames]) h
    · exact hNotV (lkStrName2 "Nat" "succ") (by simp [lkKissatDeclaredNames]) h
    · exact hNotV (lkStrName2 "Nat" "rec") (by simp [lkKissatDeclaredNames]) h)]
  rw [envKissat1, addInduct_lookup_old (by
    intro hm
    simp only [VInductDecl.allDeclaredNames, vFalseDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · exact hNotV (lkStrName1 "False") (by simp [lkKissatDeclaredNames]) h
    · exact hNotV (lkStrName2 "False" "rec") (by simp [lkKissatDeclaredNames]) h)]
  rfl

/-- **Honest Obstruction (`obstruct_trEnvCastB_raw_strLit_without_char`):**
Because `TrExprS.lit` desugars `.lit (.strVal bs)` to `trStrLit bs` (which references
`String.ofList`, `List.nil`, and `Char`), ANY `WFStd3CastB` environment `env` with
`env.constants vNameChar = none` (including `envKissat10`) PROVABLY refutes `TrEnvCastB` for any
`lkenv` whose `NativeBinWp.mk_bv_unsat` constructor type uses a raw `.lit (.strVal bs)`! -/
theorem obstruct_trEnvCastB_raw_strLit_without_char {InBound : Nat → Prop}
    (H : SemHierarchy InBound) {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {cv : LkConstructorVal} {bs : List UInt8} {eB0 eB1 eW : LkExpr}
    (hNoChar : env.constants vNameChar = none)
    (hFind : lkenv.find? (lkStrName2 "NativeBinWp" "mk_bv_unsat") = some (.ctorInfo cv))
    (hTy : cv.toConstantVal.type =
      .app (.app (.app (.app (.const (lkStrName1 "NativeBinWp") []) (.lit (.strVal bs))) eB0) eB1)
        eW) :
    ¬ TrEnvCastB InBound budSub bud env oc lkenv := by
  intro hTr
  obtain ⟨⟨uv, ty⟩, hvc, _, _, htrTy⟩ := hTr.consts_tr _ _ hFind
  simp only [LkConstInfo.toConstantVal] at htrTy
  rw [hTy] at htrTy
  cases htrTy with | app hf1 _ =>
  cases hf1 with | app hf2 _ =>
  cases hf2 with | app hf3 _ =>
  cases hf3 with | app _ hSym =>
  cases hSym with | lit =>
  have hUses := (wfStd3CastB_model_exists_cast H hTr.wf_cast).2.1.1 _ _ hvc
  have hCharTrue : (trStrLit bs).hasConst (fun n => (env.constants n).isNone) = true := by
    unfold trStrLit
    have hfold : ∀ cps : List Nat,
        VExpr.hasConst (fun n => (env.constants n).isNone)
          (cps.foldr (fun cp acc =>
            VExpr.app (VExpr.app (VExpr.app (.const vNameListCons [.zero]) (.const vNameChar []))
              (VExpr.app (.const vNameCharOfNat []) (trNatLit cp))) acc)
            (VExpr.app (.const vNameListNil [.zero]) (.const vNameChar []))) = true := fun cps => by
      induction cps with
      | nil => simp [VExpr.hasConst, hNoChar]
      | cons _ _ ih => simp [VExpr.hasConst, hNoChar, ih]
    simp [VExpr.hasConst, hfold]
  simp only [VExpr.hasConst, trLit, hCharTrue, Bool.or_true, Bool.true_or] at hUses
  cases hUses

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 vNameStringMk
#assert_std3 vNameByteArray
#assert_std3 vNameByteArrayMk
#assert_std3 vNameNativeBinWp
#assert_std3 vNameNativeBinWpCtor
#assert_std3 vNameEvalNativeBinRc
#assert_std3 vNameBvSolveRc
#assert_std3 vNameKissatUnsatOk
#assert_std3 vSymExpr
#assert_std3 vBAExpr
#assert_std3 kissatSymNat
#assert_std3 vWpDeclParam
#assert_std3 vEvalBinTy
#assert_std3 vEvalBinVal
#assert_std3 vEvalBinDf
#assert_std3 vBvSolveTy
#assert_std3 vBvSolveVal
#assert_std3 vBvSolveDf
#assert_std3 vThmTy
#assert_std3 vThmVal
#assert_std3 envKissat7Param
#assert_std3 envKissat8Param
#assert_std3 envKissat9Param
#assert_std3 envKissat10Param
#assert_std3 budKissat7Param
#assert_std3 budKissat8Param
#assert_std3 budKissat9Param
#assert_std3 budKissat10Param
#assert_std3 ocKissat10
#assert_std3 vWpDeclKissat
#assert_std3 envKissat7
#assert_std3 envKissat8
#assert_std3 envKissat9
#assert_std3 envKissat10
#assert_std3 envKissat8ModeV
#assert_std3 envKissat9ModeV
#assert_std3 budKissat7
#assert_std3 budKissat8
#assert_std3 budKissat9
#assert_std3 budKissat10
#assert_std3 budKissat8ModeV
#assert_std3 budKissat9ModeV
#assert_std3 trNatLit_liftN
#assert_std3 trNatLit_inst
#assert_std3 trNatLit_instL
#assert_std3 trNatLit_hasConst
#assert_std3 trNatLit_wfBool
#assert_std3 trNatLit_levelWFBool
#assert_std3 trNatLit_closedNBool
#assert_std3 vSymExpr_wf
#assert_std3 vBAExpr_wf
#assert_std3 vSymExpr_liftN
#assert_std3 vBAExpr_liftN
#assert_std3 vSymExpr_inst
#assert_std3 vBAExpr_inst
#assert_std3 vSymExpr_instL
#assert_std3 vBAExpr_instL
#assert_std3 envKissat6_fresh_of_root
#assert_std3 wfStd3CastB7_kissat6
#assert_std3 envKissat6_const_lookups
#assert_std3 budKissat6_ok_lookups
#assert_std3 vWpDeclParam_wf
#assert_std3 vWpDeclParam_inductWFB
#assert_std3 wfStd3CastB7_kissat7Param
#assert_std3 wfStd3CastB7_kissat8Param
#assert_std3 wfStd3CastB7_kissat9Param
#assert_std3 wfStd3CastB7_kissat10Param
#assert_std3 wfStd3CastB7_kissat7
#assert_std3 wfStd3CastB7_kissat8
#assert_std3 wfStd3CastB7_kissat9
#assert_std3 wfStd3CastB7_kissat10
#assert_std3 wfStd3CastB7_kissat9ModeV
#assert_std3 envKissat10_closed
#assert_std3 envKissat9ModeV_closed
#assert_std3 wfStd3CastB7_kissat10_consistent
#assert_std3 wfStd3CastB7_kissat9ModeV_consistent
#assert_std3 lkKissatDeclaredNames
#assert_std3 envFreshAligned_kissat10
#assert_std3 obstruct_trEnvCastB_raw_strLit_without_char

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvEnv
