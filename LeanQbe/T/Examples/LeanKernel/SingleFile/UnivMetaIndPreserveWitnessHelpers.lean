/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecWitness
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Witness Chain Helpers (`SingleFile/UnivMetaIndPreserveWitnessHelpers`)
(`SingleFile/UnivMetaIndPreserveWitness`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations, compile-time `#eval` `isForall = false`
check) non-vacuity certification of Wave-E5 `SF-E5-MetaInd`:

1. **`nv_indPreserve_chain_eq_quot_nat_bool_myId_zero_hyp` (`0` hyps, `isForall = false`):**
   - Runs our ACTUAL inductive step theorems from `VEnv.empty` through ALL 5 declarations
     `empty → Eq.{u} → Quot → Nat → Bool → def myId.{u}` in BOTH:
     - **Regime A (`Sort 0..8`, `<= std3`, `0` `OmegaInaccessible`!)**:
       `sfMetaIndState7_empty → Eq → Quot → Nat → Bool → sfMetaIndState7_step_defn_to_verbatim8`,
       producing **VERBATIM `SfMetaIndState InBound8 boundedHierarchy8`** + all structural guards
       (`NoMultiFieldStruct`, `NoZeroIndexOneCtor`, `hnoEta`, `hKLink`, `hNoEtaEnv`) +
       `CrMetaBase → SfZeroAlgMetaInput InBound8` + live `pi_spine_bound`, `delta_defn_castB`,
       `DefEqsLamInvCastB` on `Eq.rec.{7,5}`/`Quot.lift.{5,5}`/`Nat.rec.{7}`/`Bool.rec.{7}`/
       `myId.{6}`, `nat_lit_ty`, `bool_true_no_us`, and `<= std3` consistency!
     - **Regime B (`InBound := fun _ => True`, `VBudget.top`, `0` `Sort 8` ceiling!)**:
       `sfMetaIndState_empty_top → Eq → Quot → Nat → Bool → myId` over ANY
       `Hsem : SemHierarchy (fun _ => True)`, producing **VERBATIM
       `SfMetaIndState (fun _ => True)`**
       and `CrMetaBase → SfZeroAlgMetaInput (fun _ => True)`!
2. **`nv_indPreserve_bs_kissat_audit_and_chain_zero_hyp` (`0` hyps, `isForall = false`):**
   - Certifies the exact concrete `sfDecodeFilePure` audits for `bs_kissat`, `bs_kissat_cic`,
     `bs_cec`, `bs_cec_cic`, `bs_arisca`, `bs_arisca_cic` (`maxConcreteLevel = 1 ≤ 7`,
     `maxEvalLevelAtParam5 = 5 ≤ 7`, `allPureCore = true`, 6 inducts / 3 defns / 1 thm),
   - Runs the live Regime A (`WFStd3CastB7`, `Sort 0..8`, `<= std3`, `0` `OmegaInaccessible`) +
     `DEnvModel boundedHierarchy8` + `DOneCtorProjSem` + `DefEqsLamInvCastB InBound8` +
     `DefEqsLamInv13` inductive chain across the **exact first 6 declarations of `bs_kissat`**:
     `VEnv.empty → False → Nat → String (oc ≠ False!) → UInt64 := Nat → ByteArray (oc ≠ False!) →
     Eq.{u}`, firing LIVE `pi_spine_bound_of_dEnvModel_oc` (with `oc ≠ False`!) and
     `wfStd3CastB7_consistent` (`¬ ∃ t, ... False`, `<= std3`),
   - Jointly certifies ALL **5** honest `0`-hypothesis obstructions (`String`/`ByteArray` 1-field
     struct refuting `NoMultiFieldStruct`, `vStringDeclKw` struct-η refuting `hNoEtaEnv`,
     `bs_kissat` missing `Char`/`List`/`String.ofList` refuting `StdStringPreludeOk`, unlinked
     `hKLink` on `Nat`+`NativeBinWp`, and `obstruct_dEnvModel_badAcc_false`)!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitnessHelpers

open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepthInd
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaIndPreserveWitnessHelpers leaked arch imports: {arch.toList}"

public section

/-! ## 1. Witness 1 Definitions (`empty → Eq → Quot → Nat → Bool → def myId.{u}`) -/

@[expose] def okLe5 (us : List Nat) : Prop := ∀ u ∈ us, u ≤ 5

@[expose] def lkEqIndValW : LkInductiveVal :=
  let uN := lkStrName1 "u"; let eqNm := lkStrName1 "Eq"; let bx := lkStrName1 "x"
  { toConstantVal :=
      { name := eqNm, levelParams := [uN]
      , type := .forallE bx (.sort (.param uN))
          (.forallE bx (.bvar 0) (.forallE bx (.bvar 1) (.sort .zero) .default) .default)
          .default }
  , numParams := 2, numIndices := 1, all := [eqNm], ctors := [lkStrName2 "Eq" "refl"]
  , numNested := 0, isRec := false, isUnsafe := false, isImpredicative := true
  , isK := true, hasLargeElim := true }

@[expose] def lkEqReflValW : LkConstructorVal :=
  let uN := lkStrName1 "u"; let eqNm := lkStrName1 "Eq"; let bx := lkStrName1 "x"
  { toConstantVal :=
      { name := lkStrName2 "Eq" "refl", levelParams := [uN]
      , type := .forallE bx (.sort (.param uN))
          (.forallE bx (.bvar 0)
            (.app (.app (.app (.const eqNm [.param uN]) (.bvar 1)) (.bvar 0)) (.bvar 0))
            .default) .default }
  , induct := eqNm, cidx := 0, numParams := 2, numFields := 0, isUnsafe := false }

@[expose] def lkEqRecValW : LkRecursorVal :=
  let uN := lkStrName1 "u"; let u1N := lkStrName1 "u1"; let bx := lkStrName1 "x"
  let eqNm := lkStrName1 "Eq"; let eqReflNm := lkStrName2 "Eq" "refl"
  let eqApp (a b c : LkExpr) : LkExpr :=
    .app (.app (.app (.const eqNm [.param uN]) a) b) c
  { toConstantVal :=
      { name := lkStrName2 "Eq" "rec", levelParams := [u1N, uN]
      , type := .forallE bx (.sort (.param uN)) (.forallE bx (.bvar 0)
          (.forallE bx (.forallE bx (.bvar 1)
            (.forallE bx (eqApp (.bvar 2) (.bvar 1) (.bvar 0)) (.sort (.param u1N)) .default)
            .default)
            (.forallE bx (.app (.app (.bvar 0) (.bvar 1))
                (.app (.app (.const eqReflNm [.param uN]) (.bvar 2)) (.bvar 1)))
              (.forallE bx (.bvar 3)
                (.forallE bx (eqApp (.bvar 4) (.bvar 3) (.bvar 0))
                  (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)) .default) .default) .default)
            .default) .default) .default }
  , all := [eqNm], numParams := 2, numIndices := 1, numMotives := 1, numMinors := 1
  , rules :=
      [ { ctor := eqReflNm, nfields := 0
        , rhs := .lam bx (.sort (.param uN)) (.lam bx (.bvar 0)
            (.lam bx (.forallE bx (.bvar 1)
              (.forallE bx (eqApp (.bvar 2) (.bvar 1) (.bvar 0)) (.sort (.param u1N)) .default)
              .default)
              (.lam bx (.app (.app (.bvar 0) (.bvar 1))
                  (.app (.app (.const eqReflNm [.param uN]) (.bvar 2)) (.bvar 1)))
                (.bvar 0) .default) .default) .default) .default } ]
  , k := true, isUnsafe := false }

@[expose] def lkNatIndValW : LkInductiveVal :=
  { toConstantVal := ⟨lkStrName1 "Nat", [], .sort (.succ .zero)⟩
  , numParams := 0, numIndices := 0, all := [lkStrName1 "Nat"]
  , ctors := [lkStrName2 "Nat" "zero", lkStrName2 "Nat" "succ"]
  , numNested := 0, isRec := true, isUnsafe := false, isReflexive := false
  , hasProjections := false, hasEta := false }

@[expose] def lkNatZeroValW : LkConstructorVal :=
  { toConstantVal := ⟨lkStrName2 "Nat" "zero", [], .const (lkStrName1 "Nat") []⟩
  , induct := lkStrName1 "Nat", cidx := 0, numParams := 0, numFields := 0, isUnsafe := false }

@[expose] def lkNatSuccValW : LkConstructorVal :=
  { toConstantVal :=
      ⟨lkStrName2 "Nat" "succ", [],
       .forallE (lkStrName1 "x") (.const (lkStrName1 "Nat") [])
         (.const (lkStrName1 "Nat") []) .default⟩
  , induct := lkStrName1 "Nat", cidx := 1, numParams := 0, numFields := 1, isUnsafe := false }

@[expose] def lkNatRecValW : LkRecursorVal :=
  let uN := lkStrName1 "u"; let bx := lkStrName1 "x"
  let natNm := lkStrName1 "Nat"; let zNm := lkStrName2 "Nat" "zero"
  let sNm := lkStrName2 "Nat" "succ"; let rNm := lkStrName2 "Nat" "rec"
  let mT : LkExpr := .forallE bx (.const natNm []) (.sort (.param uN)) .default
  let zT : LkExpr := .app (.bvar 0) (.const zNm [])
  let sT : LkExpr := .forallE bx (.const natNm [])
    (.forallE bx (.app (.bvar 2) (.bvar 0))
      (.app (.bvar 3) (.app (.const sNm []) (.bvar 1))) .default) .default
  { toConstantVal :=
      ⟨rNm, [uN], .forallE bx mT (.forallE bx zT (.forallE bx sT
        (.forallE bx (.const natNm []) (.app (.bvar 3) (.bvar 0)) .default) .default)
        .default) .default⟩
  , all := [natNm], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 2
  , rules :=
      [ { ctor := zNm, nfields := 0
        , rhs := .lam bx mT (.lam bx zT (.lam bx sT (.bvar 1) .default) .default) .default }
      , { ctor := sNm, nfields := 1
        , rhs := .lam bx mT (.lam bx zT (.lam bx sT
            (.lam bx (.const natNm [])
              (.app (.app (.bvar 1) (.bvar 0))
                (.app (.app (.app (.app (.const rNm [.param uN]) (.bvar 3))
                  (.bvar 2)) (.bvar 1)) (.bvar 0))) .default) .default) .default) .default } ]
  , k := false, isUnsafe := false }

@[expose] def lkBoolIndValW : LkInductiveVal :=
  { toConstantVal := ⟨lkNmBool, [], .sort (.succ .zero)⟩
  , numParams := 0, numIndices := 0, all := [lkNmBool]
  , ctors := [lkNmBoolFalse, lkNmBoolTrue]
  , numNested := 0, isRec := false, isUnsafe := false, isReflexive := false
  , hasProjections := false, hasEta := false }

@[expose] def lkBoolFalseValW : LkConstructorVal :=
  { toConstantVal := ⟨lkNmBoolFalse, [], .const lkNmBool []⟩
  , induct := lkNmBool, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false }

@[expose] def lkBoolTrueValW : LkConstructorVal :=
  { toConstantVal := ⟨lkNmBoolTrue, [], .const lkNmBool []⟩
  , induct := lkNmBool, cidx := 1, numParams := 0, numFields := 0, isUnsafe := false }

@[expose] def lkBoolRecValW : LkRecursorVal :=
  let mT : LkExpr := .forallE .anonymous (.const lkNmBool []) (.sort (.param lkNmU)) .default
  let fT : LkExpr := .app (.bvar 0) (.const lkNmBoolFalse [])
  let tT : LkExpr := .app (.bvar 1) (.const lkNmBoolTrue [])
  { toConstantVal := ⟨lkNmBoolRec, [lkNmU], lkBoolRecTy⟩
  , all := [lkNmBool], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 2
  , rules :=
      [ { ctor := lkNmBoolFalse, nfields := 0
        , rhs := .lam .anonymous mT (.lam .anonymous fT (.lam .anonymous tT (.bvar 1) .default)
            .default) .default }
      , { ctor := lkNmBoolTrue, nfields := 0
        , rhs := .lam .anonymous mT (.lam .anonymous fT (.lam .anonymous tT (.bvar 0) .default)
            .default) .default } ]
  , k := false, isUnsafe := false }

@[expose] def lkMyIdDefnValW : LkDefinitionVal :=
  { toConstantVal := ⟨lkNmMyId, [lkNmU], lkMyIdTy⟩
  , value := lkMyIdVal, hints := .abbrevHint, safety := .safeDef, all := [lkNmMyId] }

@[expose] def lkenvW1 : LkEnv :=
  { constants :=
      [(lkStrName2 "Eq" "rec", .recInfo lkEqRecValW),
       (lkStrName2 "Eq" "refl", .ctorInfo lkEqReflValW),
       (lkStrName1 "Eq", .inductInfo lkEqIndValW)] }

@[expose] def lkenvW2 : LkEnv :=
  { constants :=
      (lkStrName2 "Quot" "ind", .quotInfo lkQuotIndVal) ::
      (lkStrName2 "Quot" "lift", .quotInfo lkQuotLiftVal) ::
      (lkStrName2 "Quot" "mk", .quotInfo lkQuotMkVal) ::
      (lkStrName1 "Quot", .quotInfo lkQuotVal) :: lkenvW1.constants
  , quotInit := true }

@[expose] def lkenvW3 : LkEnv :=
  { constants :=
      (lkStrName2 "Nat" "rec", .recInfo lkNatRecValW) ::
      (lkStrName2 "Nat" "succ", .ctorInfo lkNatSuccValW) ::
      (lkStrName2 "Nat" "zero", .ctorInfo lkNatZeroValW) ::
      (lkStrName1 "Nat", .inductInfo lkNatIndValW) :: lkenvW2.constants
  , quotInit := true }

@[expose] def lkenvW4 : LkEnv :=
  { constants :=
      (lkNmBoolRec, .recInfo lkBoolRecValW) ::
      (lkNmBoolTrue, .ctorInfo lkBoolTrueValW) ::
      (lkNmBoolFalse, .ctorInfo lkBoolFalseValW) ::
      (lkNmBool, .inductInfo lkBoolIndValW) :: lkenvW3.constants
  , quotInit := true }

@[expose] def lkenvW5 : LkEnv :=
  { constants := (lkNmMyId, .defnInfo lkMyIdDefnValW) :: lkenvW4.constants
  , quotInit := true }

@[expose] def envW5 : Spec.VEnv :=
  (envBool.addConstRaw vNameMyId ⟨1, vMyIdTy⟩).addDefEq vMyIdDf

@[expose] def budW1 : VBudget := addInductBudget (InBound := InBound7) VBudget.empty vEqDecl okLe5
@[expose] def budW2 : VBudget := budQuotBound (· ≤ 5) budW1
@[expose] def budW3 : VBudget :=
  addInductBudget (InBound := InBound7) budW2 vNatDecl (fun _ => True)
@[expose] def budW4 : VBudget :=
  addInductBudget (InBound := InBound7) budW3 vBoolDecl (fun _ => True)
@[expose] def budW5 : VBudget := budAddDefn budW4 vNameMyId vMyIdDf (fun us => us.getD 0 0 ≤ 6)


/-! ## 2. Step-by-Step Inductive Proofs for Witness 1 (`Eq → Quot → Nat → Bool → myId`) -/

theorem respectsStdHooks_of_root_w {d : VDecl} {r : String}
    (hrt : ∀ nm ∈ declDeclaredNames d, vNameRoot nm = some r.toUTF8.toList)
    (hneEq : r ≠ "Eq") (hneIff : r ≠ "Iff") (hneNE : r ≠ "Nonempty")
    (hneQ : r ≠ "Quot") (hneF : r ≠ "False") : RespectsStdHooks d := by
  have hne : ∀ s, r ≠ s → ∀ nm ∈ declDeclaredNames d, vNameRoot nm = some s.toUTF8.toList →
      False := fun s hs nm hnm h1 => by
    rw [hrt nm hnm] at h1; injection h1 with heq; exact hs (String.toUTF8_toList_inj heq)
  exact ⟨fun hm => False.elim (hne "Eq" hneEq _ hm rfl),
    fun hm => False.elim (hne "Iff" hneIff _ hm rfl),
    fun hm => False.elim (hne "Nonempty" hneNE _ hm rfl),
    fun hm => False.elim (hne "Quot" hneQ _ hm rfl),
    fun hm => False.elim (hne "Quot" hneQ _ hm rfl),
    fun hm => False.elim (hne "False" hneF _ hm rfl)⟩

theorem respectsStdHooks_eq_w : RespectsStdHooks (.induct vEqDecl) := by
  have hrt : ∀ nm ∈ declDeclaredNames (.induct canonEqDecl),
      vNameRoot nm = some "Eq".toUTF8.toList := by
    intro nm hnm
    simp only [declDeclaredNames, VInductDecl.allDeclaredNames, canonEqDecl, List.map_cons,
      List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl <;> rfl
  have hne : ∀ s, s ≠ "Eq" → ∀ nm ∈ declDeclaredNames (.induct canonEqDecl),
      vNameRoot nm = some s.toUTF8.toList → False := fun s hs nm hnm h1 => by
    rw [hrt nm hnm] at h1; injection h1 with heq
    exact hs (String.toUTF8_toList_inj heq).symm
  exact ⟨fun _ => rfl,
    fun hm => False.elim (hne "Iff" (by decide) _ hm rfl),
    fun hm => False.elim (hne "Nonempty" (by decide) _ hm rfl),
    fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
    fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
    fun hm => False.elim (hne "False" (by decide) _ hm rfl)⟩

theorem respectsStdHooks_nat_w : RespectsStdHooks (.induct vNatDecl) :=
  respectsStdHooks_of_root_w (r := "Nat") (fun nm hnm => by
    simp only [declDeclaredNames, VInductDecl.allDeclaredNames, vNatDecl, List.map_cons,
      List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl <;> rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem respectsStdHooks_bool_w : RespectsStdHooks (.induct vBoolDecl) :=
  respectsStdHooks_of_root_w (r := "Bool") (fun nm hnm => by
    simp only [declDeclaredNames, VInductDecl.allDeclaredNames, vBoolDecl, List.map_cons,
      List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl <;> rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem respectsStdHooks_false_w : RespectsStdHooks (.induct vFalseDecl) := by
  have hrt : ∀ nm ∈ declDeclaredNames (.induct vFalseDecl),
      vNameRoot nm = some "False".toUTF8.toList := by
    intro nm hnm
    simp only [declDeclaredNames, VInductDecl.allDeclaredNames, vFalseDecl, List.map_cons,
      List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl <;> rfl
  have hne : ∀ s, s ≠ "False" → ∀ nm ∈ declDeclaredNames (.induct vFalseDecl),
      vNameRoot nm = some s.toUTF8.toList → False := fun s hs nm hnm h1 => by
    rw [hrt nm hnm] at h1; injection h1 with heq
    exact hs (String.toUTF8_toList_inj heq).symm
  exact ⟨fun hm => False.elim (hne "Eq" (by decide) _ hm rfl),
    fun hm => False.elim (hne "Iff" (by decide) _ hm rfl),
    fun hm => False.elim (hne "Nonempty" (by decide) _ hm rfl),
    fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
    fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
    fun _ => rfl⟩

theorem respectsStdHooks_myId_w :
    RespectsStdHooks (.defn vNameMyId 1 vMyIdTy vMyIdVal) :=
  respectsStdHooks_of_root_w (r := "myId") (fun nm hnm => by
    simp only [declDeclaredNames, List.mem_singleton] at hnm; subst hnm; rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem vEqDecl_inductWFB_gen_w {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {okInd : List Nat → Prop} (hIB : InBoundWf InBound)
    (hwf : vEqDecl.WF env)
    (hOk : ∀ u, okInd [u] → InBound (u + 1)) :
    InductWFB InBound bud env vEqDecl okInd := by
  refine ⟨hwf, fun us hlen hok => ?_⟩
  match us, hlen with
  | [u], _ =>
    have hu1 : InBound (u + 1) := hOk u hok
    have hu : InBound u := hIB.2.2 (Nat.le_succ u) hu1
    refine ⟨by simpa [vEqDecl, VLevel.eval] using hIB.1, ?_, ?_, ?_⟩
    · exact .cons (by simpa [VLevel.eval] using hu1)
        (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl)
          (by simpa [VLevel.eval] using hu1))
        (.cons (by simpa [VLevel.eval] using hu) (.bvar .zero) .nil)
    · intro it hit; simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
      subst hit; exact .cons (by simpa [VLevel.eval] using hu) (.bvar (.succ .zero)) .nil
    · intro it hit c hc
      simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      exact ⟨.nil, .cons (.bvar .zero) .nil⟩

theorem vNatDecl_inductWFB_gen_w {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    (hIB : InBoundWf InBound) (hwf : vNatDecl.WF env) :
    InductWFB InBound bud env vNatDecl (fun _ => True) := by
  refine ⟨hwf, fun us hlen _ => ?_⟩
  have hnil : us = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil
  refine ⟨by simpa [vNatDecl, VLevel.eval] using hIB.2.1, .nil, fun it hit => by
    simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit; exact .nil,
    fun it hit c hc => ?_⟩
  simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨.nil, .nil⟩
  · refine ⟨.cons trivial (Or.inl fun _ => Nat.le_refl _)
      (by simpa [VLevel.eval] using hIB.2.1) ?_ ?_ .nil, .nil⟩
    · have hNatLk : (vNatDecl.addIndTypes env).constants vNameNat =
          some ⟨0, .sort (.succ .zero)⟩ := by
        simpa [vNatDecl, VInductDecl.indTypeExpr, VExpr.foralls] using
          addIndTypes_lookup_getElem (d := 0) hwf (by simp [vNatDecl])
      have hokN : (addIndTypesBudget bud vNatDecl (fun _ => True)).okConst vNameNat [] := by
        simp [addIndTypesBudget, VInductDecl.indNames, vNatDecl]
      exact .constDF hNatLk rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
        VLevel.ListEquiv.nil hokN
    · right; simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
        VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
        VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.getAppFn,
        VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vNatDecl]

theorem vBoolDecl_inductWFB_gen_w {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    (hIB : InBoundWf InBound) (hwf : vBoolDecl.WF env) :
    InductWFB InBound bud env vBoolDecl (fun _ => True) := by
  refine ⟨hwf, fun us hlen _ => ?_⟩
  have hnil : us = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil
  refine ⟨by simpa [vBoolDecl, VLevel.eval] using hIB.2.1, .nil, fun it hit => by
    simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit; exact .nil,
    fun it hit c hc => ?_⟩
  simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact ⟨.nil, .nil⟩

theorem vFalseDecl_inductWFB_gen_w {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    (hIB : InBoundWf InBound) (hwf : vFalseDecl.WF env) :
    InductWFB InBound bud env vFalseDecl (fun _ => True) := by
  refine ⟨hwf, fun us hlen _ => ?_⟩
  have hnil : us = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil
  refine ⟨by simpa [vFalseDecl, VLevel.eval] using hIB.1, .nil, fun it hit => by
    simp only [vFalseDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit; exact .nil,
    fun it hit c hc => ?_⟩
  simp only [vFalseDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
  exact False.elim (List.not_mem_nil hc)

theorem lkName_eq_false_w {a b : LkName} (h : lkNameToVName a ≠ lkNameToVName b) :
    (a == b) = false :=
  beq_eq_false_iff_ne.mpr fun heq => h (congrArg lkNameToVName heq)

theorem vName_ne_of_root_w {a b : VName} {ra rb : String}
    (ha : vNameRoot a = some ra.toUTF8.toList) (hb : vNameRoot b = some rb.toUTF8.toList)
    (hne : ra ≠ rb) : a ≠ b := fun heq => by
  subst heq; rw [ha] at hb; injection hb with hs; exact hne (String.toUTF8_toList_inj hs)

theorem envBool_consts_lookup_w :
    envBool.constants vNameEq = some ⟨1, vEqType⟩ ∧
    envBool.constants vNameEqRefl = some ⟨1, vEqReflType⟩ ∧
    envBool.constants vNameEq.mkRec =
      some ⟨2, vEqDecl.recTypeExpr 0 (vEqDecl.types[0]'(by decide))⟩ ∧
    envBool.constants vNameQuot = some ⟨1, vQuotType⟩ ∧
    envBool.constants vNameQuotMk = some ⟨1, vQuotMkType⟩ ∧
    envBool.constants vNameQuotLift = some ⟨2, vQuotLiftType⟩ ∧
    envBool.constants vNameQuotInd = some ⟨1, vQuotIndType⟩ ∧
    envBool.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ ∧
    envBool.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ ∧
    envBool.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ ∧
    envBool.constants vNameNat.mkRec =
      some ⟨1, vNatDecl.recTypeExpr 0 (vNatDecl.types[0]'(by decide))⟩ ∧
    envBool.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩ ∧
    envBool.constants vNameBoolFalse = some ⟨0, .const vNameBool []⟩ ∧
    envBool.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩ ∧
    envBool.constants vNameBool.mkRec =
      some ⟨1, vBoolDecl.recTypeExpr 0 (vBoolDecl.types[0]'(by decide))⟩ := by
  have hle : envNat.LE envBool := VInductDecl.le_addInduct vBoolDecl_wf
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := envNat_consts_lookup_wt
  have hB := addInduct_const_lookup vBoolDecl_wf
  exact ⟨hle.1 _ _ h1, hle.1 _ _ h2, hle.1 _ _ h3, hle.1 _ _ h4, hle.1 _ _ h5, hle.1 _ _ h6,
    hle.1 _ _ h7, hle.1 _ _ h8, hle.1 _ _ h9, hle.1 _ _ h10, hle.1 _ _ h11,
    hB.1 0 (by decide), hB.2.1 0 (by decide) 0 (by decide),
    hB.2.1 0 (by decide) 1 (by decide), hB.2.2 0 (by decide)⟩

theorem envBool_not_natOp_w {s : String}
    (hs : s ≠ "zero" ∧ s ≠ "succ" ∧ s ≠ "rec") :
    envBool.constants (VName.mkStr2 "Nat" s) = none := by
  have hNm : VName.mkStr2 "Nat" s ∉ vBoolDecl.allDeclaredNames := by
    intro hm
    simp only [VInductDecl.allDeclaredNames, vBoolDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h
    · exact vName_ne_of_root_w (ra := "Nat") (rb := "Bool") rfl rfl (by decide) h
    · exact vName_ne_of_root_w (ra := "Nat") (rb := "Bool") rfl rfl (by decide) h
    · exact vName_ne_of_root_w (ra := "Nat") (rb := "Bool") rfl rfl (by decide) h
    · exact vName_ne_of_root_w (ra := "Nat") (rb := "Bool") rfl rfl (by decide) h
  rw [envBool, addInduct_lookup_old hNm]
  exact envNat_natOp_none_wt hs

theorem natOps_of_no_ops_w {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hNoOp : ∀ s : String, s ≠ "zero" ∧ s ≠ "succ" ∧ s ≠ "rec" →
      env.constants (VName.mkStr2 "Nat" s) = none) :
    NatOpsEnvSoundCastB InBound bud env oc := by
  have hne : ∀ (s : String), env.constants (VName.mkStr2 "Nat" s) ≠ none →
      s ≠ "zero" → s ≠ "succ" → s ≠ "rec" → False := fun s hc h1 h2 h3 =>
    hc (hNoOp s ⟨h1, h2, h3⟩)
  refine ⟨fun {op fnm} _ _ hM hc _ => False.elim ?_, fun {op fnm} _ _ hM hc _ => False.elim ?_⟩
  · rcases hM with hM | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · unfold LkNatBinOpMatch at hM
      rcases hM with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
        ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact hne _ (by simpa [lkNameToVName_lkStrName2] using hc) (by decide) (by decide) (by decide)
    · exact hne "pow" (by simpa [lkNameToVName_lkStrName2] using hc)
        (by decide) (by decide) (by decide)
    · exact hne "shiftLeft" (by simpa [lkNameToVName_lkStrName2] using hc)
        (by decide) (by decide) (by decide)
  · unfold LkNatPredMatch at hM
    rcases hM with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    exact hne _ (by simpa [lkNameToVName_lkStrName2] using hc) (by decide) (by decide) (by decide)

theorem trExprS_lkEqInd_w (env : Spec.VEnv) (lkenv : LkEnv) :
    TrExprS env lkenv [lkStrName1 "u"] .empty lkEqIndValW.toConstantVal.type vEqType := by
  refine .forallE (.sort (by simp [lkLevelToVLevel, lkLookupParamIdx]))
    (.forallE (.bvar rfl) (.forallE (.bvar rfl) (.sort rfl)))

theorem trExprS_lkEqRefl_w (env : Spec.VEnv) (lkenv : LkEnv) :
    TrExprS env lkenv [lkStrName1 "u"] .empty lkEqReflValW.toConstantVal.type vEqReflType := by
  refine .forallE (.sort (by simp [lkLevelToVLevel, lkLookupParamIdx]))
    (.forallE (.bvar rfl)
      (.app (.app (.app (.const (by simp [lkLevelsToVLevels, lkLevelToVLevel, lkLookupParamIdx]))
        (.bvar rfl)) (.bvar rfl)) (.bvar rfl)))

theorem trExprS_lkEqRec_w (env : Spec.VEnv) (lkenv : LkEnv) :
    TrExprS env lkenv [lkStrName1 "u1", lkStrName1 "u"] .empty lkEqRecValW.toConstantVal.type
      (vEqDecl.recTypeExpr 0 (vEqDecl.types[0]'(by decide))) := by
  have hu1 : lkLevelToVLevel [lkStrName1 "u1", lkStrName1 "u"] (.param (lkStrName1 "u1")) =
      some (.param 0) := by simp [lkLevelToVLevel, lkLookupParamIdx]
  have hu : lkLevelToVLevel [lkStrName1 "u1", lkStrName1 "u"] (.param (lkStrName1 "u")) =
      some (.param 1) := by
    have hne : (lkStrName1 "u1" == lkStrName1 "u") = false :=
      lkName_eq_false_w (VName.mkStr1_ne_of_ne (by decide : "u1" ≠ "u"))
    simp [lkLevelToVLevel, lkLookupParamIdx, hne]
  have hus : lkLevelsToVLevels [lkStrName1 "u1", lkStrName1 "u"] [.param (lkStrName1 "u")] =
      some [.param 1] := by simp [lkLevelsToVLevels, hu]
  exact .forallE (.sort hu) (.forallE (.bvar rfl)
    (.forallE (.forallE (.bvar rfl) (.forallE (.app (.app (.app (.const hus) (.bvar rfl))
        (.bvar rfl)) (.bvar rfl)) (.sort hu1)))
      (.forallE (.app (.app (.bvar rfl) (.bvar rfl))
          (.app (.app (.const hus) (.bvar rfl)) (.bvar rfl)))
        (.forallE (.bvar rfl) (.forallE (.app (.app (.app (.const hus) (.bvar rfl))
          (.bvar rfl)) (.bvar rfl)) (.app (.app (.bvar rfl) (.bvar rfl)) (.bvar rfl)))))))

theorem trExprS_lkEqRecRule_w (env : Spec.VEnv) (lkenv : LkEnv) :
    let vC := (vEqDecl.types[0]'(by decide)).ctors[0]'(by decide)
    TrExprS env lkenv [lkStrName1 "u1", lkStrName1 "u"] .empty
      (lkEqRecValW.rules[0]'(by decide)).rhs
      (vEqDecl.mkRecRule (vEqDecl.minorIdxOf 0 0) vC).rhs := by
  have hu1 : lkLevelToVLevel [lkStrName1 "u1", lkStrName1 "u"] (.param (lkStrName1 "u1")) =
      some (.param 0) := by simp [lkLevelToVLevel, lkLookupParamIdx]
  have hu : lkLevelToVLevel [lkStrName1 "u1", lkStrName1 "u"] (.param (lkStrName1 "u")) =
      some (.param 1) := by
    have hne : (lkStrName1 "u1" == lkStrName1 "u") = false :=
      lkName_eq_false_w (VName.mkStr1_ne_of_ne (by decide : "u1" ≠ "u"))
    simp [lkLevelToVLevel, lkLookupParamIdx, hne]
  have hus : lkLevelsToVLevels [lkStrName1 "u1", lkStrName1 "u"] [.param (lkStrName1 "u")] =
      some [.param 1] := by simp [lkLevelsToVLevels, hu]
  exact .lam (.sort hu) (.lam (.bvar rfl)
    (.lam (.forallE (.bvar rfl) (.forallE (.app (.app (.app (.const hus) (.bvar rfl))
        (.bvar rfl)) (.bvar rfl)) (.sort hu1)))
      (.lam (.app (.app (.bvar rfl) (.bvar rfl))
          (.app (.app (.const hus) (.bvar rfl)) (.bvar rfl)))
        (.bvar rfl))))

theorem trExprS_lkNatRec_w (env : Spec.VEnv) (lkenv : LkEnv) :
    TrExprS env lkenv [lkStrName1 "u"] .empty lkNatRecValW.toConstantVal.type
      (vNatDecl.recTypeExpr 0 (vNatDecl.types[0]'(by decide))) := by
  have hu : lkLevelToVLevel [lkStrName1 "u"] (.param (lkStrName1 "u")) = some (.param 0) := by
    simp [lkLevelToVLevel, lkLookupParamIdx]
  have hRecTy : vNatDecl.recTypeExpr 0 (vNatDecl.types[0]'(by decide)) =
      .forallE (.forallE (.const vNameNat []) (.sort (.param 0)))
        (.forallE (.app (.bvar 0) (.const vNameNatZero []))
          (.forallE (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
            (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
            (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0))))) := by
    have h := vEq_nat_recTypes_wt.2.1
    simpa [VExpr.instL, VLevel.inst] using h
  rw [hRecTy]
  exact .forallE (.forallE (.const rfl) (.sort hu))
    (.forallE (.app (.bvar rfl) (.const rfl))
      (.forallE (.forallE (.const rfl) (.forallE (.app (.bvar rfl) (.bvar rfl))
        (.app (.bvar rfl) (.app (.const rfl) (.bvar rfl)))))
        (.forallE (.const rfl) (.app (.bvar rfl) (.bvar rfl)))))

theorem trExprS_lkNatRecRules_w (env : Spec.VEnv) (lkenv : LkEnv) :
    let it := vNatDecl.types[0]'(by decide)
    TrExprS env lkenv [lkStrName1 "u"] .empty (lkNatRecValW.rules[0]'(by decide)).rhs
      (vNatDecl.mkRecRule (vNatDecl.minorIdxOf 0 0) (it.ctors[0]'(by decide))).rhs ∧
    TrExprS env lkenv [lkStrName1 "u"] .empty (lkNatRecValW.rules[1]'(by decide)).rhs
      (vNatDecl.mkRecRule (vNatDecl.minorIdxOf 0 1) (it.ctors[1]'(by decide))).rhs := by
  have hu : lkLevelToVLevel [lkStrName1 "u"] (.param (lkStrName1 "u")) = some (.param 0) := by
    simp [lkLevelToVLevel, lkLookupParamIdx]
  have hus : lkLevelsToVLevels [lkStrName1 "u"] [.param (lkStrName1 "u")] = some [.param 0] := by
    simp [lkLevelsToVLevels, hu]
  have hR0 : (vNatDecl.mkRecRule (vNatDecl.minorIdxOf 0 0)
      ((vNatDecl.types[0]'(by decide)).ctors[0]'(by decide))).rhs =
      .lam (.forallE (.const vNameNat []) (.sort (.param 0)))
        (.lam (.app (.bvar 0) (.const vNameNatZero []))
          (.lam (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
            (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))))) (.bvar 1))) := by
    simp [vNatDecl, VInductDecl.mkRecRule, VInductDecl.minorIdxOf, VInductDecl.recUvars,
      VInductDecl.mkRecCall, VInductDecl.elimLevel, VInductDecl.motiveTele, VInductDecl.motiveBase,
      VInductDecl.minorTele, VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.minorBase,
      VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc,
      VInductDecl.parseRecField, VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp,
      VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, VInductDecl.indNames,
      VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams,
      VInductDecl.ihBase, VExpr.hasConst, VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc,
      VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL, VLevel.params]
  have hR1 : (vNatDecl.mkRecRule (vNatDecl.minorIdxOf 0 1)
      ((vNatDecl.types[0]'(by decide)).ctors[1]'(by decide))).rhs =
      .lam (.forallE (.const vNameNat []) (.sort (.param 0)))
        (.lam (.app (.bvar 0) (.const vNameNatZero []))
          (.lam (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
            (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
            (.lam (.const vNameNat [])
              (.app (.app (.bvar 1) (.bvar 0))
                (VExpr.apps (.const vNameNat.mkRec [.param 0])
                  [.bvar 3, .bvar 2, .bvar 1, .bvar 0]))))) := by
    simp [vNatDecl, VInductDecl.mkRecRule, VInductDecl.minorIdxOf, VInductDecl.recUvars,
      VInductDecl.mkRecCall, VInductDecl.elimLevel, VInductDecl.motiveTele, VInductDecl.motiveBase,
      VInductDecl.minorTele, VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.minorBase,
      VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc,
      VInductDecl.parseRecField, VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp,
      VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, VInductDecl.indNames,
      VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams,
      VInductDecl.ihBase, VExpr.hasConst, VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc,
      VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL, VLevel.params]
  refine ⟨?_, ?_⟩
  · rw [hR0]
    exact .lam (.forallE (.const rfl) (.sort hu))
      (.lam (.app (.bvar rfl) (.const rfl))
        (.lam (.forallE (.const rfl) (.forallE (.app (.bvar rfl) (.bvar rfl))
          (.app (.bvar rfl) (.app (.const rfl) (.bvar rfl))))) (.bvar rfl)))
  · rw [hR1]
    exact .lam (.forallE (.const rfl) (.sort hu))
      (.lam (.app (.bvar rfl) (.const rfl))
        (.lam (.forallE (.const rfl) (.forallE (.app (.bvar rfl) (.bvar rfl))
          (.app (.bvar rfl) (.app (.const rfl) (.bvar rfl)))))
          (.lam (.const rfl)
            (.app (.app (.bvar rfl) (.bvar rfl))
              (.app (.app (.app (.app (.const hus) (.bvar rfl)) (.bvar rfl)) (.bvar rfl))
                (.bvar rfl))))))

theorem trExprS_lkBoolRec_w (env : Spec.VEnv) (lkenv : LkEnv) :
    TrExprS env lkenv [lkNmU] .empty lkBoolRecValW.toConstantVal.type
      (vBoolDecl.recTypeExpr 0 (vBoolDecl.types[0]'(by decide))) ∧
    TrExprS env lkenv [lkNmU] .empty (lkBoolRecValW.rules[0]'(by decide)).rhs
      (vBoolDecl.mkRecRule (vBoolDecl.minorIdxOf 0 0)
        ((vBoolDecl.types[0]'(by decide)).ctors[0]'(by decide))).rhs ∧
    TrExprS env lkenv [lkNmU] .empty (lkBoolRecValW.rules[1]'(by decide)).rhs
      (vBoolDecl.mkRecRule (vBoolDecl.minorIdxOf 0 1)
        ((vBoolDecl.types[0]'(by decide)).ctors[1]'(by decide))).rhs := by
  have hu : lkLevelToVLevel [lkNmU] (.param lkNmU) = some (.param 0) := by
    simp [lkLevelToVLevel, lkLookupParamIdx]
  exact ⟨.forallE (.forallE (.const rfl) (.sort hu))
      (.forallE (.app (.bvar rfl) (.const rfl))
        (.forallE (.app (.bvar rfl) (.const rfl))
          (.forallE (.const rfl) (.app (.bvar rfl) (.bvar rfl))))),
    .lam (.forallE (.const rfl) (.sort hu))
      (.lam (.app (.bvar rfl) (.const rfl)) (.lam (.app (.bvar rfl) (.const rfl)) (.bvar rfl))),
    .lam (.forallE (.const rfl) (.sort hu))
      (.lam (.app (.bvar rfl) (.const rfl)) (.lam (.app (.bvar rfl) (.const rfl)) (.bvar rfl)))⟩

private theorem addIndTypes_le_addInduct_w {env : Spec.VEnv} {decl : VInductDecl}
    (hwf : decl.WF env) : (decl.addIndTypes env).LE (decl.addInduct env) := by
  refine ⟨fun nm ci hc => ?_, fun df hd => ?_⟩
  · by_cases hmem : nm ∈ decl.indNames
    · obtain ⟨d, hd, hnmEq⟩ : ∃ (d : Nat) (hd : d < decl.types.length),
          (decl.types[d]'hd).name = nm := by
        obtain ⟨it, hit, hEq⟩ := List.mem_map.mp hmem
        obtain ⟨d, hd, rfl⟩ := List.getElem_of_mem hit
        exact ⟨d, hd, hEq⟩
      have h1 := addIndTypes_lookup_getElem hwf hd
      rw [hnmEq] at h1; rw [h1] at hc; injection hc with hci; subst hci
      have h2 := (addInduct_const_lookup hwf).1 d hd
      rwa [hnmEq] at h2
    · have hcOld : env.constants nm = some ci := by
        have hgo : ∀ (ts : List VInductType) (e : Spec.VEnv),
            nm ∉ ts.map VInductType.name →
            (ts.foldl (fun e it => e.addConstRaw it.name ⟨decl.uvars, decl.indTypeExpr it⟩)
              e).constants nm = e.constants nm := by
          intro ts; induction ts with
          | nil => intro _ _; rfl
          | cons t rs ih =>
            intro e hnm; simp only [List.map_cons, List.mem_cons, not_or] at hnm
            rw [List.foldl_cons, ih _ hnm.2]
            simp [Spec.VEnv.addConstRaw, hnm.1]
        rw [VInductDecl.addIndTypes, hgo _ _ hmem] at hc; exact hc
      exact (VInductDecl.le_addInduct hwf).1 nm ci hcOld
  · have hgo : ∀ (ts : List VInductType) (e : Spec.VEnv),
        (ts.foldl (fun e it => e.addConstRaw it.name ⟨decl.uvars, decl.indTypeExpr it⟩) e).defeqs =
        e.defeqs := by
      intro ts; induction ts with | nil => intro _; rfl | cons _ _ ih => intro e; exact ih _
    rw [VInductDecl.addIndTypes, hgo] at hd
    exact (VInductDecl.le_addInduct hwf).2 df hd

theorem lkenvW1_addInduct_w :
    AddInduct {} Spec.VEnv.empty [lkStrName1 "u"] 2
      [{ name := lkStrName1 "Eq", type := lkEqIndValW.toConstantVal.type
       , ctors := [{ name := lkStrName2 "Eq" "refl", type := lkEqReflValW.toConstantVal.type }] }]
      false lkenvW1 envEq ∧
    AddInductDomainClosed {} lkenvW1
      [{ name := lkStrName1 "Eq", type := lkEqIndValW.toConstantVal.type
       , ctors := [{ name := lkStrName2 "Eq" "refl"
                   , type := lkEqReflValW.toConstantVal.type }] }] := by
  have hnd1 : ([lkStrName1 "u"] : List LkName).Nodup := by simp [List.Nodup]
  have hnd2 : ([lkStrName1 "u1", lkStrName1 "u"] : List LkName).Nodup := by
    simp only [List.Nodup, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, List.Pairwise.nil, and_true]
    exact ⟨fun h => VName.mkStr1_ne_of_ne (by decide : "u1" ≠ "u")
      (by simpa [lkNameToVName_lkStrName1] using congrArg lkNameToVName h), fun _ h => h.elim⟩
  have hIBt : InBoundWf (fun _ => True) := ⟨trivial, trivial, fun _ _ => trivial⟩
  have hEqLk := addInduct_const_lookup vEqDecl_wf
  have hE1 : envEq.constants vNameEq = some ⟨1, vEqType⟩ := hEqLk.1 0 (by decide)
  have hE2 : envEq.constants vNameEqRefl = some ⟨1, vEqReflType⟩ :=
    hEqLk.2.1 0 (by decide) 0 (by decide)
  have hE3 : envEq.constants vNameEq.mkRec =
      some ⟨2, vEqDecl.recTypeExpr 0 (vEqDecl.types[0]'(by decide))⟩ := hEqLk.2.2 0 (by decide)
  obtain ⟨_, _, hIRt, _, _⟩ :=
    vEqDecl_syn (InBound := fun _ => True) (bud := VBudget.top) hIBt
      (hEqLk.1 0 (by decide)) (hEqLk.2.1 0 (by decide) 0 (by decide)) (hEqLk.2.2 0 (by decide))
      (uE := 0) (u := 0) trivial trivial trivial trivial trivial
  have hEqTy : ∃ u, Spec.VEnv.empty.HasType 1 [] vEqType (.sort u) :=
    ⟨_, .forallEDF (.sortDF (l1 := .param 0) (l2 := .param 0) Nat.zero_lt_one Nat.zero_lt_one
        (fun _ => rfl))
      (.forallEDF (.bvar .zero) (.forallEDF (.bvar (.succ .zero))
        (.sortDF (l1 := .zero) (l2 := .zero) trivial trivial (fun _ => rfl))))⟩
  have hEqReflTy : ∃ u,
      (vEqDecl.addIndTypes Spec.VEnv.empty).HasType 1 [] vEqReflType (.sort u) := by
    have hE := addIndTypes_lookup_getElem (d := 0) vEqDecl_wf (by decide)
    exact ⟨_, .forallEDF (.sortDF (l1 := .param 0) (l2 := .param 0) Nat.zero_lt_one Nat.zero_lt_one
        (fun _ => rfl))
      (.forallEDF (.bvar .zero)
        (.appDF (.appDF (.appDF (.constDF hE rfl rfl
            (fun l hl => by simp at hl; subst hl; exact Nat.zero_lt_one)
            (fun l hl => by simp at hl; subst hl; exact Nat.zero_lt_one)
            (VLevel.listEquiv_refl _)) (.bvar (.succ .zero))) (.bvar .zero)) (.bvar .zero)))⟩
  have hEqRecTy : ∃ u, envEq.HasType 2 []
      (vEqDecl.recTypeExpr 0 (vEqDecl.types[0]'(by decide))) (.sort u) := by
    have hEqC : ∀ Γ, envEq.HasType 2 Γ (.const vNameEq [.param 1])
        (.forallE (.sort (.param 1)) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) :=
      fun Γ => .constDF (hEqLk.1 0 (by decide)) rfl rfl
        (fun l hl => by simp at hl; subst hl; exact Nat.lt_succ_self 1)
        (fun l hl => by simp at hl; subst hl; exact Nat.lt_succ_self 1) (VLevel.listEquiv_refl _)
    have hEqRC : ∀ Γ, envEq.HasType 2 Γ (.const vNameEqRefl [.param 1])
        (.forallE (.sort (.param 1)) (.forallE (.bvar 0)
          (VExpr.apps (.const vNameEq [.param 1]) [.bvar 1, .bvar 0, .bvar 0]))) :=
      fun Γ => .constDF (hEqLk.2.1 0 (by decide) 0 (by decide)) rfl rfl
        (fun l hl => by simp at hl; subst hl; exact Nat.lt_succ_self 1)
        (fun l hl => by simp at hl; subst hl; exact Nat.lt_succ_self 1) (VLevel.listEquiv_refl _)
    have hReflM : ∀ Γ, envEq.HasType 2 Γ (.bvar 2) (.sort (.param 1)) →
        envEq.HasType 2 Γ (.bvar 1) (.bvar 2) →
        envEq.HasType 2 Γ (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1])
          (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 1]) := fun Γ h2 h1 =>
      .appDF (.appDF (hEqRC Γ) h2) h1
    refine ⟨_, .forallEDF (.sortDF (l1 := .param 1) (l2 := .param 1) (Nat.lt_succ_self 1)
        (Nat.lt_succ_self 1) (fun _ => rfl))
      (.forallEDF (.bvar .zero) (.forallEDF
        (.forallEDF (.bvar (.succ .zero)) (.forallEDF
          (.appDF (.appDF (.appDF (hEqC _) (.bvar (.succ (.succ .zero)))) (.bvar (.succ .zero)))
            (.bvar .zero))
          (.sortDF (l1 := .param 0) (l2 := .param 0) Nat.zero_lt_two Nat.zero_lt_two
            (fun _ => rfl))))
        (.forallEDF
          (.appDF (B := .sort (.param 0))
            (.appDF (A := .bvar 2)
              (B := .forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 3, .bvar 2, .bvar 0])
                (.sort (.param 0))) (.bvar .zero) (.bvar (.succ .zero)))
            (hReflM _ (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero))))
          (.forallEDF (.bvar (.succ (.succ (.succ .zero))))
            (.forallEDF
              (.appDF (.appDF (.appDF (hEqC _) (.bvar (.succ (.succ (.succ (.succ .zero))))))
                (.bvar (.succ (.succ (.succ .zero))))) (.bvar .zero))
              (.appDF (B := .sort (.param 0))
                (.appDF (A := .bvar 5)
                  (B := .forallE (VExpr.apps (.const vNameEq [.param 1])
                    [.bvar 6, .bvar 5, .bvar 0]) (.sort (.param 0)))
                  (.bvar (.succ (.succ (.succ .zero)))) (.bvar (.succ .zero)))
                (.bvar .zero)))))))⟩
  have h1ne2 : (lkStrName2 "Eq" "rec" == lkStrName2 "Eq" "refl") = false :=
    lkName_eq_false_w (VName.mkStr2_ne_of_snd_ne (by decide))
  have h1ne3 : (lkStrName2 "Eq" "rec" == lkStrName1 "Eq") = false :=
    lkName_eq_false_w (VName.mkStr2_ne_mkStr1 "Eq" "rec" "Eq")
  have h2ne3 : (lkStrName2 "Eq" "refl" == lkStrName1 "Eq") = false :=
    lkName_eq_false_w (VName.mkStr2_ne_mkStr1 "Eq" "refl" "Eq")
  obtain ⟨uEq, hEqTy'⟩ := hEqTy
  obtain ⟨uEqR, hEqReflTy'⟩ := hEqReflTy
  refine ⟨⟨rfl, hnd1, vEqDecl, rfl, rfl, rfl, .induct vEqDecl_wf, rfl, rfl,
    (fun _ _ h => by cases h), fun d lkIt vIt hd1 hd2 => ?_⟩, fun nm ci hf => ?_⟩
  · cases d with
    | succ _ => simp at hd1
    | zero =>
      dsimp only [vEqDecl] at hd2
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hd1 hd2; subst hd1; subst hd2
      refine ⟨rfl, rfl, ⟨vEqType, uEq, trExprS_lkEqInd_w _ _, hEqTy'⟩,
        ⟨lkEqIndValW, by simp [lkenvW1, LkEnv.find?, h1ne3, h2ne3], rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, hnd1, rfl, trExprS_lkEqInd_w _ _, ⟨uEq, hEqTy'.mono_env
            (VInductDecl.le_addInduct vEqDecl_wf)⟩⟩,
        fun ci lkC vC hc1 hc2 => ?_,
        ⟨lkEqRecValW, by
            have hnm : vNameToLkName vNameEq.mkRec = lkStrName2 "Eq" "rec" := rfl
            dsimp only; rw [hnm]; simp [lkenvW1, LkEnv.find?],
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun ci lkR lkC vC hr hc1 hc2 => ?_,
          hnd2, rfl, trExprS_lkEqRec_w _ _, hEqRecTy⟩⟩
      · cases ci with
        | succ _ => simp at hc1
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hc1 hc2; subst hc1; subst hc2
          exact ⟨rfl, ⟨vEqReflType, uEqR, trExprS_lkEqRefl_w _ _, hEqReflTy'⟩,
            ⟨lkEqReflValW, by simp [lkenvW1, LkEnv.find?, h1ne2], rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, hnd1, rfl, trExprS_lkEqRefl_w _ _,
              ⟨uEqR, hEqReflTy'.mono_env (addIndTypes_le_addInduct_w vEqDecl_wf)⟩⟩⟩
      · cases ci with
        | succ _ => dsimp only [lkEqRecValW] at hr; simp at hr
        | zero =>
          dsimp only [lkEqRecValW] at hr
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hr hc1 hc2
          subst hr; subst hc1; subst hc2
          have hTyR : ∃ t, envEq.HasType 2 []
              (vEqDecl.mkRecRule 0
                ((vEqDecl.types[0]'(by decide)).ctors[0]'(by decide))).rhs t :=
            ⟨_, .lamDF (.sortDF (Nat.lt_succ_self 1) (Nat.lt_succ_self 1) (fun _ => rfl))
              hIRt.to_13⟩
          obtain ⟨tR, htR⟩ := hTyR
          exact ⟨rfl, rfl, _, tR, trExprS_lkEqRecRule_w _ _, htR⟩
  · unfold lkenvW1 LkEnv.find? at hf
    by_cases c1 : lkStrName2 "Eq" "rec" = nm
    · subst c1; simp at hf; subst hf
      exact Or.inr ⟨0, _, rfl, Or.inr (Or.inr ⟨rfl, lkEqRecValW, rfl⟩)⟩
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr c1] at hf
    by_cases c2 : lkStrName2 "Eq" "refl" = nm
    · subst c2; simp at hf; subst hf
      exact Or.inr ⟨0, _, rfl, Or.inr (Or.inl ⟨0, _, rfl, rfl, lkEqReflValW, rfl⟩)⟩
    simp only [beq_eq_false_iff_ne.mpr c2] at hf
    by_cases c3 : lkStrName1 "Eq" = nm
    · subst c3; simp at hf; subst hf
      exact Or.inr ⟨0, _, rfl, Or.inl ⟨rfl, lkEqIndValW, rfl⟩⟩
    simp only [beq_eq_false_iff_ne.mpr c3, List.find?_nil, Option.map_none] at hf; cases hf

theorem lkenvW3_addInduct_w :
    AddInduct lkenvW2 envQuot [] 0
      [{ name := lkStrName1 "Nat", type := lkNatIndValW.toConstantVal.type
       , ctors := [{ name := lkStrName2 "Nat" "zero", type := lkNatZeroValW.toConstantVal.type }
                 , { name := lkStrName2 "Nat" "succ", type := lkNatSuccValW.toConstantVal.type }] }]
      false lkenvW3 envNat ∧
    AddInductDomainClosed lkenvW2 lkenvW3
      [{ name := lkStrName1 "Nat", type := lkNatIndValW.toConstantVal.type
       , ctors := [{ name := lkStrName2 "Nat" "zero", type := lkNatZeroValW.toConstantVal.type }
                 , { name := lkStrName2 "Nat" "succ"
                   , type := lkNatSuccValW.toConstantVal.type }] }] := by
  have hnd1 : ([lkStrName1 "u"] : List LkName).Nodup := by simp [List.Nodup]
  have hNatLk := addInduct_const_lookup vNatDecl_wf
  have hIBt : InBoundWf (fun _ => True) := ⟨trivial, trivial, fun _ _ => trivial⟩
  obtain ⟨hDmT, _, h0Rt, _, h1Rt⟩ :=
    vNatDecl_syn (InBound := fun _ => True) (bud := VBudget.top) hIBt
      (hNatLk.1 0 (by decide)) (hNatLk.2.1 0 (by decide) 0 (by decide))
      (hNatLk.2.1 0 (by decide) 1 (by decide)) (hNatLk.2.2 0 (by decide))
      ⟨trivial, trivial, trivial⟩ (uE := 0) trivial trivial
  have hNatTy : envQuot.HasType 0 [] (.sort (.succ .zero)) (.sort (.succ (.succ .zero))) :=
    .sortDF trivial trivial (fun _ => rfl)
  have hNatIndC : ∀ (e0 : Spec.VEnv) (Γ : List VExpr) (U : Nat),
      e0.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ →
      e0.HasType U Γ (.const vNameNat []) (.sort (.succ .zero)) := fun e0 Γ U hN =>
    .constDF hN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
  have hIndN : (vNatDecl.addIndTypes envQuot).constants vNameNat =
      some ⟨0, .sort (.succ .zero)⟩ := by
    simpa [vNatDecl, VInductDecl.indTypeExpr, VExpr.foralls] using
      addIndTypes_lookup_getElem (d := 0) vNatDecl_wf (by decide)
  have hZeroTy : (vNatDecl.addIndTypes envQuot).HasType 0 [] (.const vNameNat [])
      (.sort (.succ .zero)) := hNatIndC _ [] 0 hIndN
  have hSuccTy : (vNatDecl.addIndTypes envQuot).HasType 0 []
      (.forallE (.const vNameNat []) (.const vNameNat []))
      (.sort (.imax (.succ .zero) (.succ .zero))) :=
    .forallEDF (hNatIndC _ _ 0 hIndN) (hNatIndC _ _ 0 hIndN)
  have hRecTy : envNat.HasType 1 [] (vNatDecl.recTypeExpr 0 (vNatDecl.types[0]'(by decide)))
      (.sort (.imax (.imax (.succ .zero) (.succ (.param 0)))
        (.imax (.param 0) (.imax (.imax (.succ .zero) (.imax (.param 0) (.param 0)))
          (.imax (.succ .zero) (.param 0)))))) := by
    have hEq := vEq_nat_recTypes_wt.2.1
    have hEq' : vNatDecl.recTypeExpr 0 (vNatDecl.types[0]'(by decide)) =
        .forallE (.forallE (.const vNameNat []) (.sort (.param 0)))
          (.forallE (.app (.bvar 0) (.const vNameNatZero []))
            (.forallE (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
              (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
              (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0))))) := by
      simpa [VExpr.instL, VLevel.inst] using hEq
    rw [hEq']
    have hZT : ∀ Γ, envNat.HasType 1 Γ (.const vNameNatZero []) (.const vNameNat []) := fun Γ =>
      .constDF (hNatLk.2.1 0 (by decide) 0 (by decide)) rfl rfl (fun _ h => nomatch h)
        (fun _ h => nomatch h) .nil
    have hST : ∀ Γ, envNat.HasType 1 Γ (.const vNameNatSucc [])
        (.forallE (.const vNameNat []) (.const vNameNat [])) := fun Γ =>
      .constDF (hNatLk.2.1 0 (by decide) 1 (by decide)) rfl rfl (fun _ h => nomatch h)
        (fun _ h => nomatch h) .nil
    refine .forallEDF hDmT.to_13 (.forallEDF
      (.appDF (A := .const vNameNat []) (B := .sort (.param 0)) (.bvar .zero) (hZT _))
      (.forallEDF
        (.forallEDF (hNatIndC _ _ 1 (hNatLk.1 0 (by decide)))
          (.forallEDF
            (.appDF (A := .const vNameNat []) (B := .sort (.param 0))
              (.bvar (.succ (.succ .zero))) (.bvar .zero))
            (.appDF (A := .const vNameNat []) (B := .sort (.param 0))
              (.bvar (.succ (.succ (.succ .zero)))) (.appDF (hST _) (.bvar (.succ .zero))))))
        (.forallEDF (hNatIndC _ _ 1 (hNatLk.1 0 (by decide)))
          (.appDF (A := .const vNameNat []) (B := .sort (.param 0))
            (.bvar (.succ (.succ (.succ .zero)))) (.bvar .zero)))))
  have hNeNat : ∀ nm, lkenvW2.find? nm ≠ none →
      (lkStrName2 "Nat" "rec" == nm) = false ∧ (lkStrName2 "Nat" "succ" == nm) = false ∧
      (lkStrName2 "Nat" "zero" == nm) = false ∧ (lkStrName1 "Nat" == nm) = false := by
    intro nm hne
    have hRoot : vNameRoot (lkNameToVName nm) = some "Eq".toUTF8.toList ∨
        vNameRoot (lkNameToVName nm) = some "Quot".toUTF8.toList := by
      unfold lkenvW2 lkenvW1 LkEnv.find? at hne
      simp only [List.find?_cons, List.find?_nil] at hne
      split at hne; · rename_i h; rw [beq_iff_eq] at h; subst h; exact Or.inr rfl
      split at hne; · rename_i h; rw [beq_iff_eq] at h; subst h; exact Or.inr rfl
      split at hne; · rename_i h; rw [beq_iff_eq] at h; subst h; exact Or.inr rfl
      split at hne; · rename_i h; rw [beq_iff_eq] at h; subst h; exact Or.inr rfl
      split at hne; · rename_i h; rw [beq_iff_eq] at h; subst h; exact Or.inl rfl
      split at hne; · rename_i h; rw [beq_iff_eq] at h; subst h; exact Or.inl rfl
      split at hne; · rename_i h; rw [beq_iff_eq] at h; subst h; exact Or.inl rfl
      exact False.elim (hne rfl)
    have hNR : ∀ k, vNameRoot (lkNameToVName k) = some "Nat".toUTF8.toList → (k == nm) = false :=
      fun k hk => lkName_eq_false_w fun heq => by
        rw [heq] at hk; rcases hRoot with hr | hr <;> rw [hr] at hk <;> injection hk with hs
        · exact (by decide : "Eq" ≠ "Nat") (String.toUTF8_toList_inj hs)
        · exact (by decide : "Quot" ≠ "Nat") (String.toUTF8_toList_inj hs)
    exact ⟨hNR _ rfl, hNR _ rfl, hNR _ rfl, hNR _ rfl⟩
  have hR_S : (lkStrName2 "Nat" "rec" == lkStrName2 "Nat" "succ") = false :=
    lkName_eq_false_w (VName.mkStr2_ne_of_snd_ne (by decide))
  have hR_Z : (lkStrName2 "Nat" "rec" == lkStrName2 "Nat" "zero") = false :=
    lkName_eq_false_w (VName.mkStr2_ne_of_snd_ne (by decide))
  have hR_N : (lkStrName2 "Nat" "rec" == lkStrName1 "Nat") = false :=
    lkName_eq_false_w (VName.mkStr2_ne_mkStr1 "Nat" "rec" "Nat")
  have hS_Z : (lkStrName2 "Nat" "succ" == lkStrName2 "Nat" "zero") = false :=
    lkName_eq_false_w (VName.mkStr2_ne_of_snd_ne (by decide))
  have hS_N : (lkStrName2 "Nat" "succ" == lkStrName1 "Nat") = false :=
    lkName_eq_false_w (VName.mkStr2_ne_mkStr1 "Nat" "succ" "Nat")
  have hZ_N : (lkStrName2 "Nat" "zero" == lkStrName1 "Nat") = false :=
    lkName_eq_false_w (VName.mkStr2_ne_mkStr1 "Nat" "zero" "Nat")
  refine ⟨⟨rfl, .nil, vNatDecl, rfl, rfl, rfl, .induct vNatDecl_wf, rfl, rfl,
    fun nm ci hf => by
      obtain ⟨h1, h2, h3, h4⟩ := hNeNat nm (by simp [hf])
      unfold lkenvW3 LkEnv.find?; simp only [List.find?_cons, h1, h2, h3, h4]; exact hf,
    fun d lkIt vIt hd1 hd2 => ?_⟩, fun nm ci hf => ?_⟩
  · cases d with
    | succ _ => simp at hd1
    | zero =>
      dsimp only [vNatDecl] at hd2
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hd1 hd2; subst hd1; subst hd2
      refine ⟨rfl, rfl, ⟨.sort (.succ .zero), _, .sort rfl, hNatTy⟩,
        ⟨lkNatIndValW, by simp [lkenvW3, LkEnv.find?, hR_N, hS_N, hZ_N], rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, by simp [lkNatIndValW, VInductDecl.isRec, VInductDecl.hasIndOcc,
            VInductDecl.indNames, VExpr.hasConst, vNatDecl], rfl, rfl, .nil, rfl, .sort rfl,
          ⟨_, hNatTy.mono_env (VInductDecl.le_addInduct vNatDecl_wf)⟩⟩,
        fun ci lkC vC hc1 hc2 => ?_,
        ⟨lkNatRecValW, by
            have hnm : vNameToLkName vNameNat.mkRec = lkStrName2 "Nat" "rec" := rfl
            dsimp only; rw [hnm]; simp [lkenvW3, LkEnv.find?],
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun ci lkR lkC vC hr hc1 hc2 => ?_,
          hnd1, rfl, trExprS_lkNatRec_w _ _, ⟨_, hRecTy⟩⟩⟩
      · cases ci with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hc1 hc2; subst hc1; subst hc2
          exact ⟨rfl, ⟨.const vNameNat [], _, .const rfl, hZeroTy⟩,
            ⟨lkNatZeroValW, by simp [lkenvW3, LkEnv.find?, hR_Z, hS_Z], rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, .nil, rfl, .const rfl,
              ⟨_, hZeroTy.mono_env (addIndTypes_le_addInduct_w vNatDecl_wf)⟩⟩⟩
        | succ ci' =>
          cases ci' with
          | zero =>
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq] at hc1 hc2
            subst hc1; subst hc2
            exact ⟨rfl, ⟨.forallE (.const vNameNat []) (.const vNameNat []), _,
                .forallE (.const rfl) (.const rfl), hSuccTy⟩,
              ⟨lkNatSuccValW, by simp [lkenvW3, LkEnv.find?, hR_S], rfl, rfl, rfl, rfl, rfl, rfl,
                rfl, .nil, rfl, .forallE (.const rfl) (.const rfl),
                ⟨_, hSuccTy.mono_env (addIndTypes_le_addInduct_w vNatDecl_wf)⟩⟩⟩
          | succ _ => simp at hc1
      · cases ci with
        | zero =>
          dsimp only [lkNatRecValW] at hr
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hr hc1 hc2
          subst hr; subst hc1; subst hc2
          have hEqR0 : (vNatDecl.mkRecRule (vNatDecl.minorIdxOf 0 0)
              ((vNatDecl.types[0]'(by decide)).ctors[0]'(by decide))).rhs =
              .lam (.forallE (.const vNameNat []) (.sort (.param 0)))
                (.lam (.app (.bvar 0) (.const vNameNatZero []))
                  (.lam (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
                    (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))))) (.bvar 1))) := by
            simp [vNatDecl, VInductDecl.mkRecRule, VInductDecl.minorIdxOf, VInductDecl.recUvars,
              VInductDecl.mkRecCall, VInductDecl.elimLevel, VInductDecl.motiveTele,
              VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.allCtors,
              VInductDecl.allCtors.go, VInductDecl.minorBase, VInductDecl.recFieldsOf,
              VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc, VInductDecl.parseRecField,
              VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp, VInductDecl.findIndIdx,
              VInductDecl.findIndIdx.go, VInductDecl.indNames, VInductDecl.shiftRec,
              VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams,
              VInductDecl.ihBase, VExpr.hasConst, VExpr.getAppFn, VExpr.getAppArgs,
              VExpr.getAppArgsAcc, VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars,
              VExpr.liftN, VExpr.instL, VLevel.params]
          have hTyR0 : ∃ t, envNat.HasType 1 [] (vNatDecl.mkRecRule (vNatDecl.minorIdxOf 0 0)
              ((vNatDecl.types[0]'(by decide)).ctors[0]'(by decide))).rhs t := by
            rw [hEqR0]; exact ⟨_, .lamDF hDmT.to_13 h0Rt.to_13⟩
          obtain ⟨tR, htR⟩ := hTyR0
          exact ⟨rfl, rfl, _, tR, (trExprS_lkNatRecRules_w _ _).1, htR⟩
        | succ ci' =>
          cases ci' with
          | zero =>
            dsimp only [lkNatRecValW] at hr
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq] at hr hc1 hc2
            subst hr; subst hc1; subst hc2
            have hEqR1 : (vNatDecl.mkRecRule (vNatDecl.minorIdxOf 0 1)
                ((vNatDecl.types[0]'(by decide)).ctors[1]'(by decide))).rhs =
                .lam (.forallE (.const vNameNat []) (.sort (.param 0)))
                  (.lam (.app (.bvar 0) (.const vNameNatZero []))
                    (.lam (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
                      (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
                      (.lam (.const vNameNat [])
                        (.app (.app (.bvar 1) (.bvar 0))
                          (VExpr.apps (.const vNameNat.mkRec [.param 0])
                            [.bvar 3, .bvar 2, .bvar 1, .bvar 0]))))) := by
              simp [vNatDecl, VInductDecl.mkRecRule, VInductDecl.minorIdxOf, VInductDecl.recUvars,
                VInductDecl.mkRecCall, VInductDecl.elimLevel, VInductDecl.motiveTele,
                VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.allCtors,
                VInductDecl.allCtors.go, VInductDecl.minorBase, VInductDecl.recFieldsOf,
                VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc, VInductDecl.parseRecField,
                VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp, VInductDecl.findIndIdx,
                VInductDecl.findIndIdx.go, VInductDecl.indNames, VInductDecl.shiftRec,
                VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams,
                VInductDecl.ihBase, VExpr.hasConst, VExpr.getAppFn, VExpr.getAppArgs,
                VExpr.getAppArgsAcc, VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars,
                VExpr.liftN, VExpr.instL, VLevel.params]
            have hTyR1 : ∃ t, envNat.HasType 1 [] (vNatDecl.mkRecRule (vNatDecl.minorIdxOf 0 1)
                ((vNatDecl.types[0]'(by decide)).ctors[1]'(by decide))).rhs t := by
              rw [hEqR1]; exact ⟨_, .lamDF hDmT.to_13 h1Rt.to_13⟩
            obtain ⟨tR, htR⟩ := hTyR1
            exact ⟨rfl, rfl, _, tR, (trExprS_lkNatRecRules_w _ _).2, htR⟩
          | succ _ => dsimp only [lkNatRecValW] at hr; simp at hr
  · unfold lkenvW3 LkEnv.find? at hf
    by_cases c1 : lkStrName2 "Nat" "rec" = nm
    · subst c1; simp at hf; subst hf
      exact Or.inr ⟨0, _, rfl, Or.inr (Or.inr ⟨rfl, lkNatRecValW, rfl⟩)⟩
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr c1] at hf
    by_cases c2 : lkStrName2 "Nat" "succ" = nm
    · subst c2; simp at hf; subst hf
      exact Or.inr ⟨0, _, rfl, Or.inr (Or.inl ⟨1, _, rfl, rfl, lkNatSuccValW, rfl⟩)⟩
    simp only [beq_eq_false_iff_ne.mpr c2] at hf
    by_cases c3 : lkStrName2 "Nat" "zero" = nm
    · subst c3; simp at hf; subst hf
      exact Or.inr ⟨0, _, rfl, Or.inr (Or.inl ⟨0, _, rfl, rfl, lkNatZeroValW, rfl⟩)⟩
    simp only [beq_eq_false_iff_ne.mpr c3] at hf
    by_cases c4 : lkStrName1 "Nat" = nm
    · subst c4; simp at hf; subst hf
      exact Or.inr ⟨0, _, rfl, Or.inl ⟨rfl, lkNatIndValW, rfl⟩⟩
    simp only [beq_eq_false_iff_ne.mpr c4] at hf; exact Or.inl hf

theorem lkenvW4_addInduct_w :
    AddInduct lkenvW3 envNat [] 0
      [{ name := lkNmBool, type := lkBoolIndValW.toConstantVal.type
       , ctors := [{ name := lkNmBoolFalse, type := lkBoolFalseValW.toConstantVal.type }
                 , { name := lkNmBoolTrue, type := lkBoolTrueValW.toConstantVal.type }] }]
      false lkenvW4 envBool ∧
    AddInductDomainClosed lkenvW3 lkenvW4
      [{ name := lkNmBool, type := lkBoolIndValW.toConstantVal.type
       , ctors := [{ name := lkNmBoolFalse, type := lkBoolFalseValW.toConstantVal.type }
                 , { name := lkNmBoolTrue, type := lkBoolTrueValW.toConstantVal.type }] }] := by
  have hnd1 : ([lkNmU] : List LkName).Nodup := by simp [List.Nodup]
  have hBLk := addInduct_const_lookup vBoolDecl_wf
  have hIBt : InBoundWf (fun _ => True) := ⟨trivial, trivial, fun _ _ => trivial⟩
  obtain ⟨hDmT, _, h0Rt, _, h1Rt⟩ :=
    vBoolDecl_syn (InBound := fun _ => True) (bud := VBudget.top) hIBt
      (hBLk.1 0 (by decide)) (hBLk.2.1 0 (by decide) 0 (by decide))
      (hBLk.2.1 0 (by decide) 1 (by decide)) (hBLk.2.2 0 (by decide))
      ⟨trivial, trivial, trivial⟩ (uE := 0) trivial trivial
  have hBoolTy : envNat.HasType 0 [] (.sort (.succ .zero)) (.sort (.succ (.succ .zero))) :=
    .sortDF trivial trivial (fun _ => rfl)
  have hIndB : (vBoolDecl.addIndTypes envNat).constants vNameBool =
      some ⟨0, .sort (.succ .zero)⟩ := by
    simpa [vBoolDecl, VInductDecl.indTypeExpr, VExpr.foralls] using
      addIndTypes_lookup_getElem (d := 0) vBoolDecl_wf (by decide)
  have hCtorTy : (vBoolDecl.addIndTypes envNat).HasType 0 [] (.const vNameBool [])
      (.sort (.succ .zero)) :=
    .constDF hIndB rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
  have hRecTy : envBool.HasType 1 [] (vBoolDecl.recTypeExpr 0 (vBoolDecl.types[0]'(by decide)))
      (.sort (.imax (.imax (.succ .zero) (.succ (.param 0)))
        (.imax (.param 0) (.imax (.param 0) (.imax (.succ .zero) (.param 0)))))) := by
    have hBTy : ∀ Γ, envBool.HasType 1 Γ (.const vNameBool []) (.sort (.succ .zero)) := fun Γ =>
      .constDF (hBLk.1 0 (by decide)) rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
    have hFT : ∀ Γ, envBool.HasType 1 Γ (.const vNameBoolFalse []) (.const vNameBool []) :=
      fun Γ => .constDF (hBLk.2.1 0 (by decide) 0 (by decide)) rfl rfl (fun _ h => nomatch h)
        (fun _ h => nomatch h) .nil
    have hTT : ∀ Γ, envBool.HasType 1 Γ (.const vNameBoolTrue []) (.const vNameBool []) :=
      fun Γ => .constDF (hBLk.2.1 0 (by decide) 1 (by decide)) rfl rfl (fun _ h => nomatch h)
        (fun _ h => nomatch h) .nil
    exact .forallEDF hDmT.to_13
      (.forallEDF (.appDF (A := .const vNameBool []) (B := .sort (.param 0)) (.bvar .zero) (hFT _))
        (.forallEDF
          (.appDF (A := .const vNameBool []) (B := .sort (.param 0)) (.bvar (.succ .zero)) (hTT _))
          (.forallEDF (hBTy _)
            (.appDF (A := .const vNameBool []) (B := .sort (.param 0))
              (.bvar (.succ (.succ (.succ .zero)))) (.bvar .zero)))))
  have hNeBool : ∀ nm, lkenvW3.find? nm ≠ none →
      (lkNmBoolRec == nm) = false ∧ (lkNmBoolTrue == nm) = false ∧
      (lkNmBoolFalse == nm) = false ∧ (lkNmBool == nm) = false := by
    intro nm hne
    have hRoot : vNameRoot (lkNameToVName nm) = some "Eq".toUTF8.toList ∨
        vNameRoot (lkNameToVName nm) = some "Quot".toUTF8.toList ∨
        vNameRoot (lkNameToVName nm) = some "Nat".toUTF8.toList := by
      unfold lkenvW3 lkenvW2 lkenvW1 LkEnv.find? at hne
      simp only [List.find?_cons, List.find?_nil] at hne
      split at hne; · rename_i h; rw [beq_iff_eq] at h; subst h; exact Or.inr (Or.inr rfl)
      split at hne; · rename_i h; rw [beq_iff_eq] at h; subst h; exact Or.inr (Or.inr rfl)
      split at hne; · rename_i h; rw [beq_iff_eq] at h; subst h; exact Or.inr (Or.inr rfl)
      split at hne; · rename_i h; rw [beq_iff_eq] at h; subst h; exact Or.inr (Or.inr rfl)
      split at hne; · rename_i h; rw [beq_iff_eq] at h; subst h; exact Or.inr (Or.inl rfl)
      split at hne; · rename_i h; rw [beq_iff_eq] at h; subst h; exact Or.inr (Or.inl rfl)
      split at hne; · rename_i h; rw [beq_iff_eq] at h; subst h; exact Or.inr (Or.inl rfl)
      split at hne; · rename_i h; rw [beq_iff_eq] at h; subst h; exact Or.inr (Or.inl rfl)
      split at hne; · rename_i h; rw [beq_iff_eq] at h; subst h; exact Or.inl rfl
      split at hne; · rename_i h; rw [beq_iff_eq] at h; subst h; exact Or.inl rfl
      split at hne; · rename_i h; rw [beq_iff_eq] at h; subst h; exact Or.inl rfl
      exact False.elim (hne rfl)
    have hBR : ∀ k, vNameRoot (lkNameToVName k) = some "Bool".toUTF8.toList → (k == nm) = false :=
      fun k hk => lkName_eq_false_w fun heq => by
        rw [heq] at hk; rcases hRoot with hr | hr | hr <;> rw [hr] at hk <;> injection hk with hs
        · exact (by decide : "Eq" ≠ "Bool") (String.toUTF8_toList_inj hs)
        · exact (by decide : "Quot" ≠ "Bool") (String.toUTF8_toList_inj hs)
        · exact (by decide : "Nat" ≠ "Bool") (String.toUTF8_toList_inj hs)
    exact ⟨hBR _ rfl, hBR _ rfl, hBR _ rfl, hBR _ rfl⟩
  have hR_T : (lkNmBoolRec == lkNmBoolTrue) = false :=
    lkName_eq_false_w (VName.mkStr2_ne_of_snd_ne (by decide))
  have hR_F : (lkNmBoolRec == lkNmBoolFalse) = false :=
    lkName_eq_false_w (VName.mkStr2_ne_of_snd_ne (by decide))
  have hR_B : (lkNmBoolRec == lkNmBool) = false :=
    lkName_eq_false_w (VName.mkStr2_ne_mkStr1 "Bool" "rec" "Bool")
  have hT_F : (lkNmBoolTrue == lkNmBoolFalse) = false :=
    lkName_eq_false_w (VName.mkStr2_ne_of_snd_ne (by decide))
  have hT_B : (lkNmBoolTrue == lkNmBool) = false :=
    lkName_eq_false_w (VName.mkStr2_ne_mkStr1 "Bool" "true" "Bool")
  have hF_B : (lkNmBoolFalse == lkNmBool) = false :=
    lkName_eq_false_w (VName.mkStr2_ne_mkStr1 "Bool" "false" "Bool")
  refine ⟨⟨rfl, .nil, vBoolDecl, rfl, rfl, rfl, .induct vBoolDecl_wf, rfl, rfl,
    fun nm ci hf => by
      obtain ⟨h1, h2, h3, h4⟩ := hNeBool nm (by simp [hf])
      unfold lkenvW4 LkEnv.find?; simp only [List.find?_cons, h1, h2, h3, h4]; exact hf,
    fun d lkIt vIt hd1 hd2 => ?_⟩, fun nm ci hf => ?_⟩
  · cases d with
    | succ _ => simp at hd1
    | zero =>
      dsimp only [vBoolDecl] at hd2
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hd1 hd2; subst hd1; subst hd2
      refine ⟨rfl, rfl, ⟨.sort (.succ .zero), _, .sort rfl, hBoolTy⟩,
        ⟨lkBoolIndValW, by simp [lkenvW4, LkEnv.find?, hR_B, hT_B, hF_B], rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, .nil, rfl, .sort rfl,
          ⟨_, hBoolTy.mono_env (VInductDecl.le_addInduct vBoolDecl_wf)⟩⟩,
        fun ci lkC vC hc1 hc2 => ?_,
        ⟨lkBoolRecValW, by
            have hnm : vNameToLkName vNameBool.mkRec = lkNmBoolRec := rfl
            dsimp only; rw [hnm]; simp [lkenvW4, LkEnv.find?],
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun ci lkR lkC vC hr hc1 hc2 => ?_,
          hnd1, rfl, (trExprS_lkBoolRec_w _ _).1, ⟨_, hRecTy⟩⟩⟩
      · cases ci with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hc1 hc2; subst hc1; subst hc2
          exact ⟨rfl, ⟨.const vNameBool [], _, .const rfl, hCtorTy⟩,
            ⟨lkBoolFalseValW, by simp [lkenvW4, LkEnv.find?, hR_F, hT_F], rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, .nil, rfl, .const rfl,
              ⟨_, hCtorTy.mono_env (addIndTypes_le_addInduct_w vBoolDecl_wf)⟩⟩⟩
        | succ ci' =>
          cases ci' with
          | zero =>
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq] at hc1 hc2
            subst hc1; subst hc2
            exact ⟨rfl, ⟨.const vNameBool [], _, .const rfl, hCtorTy⟩,
              ⟨lkBoolTrueValW, by simp [lkenvW4, LkEnv.find?, hR_T], rfl, rfl, rfl, rfl, rfl, rfl,
                rfl, .nil, rfl, .const rfl,
                ⟨_, hCtorTy.mono_env (addIndTypes_le_addInduct_w vBoolDecl_wf)⟩⟩⟩
          | succ _ => simp at hc1
      · cases ci with
        | zero =>
          dsimp only [lkBoolRecValW] at hr
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hr hc1 hc2
          subst hr; subst hc1; subst hc2
          exact ⟨rfl, rfl, _, _, (trExprS_lkBoolRec_w _ _).2.1, .lamDF hDmT.to_13 h0Rt.to_13⟩
        | succ ci' =>
          cases ci' with
          | zero =>
            dsimp only [lkBoolRecValW] at hr
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq] at hr hc1 hc2
            subst hr; subst hc1; subst hc2
            exact ⟨rfl, rfl, _, _, (trExprS_lkBoolRec_w _ _).2.2, .lamDF hDmT.to_13 h1Rt.to_13⟩
          | succ _ => dsimp only [lkBoolRecValW] at hr; simp at hr
  · unfold lkenvW4 LkEnv.find? at hf
    by_cases c1 : lkNmBoolRec = nm
    · subst c1; simp at hf; subst hf
      exact Or.inr ⟨0, _, rfl, Or.inr (Or.inr ⟨rfl, lkBoolRecValW, rfl⟩)⟩
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr c1] at hf
    by_cases c2 : lkNmBoolTrue = nm
    · subst c2; simp at hf; subst hf
      exact Or.inr ⟨0, _, rfl, Or.inr (Or.inl ⟨1, _, rfl, rfl, lkBoolTrueValW, rfl⟩)⟩
    simp only [beq_eq_false_iff_ne.mpr c2] at hf
    by_cases c3 : lkNmBoolFalse = nm
    · subst c3; simp at hf; subst hf
      exact Or.inr ⟨0, _, rfl, Or.inr (Or.inl ⟨0, _, rfl, rfl, lkBoolFalseValW, rfl⟩)⟩
    simp only [beq_eq_false_iff_ne.mpr c3] at hf
    by_cases c4 : lkNmBool = nm
    · subst c4; simp at hf; subst hf
      exact Or.inr ⟨0, _, rfl, Or.inl ⟨rfl, lkBoolIndValW, rfl⟩⟩
    simp only [beq_eq_false_iff_ne.mpr c4] at hf; exact Or.inl hf

theorem lkenvW1_recWfStrong_w {InBound : Nat → Prop} {bud : VBudget}
    (hSyncEq : IndBudSyncedFor InBound bud envEq vEqDecl) :
    LkEnvRecWfStrong InBound bud envEq lkenvW1 := by
  have hEqLk := addInduct_const_lookup vEqDecl_wf
  have hE1 : envEq.constants vNameEq = some ⟨1, vEqType⟩ := hEqLk.1 0 (by decide)
  have hE2 : envEq.constants vNameEqRefl = some ⟨1, vEqReflType⟩ :=
    hEqLk.2.1 0 (by decide) 0 (by decide)
  have hE3 : envEq.constants vNameEq.mkRec =
      some ⟨2, vEqDecl.recTypeExpr 0 (vEqDecl.types[0]'(by decide))⟩ := hEqLk.2.2 0 (by decide)
  have h1ne2 : (lkStrName2 "Eq" "rec" == lkStrName2 "Eq" "refl") = false :=
    lkName_eq_false_w (VName.mkStr2_ne_of_snd_ne (by decide))
  refine
    { rec_idx_lt := fun {nm rv} hf => by
        unfold lkenvW1 LkEnv.find? at hf; simp only [List.find?_cons, List.find?_nil] at hf
        split at hf
        · simp at hf; subst hf; decide
        split at hf
        · simp at hf
        split at hf
        · simp at hf
        simp at hf
    , rec_lparams_len_lt := fun {nm rv} hf => by
        unfold lkenvW1 LkEnv.find? at hf; simp only [List.find?_cons, List.find?_nil] at hf
        split at hf
        · simp at hf; subst hf; decide
        split at hf
        · simp at hf
        split at hf
        · simp at hf
        simp at hf
    , rec_rule_rhs_reduced := fun {nm rv rule} hf hr => by
        unfold lkenvW1 LkEnv.find? at hf; simp only [List.find?_cons, List.find?_nil] at hf
        split at hf
        · simp at hf; subst hf
          simp only [lkEqRecValW, List.mem_singleton] at hr; subst hr
          simp [lkExprLevelsReduced, LkLevel.IsReduced]
        split at hf; · simp at hf
        split at hf; · simp at hf
        simp at hf
    , rec_rule_rhs_noProjNoLet := fun {nm rv rule} hf hr => by
        unfold lkenvW1 LkEnv.find? at hf; simp only [List.find?_cons, List.find?_nil] at hf
        split at hf
        · simp at hf; subst hf
          simp only [lkEqRecValW, List.mem_singleton] at hr; subst hr
          simp [lkExprNoProjNoLet]
        split at hf; · simp at hf
        split at hf; · simp at hf
        simp at hf
    , ctor_nfields_lt := fun {nm cv} hf => by
        unfold lkenvW1 LkEnv.find? at hf; simp only [List.find?_cons, List.find?_nil] at hf
        split at hf; · simp at hf
        split at hf; · simp at hf; subst hf; decide
        split at hf; · simp at hf
        simp at hf
    , induct_corr := fun {nm iv} hf => by
        unfold lkenvW1 LkEnv.find? at hf; simp only [List.find?_cons, List.find?_nil] at hf
        split at hf; · simp at hf
        split at hf; · simp at hf
        split at hf
        · rename_i heq; rw [beq_iff_eq] at heq; subst heq; simp at hf; subst hf
          refine ⟨vEqDecl, 0, by decide, rfl, rfl, rfl, rfl, rfl, rfl,
            fun h => by simp [lkEqIndValW] at h, ⟨Spec.VEnv.empty, VInductDecl.le_addInduct
              vEqDecl_wf, vEqDecl_wf⟩,
            fun n hn => by
              simp only [VInductDecl.allDeclaredNames, vEqDecl, List.map_cons, List.map_nil,
                List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
                List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hn
              rcases hn with rfl | rfl | rfl
              · rw [hE1]; simp
              · rw [hE2]; simp
              · rw [hE3]; simp,
            fun df hdf => Or.inr hdf, hE1, hE3, hSyncEq,
            fun ci hci _ => by
              cases ci with
              | succ _ => simp [vEqDecl] at hci
              | zero =>
                exact ⟨lkEqReflValW, by simp [lkenvW1, lkEqIndValW, LkEnv.find?, h1ne2], rfl, rfl,
                  rfl, rfl, hE2⟩⟩
        simp at hf
    , ctor_in_induct := fun {mkNm cv iv} hfC hfI => by
        unfold lkenvW1 LkEnv.find? at hfC hfI
        simp only [List.find?_cons, List.find?_nil] at hfC hfI
        split at hfC; · simp at hfC
        split at hfC
        · rename_i hc; rw [beq_iff_eq] at hc; subst hc; simp at hfC; subst hfC
          split at hfI; · simp at hfI
          split at hfI; · simp at hfI
          split at hfI; · simp at hfI; subst hfI; exact List.mem_cons_self
          simp at hfI
        split at hfC; · simp at hfC
        simp at hfC
    , rec_corr := fun {recNm rv} hf => by
        unfold lkenvW1 LkEnv.find? at hf; simp only [List.find?_cons, List.find?_nil] at hf
        split at hf
        · rename_i heq; rw [beq_iff_eq] at heq; subst heq; simp at hf; subst hf
          refine ⟨vEqDecl, 0, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            ⟨Spec.VEnv.empty, VInductDecl.le_addInduct vEqDecl_wf, vEqDecl_wf⟩,
            fun n hn => by
              simp only [VInductDecl.allDeclaredNames, vEqDecl, List.map_cons, List.map_nil,
                List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
                List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hn
              rcases hn with rfl | rfl | rfl
              · rw [hE1]; simp
              · rw [hE2]; simp
              · rw [hE3]; simp,
            fun df hdf => Or.inr hdf, hE1, hE3, hSyncEq,
            fun rule hr => by
              simp only [lkEqRecValW, List.mem_singleton] at hr; subst hr
              exact ⟨0, by decide, rfl, rfl, hE2, trExprS_lkEqRecRule_w _ _⟩⟩
        split at hf; · simp at hf
        split at hf; · simp at hf
        simp at hf }

theorem lkenvW_mem_of_find_w {lkenv : LkEnv} {nm : LkName} {ci : LkConstInfo}
    (hf : lkenv.find? nm = some ci) : (nm, ci) ∈ lkenv.constants := by
  unfold LkEnv.find? at hf
  cases h : lkenv.constants.find? (fun p => p.1 == nm) with
  | none => simp [h] at hf
  | some p =>
    simp only [h, Option.map_some, Option.some.injEq] at hf
    have hmem := List.mem_of_find?_eq_some h
    have heq := List.find?_some h
    rw [beq_iff_eq] at heq
    rcases p with ⟨k, v⟩; dsimp only at heq hf; subst heq; subst hf; exact hmem

theorem lkenvW1_noMultiField_w : NoMultiFieldStruct lkenvW1 := by
  intro snN iv cNm cv hf hct hfC
  have h1 := lkenvW_mem_of_find_w hf
  simp only [lkenvW1, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
  rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩
  · cases h
  · cases h
  · injection h with h; subst h; simp only [lkEqIndValW, List.cons.injEq, and_true] at hct
    subst hct
    have h2 := lkenvW_mem_of_find_w hfC
    simp only [lkenvW1, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h2
    rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · cases h
    · injection h with h; subst h; rfl
    · cases h

theorem lkenvW3_noMultiField_w : NoMultiFieldStruct lkenvW3 := by
  intro snN iv cNm cv hf hct hfC
  have h1 := lkenvW_mem_of_find_w hf
  simp only [lkenvW3, lkenvW2, lkenvW1, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h1
  rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, hEq⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
    ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, hEq⟩
  all_goals try cases h
  · injection hEq with hEq; subst hEq; simp [lkNatIndValW] at hct
  · injection hEq with hEq; subst hEq; simp only [lkEqIndValW, List.cons.injEq, and_true] at hct
    subst hct
    have h2 := lkenvW_mem_of_find_w hfC
    simp only [lkenvW3, lkenvW2, lkenvW1, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at h2
    rcases h2 with ⟨_, h⟩ | ⟨hN, _⟩ | ⟨hN, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
      ⟨_, h⟩ | ⟨_, hEq⟩ | ⟨_, h⟩
    all_goals try cases h
    · exact False.elim (vName_ne_of_root_w (ra := "Eq") (rb := "Nat") rfl rfl (by decide)
        (congrArg lkNameToVName hN))
    · exact False.elim (vName_ne_of_root_w (ra := "Eq") (rb := "Nat") rfl rfl (by decide)
        (congrArg lkNameToVName hN))
    · injection hEq with hEq; subst hEq; rfl

theorem lkenvW4_noMultiField_w : NoMultiFieldStruct lkenvW4 := by
  intro snN iv cNm cv hf hct hfC
  have h1 := lkenvW_mem_of_find_w hf
  simp only [lkenvW4, lkenvW3, lkenvW2, lkenvW1, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h1
  rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, hEq⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, hEq⟩ |
    ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, hEq⟩
  all_goals try cases h
  · injection hEq with hEq; subst hEq; simp [lkBoolIndValW] at hct
  · injection hEq with hEq; subst hEq; simp [lkNatIndValW] at hct
  · injection hEq with hEq; subst hEq; simp only [lkEqIndValW, List.cons.injEq, and_true] at hct
    subst hct
    have h2 := lkenvW_mem_of_find_w hfC
    simp only [lkenvW4, lkenvW3, lkenvW2, lkenvW1, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at h2
    rcases h2 with ⟨_, h⟩ | ⟨hB, _⟩ | ⟨hB, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hN, _⟩ | ⟨hN, _⟩ | ⟨_, h⟩ |
      ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, hEq⟩ | ⟨_, h⟩
    all_goals try cases h
    · exact False.elim (vName_ne_of_root_w (ra := "Eq") (rb := "Bool") rfl rfl (by decide)
        (congrArg lkNameToVName hB))
    · exact False.elim (vName_ne_of_root_w (ra := "Eq") (rb := "Bool") rfl rfl (by decide)
        (congrArg lkNameToVName hB))
    · exact False.elim (vName_ne_of_root_w (ra := "Eq") (rb := "Nat") rfl rfl (by decide)
        (congrArg lkNameToVName hN))
    · exact False.elim (vName_ne_of_root_w (ra := "Eq") (rb := "Nat") rfl rfl (by decide)
        (congrArg lkNameToVName hN))
    · injection hEq with hEq; subst hEq; rfl

theorem lkenvW5_guards_w :
    NoMultiFieldStruct lkenvW5 ∧
    NoZeroIndexOneCtor lkenvW5 ∧
    (∀ nm iv, lkenvW5.find? nm = some (.inductInfo iv) → iv.hasEta = false) := by
  have hInd : ∀ nm iv, lkenvW5.find? nm = some (.inductInfo iv) →
      (nm = lkNmBool ∧ iv = lkBoolIndValW) ∨ (nm = lkStrName1 "Nat" ∧ iv = lkNatIndValW) ∨
      (nm = lkStrName1 "Eq" ∧ iv = lkEqIndValW) := fun nm iv hf => by
    have h := lkenvW_mem_of_find_w hf
    simp only [lkenvW5, lkenvW4, lkenvW3, lkenvW2, lkenvW1, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, hEq⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
      ⟨rfl, hEq⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, hEq⟩
    all_goals try cases h
    · injection hEq with hEq; exact Or.inl ⟨rfl, hEq⟩
    · injection hEq with hEq; exact Or.inr (Or.inl ⟨rfl, hEq⟩)
    · injection hEq with hEq; exact Or.inr (Or.inr ⟨rfl, hEq⟩)
  refine ⟨fun snN iv cNm cv hf hct hfC => ?_, fun snN iv c hf hct => ?_, fun nm iv hf => ?_⟩
  · have hf4 : lkenvW4.find? snN = some (.inductInfo iv) := by
      unfold lkenvW5 LkEnv.find? at hf; simp only [List.find?_cons] at hf
      split at hf; · simp at hf
      · exact hf
    have hfC4 : lkenvW4.find? cNm = some (.ctorInfo cv) := by
      unfold lkenvW5 LkEnv.find? at hfC; simp only [List.find?_cons] at hfC
      split at hfC; · simp at hfC
      · exact hfC
    exact lkenvW4_noMultiField_w snN iv cNm cv hf4 hct hfC4
  · rcases hInd snN iv hf with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp [lkBoolIndValW] at hct
    · simp [lkNatIndValW] at hct
    · decide
  · rcases hInd nm iv hf with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

theorem lkenvW3_recWfStrong_w {InBound : Nat → Prop} {bud : VBudget}
    (hSyncEq : IndBudSyncedFor InBound bud envNat vEqDecl)
    (hSyncNat : IndBudSyncedFor InBound bud envNat vNatDecl) :
    LkEnvRecWfStrong InBound bud envNat lkenvW3 := by
  obtain ⟨hEq, hEqR, hEqRec, _, _, _, _, hN, hNZ, hNS, hNRec⟩ := envNat_consts_lookup_wt
  have hLeEq : envEq.LE envNat :=
    VEnv.le_trans (VEnv.le_addQuot nv_quot_precond) (VInductDecl.le_addInduct vNatDecl_wf)
  have hLeQ : envQuot.LE envNat := VInductDecl.le_addInduct vNatDecl_wf
  have h1ne2 : (lkStrName2 "Eq" "rec" == lkStrName2 "Eq" "refl") = false :=
    lkName_eq_false_w (VName.mkStr2_ne_of_snd_ne (by decide))
  have hR_S : (lkStrName2 "Nat" "rec" == lkStrName2 "Nat" "succ") = false :=
    lkName_eq_false_w (VName.mkStr2_ne_of_snd_ne (by decide))
  have hR_Z : (lkStrName2 "Nat" "rec" == lkStrName2 "Nat" "zero") = false :=
    lkName_eq_false_w (VName.mkStr2_ne_of_snd_ne (by decide))
  have hS_Z : (lkStrName2 "Nat" "succ" == lkStrName2 "Nat" "zero") = false :=
    lkName_eq_false_w (VName.mkStr2_ne_of_snd_ne (by decide))
  have hEqReflFind : lkenvW3.find? (lkStrName2 "Eq" "refl") = some (.ctorInfo lkEqReflValW) := by
    have hpres := lkenvW3_addInduct_w.1.2.2.choose_spec.2.2.2.2.2.2.1
    have hqF : lkenvW2.find? (lkStrName2 "Eq" "refl") = some (.ctorInfo lkEqReflValW) := by
      have hne : ∀ s, vNameRoot (lkNameToVName s) = some "Quot".toUTF8.toList →
          (s == lkStrName2 "Eq" "refl") = false := fun s hs =>
        lkName_eq_false_w (vName_ne_of_root_w (ra := "Quot") (rb := "Eq") hs rfl (by decide))
      unfold lkenvW2 lkenvW1 LkEnv.find?
      simp only [List.find?_cons, hne (lkStrName2 "Quot" "ind") rfl,
        hne (lkStrName2 "Quot" "lift") rfl, hne (lkStrName2 "Quot" "mk") rfl,
        hne (lkStrName1 "Quot") rfl, h1ne2, beq_self_eq_true, Option.map_some]
    exact hpres _ _ hqF
  have hRecInfo : ∀ nm rv, lkenvW3.find? nm = some (.recInfo rv) →
      (nm = lkStrName2 "Nat" "rec" ∧ rv = lkNatRecValW) ∨
      (nm = lkStrName2 "Eq" "rec" ∧ rv = lkEqRecValW) := fun nm rv hf => by
    have h := lkenvW_mem_of_find_w hf
    simp only [lkenvW3, lkenvW2, lkenvW1, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at h
    rcases h with ⟨rfl, hEq⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
      ⟨rfl, hEq⟩ | ⟨_, h⟩ | ⟨_, h⟩
    all_goals try cases h
    · injection hEq with hEq; exact Or.inl ⟨rfl, hEq⟩
    · injection hEq with hEq; exact Or.inr ⟨rfl, hEq⟩
  have hIndInfo : ∀ nm iv, lkenvW3.find? nm = some (.inductInfo iv) →
      (nm = lkStrName1 "Nat" ∧ iv = lkNatIndValW) ∨
      (nm = lkStrName1 "Eq" ∧ iv = lkEqIndValW) := fun nm iv hf => by
    have h := lkenvW_mem_of_find_w hf
    simp only [lkenvW3, lkenvW2, lkenvW1, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, hEq⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
      ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, hEq⟩
    all_goals try cases h
    · injection hEq with hEq; exact Or.inl ⟨rfl, hEq⟩
    · injection hEq with hEq; exact Or.inr ⟨rfl, hEq⟩
  have hCtorInfo : ∀ nm cv, lkenvW3.find? nm = some (.ctorInfo cv) →
      (nm = lkStrName2 "Nat" "succ" ∧ cv = lkNatSuccValW) ∨
      (nm = lkStrName2 "Nat" "zero" ∧ cv = lkNatZeroValW) ∨
      (nm = lkStrName2 "Eq" "refl" ∧ cv = lkEqReflValW) := fun nm cv hf => by
    have h := lkenvW_mem_of_find_w hf
    simp only [lkenvW3, lkenvW2, lkenvW1, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at h
    rcases h with ⟨_, h⟩ | ⟨rfl, hEq⟩ | ⟨rfl, hEq⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
      ⟨_, h⟩ | ⟨rfl, hEq⟩ | ⟨_, h⟩
    all_goals try cases h
    · injection hEq with hEq; exact Or.inl ⟨rfl, hEq⟩
    · injection hEq with hEq; exact Or.inr (Or.inl ⟨rfl, hEq⟩)
    · injection hEq with hEq; exact Or.inr (Or.inr ⟨rfl, hEq⟩)
  refine
    { rec_idx_lt := fun hf => by
        rcases hRecInfo _ _ hf with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    , rec_lparams_len_lt := fun hf => by
        rcases hRecInfo _ _ hf with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    , rec_rule_rhs_reduced := fun hf hr => by
        rcases hRecInfo _ _ hf with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · simp only [lkNatRecValW, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> simp [lkExprLevelsReduced, LkLevel.IsReduced]
        · simp only [lkEqRecValW, List.mem_singleton] at hr; subst hr
          simp [lkExprLevelsReduced, LkLevel.IsReduced]
    , rec_rule_rhs_noProjNoLet := fun hf hr => by
        rcases hRecInfo _ _ hf with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · simp only [lkNatRecValW, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> simp [lkExprNoProjNoLet]
        · simp only [lkEqRecValW, List.mem_singleton] at hr; subst hr
          simp [lkExprNoProjNoLet]
    , ctor_nfields_lt := fun hf => by
        rcases hCtorInfo _ _ hf with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    , induct_corr := fun hf => by
        rcases hIndInfo _ _ hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨vNatDecl, 0, by decide, rfl, rfl, rfl, rfl,
            by simp [lkNatIndValW, VInductDecl.isRec, VInductDecl.hasIndOcc, VInductDecl.indNames,
              VExpr.hasConst, vNatDecl], rfl,
            fun h => by simp [lkNatIndValW] at h, ⟨envQuot, hLeQ, vNatDecl_wf⟩,
            fun n hn => by
              simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
                List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
                List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hn
              rcases hn with rfl | rfl | rfl | rfl
              · rw [hN]; simp
              · rw [hNZ]; simp
              · rw [hNS]; simp
              · rw [hNRec]; simp,
            fun df hdf => Or.inr hdf, hN, hNRec, hSyncNat, fun ci hci _ => ?_⟩
          cases ci with
          | zero =>
            exact ⟨lkNatZeroValW, by simp [lkenvW3, lkNatIndValW, LkEnv.find?, hR_Z, hS_Z],
              rfl, rfl, rfl, rfl, hNZ⟩
          | succ ci' =>
            cases ci' with
            | zero =>
              exact ⟨lkNatSuccValW, by simp [lkenvW3, lkNatIndValW, LkEnv.find?, hR_S],
                rfl, rfl, rfl, rfl, hNS⟩
            | succ _ =>
              simp only [vNatDecl, List.getElem_cons_zero, List.length_cons,
                List.length_nil] at hci; omega
        · refine ⟨vEqDecl, 0, by decide, rfl, rfl, rfl, rfl, rfl, rfl,
            fun h => by simp [lkEqIndValW] at h,
            ⟨Spec.VEnv.empty, VEnv.le_trans (VInductDecl.le_addInduct vEqDecl_wf) hLeEq,
              vEqDecl_wf⟩,
            fun n hn => by
              simp only [VInductDecl.allDeclaredNames, vEqDecl, List.map_cons, List.map_nil,
                List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
                List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hn
              rcases hn with rfl | rfl | rfl
              · rw [hEq]; simp
              · rw [hEqR]; simp
              · rw [hEqRec]; simp,
            fun df hdf => hLeEq.2 df (Or.inr hdf), hEq, hEqRec, hSyncEq, fun ci hci _ => ?_⟩
          cases ci with
          | zero => exact ⟨lkEqReflValW, hEqReflFind, rfl, rfl, rfl, rfl, hEqR⟩
          | succ _ => simp [vEqDecl] at hci
    , ctor_in_induct := fun hfC hfI => by
        rcases hCtorInfo _ _ hfC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hIndInfo _ _ hfI with ⟨_, rfl⟩ | ⟨h, _⟩
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact False.elim (vName_ne_of_root_w (ra := "Nat") (rb := "Eq") rfl rfl (by decide)
              (congrArg lkNameToVName h))
        · rcases hIndInfo _ _ hfI with ⟨_, rfl⟩ | ⟨h, _⟩
          · exact List.mem_cons_self
          · exact False.elim (vName_ne_of_root_w (ra := "Nat") (rb := "Eq") rfl rfl (by decide)
              (congrArg lkNameToVName h))
        · rcases hIndInfo _ _ hfI with ⟨h, _⟩ | ⟨_, rfl⟩
          · exact False.elim (vName_ne_of_root_w (ra := "Eq") (rb := "Nat") rfl rfl (by decide)
              (congrArg lkNameToVName h))
          · exact List.mem_cons_self
    , rec_corr := fun hf => by
        rcases hRecInfo _ _ hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨vNatDecl, 0, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            ⟨envQuot, hLeQ, vNatDecl_wf⟩,
            fun n hn => by
              simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
                List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
                List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hn
              rcases hn with rfl | rfl | rfl | rfl
              · rw [hN]; simp
              · rw [hNZ]; simp
              · rw [hNS]; simp
              · rw [hNRec]; simp,
            fun df hdf => Or.inr hdf, hN, hNRec, hSyncNat, fun rule hr => ?_⟩
          simp only [lkNatRecValW, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact ⟨0, by decide, rfl, rfl, hNZ, (trExprS_lkNatRecRules_w _ _).1⟩
          · exact ⟨1, by decide, rfl, rfl, hNS, (trExprS_lkNatRecRules_w _ _).2⟩
        · refine ⟨vEqDecl, 0, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            ⟨Spec.VEnv.empty, VEnv.le_trans (VInductDecl.le_addInduct vEqDecl_wf) hLeEq,
              vEqDecl_wf⟩,
            fun n hn => by
              simp only [VInductDecl.allDeclaredNames, vEqDecl, List.map_cons, List.map_nil,
                List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
                List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hn
              rcases hn with rfl | rfl | rfl
              · rw [hEq]; simp
              · rw [hEqR]; simp
              · rw [hEqRec]; simp,
            fun df hdf => hLeEq.2 df (Or.inr hdf), hEq, hEqRec, hSyncEq, fun rule hr => ?_⟩
          simp only [lkEqRecValW, List.mem_singleton] at hr; subst hr
          exact ⟨0, by decide, rfl, rfl, hEqR, trExprS_lkEqRecRule_w _ _⟩ }

theorem lkenvW4_recWfStrong_w {InBound : Nat → Prop} {bud : VBudget}
    (hSyncEq : IndBudSyncedFor InBound bud envBool vEqDecl)
    (hSyncNat : IndBudSyncedFor InBound bud envBool vNatDecl)
    (hSyncBool : IndBudSyncedFor InBound bud envBool vBoolDecl) :
    LkEnvRecWfStrong InBound bud envBool lkenvW4 := by
  obtain ⟨hEq, hEqR, hEqRec, _, _, _, _, hN, hNZ, hNS, hNRec, hB, hBF, hBT, hBRec⟩ :=
    envBool_consts_lookup_w
  have hLeNat : envNat.LE envBool := VInductDecl.le_addInduct vBoolDecl_wf
  have hLeEq : envEq.LE envBool :=
    VEnv.le_trans (VEnv.le_trans (VEnv.le_addQuot nv_quot_precond)
      (VInductDecl.le_addInduct vNatDecl_wf)) hLeNat
  have hLeQ : envQuot.LE envBool := VEnv.le_trans (VInductDecl.le_addInduct vNatDecl_wf) hLeNat
  have hPres4 := lkenvW4_addInduct_w.1.2.2.choose_spec.2.2.2.2.2.2.1
  have hR_T : (lkNmBoolRec == lkNmBoolTrue) = false :=
    lkName_eq_false_w (VName.mkStr2_ne_of_snd_ne (by decide))
  have hR_F : (lkNmBoolRec == lkNmBoolFalse) = false :=
    lkName_eq_false_w (VName.mkStr2_ne_of_snd_ne (by decide))
  have hT_F : (lkNmBoolTrue == lkNmBoolFalse) = false :=
    lkName_eq_false_w (VName.mkStr2_ne_of_snd_ne (by decide))
  have hRec3 := lkenvW3_recWfStrong_w (InBound := fun _ => True) (bud := VBudget.top)
    (indBudSyncedFor_top (env := envNat) (decl := vEqDecl)
      ⟨Spec.VEnv.empty, VEnv.le_trans (VInductDecl.le_addInduct vEqDecl_wf)
        (VEnv.le_trans (VEnv.le_addQuot nv_quot_precond) (VInductDecl.le_addInduct vNatDecl_wf)),
        vEqDecl_wf⟩)
    (indBudSyncedFor_top (env := envNat) (decl := vNatDecl)
      ⟨envQuot, VInductDecl.le_addInduct vNatDecl_wf, vNatDecl_wf⟩)
  have hRecInfo : ∀ nm rv, lkenvW4.find? nm = some (.recInfo rv) →
      (nm = lkNmBoolRec ∧ rv = lkBoolRecValW) ∨ lkenvW3.find? nm = some (.recInfo rv) := by
    intro nm rv hf; unfold lkenvW4 LkEnv.find? at hf
    by_cases c1 : lkNmBoolRec = nm
    · subst c1; simp at hf; subst hf; exact Or.inl ⟨rfl, rfl⟩
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr c1] at hf
    by_cases c2 : lkNmBoolTrue = nm; · subst c2; simp at hf
    simp only [beq_eq_false_iff_ne.mpr c2] at hf
    by_cases c3 : lkNmBoolFalse = nm; · subst c3; simp at hf
    simp only [beq_eq_false_iff_ne.mpr c3] at hf
    by_cases c4 : lkNmBool = nm; · subst c4; simp at hf
    simp only [beq_eq_false_iff_ne.mpr c4] at hf; exact Or.inr hf
  have hIndInfo : ∀ nm iv, lkenvW4.find? nm = some (.inductInfo iv) →
      (nm = lkNmBool ∧ iv = lkBoolIndValW) ∨ lkenvW3.find? nm = some (.inductInfo iv) := by
    intro nm iv hf; unfold lkenvW4 LkEnv.find? at hf
    by_cases c1 : lkNmBoolRec = nm; · subst c1; simp at hf
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr c1] at hf
    by_cases c2 : lkNmBoolTrue = nm; · subst c2; simp at hf
    simp only [beq_eq_false_iff_ne.mpr c2] at hf
    by_cases c3 : lkNmBoolFalse = nm; · subst c3; simp at hf
    simp only [beq_eq_false_iff_ne.mpr c3] at hf
    by_cases c4 : lkNmBool = nm
    · subst c4; simp at hf; subst hf; exact Or.inl ⟨rfl, rfl⟩
    simp only [beq_eq_false_iff_ne.mpr c4] at hf; exact Or.inr hf
  have hCtorInfo : ∀ nm cv, lkenvW4.find? nm = some (.ctorInfo cv) →
      (nm = lkNmBoolTrue ∧ cv = lkBoolTrueValW) ∨ (nm = lkNmBoolFalse ∧ cv = lkBoolFalseValW) ∨
      lkenvW3.find? nm = some (.ctorInfo cv) := by
    intro nm cv hf; unfold lkenvW4 LkEnv.find? at hf
    by_cases c1 : lkNmBoolRec = nm; · subst c1; simp at hf
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr c1] at hf
    by_cases c2 : lkNmBoolTrue = nm
    · subst c2; simp at hf; subst hf; exact Or.inl ⟨rfl, rfl⟩
    simp only [beq_eq_false_iff_ne.mpr c2] at hf
    by_cases c3 : lkNmBoolFalse = nm
    · subst c3; simp at hf; subst hf; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    simp only [beq_eq_false_iff_ne.mpr c3] at hf
    by_cases c4 : lkNmBool = nm; · subst c4; simp at hf
    simp only [beq_eq_false_iff_ne.mpr c4] at hf; exact Or.inr (Or.inr hf)
  refine
    { rec_idx_lt := fun hf => (hRecInfo _ _ hf).elim (fun ⟨_, h⟩ => h ▸ by decide) hRec3.rec_idx_lt
    , rec_lparams_len_lt := fun hf =>
        (hRecInfo _ _ hf).elim (fun ⟨_, h⟩ => h ▸ by decide) hRec3.rec_lparams_len_lt
    , rec_rule_rhs_reduced := fun hf hr => by
        rcases hRecInfo _ _ hf with ⟨_, rfl⟩ | h3
        · simp only [lkBoolRecValW, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> simp [lkExprLevelsReduced, LkLevel.IsReduced]
        · exact hRec3.rec_rule_rhs_reduced h3 hr
    , rec_rule_rhs_noProjNoLet := fun hf hr => by
        rcases hRecInfo _ _ hf with ⟨_, rfl⟩ | h3
        · simp only [lkBoolRecValW, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> simp [lkExprNoProjNoLet]
        · exact hRec3.rec_rule_rhs_noProjNoLet h3 hr
    , ctor_nfields_lt := fun hf => by
        rcases hCtorInfo _ _ hf with ⟨_, rfl⟩ | ⟨_, rfl⟩ | h3
        · decide
        · decide
        · exact hRec3.ctor_nfields_lt h3
    , induct_corr := fun hf => by
        rcases hIndInfo _ _ hf with ⟨rfl, rfl⟩ | h3
        · refine ⟨vBoolDecl, 0, by decide, rfl, rfl, rfl, rfl, rfl, rfl,
            fun h => by simp [lkBoolIndValW] at h, ⟨envNat, hLeNat, vBoolDecl_wf⟩,
            fun n hn => by
              simp only [VInductDecl.allDeclaredNames, vBoolDecl, List.map_cons, List.map_nil,
                List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
                List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hn
              rcases hn with rfl | rfl | rfl | rfl
              · rw [hB]; simp
              · rw [hBF]; simp
              · rw [hBT]; simp
              · rw [hBRec]; simp,
            fun df hdf => Or.inr hdf, hB, hBRec, hSyncBool, fun ci hci _ => ?_⟩
          cases ci with
          | zero =>
            exact ⟨lkBoolFalseValW, by simp [lkenvW4, lkBoolIndValW, LkEnv.find?, hR_F, hT_F],
              rfl, rfl, rfl, rfl, hBF⟩
          | succ ci' =>
            cases ci' with
            | zero =>
              exact ⟨lkBoolTrueValW, by simp [lkenvW4, lkBoolIndValW, LkEnv.find?, hR_T],
                rfl, rfl, rfl, rfl, hBT⟩
            | succ _ =>
              simp only [vBoolDecl, List.getElem_cons_zero, List.length_cons,
                List.length_nil] at hci; omega
        · have h := lkenvW_mem_of_find_w h3
          simp only [lkenvW3, lkenvW2, lkenvW1, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at h
          rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, hEq0⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
            ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, hEq0⟩
          all_goals try cases h
          · injection hEq0 with hEq0; subst hEq0
            have hRN_S : (lkStrName2 "Nat" "rec" == lkStrName2 "Nat" "succ") = false :=
              lkName_eq_false_w (VName.mkStr2_ne_of_snd_ne (by decide))
            have hRN_Z : (lkStrName2 "Nat" "rec" == lkStrName2 "Nat" "zero") = false :=
              lkName_eq_false_w (VName.mkStr2_ne_of_snd_ne (by decide))
            have hSN_Z : (lkStrName2 "Nat" "succ" == lkStrName2 "Nat" "zero") = false :=
              lkName_eq_false_w (VName.mkStr2_ne_of_snd_ne (by decide))
            refine ⟨vNatDecl, 0, by decide, rfl, rfl, rfl, rfl,
              by simp [lkNatIndValW, VInductDecl.isRec, VInductDecl.hasIndOcc, VInductDecl.indNames,
                VExpr.hasConst, vNatDecl], rfl,
              fun hx => by simp [lkNatIndValW] at hx, ⟨envQuot, hLeQ, vNatDecl_wf⟩,
              fun n hn => by
                simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
                  List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
                  List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hn
                rcases hn with rfl | rfl | rfl | rfl <;> simp [hN, hNZ, hNS, hNRec],
              fun df hdf => hLeNat.2 df (Or.inr hdf), hN, hNRec, hSyncNat,
              fun ci hci _ => ?_⟩
            cases ci with
            | zero =>
              exact ⟨lkNatZeroValW, hPres4 _ _
                (by simp [lkenvW3, lkNatIndValW, LkEnv.find?, hRN_Z, hSN_Z]),
                rfl, rfl, rfl, rfl, hNZ⟩
            | succ ci' =>
              cases ci' with
              | zero =>
                exact ⟨lkNatSuccValW, hPres4 _ _
                  (by simp [lkenvW3, lkNatIndValW, LkEnv.find?, hRN_S]),
                  rfl, rfl, rfl, rfl, hNS⟩
              | succ _ =>
                simp only [vNatDecl, List.getElem_cons_zero, List.length_cons,
                  List.length_nil] at hci; omega
          · injection hEq0 with hEq0; subst hEq0
            have hRE_R : (lkStrName2 "Eq" "rec" == lkStrName2 "Eq" "refl") = false :=
              lkName_eq_false_w (VName.mkStr2_ne_of_snd_ne (by decide))
            have hQ_R : ∀ q ∈ [lkStrName2 "Quot" "ind", lkStrName2 "Quot" "lift",
                lkStrName2 "Quot" "mk", lkStrName1 "Quot"],
                (q == lkStrName2 "Eq" "refl") = false := by
              intro q hq
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl | rfl | rfl <;>
              exact lkName_eq_false_w (vName_ne_of_root_w (ra := "Quot") (rb := "Eq")
                rfl rfl (by decide))
            have hN_R : ∀ n ∈ [lkStrName2 "Nat" "rec", lkStrName2 "Nat" "succ",
                lkStrName2 "Nat" "zero", lkStrName1 "Nat"],
                (n == lkStrName2 "Eq" "refl") = false := by
              intro n hn
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
              rcases hn with rfl | rfl | rfl | rfl <;>
              exact lkName_eq_false_w (vName_ne_of_root_w (ra := "Nat") (rb := "Eq")
                rfl rfl (by decide))
            refine ⟨vEqDecl, 0, by decide, rfl, rfl, rfl, rfl, rfl, rfl,
              fun hx => by simp [lkEqIndValW] at hx,
              ⟨Spec.VEnv.empty, VEnv.le_trans (VInductDecl.le_addInduct vEqDecl_wf) hLeEq,
                vEqDecl_wf⟩,
              fun n hn => by
                simp only [VInductDecl.allDeclaredNames, vEqDecl, List.map_cons, List.map_nil,
                  List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
                  List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hn
                rcases hn with rfl | rfl | rfl <;> simp [hEq, hEqR, hEqRec],
              fun df hdf => hLeEq.2 df (Or.inr hdf), hEq, hEqRec, hSyncEq,
              fun ci hci _ => ?_⟩
            cases ci with
            | succ _ =>
              simp only [vEqDecl, List.getElem_cons_zero, List.length_cons,
                List.length_nil] at hci; omega
            | zero =>
              have hF3 : lkenvW3.find? (lkStrName2 "Eq" "refl") =
                  some (.ctorInfo lkEqReflValW) := by
                simp only [lkenvW3, lkenvW2, lkenvW1, LkEnv.find?, List.find?_cons,
                  hN_R (lkStrName2 "Nat" "rec") (by simp),
                  hN_R (lkStrName2 "Nat" "succ") (by simp),
                  hN_R (lkStrName2 "Nat" "zero") (by simp),
                  hN_R (lkStrName1 "Nat") (by simp),
                  hQ_R (lkStrName2 "Quot" "ind") (by simp),
                  hQ_R (lkStrName2 "Quot" "lift") (by simp),
                  hQ_R (lkStrName2 "Quot" "mk") (by simp),
                  hQ_R (lkStrName1 "Quot") (by simp),
                  hRE_R, beq_self_eq_true, Option.map_some]
              exact ⟨lkEqReflValW, hPres4 _ _ hF3, rfl, rfl, rfl, rfl, hEqR⟩
    , ctor_in_induct := fun hfC hfI => by
        rcases hCtorInfo _ _ hfC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hC3
        · rcases hIndInfo _ _ hfI with ⟨_, rfl⟩ | hI3
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · have h := lkenvW_mem_of_find_w hI3
            simp only [lkenvW3, lkenvW2, lkenvW1, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at h
            rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hN, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
              ⟨_, h⟩ | ⟨_, h⟩ | ⟨hE, _⟩
            all_goals try cases h
            · exact False.elim (vName_ne_of_root_w (ra := "Bool") (rb := "Nat") rfl rfl (by decide)
                (congrArg lkNameToVName hN))
            · exact False.elim (vName_ne_of_root_w (ra := "Bool") (rb := "Eq") rfl rfl (by decide)
                (congrArg lkNameToVName hE))
        · rcases hIndInfo _ _ hfI with ⟨_, rfl⟩ | hI3
          · exact List.mem_cons_self
          · have h := lkenvW_mem_of_find_w hI3
            simp only [lkenvW3, lkenvW2, lkenvW1, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at h
            rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hN, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
              ⟨_, h⟩ | ⟨_, h⟩ | ⟨hE, _⟩
            all_goals try cases h
            · exact False.elim (vName_ne_of_root_w (ra := "Bool") (rb := "Nat") rfl rfl (by decide)
                (congrArg lkNameToVName hN))
            · exact False.elim (vName_ne_of_root_w (ra := "Bool") (rb := "Eq") rfl rfl (by decide)
                (congrArg lkNameToVName hE))
        · rcases hIndInfo _ _ hfI with ⟨hEqB, _⟩ | hI3
          · have h := lkenvW_mem_of_find_w hC3
            simp only [lkenvW3, lkenvW2, lkenvW1, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at h
            rcases h with ⟨_, h⟩ | ⟨_, hEq0⟩ | ⟨_, hEq0⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
              ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, hEq0⟩ | ⟨_, h⟩
            all_goals try cases h
            · injection hEq0 with hEq0; subst hEq0
              exact False.elim (vName_ne_of_root_w (ra := "Nat") (rb := "Bool") rfl rfl (by decide)
                (congrArg lkNameToVName hEqB))
            · injection hEq0 with hEq0; subst hEq0
              exact False.elim (vName_ne_of_root_w (ra := "Nat") (rb := "Bool") rfl rfl (by decide)
                (congrArg lkNameToVName hEqB))
            · injection hEq0 with hEq0; subst hEq0
              exact False.elim (vName_ne_of_root_w (ra := "Eq") (rb := "Bool") rfl rfl (by decide)
                (congrArg lkNameToVName hEqB))
          · exact hRec3.ctor_in_induct hC3 hI3
    , rec_corr := fun hf => by
        rcases hRecInfo _ _ hf with ⟨rfl, rfl⟩ | h3
        · refine ⟨vBoolDecl, 0, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            ⟨envNat, hLeNat, vBoolDecl_wf⟩,
            fun n hn => by
              simp only [VInductDecl.allDeclaredNames, vBoolDecl, List.map_cons, List.map_nil,
                List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
                List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hn
              rcases hn with rfl | rfl | rfl | rfl <;> simp [hB, hBF, hBT, hBRec],
            fun df hdf => Or.inr hdf, hB, hBRec, hSyncBool, fun rule hr => ?_⟩
          simp only [lkBoolRecValW, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact ⟨0, by decide, rfl, rfl, hBF, (trExprS_lkBoolRec_w _ _).2.1⟩
          · exact ⟨1, by decide, rfl, rfl, hBT, (trExprS_lkBoolRec_w _ _).2.2⟩
        · have h := lkenvW_mem_of_find_w h3
          simp only [lkenvW3, lkenvW2, lkenvW1, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at h
          rcases h with ⟨rfl, hEq0⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
            ⟨_, h⟩ | ⟨rfl, hEq0⟩ | ⟨_, h⟩ | ⟨_, h⟩
          all_goals try cases h
          · injection hEq0 with hEq0; subst hEq0
            refine ⟨vNatDecl, 0, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              ⟨envQuot, hLeQ, vNatDecl_wf⟩,
              fun n hn => by
                simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
                  List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
                  List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hn
                rcases hn with rfl | rfl | rfl | rfl <;> simp [hN, hNZ, hNS, hNRec],
              fun df hdf => hLeNat.2 df (Or.inr hdf), hN, hNRec, hSyncNat, fun rule hr => ?_⟩
            simp only [lkNatRecValW, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · exact ⟨0, by decide, rfl, rfl, hNZ, (trExprS_lkNatRecRules_w _ _).1⟩
            · exact ⟨1, by decide, rfl, rfl, hNS, (trExprS_lkNatRecRules_w _ _).2⟩
          · injection hEq0 with hEq0; subst hEq0
            refine ⟨vEqDecl, 0, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              ⟨Spec.VEnv.empty, VEnv.le_trans (VInductDecl.le_addInduct vEqDecl_wf) hLeEq,
                vEqDecl_wf⟩,
              fun n hn => by
                simp only [VInductDecl.allDeclaredNames, vEqDecl, List.map_cons, List.map_nil,
                  List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
                  List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hn
                rcases hn with rfl | rfl | rfl <;> simp [hEq, hEqR, hEqRec],
              fun df hdf => hLeEq.2 df (Or.inr hdf), hEq, hEqRec, hSyncEq, fun rule hr => ?_⟩
            simp only [lkEqRecValW, List.mem_singleton] at hr; subst hr
            exact ⟨0, by decide, rfl, rfl, hEqR, trExprS_lkEqRecRule_w _ _⟩ }

private theorem envW5_defeq_cases_w {df : VDefEq} (hdf : envW5.defeqs df) :
    df = vEqDecl.mkIotaDefEq 0 0 (vEqDecl.types[0]'(by decide))
        ((vEqDecl.types[0]'(by decide)).ctors[0]'(by decide)) ∨
    (∃ dfK, vEqDecl.kDefEq? = some dfK ∧ df = dfK) ∨
    df = vQuotLiftDefEq ∨ df = vQuotIndDefEq ∨
    df = vNatDecl.mkIotaDefEq 0 0 (vNatDecl.types[0]'(by decide))
        ((vNatDecl.types[0]'(by decide)).ctors[0]'(by decide)) ∨
    df = vNatDecl.mkIotaDefEq 0 1 (vNatDecl.types[0]'(by decide))
        ((vNatDecl.types[0]'(by decide)).ctors[1]'(by decide)) ∨
    df = vBoolDecl.mkIotaDefEq 0 0 (vBoolDecl.types[0]'(by decide))
        ((vBoolDecl.types[0]'(by decide)).ctors[0]'(by decide)) ∨
    df = vBoolDecl.mkIotaDefEq 0 1 (vBoolDecl.types[0]'(by decide))
        ((vBoolDecl.types[0]'(by decide)).ctors[1]'(by decide)) ∨
    df = vMyIdDf := by
  have hBoolAll : vBoolDecl.allDefEqs =
      [vBoolDecl.mkIotaDefEq 0 0 (vBoolDecl.types[0]'(by decide))
        ((vBoolDecl.types[0]'(by decide)).ctors[0]'(by decide)),
       vBoolDecl.mkIotaDefEq 0 1 (vBoolDecl.types[0]'(by decide))
        ((vBoolDecl.types[0]'(by decide)).ctors[1]'(by decide))] := by
    simp [VInductDecl.allDefEqs, VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
      VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.kDefEq?,
      VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, VInductDecl.projRedDefEqs,
      VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct, vBoolDecl]
  rcases hdf with hdBool | rfl
  · rcases hdBool with hdNat | hBmem
    · rw [addInduct_prefix_defeqs] at hdNat
      rcases hdNat with hdQ | hNmem
      · rw [addInduct_prefix_defeqs] at hdQ
        rcases hdQ with hdEq | hQmem
        · change envEq.defeqs df at hdEq
          rcases hdEq with hdEmpty | hEmem
          · exact False.elim hdEmpty
          · rw [vEq_vNat_allDefEqs_wt.2.1, List.mem_append, List.mem_singleton,
              Option.mem_toList] at hEmem
            rcases hEmem with rfl | hkE
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨df, hkE, rfl⟩)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hQmem
          rcases hQmem with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [vEq_vNat_allDefEqs_wt.2.2.2, vEq_vNat_allDefEqs_wt.2.2.1] at hNmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hNmem
        rcases hNmem with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · rw [hBoolAll] at hBmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hBmem
      rcases hBmem with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))

theorem envW5_hNoEtaEnv_and_hKLink_w :
    (∀ {decl : VInductDecl} {df : VDefEq},
      (∀ d ∈ decl.allDefEqs, envW5.defeqs d) → decl.structEtaDefEq? = some df → False) ∧
    (∀ {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq},
      lkenvW5.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
      decl.numParams = ivVal.numParams → (∀ d ∈ decl.allDefEqs, envW5.defeqs d) →
      decl.kDefEq? = some df →
      ∃ it, decl.types = [it] ∧ it.name = lkNameToVName ivVal.toConstantVal.name) := by
  have hNat0L : peelLamsSt (vNatDecl.mkIotaDefEq 0 0 (vNatDecl.types[0]'(by decide))
      ((vNatDecl.types[0]'(by decide)).ctors[0]'(by decide))).lhs =
      VExpr.apps (.const vNameNat.mkRec [.param 0])
        [.bvar 2, .bvar 1, .bvar 0, .const vNameNatZero []] := by
    simp [peelLamsSt, vNatDecl, VInductDecl.mkIotaDefEq, VInductDecl.recUvars,
      VInductDecl.mkRecCall, VInductDecl.elimLevel, VInductDecl.motiveTele, VInductDecl.motiveBase,
      VInductDecl.minorTele, VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.minorBase,
      VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc,
      VInductDecl.parseRecField, VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp,
      VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, VInductDecl.indNames,
      VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams,
      VInductDecl.ihBase, VExpr.hasConst, VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc,
      VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL, VLevel.params]
  have hNat1L : peelLamsSt (vNatDecl.mkIotaDefEq 0 1 (vNatDecl.types[0]'(by decide))
      ((vNatDecl.types[0]'(by decide)).ctors[1]'(by decide))).lhs =
      VExpr.apps (.const vNameNat.mkRec [.param 0])
        [.bvar 3, .bvar 2, .bvar 1, .app (.const vNameNatSucc []) (.bvar 0)] := by
    simp [peelLamsSt, vNatDecl, VInductDecl.mkIotaDefEq, VInductDecl.recUvars,
      VInductDecl.mkRecCall, VInductDecl.elimLevel, VInductDecl.motiveTele, VInductDecl.motiveBase,
      VInductDecl.minorTele, VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.minorBase,
      VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc,
      VInductDecl.parseRecField, VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp,
      VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, VInductDecl.indNames,
      VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams,
      VInductDecl.ihBase, VExpr.hasConst, VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc,
      VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL, VLevel.params]
  have hNat1R : peelLamsSt (vNatDecl.mkIotaDefEq 0 1 (vNatDecl.types[0]'(by decide))
      ((vNatDecl.types[0]'(by decide)).ctors[1]'(by decide))).rhs =
      .app (.app (.bvar 1) (.bvar 0))
        (VExpr.apps (.const vNameNat.mkRec [.param 0]) [.bvar 3, .bvar 2, .bvar 1, .bvar 0]) := by
    simp [peelLamsSt, vNatDecl, VInductDecl.mkIotaDefEq, VInductDecl.recUvars,
      VInductDecl.mkRecCall, VInductDecl.elimLevel, VInductDecl.motiveTele, VInductDecl.motiveBase,
      VInductDecl.minorTele, VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.minorBase,
      VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc,
      VInductDecl.parseRecField, VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp,
      VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, VInductDecl.indNames,
      VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams,
      VInductDecl.ihBase, VExpr.hasConst, VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc,
      VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars, VExpr.liftN, VExpr.instL, VLevel.params]
  have hNoEta : ∀ {decl : VInductDecl} {df : VDefEq},
      (∀ d ∈ decl.allDefEqs, envW5.defeqs d) → decl.structEtaDefEq? = some df → False := by
    intro decl df hall heta
    have hdf : envW5.defeqs df := hall df (by simp [VInductDecl.allDefEqs, heta])
    have hLhsB0 : peelLamsSt df.lhs = .bvar 0 := by
      unfold VInductDecl.structEtaDefEq? at heta
      cases hnr : (decl.isNonRecStruct && decl.largeElim) with
      | false => simp [hnr] at heta
      | true =>
        simp only [hnr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heta
        match hts : decl.types with
        | [it] =>
          rw [hts] at heta; dsimp only at heta
          match hcs : it.ctors with
          | [c] =>
            rw [hcs] at heta; injection heta with heq; subst heq
            exact peelLamsSt_lams _ _ (fun _ _ h => by cases h)
          | [] | _ :: _ :: _ => rw [hcs] at heta; cases heta
        | [] | _ :: _ :: _ => rw [hts] at heta; cases heta
    rcases envW5_defeq_cases_w hdf with
      rfl | ⟨_, hkE, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases hLhsB0
    · injection hkE with h; subst h; cases hLhsB0
    · cases hLhsB0
    · cases hLhsB0
    · rw [hNat0L] at hLhsB0; cases hLhsB0
    · rw [hNat1L] at hLhsB0; cases hLhsB0
    · cases hLhsB0
    · cases hLhsB0
    · cases hLhsB0
  refine ⟨hNoEta, fun {ivVal decl df} hf hnp hall hk => ?_⟩
  have h1 := lkenvW_mem_of_find_w hf
  simp only [lkenvW5, lkenvW4, lkenvW3, lkenvW2, lkenvW1, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at h1
  have hIvCases : ivVal = lkBoolIndValW ∨ ivVal = lkNatIndValW ∨ ivVal = lkEqIndValW := by
    rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, hEq0⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
      ⟨_, hEq0⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, hEq0⟩
    all_goals try cases h
    · injection hEq0 with hEq0; exact Or.inl hEq0
    · injection hEq0 with hEq0; exact Or.inr (Or.inl hEq0)
    · injection hEq0 with hEq0; exact Or.inr (Or.inr hEq0)
  have hDfMem : envW5.defeqs df := hall df (by simp [VInductDecl.allDefEqs, hk])
  have hKProps : ∃ it c, decl.types = [it] ∧ it.ctors = [c] ∧
      (peelLamsSt df.lhs).getAppFn = .const it.name.mkRec (VLevel.params decl.recUvars) ∧
      (∃ f0, peelLamsSt df.lhs = .app f0 (.bvar 0)) ∧
      peelLamsSt df.rhs = .bvar 1 ∧
      lamDepthWt df.lhs = decl.numParams + 3 := by
    unfold VInductDecl.kDefEq? at hk
    cases hK : decl.isK with
    | false => simp [hK] at hk
    | true =>
      simp only [hK, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hk
      match hts : decl.types with
      | [it] =>
        rw [hts] at hk; dsimp only at hk
        match hcs : it.ctors with
        | [c] =>
          rw [hcs] at hk; injection hk with heq; subst heq
          have hP := peelLamsSt_lams
            (decl.params.map decl.shiftRec ++ [decl.motiveBase it, decl.minorBase 0 c,
              VExpr.apps (.const it.name decl.indLvlsInRec)
                (VExpr.bvars decl.numParams 2 ++
                  c.indices.map fun idx => (decl.shiftRec idx).liftN 2 0)])
            (VExpr.apps (.const it.name.mkRec (VLevel.params decl.recUvars))
              (VExpr.bvars decl.numParams 3 ++ [.bvar 2, .bvar 1] ++
                (c.indices.map fun idx => (decl.shiftRec idx).liftN 2 0).map (·.liftN 1 0) ++
                [.bvar 0]))
            (fun A B => apps_ne_lam_st _ _ A B (fun _ _ h => by cases h))
          have hld : ∀ ts b, (∀ A B, b ≠ .lam A B) → lamDepthWt (VExpr.lams ts b) = ts.length := by
            intro ts b hnb; induction ts with
            | nil => cases b with | lam A B => exact absurd rfl (hnb A B) | _ => rfl
            | cons a ts' ih =>
              change lamDepthWt (.lam a (VExpr.lams ts' b)) = ts'.length + 1
              simp only [lamDepthWt, ih]
          refine ⟨it, c, rfl, hcs, ?_, ?_, peelLamsSt_lams _ _ (fun _ _ h => by cases h), ?_⟩
          · dsimp only; rw [hP, apps_getAppFn_st _ _ (fun _ _ h => by cases h)]
          · dsimp only; rw [hP]; exact ⟨_, by simp [VExpr.apps, List.foldl_append]; rfl⟩
          · dsimp only
            rw [hld _ _ (fun A B => apps_ne_lam_st _ _ A B (fun _ _ h => by cases h))]
            simp [VInductDecl.numParams]
        | [] | _ :: _ :: _ => rw [hcs] at hk; cases hk
      | [] | _ :: _ :: _ => rw [hts] at hk; cases hk
  obtain ⟨it, c, hts, _, hFn, ⟨f0, hLast⟩, hRhsB1, hDepth⟩ := hKProps
  -- Only `vEqDecl`'s K-rule satisfies all 3 (`hLast`, `hRhsB1`, `hFn`)!
  rcases envW5_defeq_cases_w hDfMem with
    rfl | ⟨_, hkE, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases hRhsB1
  · injection hkE with hEqK; subst hEqK
    change VExpr.const vNameEq.mkRec _ = _ at hFn
    injection hFn with hRecEq _; unfold VName.mkRec at hRecEq; injection hRecEq with hItEq _
    change 5 = decl.numParams + 3 at hDepth
    rcases hIvCases with rfl | rfl | rfl
    · simp [lkBoolIndValW] at hnp; omega
    · simp [lkNatIndValW] at hnp; omega
    · exact ⟨it, hts, hItEq.symm⟩
  · cases hRhsB1
  · cases hRhsB1
  · rw [hNat0L] at hLast; cases hLast
  · rw [hNat1R] at hRhsB1; cases hRhsB1
  · cases hLast
  · cases hRhsB1
  · cases hRhsB1

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 okLe5
#assert_std3 lkEqIndValW
#assert_std3 lkEqReflValW
#assert_std3 lkEqRecValW
#assert_std3 lkNatIndValW
#assert_std3 lkNatZeroValW
#assert_std3 lkNatSuccValW
#assert_std3 lkNatRecValW
#assert_std3 lkBoolIndValW
#assert_std3 lkBoolFalseValW
#assert_std3 lkBoolTrueValW
#assert_std3 lkBoolRecValW
#assert_std3 lkMyIdDefnValW
#assert_std3 lkenvW1
#assert_std3 lkenvW2
#assert_std3 lkenvW3
#assert_std3 lkenvW4
#assert_std3 lkenvW5
#assert_std3 envW5
#assert_std3 budW1
#assert_std3 budW2
#assert_std3 budW3
#assert_std3 budW4
#assert_std3 budW5
#assert_std3 respectsStdHooks_of_root_w
#assert_std3 respectsStdHooks_eq_w
#assert_std3 respectsStdHooks_nat_w
#assert_std3 respectsStdHooks_bool_w
#assert_std3 respectsStdHooks_false_w
#assert_std3 respectsStdHooks_myId_w
#assert_std3 vEqDecl_inductWFB_gen_w
#assert_std3 vNatDecl_inductWFB_gen_w
#assert_std3 vBoolDecl_inductWFB_gen_w
#assert_std3 vFalseDecl_inductWFB_gen_w
#assert_std3 lkName_eq_false_w
#assert_std3 vName_ne_of_root_w
#assert_std3 envBool_consts_lookup_w
#assert_std3 envBool_not_natOp_w
#assert_std3 natOps_of_no_ops_w
#assert_std3 trExprS_lkEqInd_w
#assert_std3 trExprS_lkEqRefl_w
#assert_std3 trExprS_lkEqRec_w
#assert_std3 trExprS_lkEqRecRule_w
#assert_std3 trExprS_lkNatRec_w
#assert_std3 trExprS_lkNatRecRules_w
#assert_std3 trExprS_lkBoolRec_w
#assert_std3 lkenvW1_addInduct_w
#assert_std3 lkenvW3_addInduct_w
#assert_std3 lkenvW4_addInduct_w
#assert_std3 lkenvW1_recWfStrong_w
#assert_std3 lkenvW_mem_of_find_w
#assert_std3 lkenvW1_noMultiField_w
#assert_std3 lkenvW3_noMultiField_w
#assert_std3 lkenvW4_noMultiField_w
#assert_std3 lkenvW5_guards_w
#assert_std3 lkenvW3_recWfStrong_w
#assert_std3 lkenvW4_recWfStrong_w
#assert_std3 envW5_hNoEtaEnv_and_hKLink_w

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitnessHelpers
