/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Prog
meta import LeanQbe.T.Native.Std3Guard

/-!
# Concrete Witness of `VEnvFaithfulLqb0` & `lkenv|_h` (`Spec/FaithfulLqb0Witness`)

Zero-ISA, `0` `import Lean`, `<= std3`, `0`-`sorry` closing BOTH semantic-layer gaps flagged by
the TCB panel:

1. **Concrete Non-Vacuous Inhabitant of Unmodified `VEnvFaithfulLqb0` (`envFaithfulLqb0`)**:
   - Extends `lqb0DefEnv.toVEnv envLqb0Base` (43 compiled pure-CIC `LQB0` interpreter `VDecl.defn`s
     over `envLqb0Base`, which already contains `Eq`, `Quot`, `Nat`, `Bool`, `Prod`, `PUnit`,
     `False`, `True`, `Iff`, `Nonempty`, `Exists`, `List`, `Res`, `Res.isOk`, `propext`,
     `Quot.sound`, and `Classical.choice`) with:
     - `Accel.runSafeLqb0 : Nat → Nat → Nat → Nat → Res (Prod.{0, 0} Nat Nat)`
     - `Accel.CallSafeWithin : Nat → Nat → Nat → Nat → Prop := vCallSafeWithinBody {}`
     - `Accel.CallSafe : Nat → Nat → Nat → Prop := vCallSafeBody {}`
   - **`exists_faithful_lqb0_bounded8`**: concrete `(ns, bud, env)` satisfying
     `WFStd3B (fun k => k ≤ 8) bud env ∧ VEnvFaithfulLqb0 (fun k => k ≤ 8) ns bud env`
     (unconditional `<= std3`, `0` `OmegaInaccessible`!).
   - **`exists_faithful_lqb0_unbounded`**: concrete `(ns, env)` satisfying
     `WFStd3StdHooks env ∧ VEnvFaithfulLqb0 (fun _ => True) ns VBudget.top env`.
   - Concrete positive (`progRet0` inhabited via `Eq.refl.{1} Bool Bool.true`) and negative
     (`progTrap` provably uninhabited in both bounded `≤ 8` and unbounded `OmegaInaccessible`)
     `CallSafeWithin` witnesses on `envFaithfulLqb0`.
2. **Concrete `LkExprClosedStd3` Sub-Environment Restriction, Concrete `LkSubEnvProj{B,Unbounded}`
   Inhabitants & Mutation Refutation**:
   - **`nv_sorryAx_polluted_subEnv_trEnvStd3`**: concrete `lkenvPolluted` polluted with `sorryAx`,
     `boom : False`, `.opaqueInfo`, and `.partialDef` — provably NOT globally translatable to any
     `WFStd3StdHooks` `VEnv` (under `OmegaInaccessible`) — whose sub-environment restriction
     `lkenv|_h := lkEnvRestrictClosedStd3 lkenvPolluted hClean` strips ALL four bad declarations
     (`find? = none`), satisfies `LkEnvClosedSafeStd3`, and genuinely translates
     (`TrEnvStd3 lkenv|_h envFaithfulLqb0 ∧ WFStd3StdHooks envFaithfulLqb0`)!
   - **`subEnvProjB8Concrete` & `subEnvProjUnboundedConcrete`**: concrete non-vacuous inhabitants
     of `LkSubEnvProjB (fun k => k ≤ 8) {}` and `LkSubEnvProjUnbounded {}` on
     `Dom lkenvSub := TrEnvStd3 lkenvSub envFaithfulLqb0`, positively accepting BOTH `True.intro`
     on `lkenvPolluted` (`nv_subEnvProj_polluted_dom_and_accept`) AND `Eq.refl.{1} Bool Bool.true`
     at `CallSafeWithin progRet0 emptyInBuf 0 4` on `sorryAx`-polluted `lkenvPollutedRefl`
     (`nv_subEnvProj_polluted_callSafeWithin_accept`), while rejecting `progTrap` unconditionally!
   - **`mutation_trSpecGate_no_std3_refuted[_of]`**: dropping `LkExprClosedStd3` from
     `lkTrSpecGate` admits `sorryAx` in a `VEnv.WF` (non-`WFStd3`) extension
     `envFaithfulWithSorryAx` of `envFaithfulLqb0`, genuinely typing `CallSafeWithin prog ...` via
     `VEnv.HasType 0 []` and formally refuting BOTH `LkKernelStd3Sound` AND `LkWhnfAccelTopSpec`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Witness

open LeanQbe.T.NatBytesCore
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Recs
open LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Compiler
open LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Prog
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs

public section

attribute [local irreducible] SDefEnv.sem

private theorem instL_nil {e : VExpr} (h : e.WF 0 0) : e.instL [] = e :=
  VExpr.instL_id (U := 0) h.1

private theorem hNatArrowTyB0 {bud : VBudget} {env : VEnv} {B : VExpr}
    (hS : VEnvHasSystemT bud env)
    (hB : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] B (.sort (.succ .zero))) :
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) []
      (.forallE (.const vNameNat []) B) (.sort (.succ .zero)) :=
  hArrowTyB hS.closed (IsDefEqB.closedN hS.closed hB).1 (hNatTyB hS) hB

/-! ## 1. Base Prelude Lookup & Budget Lifting Helpers -/

private theorem envEq_le_envLqb0Base : envEq.LE envLqb0Base :=
  VEnv.le_trans
    (VEnv.le_trans (VEnv.le_addQuot nv_quot_precond)
      (VEnv.le_trans (VInductDecl.le_addInduct vNatDecl_wf)
        (VEnv.le_trans (VInductDecl.le_addInduct vBoolDecl_wf)
          (VEnv.le_trans (VInductDecl.le_addInduct vProdDecl_wf)
            (VEnv.le_trans (VInductDecl.le_addInduct vPUnitDecl_wf)
              (VEnv.le_trans (VInductDecl.le_addInduct vFalseDecl_wf)
                (VEnv.le_trans (VInductDecl.le_addInduct vTrueDecl_wf)
                  (VEnv.le_trans nv_id_addDecl.le nv_id_rfl_addDecl.le))))))))
    (VEnv.le_trans envPrelude_le_envPreludeFullStd3 envPreludeFullStd3_le_envLqb0Base)

private theorem envTrue_le_envLqb0Base : envTrue.LE envLqb0Base :=
  VEnv.le_trans (VEnv.le_trans nv_id_addDecl.le nv_id_rfl_addDecl.le)
    (VEnv.le_trans envPrelude_le_envPreludeFullStd3 envPreludeFullStd3_le_envLqb0Base)

private theorem envLqb0Base_eq_const : envLqb0Base.constants vNameEq = some ⟨1, vEqType⟩ :=
  envEq_le_envLqb0Base.1 _ _ nv_quot_precond.1

private theorem envLqb0Base_eqRefl_const :
    envLqb0Base.constants vNameEqRefl = some ⟨1, vEqReflType⟩ :=
  envEq_le_envLqb0Base.1 _ _ nv_quot_precond.2.1

private theorem envLqb0Base_true_const :
    envLqb0Base.constants vNameTrue = some ⟨0, .sort .zero⟩ :=
  envTrue_le_envLqb0Base.1 _ _ (by
    simpa [envTrue, vTrueDecl, VInductDecl.indTypeExpr, VExpr.foralls] using
      (addInduct_const_lookup vTrueDecl_wf).1 0 (by simp [vTrueDecl]))

private theorem envLqb0Base_trueIntro_const :
    envLqb0Base.constants vNameTrueIntro = some ⟨0, .const vNameTrue []⟩ :=
  envTrue_le_envLqb0Base.1 _ _ (by
    simpa [envTrue, vTrueDecl, VInductDecl.ctorTypeExpr, VExpr.foralls, VExpr.apps, VExpr.bvars,
      VInductDecl.indLvls, VLevel.params, VInductDecl.numParams] using
      (addInduct_const_lookup vTrueDecl_wf).2.1 0 (by simp [vTrueDecl]) 0 (by simp [vTrueDecl]))

private theorem budEq8_lift_to_lqb0Base8 {c : VName} {us : List Nat}
    (hc : vNameRoot c = some "Eq".toUTF8.toList) (hok : budEq8.okConst c us) :
    budLqb0Base8.okConst c us := by
  have hneOf : ∀ (nm : VName) (s : String),
      vNameRoot nm = some s.toUTF8.toList → "Eq" ≠ s → c ≠ nm := fun nm s hnm hne heq => by
    subst heq; rw [hc] at hnm; injection hnm with h
    exact hne (String.toUTF8_toList_inj h)
  have hNotInd : ∀ (bud : VBudget) (decl : VInductDecl) (okInd : List Nat → Prop) (rd : String),
      (∀ it ∈ decl.types, vNameRoot it.name = some rd.toUTF8.toList ∧
        ∀ ct ∈ it.ctors, vNameRoot ct.name = some rd.toUTF8.toList) →
      "Eq" ≠ rd → bud.okConst c us →
      (addInductBudget (InBound := fun k => k ≤ 8) bud decl okInd).okConst c us :=
    fun bud decl okInd rd hrt hne hb => by
      have hAll : ∀ nm ∈ decl.allDeclaredNames, vNameRoot nm = some rd.toUTF8.toList := by
        intro nm hnm
        simp only [VInductDecl.allDeclaredNames, List.mem_append, List.mem_map,
          List.mem_flatMap] at hnm
        rcases hnm with (⟨it, hit, rfl⟩ | ⟨it, hit, ct, hct, rfl⟩) | ⟨it, hit, rfl⟩
        · exact (hrt it hit).1
        · exact (hrt it hit).2 ct hct
        · have h1 := (hrt it hit).1
          cases hnm' : it.name with
          | anonymous => rw [hnm'] at h1; cases h1
          | str _ _ => simpa [VName.mkRec, VName.appendStr, vNameRoot, hnm'] using h1
          | num _ _ => simpa [VName.mkRec, VName.appendStr, vNameRoot, hnm'] using h1
      have hnotmem : c ∉ decl.allDeclaredNames := fun hm => by
        have h0 := hAll c hm; rw [hc] at h0; injection h0 with heq
        exact hne (String.toUTF8_toList_inj heq)
      have h1 : decl.indNames.contains c = false := by
        cases h : decl.indNames.contains c with
        | false => rfl
        | true => exact False.elim (hnotmem (List.mem_append_left _ (List.mem_append_left _
            (List.elem_iff.mp h))))
      have h2 :
          (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c = false := by
        cases h : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c with
        | false => rfl
        | true => exact False.elim (hnotmem (List.mem_append_left _ (List.mem_append_right _
            (List.elem_iff.mp h))))
      have h3 : (decl.types.map fun it => it.name.mkRec).contains c = false := by
        cases h : (decl.types.map fun it => it.name.mkRec).contains c with
        | false => rfl
        | true => exact False.elim (hnotmem (List.mem_append_right _ (List.elem_iff.mp h)))
      dsimp only [addInductBudget]; rw [h1, h2, h3]; exact hb
  have hQ : budQuot8.okConst c us := by
    simp [budQuot8, hneOf vNameQuot "Quot" rfl (by decide),
      hneOf vNameQuotMk "Quot" rfl (by decide), hneOf vNameQuotInd "Quot" rfl (by decide),
      hneOf vNameQuotLift "Quot" rfl (by decide), hok]
  have hN := hNotInd budQuot8 vNatDecl (fun _ => True) "Nat"
    (fun it hit => by
      simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> rfl⟩)
    (by decide) hQ
  have hB := hNotInd budNat8 vBoolDecl (fun _ => True) "Bool"
    (fun it hit => by
      simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> rfl⟩)
    (by decide) hN
  have hP := hNotInd budBool8 vProdDecl okLe6 "Prod"
    (fun it hit => by
      simp only [vProdDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl⟩)
    (by decide) hB
  have hU := hNotInd budProd8 vPUnitDecl okLe6 "PUnit"
    (fun it hit => by
      simp only [vPUnitDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl⟩)
    (by decide) hP
  have hF := hNotInd budPUnit8 vFalseDecl (fun _ => True) "False"
    (fun it hit => by
      simp only [vFalseDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun _ hx => nomatch hx⟩)
    (by decide) hU
  have hT := hNotInd budFalse8 vTrueDecl (fun _ => True) "True"
    (fun it hit => by
      simp only [vTrueDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl⟩)
    (by decide) hF
  have hPre : budPrelude8.okConst c us := by
    simp [budPrelude8, budId8, hneOf vNameId "id" rfl (by decide),
      hneOf vNameIdRfl "id_rfl" rfl (by decide)]
    exact hT
  have hRes := budPreludeFullStd3_lift_to_lqb0Res8 hc (by decide) (by decide) (by decide)
    (budPrelude8_lift_to_fullStd3_8 hc (by decide) (by decide) (by decide)
      (by decide) (by decide) hPre)
  dsimp only [budLqb0Base8]
  split
  · trivial
  · exact hRes

private theorem budLqb0Base8_ok_eq1 : budLqb0Base8.okConst vNameEq [1] :=
  budEq8_lift_to_lqb0Base8 rfl
    (by simp [budEq8, addInductBudget, VInductDecl.indNames, vEqDecl, okLe6])

private theorem budLqb0Base8_ok_eqRefl1 : budLqb0Base8.okConst vNameEqRefl [1] :=
  budEq8_lift_to_lqb0Base8 rfl
    (by simp [budEq8, addInductBudget, VInductDecl.indNames, vEqDecl, okLe6])

private theorem budLqb0Base8_ok_trueIntro : budLqb0Base8.okConst vNameTrueIntro [] := by
  have hT : budTrue8.okConst vNameTrueIntro [] := by
    simp [budTrue8, addInductBudget, VInductDecl.indNames, vTrueDecl]
  have hneId : vNameTrueIntro ≠ vNameId := VName.mkStr2_ne_mkStr1 "True" "intro" "id"
  have hneIdRfl : vNameTrueIntro ≠ vNameIdRfl := VName.mkStr2_ne_mkStr1 "True" "intro" "id_rfl"
  have hPre : budPrelude8.okConst vNameTrueIntro [] := by
    simp [budPrelude8, budId8, hneId, hneIdRfl, hT]
  have hRes := budPreludeFullStd3_lift_to_lqb0Res8 (rk := "True") rfl
    (by decide) (by decide) (by decide)
    (budPrelude8_lift_to_fullStd3_8 (rk := "True") rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) hPre)
  dsimp only [budLqb0Base8]
  split
  · trivial
  · exact hRes

/-! ## 2. Concrete `envFaithfulLqb0` (`runSafeLqb0`, `CallSafeWithin`, `CallSafe`) -/

@[expose] def envLqb0Core : VEnv := lqb0DefEnv.toVEnv envLqb0Base
@[expose] def budLqb0Core8 : VBudget := lqb0DefEnv.toBudget budLqb0Base8

@[expose] def vNameRunSafeLqb0 : VName := accelName "runSafeLqb0"
@[expose] def vNameCallSafeWithin : VName := accelName "CallSafeWithin"
@[expose] def vNameCallSafe : VName := accelName "CallSafe"

@[expose] def vProdNatNat : VExpr :=
  VExpr.apps (.const vNameProd [.zero, .zero]) [.const vNameNat [], .const vNameNat []]

@[expose] def vResPairNatNat : VExpr := .app (.const vNameRes []) vProdNatNat

@[expose] def vRunSafeLqb0Type : VExpr :=
  let natTy := VExpr.const vNameNat []
  .forallE natTy (.forallE natTy (.forallE natTy (.forallE natTy vResPairNatNat)))

/-- Dispatch body mapping `(tag, (rc, out)) : Prod.{0,0} Nat (Prod.{0,0} Nat Nat)` (`bvar 0`)
into `Res (Prod.{0,0} Nat Nat)`: `0 ↦ Res.ok (rc, out)`, `1 ↦ Res.stuck`, `≥ 2 ↦ Res.outOfFuel`. -/
@[expose] def vDispatchResBody : VExpr :=
  let natTy := VExpr.const vNameNat []
  vNatRec vResPairNatNat
    (VExpr.apps (.const vNameResOk []) [vProdNatNat, vProdSnd natTy vProdNatNat (.bvar 0)])
    (.lam natTy (.lam vResPairNatNat
      (vNatRec vResPairNatNat
        (.app (.const vNameResStuck []) vProdNatNat)
        (.lam natTy (.lam vResPairNatNat (.app (.const vNameResOutOfFuel []) vProdNatNat)))
        (.bvar 1))))
    (vProdFst natTy vProdNatNat (.bvar 0))

/-- Full pure-CIC body of `Accel.runSafeLqb0` wrapping `Accel.s_runSafeLqb0Core`. -/
@[expose] def vRunSafeLqb0Body : VExpr :=
  let natTy := VExpr.const vNameNat []
  let coreApp := VExpr.apps (.const (accelName "s_runSafeLqb0Core") [])
    [.bvar 3, .bvar 2, .bvar 1, .bvar 0]
  .lam natTy (.lam natTy (.lam natTy (.lam natTy
    (.app (.lam tyRunRes.toVExpr vDispatchResBody) coreApp))))

@[expose] def vRunSafeLqb0DefEq : VDefEq :=
  ⟨0, .const vNameRunSafeLqb0 [], vRunSafeLqb0Body, vRunSafeLqb0Type⟩

@[expose] def envLqb0Run : VEnv :=
  (envLqb0Core.addConstRaw vNameRunSafeLqb0 ⟨0, vRunSafeLqb0Type⟩).addDefEq vRunSafeLqb0DefEq

@[expose] def budLqb0Run8 : VBudget :=
  { okConst := fun c us => if c = vNameRunSafeLqb0 then True else budLqb0Core8.okConst c us
  , okDefEq := fun df us => if df = vRunSafeLqb0DefEq then True else budLqb0Core8.okDefEq df us }

@[expose] def vCallSafeWithinDefEq : VDefEq :=
  ⟨0, .const vNameCallSafeWithin [], vCallSafeWithinBody {}, vCallSafeWithinType⟩

@[expose] def envLqb0Csw : VEnv :=
  (envLqb0Run.addConstRaw vNameCallSafeWithin ⟨0, vCallSafeWithinType⟩).addDefEq
    vCallSafeWithinDefEq

@[expose] def budLqb0Csw8 : VBudget :=
  { okConst := fun c us => if c = vNameCallSafeWithin then True else budLqb0Run8.okConst c us
  , okDefEq := fun df us => if df = vCallSafeWithinDefEq then True else budLqb0Run8.okDefEq df us }

@[expose] def vCallSafeDefEq : VDefEq :=
  ⟨0, .const vNameCallSafe [], vCallSafeBody {}, vCallSafeType⟩

/-- **Concrete `VEnvFaithfulLqb0` Environment (`envFaithfulLqb0`)**:
full-`std3` prelude (`Eq`, `Quot`, `Nat`, `Bool`, `Prod`, `PUnit`, `False`, `True`, `Iff`,
`Nonempty`, `Exists`, `List`, `Res`, `Res.isOk`, `propext`, `Quot.sound`, `Classical.choice`)
plus the 43 compiled System-T `LQB0` interpreter `VDecl.defn`s plus `Accel.runSafeLqb0`,
`Accel.CallSafeWithin`, and `Accel.CallSafe`! -/
@[expose] def envFaithfulLqb0 : VEnv :=
  (envLqb0Csw.addConstRaw vNameCallSafe ⟨0, vCallSafeType⟩).addDefEq vCallSafeDefEq

/-- Matching bounded (`Sort 0 .. Sort 8`) budget for `envFaithfulLqb0`. -/
@[expose] def budFaithfulLqb0_8 : VBudget :=
  { okConst := fun c us => if c = vNameCallSafe then True else budLqb0Csw8.okConst c us
  , okDefEq := fun df us => if df = vCallSafeDefEq then True else budLqb0Csw8.okDefEq df us }

/-! ### Well-Formedness (`WFStd3B (≤ 8)` & `WFStd3StdHooks`) of `envFaithfulLqb0` -/

private theorem envLqb0Core_wf_bundle :
    WFStd3B (fun k => k ≤ 8) budLqb0Core8 envLqb0Core ∧
    WFStd3StdHooks envLqb0Core ∧
    envLqb0Base.LE envLqb0Core ∧
    budLqb0Base8.LE budLqb0Core8 ∧
    SConstTyped budLqb0Core8 envLqb0Core (sigOf lqb0DefEnv) :=
  lqb0DefEnv.wf_and_le lqb0DefEnv_allAccelFresh

private theorem envLqb0Base_none_of_accel (s : String) :
    envLqb0Base.constants (accelName s) = none :=
  envLqb0Base_const_none_of_root (vNameRoot_accelName s)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem envLqb0Core_const_none_of_not_mem (s : String)
    (hnot : accelName s ∉ lqb0DefEnv.names) :
    envLqb0Core.constants (accelName s) = none := by
  have hgo : ∀ {sig : List SConst} (ds : SDefEnv sig),
      accelName s ∉ ds.names → (ds.toVEnv envLqb0Base).constants (accelName s) = none := by
    intro sig ds hnm
    induction ds with
    | base => exact envLqb0Base_none_of_accel s
    | defn prev nm τ body ih =>
      have hne : accelName s ≠ nm := fun h => hnm (h ▸ List.mem_cons_self)
      simp only [SDefEnv.toVEnv, VEnv.addDefEq, VEnv.addConstRaw, hne, ↓reduceIte]
      exact ih fun hm => hnm (List.mem_cons_of_mem nm hm)
  exact hgo lqb0DefEnv hnot

private theorem accel_not_mem_lqb0DefEnv (s : String)
    (hnot : s ∉ ["s_runSafeLqb0Core", "s_initState", "s_fnsRegsOk", "s_runSteps", "s_stepMod0",
     "s_stepCtrl", "s_stepAluMem", "s_evalBinOp", "s_storeLE", "s_loadLE", "s_sliceRegs",
     "s_listLenInstr", "s_getInstr", "s_getFn", "s_decodeMod0", "s_decodeFns",
     "s_decodeInstrs", "s_readWord64", "s_encodeBytesNat", "s_decodeBytesNatAux",
     "s_sizedBytesLen", "s_sizedBytesLenAux", "s_setNat", "s_nthNat",
     "s_listTakeNat", "s_listDropNat", "s_listRepZero", "s_listAppNat", "s_listLenNat",
     "s_bitOp", "s_bitAux", "s_shr", "s_shl", "s_pow2",
     "s_mod", "s_div", "s_divAux", "s_beq", "s_ble", "s_mul", "s_sub", "s_pred", "s_add"]) :
    accelName s ∉ lqb0DefEnv.names := by
  intro hm
  have hNames : lqb0DefEnv.names =
      (["s_runSafeLqb0Core", "s_initState", "s_fnsRegsOk", "s_runSteps", "s_stepMod0",
        "s_stepCtrl", "s_stepAluMem", "s_evalBinOp", "s_storeLE", "s_loadLE", "s_sliceRegs",
        "s_listLenInstr", "s_getInstr", "s_getFn", "s_decodeMod0", "s_decodeFns",
        "s_decodeInstrs", "s_readWord64", "s_encodeBytesNat", "s_decodeBytesNatAux",
        "s_sizedBytesLen", "s_sizedBytesLenAux", "s_setNat", "s_nthNat",
        "s_listTakeNat", "s_listDropNat", "s_listRepZero", "s_listAppNat", "s_listLenNat",
        "s_bitOp", "s_bitAux", "s_shr", "s_shl", "s_pow2",
        "s_mod", "s_div", "s_divAux", "s_beq", "s_ble", "s_mul", "s_sub", "s_pred", "s_add"]).map
      accelName := rfl
  rw [hNames] at hm
  obtain ⟨t, ht, heq⟩ := List.mem_map.mp hm
  exact hnot (accelName_inj heq ▸ ht)

private theorem envLqb0Core_runSafeLqb0_none : envLqb0Core.constants vNameRunSafeLqb0 = none :=
  envLqb0Core_const_none_of_not_mem "runSafeLqb0"
    (accel_not_mem_lqb0DefEnv "runSafeLqb0" (by decide))

private theorem envLqb0Run_csw_none : envLqb0Run.constants vNameCallSafeWithin = none := by
  have hne : vNameCallSafeWithin ≠ vNameRunSafeLqb0 := fun h =>
    (by decide : "CallSafeWithin" ≠ "runSafeLqb0") (accelName_inj h)
  simp only [envLqb0Run, VEnv.addDefEq, VEnv.addConstRaw, hne, ↓reduceIte]
  exact envLqb0Core_const_none_of_not_mem "CallSafeWithin"
    (accel_not_mem_lqb0DefEnv "CallSafeWithin" (by decide))

private theorem envLqb0Csw_cs_none : envLqb0Csw.constants vNameCallSafe = none := by
  have hne1 : vNameCallSafe ≠ vNameCallSafeWithin := fun h =>
    (by decide : "CallSafe" ≠ "CallSafeWithin") (accelName_inj h)
  have hne2 : vNameCallSafe ≠ vNameRunSafeLqb0 := fun h =>
    (by decide : "CallSafe" ≠ "runSafeLqb0") (accelName_inj h)
  simp only [envLqb0Csw, envLqb0Run, VEnv.addDefEq, VEnv.addConstRaw, hne1, hne2, ↓reduceIte]
  exact envLqb0Core_const_none_of_not_mem "CallSafe"
    (accel_not_mem_lqb0DefEnv "CallSafe" (by decide))

private theorem hResPairTyB {bud : VBudget} {env : VEnv} {Γ : List VExpr}
    (hS : VEnvHasSystemT bud env) (hR : VEnvHasRes bud env) :
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ vResPairNatNat (.sort (.succ .zero)) := by
  have hRC : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ (.const vNameRes [])
      (.forallE (.sort (.succ .zero)) (.sort (.succ .zero))) :=
    .constDF hR.res_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil hR.ok_res
  exact .appDF hRC (hProdTyB hS (hNatTyB hS) (hNatTyB hS))

private theorem hResOkPairB {bud : VBudget} {env : VEnv} {Γ : List VExpr}
    (hS : VEnvHasSystemT bud env) (hR : VEnvHasRes bud env) {v : VExpr}
    (hv : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ v vProdNatNat) :
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ
      (VExpr.apps (.const vNameResOk []) [vProdNatNat, v]) vResPairNatNat := by
  have hOkC : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ (.const vNameResOk [])
      (.forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.app (.const vNameRes []) (.bvar 1)))) :=
    .constDF hR.ok_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil hR.ok_ok
  have h1 := IsDefEqB.appDF hOkC (hProdTyB hS (hNatTyB hS) (hNatTyB hS))
  simp [VExpr.inst] at h1
  have h2 := IsDefEqB.appDF h1 hv
  simp [VExpr.inst] at h2
  exact h2

private theorem hResStuckPairB {bud : VBudget} {env : VEnv} {Γ : List VExpr}
    (hS : VEnvHasSystemT bud env) (hR : VEnvHasRes bud env) :
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ
      (.app (.const vNameResStuck []) vProdNatNat) vResPairNatNat := by
  have hStC : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ (.const vNameResStuck [])
      (.forallE (.sort (.succ .zero)) (.app (.const vNameRes []) (.bvar 0))) :=
    .constDF hR.stuck_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil hR.ok_stuck
  exact .appDF hStC (hProdTyB hS (hNatTyB hS) (hNatTyB hS))

private theorem hResOofPairB {bud : VBudget} {env : VEnv} {Γ : List VExpr}
    (hS : VEnvHasSystemT bud env) (hR : VEnvHasRes bud env) :
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ
      (.app (.const vNameResOutOfFuel []) vProdNatNat) vResPairNatNat := by
  have hOofC : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ (.const vNameResOutOfFuel [])
      (.forallE (.sort (.succ .zero)) (.app (.const vNameRes []) (.bvar 0))) :=
    .constDF hR.oof_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil hR.ok_oof
  exact .appDF hOofC (hProdTyB hS (hNatTyB hS) (hNatTyB hS))

private theorem vDispatchResBody_hasTypeB {bud : VBudget} {env : VEnv} {Γ : List VExpr}
    (hS : VEnvHasSystemT bud env) (hR : VEnvHasRes bud env) :
    HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) (tyRunRes.toVExpr :: Γ)
      vDispatchResBody vResPairNatNat := by
  have hResCl : vResPairNatNat.ClosedN 0 := ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩
  have hPairCl : vProdNatNat.ClosedN 0 := ⟨⟨trivial, trivial⟩, trivial⟩
  have hRunCl : tyRunRes.toVExpr.ClosedN 0 := tyRunRes.toVExpr_wf.2
  have hResT : ∀ Δ, HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Δ
      vResPairNatNat (.sort (.succ .zero)) := fun _ => hResPairTyB hS hR
  have hFst : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) (tyRunRes.toVExpr :: Γ)
      (vProdFst (.const vNameNat []) vProdNatNat (.bvar 0)) (.const vNameNat []) :=
    vProdFst_hasTypeB hS trivial hPairCl (hNatTyB hS) (hProdTyB hS (hNatTyB hS) (hNatTyB hS))
      (bvar0_closed hRunCl)
  have hSnd : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) (tyRunRes.toVExpr :: Γ)
      (vProdSnd (.const vNameNat []) vProdNatNat (.bvar 0)) vProdNatNat :=
    vProdSnd_hasTypeB hS trivial hPairCl (hNatTyB hS) (hProdTyB hS (hNatTyB hS) (hNatTyB hS))
      (bvar0_closed hRunCl)
  have hInner : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0)
      (vResPairNatNat :: .const vNameNat [] :: tyRunRes.toVExpr :: Γ)
      (vNatRec vResPairNatNat (.app (.const vNameResStuck []) vProdNatNat)
        (.lam (.const vNameNat []) (.lam vResPairNatNat
          (.app (.const vNameResOutOfFuel []) vProdNatNat))) (.bvar 1))
      vResPairNatNat :=
    vNatRec_hasTypeB hS hResCl (hResT _) (hResStuckPairB hS hR)
      (.lamDF (by decide) (hNatTyB hS) (.lamDF (by decide) (hResT _) (hResOofPairB hS hR)))
      (bvar1_closed trivial)
  exact vNatRec_hasTypeB hS hResCl (hResT _) (hResOkPairB hS hR hSnd)
    (.lamDF (by decide) (hNatTyB hS) (.lamDF (by decide) (hResT _) hInner)) hFst

private theorem envLqb0Run_wf :
    WFStd3B (fun k => k ≤ 8) budLqb0Run8 envLqb0Run ∧
    WFStd3StdHooks envLqb0Run ∧
    envLqb0Core.LE envLqb0Run ∧
    budLqb0Core8.LE budLqb0Run8 := by
  obtain ⟨hWfB, hWfU, hLeE, hLeB, hSigT⟩ := envLqb0Core_wf_bundle
  have hSys := envLqb0Base_hasSystemT_bud8.mono hLeB hLeE hWfU.closed
  have hRes := envLqb0Base_hasRes_bud8.mono hLeB hLeE
  have hTyWf : vRunSafeLqb0Type.WF 0 0 := VExpr.wf_of_wfBool (by decide)
  have hBodyWf : vRunSafeLqb0Body.WF 0 0 := VExpr.wf_of_wfBool (by decide)
  have hBodyTy : HasTypeB (fun k => k ≤ 8) budLqb0Core8 envLqb0Core 0 (fun _ => 0) []
      vRunSafeLqb0Body vRunSafeLqb0Type := by
    have hCoreC : HasTypeB (fun k => k ≤ 8) budLqb0Core8 envLqb0Core 0 (fun _ => 0)
        [.const vNameNat [], .const vNameNat [], .const vNameNat [], .const vNameNat []]
        (.const (accelName "s_runSafeLqb0Core") [])
        (STy.arrow .nat (.arrow .nat (.arrow .nat (.arrow .nat tyRunRes)))).toVExpr := by
      have h0 := IsDefEqB.constDF (InBound := fun k => k ≤ 8) (bud := budLqb0Core8)
        (env := envLqb0Core) (U := 0) (v := fun _ => 0)
        (Γ := [.const vNameNat [], .const vNameNat [], .const vNameNat [], .const vNameNat []])
        (hSigT .zero).1 rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil (hSigT .zero).2
      dsimp only [SRef.name] at h0
      rwa [instL_nil
        (STy.arrow .nat (.arrow .nat (.arrow .nat (.arrow .nat tyRunRes)))).toVExpr_wf] at h0
    have hCoreApp : HasTypeB (fun k => k ≤ 8) budLqb0Core8 envLqb0Core 0 (fun _ => 0)
        [.const vNameNat [], .const vNameNat [], .const vNameNat [], .const vNameNat []]
        (VExpr.apps (.const (accelName "s_runSafeLqb0Core") [])
          [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
        tyRunRes.toVExpr := by
      have hb3 : HasTypeB (fun k => k ≤ 8) budLqb0Core8 envLqb0Core 0 (fun _ => 0)
          [.const vNameNat [], .const vNameNat [], .const vNameNat [], .const vNameNat []]
          (.bvar 3) (.const vNameNat []) :=
        .bvar (.succ (.succ (.succ .zero)))
      have h1 := IsDefEqB.appDF hCoreC hb3
      simp [inst_closed0 (STy.arrow .nat (.arrow .nat (.arrow .nat tyRunRes))).toVExpr_wf.2] at h1
      have h2 := IsDefEqB.appDF h1 (bvar2_closed trivial)
      simp [inst_closed0 (STy.arrow .nat (.arrow .nat tyRunRes)).toVExpr_wf.2] at h2
      have h3 := IsDefEqB.appDF h2 (bvar1_closed trivial)
      simp [inst_closed0 (STy.arrow .nat tyRunRes).toVExpr_wf.2] at h3
      have h4 := IsDefEqB.appDF h3 (bvar0_closed trivial)
      simp [inst_closed0 tyRunRes.toVExpr_wf.2] at h4
      exact h4
    have hDispLam : HasTypeB (fun k => k ≤ 8) budLqb0Core8 envLqb0Core 0 (fun _ => 0)
        [.const vNameNat [], .const vNameNat [], .const vNameNat [], .const vNameNat []]
        (.lam tyRunRes.toVExpr vDispatchResBody) (.forallE tyRunRes.toVExpr vResPairNatNat) :=
      .lamDF (by decide) (tyRunRes.toVExpr_hasTypeB hSys) (vDispatchResBody_hasTypeB hSys hRes)
    have hApp := IsDefEqB.appDF hDispLam hCoreApp
    have hResCl : vResPairNatNat.ClosedN 0 := ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩
    rw [inst_closed0 hResCl] at hApp
    exact .lamDF (by decide) (hNatTyB hSys) (.lamDF (by decide) (hNatTyB hSys)
      (.lamDF (by decide) (hNatTyB hSys) (.lamDF (by decide) (hNatTyB hSys) hApp)))
  have hTySort : envLqb0Core.HasType 0 [] vRunSafeLqb0Type (.sort (.succ .zero)) :=
    (hNatArrowTyB0 hSys (hNatArrowTyB0 hSys (hNatArrowTyB0 hSys
      (hNatArrowTyB0 hSys (hResPairTyB hSys hRes))))).toIsDefEq
  have hHooks : RespectsStdHooks (.defn vNameRunSafeLqb0 0 vRunSafeLqb0Type vRunSafeLqb0Body) :=
    respectsStdHooks_of_root_ne (root := "Accel")
      (fun c hc => by simp only [declDeclaredNames, List.mem_singleton] at hc; subst hc; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hCoreConst : envLqb0Core.constants (accelName "s_runSafeLqb0Core") =
      some ⟨0, (STy.arrow .nat (.arrow .nat (.arrow .nat (.arrow .nat tyRunRes)))).toVExpr⟩ := by
    simpa [SRef.name] using (hSigT .zero).1
  have hTyHC : vRunSafeLqb0Type.hasConst (fun n => (envLqb0Core.constants n).isNone) = false := by
    simp [vRunSafeLqb0Type, vResPairNatNat, vProdNatNat, VExpr.apps, VExpr.hasConst,
      hSys.nat_const, hSys.prod_const, hRes.res_const]
  have hBodyHC : vRunSafeLqb0Body.hasConst (fun n => (envLqb0Core.constants n).isNone) = false := by
    simp [vRunSafeLqb0Body, vDispatchResBody, STy.toVExpr, vResPairNatNat,
      vProdNatNat, vNatRec, vProdFst, vProdSnd, vProdRec, VExpr.apps, VExpr.hasConst,
      hSys.nat_const, hSys.natRec_const, hSys.prod_const, hSys.prodRec_const,
      hRes.res_const, hRes.ok_const, hRes.stuck_const, hRes.oof_const, hCoreConst]
  have hStepLeB : budLqb0Core8.LE budLqb0Run8 := by
    refine ⟨fun c us hok => ?_, fun df us hok => ?_⟩
    · dsimp only [budLqb0Run8]; split
      · trivial
      · exact hok
    · dsimp only [budLqb0Run8]; split
      · trivial
      · exact hok
  refine ⟨.decl hWfB (.defn envLqb0Core_runSafeLqb0_none hHooks hTyWf hBodyWf hTyHC hBodyHC
      (fun c us hne hok => by simp only [budLqb0Run8, hne, ↓reduceIte] at hok; exact hok)
      (fun df us hne hok => by
        have hne' : df ≠ vRunSafeLqb0DefEq := hne
        simp only [budLqb0Run8, hne', ↓reduceIte] at hok; exact hok)
      (fun us hlen _ => by
        have hnil : us = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil
        have hv0 : (fun i => ([] : List Nat).getD i 0) = (fun _ => 0) := by funext i; rfl
        rw [hv0]; exact hBodyTy)),
    .decl (d := .defn vNameRunSafeLqb0 0 vRunSafeLqb0Type vRunSafeLqb0Body) hWfU trivial hHooks
      (.defn envLqb0Core_runSafeLqb0_none hTySort hBodyTy.toIsDefEq hTyWf hBodyWf),
    VEnv.le_trans (VEnv.le_addConstRaw envLqb0Core_runSafeLqb0_none) (VEnv.le_addDefEq _ _),
    hStepLeB⟩

private theorem envLqb0Csw_wf :
    WFStd3B (fun k => k ≤ 8) budLqb0Csw8 envLqb0Csw ∧
    WFStd3StdHooks envLqb0Csw ∧
    envLqb0Run.LE envLqb0Csw ∧
    budLqb0Run8.LE budLqb0Csw8 := by
  obtain ⟨hCoreWfB, hCoreWfU, hBaseToCoreE, hBaseToCoreB, _⟩ := envLqb0Core_wf_bundle
  obtain ⟨hWfB, hWfU, hCoreToRunE, hCoreToRunB⟩ := envLqb0Run_wf
  have hBaseToRunE : envLqb0Base.LE envLqb0Run := VEnv.le_trans hBaseToCoreE hCoreToRunE
  have hBaseToRunB : budLqb0Base8.LE budLqb0Run8 :=
    ⟨fun c us h => hCoreToRunB.1 c us (hBaseToCoreB.1 c us h),
     fun df us h => hCoreToRunB.2 df us (hBaseToCoreB.2 df us h)⟩
  have hSys := envLqb0Base_hasSystemT_bud8.mono hBaseToRunB hBaseToRunE hWfU.closed
  have hRes := envLqb0Base_hasRes_bud8.mono hBaseToRunB hBaseToRunE
  have hTyWf : vCallSafeWithinType.WF 0 0 := VExpr.wf_of_wfBool (by decide)
  have hBodyWf : (vCallSafeWithinBody {}).WF 0 0 := VExpr.wf_of_wfBool (by decide)
  have hBodyTy : HasTypeB (fun k => k ≤ 8) budLqb0Run8 envLqb0Run 0 (fun _ => 0) []
      (vCallSafeWithinBody {}) vCallSafeWithinType := by
    let Γ4 := [VExpr.const vNameNat [], .const vNameNat [], .const vNameNat [], .const vNameNat []]
    have hRunC : HasTypeB (fun k => k ≤ 8) budLqb0Run8 envLqb0Run 0 (fun _ => 0) Γ4
        (.const vNameRunSafeLqb0 []) vRunSafeLqb0Type := by
      have h0 := IsDefEqB.constDF (InBound := fun k => k ≤ 8) (bud := budLqb0Run8)
        (env := envLqb0Run) (U := 0) (v := fun _ => 0) (Γ := Γ4) (c := vNameRunSafeLqb0)
        (ci := ⟨0, vRunSafeLqb0Type⟩)
        (by simp [envLqb0Run, VEnv.addDefEq, VEnv.addConstRaw]) rfl rfl
        (fun _ h => by cases h) (fun _ h => by cases h) .nil (by simp [budLqb0Run8])
      dsimp only [VConstant.type] at h0
      rwa [instL_nil (VExpr.wf_of_wfBool (by decide : vRunSafeLqb0Type.wfBool 0 0 = true))] at h0
    have hRunApp : HasTypeB (fun k => k ≤ 8) budLqb0Run8 envLqb0Run 0 (fun _ => 0) Γ4
        (VExpr.apps (.const vNameRunSafeLqb0 []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
        vResPairNatNat := by
      have hb3 : HasTypeB (fun k => k ≤ 8) budLqb0Run8 envLqb0Run 0 (fun _ => 0) Γ4
          (.bvar 3) (.const vNameNat []) := .bvar (.succ (.succ (.succ .zero)))
      have h1 := IsDefEqB.appDF hRunC hb3
      have h2 := IsDefEqB.appDF h1 (bvar2_closed trivial)
      have h3 := IsDefEqB.appDF h2 (bvar1_closed trivial)
      have h4 := IsDefEqB.appDF h3 (bvar0_closed trivial)
      have hResCl : vResPairNatNat.ClosedN 0 := ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩
      simp [inst_closed0 hResCl] at h4
      exact h4
    have hIsOkC : HasTypeB (fun k => k ≤ 8) budLqb0Run8 envLqb0Run 0 (fun _ => 0) Γ4
        (.const vNameResIsOk []) vResIsOkType :=
      .constDF hRes.isOk_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil
        hRes.ok_isOk
    have hIsOk1 := IsDefEqB.appDF hIsOkC (hProdTyB hSys (hNatTyB hSys) (hNatTyB hSys))
    simp [VExpr.inst, VExpr.liftN_zero] at hIsOk1
    have hIsOkApp := IsDefEqB.appDF hIsOk1 hRunApp
    have hEqC : HasTypeB (fun k => k ≤ 8) budLqb0Run8 envLqb0Run 0 (fun _ => 0) Γ4
        (.const vNameEq [.succ .zero]) (vEqType.instL [.succ .zero]) :=
      .constDF (hBaseToRunE.1 _ _ envLqb0Base_eq_const) rfl rfl
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (.cons (fun _ => rfl) .nil)
        (by simpa [VLevel.eval] using hBaseToRunB.1 _ _ budLqb0Base8_ok_eq1)
    have hEqApp := IsDefEqB.appDF (.appDF (.appDF hEqC (hBoolTyB hSys)) hIsOkApp) (hBoolTrueB hSys)
    exact .lamDF (by decide) (hNatTyB hSys) (.lamDF (by decide) (hNatTyB hSys)
      (.lamDF (by decide) (hNatTyB hSys) (.lamDF (by decide) (hNatTyB hSys) hEqApp)))
  have hTySort : envLqb0Run.HasType 0 [] vCallSafeWithinType (.sort (.succ .zero)) := by
    have hProp : HasTypeB (fun k => k ≤ 8) budLqb0Run8 envLqb0Run 0 (fun _ => 0) []
        (.sort .zero) (.sort (.succ .zero)) :=
      .sortDF trivial trivial (fun _ => rfl) (by decide)
    exact (hNatArrowTyB0 hSys (hNatArrowTyB0 hSys (hNatArrowTyB0 hSys
      (hNatArrowTyB0 hSys hProp)))).toIsDefEq
  have hHooks : RespectsStdHooks (.defn vNameCallSafeWithin 0 vCallSafeWithinType
      (vCallSafeWithinBody {})) :=
    respectsStdHooks_of_root_ne (root := "Accel")
      (fun c hc => by simp only [declDeclaredNames, List.mem_singleton] at hc; subst hc; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hTyHC : vCallSafeWithinType.hasConst (fun n => (envLqb0Run.constants n).isNone) = false := by
    simp [vCallSafeWithinType, VExpr.hasConst, hSys.nat_const]
  have hRunConst : envLqb0Run.constants vNameRunSafeLqb0 = some ⟨0, vRunSafeLqb0Type⟩ := by
    simp [envLqb0Run, VEnv.addDefEq, VEnv.addConstRaw]
  have hBodyHC : (vCallSafeWithinBody {}).hasConst (fun n => (envLqb0Run.constants n).isNone) =
      false := by
    have hRunEq : lkNameToVName ({} : LkAccelNames).runSafeLqb0Name = vNameRunSafeLqb0 := rfl
    have hNatEq : lkNameToVName ({} : LkAccelNames).natName = vNameNat := rfl
    have hProdEq : lkNameToVName ({} : LkAccelNames).prodName = vNameProd := rfl
    have hIsOkEq : VName.mkStr2 "Res" "isOk" = vNameResIsOk := rfl
    simp [vCallSafeWithinBody, VExpr.apps, VExpr.hasConst, hRunEq, hNatEq, hProdEq, hIsOkEq,
      hSys.nat_const, hSys.prod_const, hSys.hasBool.bool_const, hSys.hasBool.true_const,
      hRes.isOk_const, hBaseToRunE.1 _ _ envLqb0Base_eq_const, hRunConst]
  have hStepLeB : budLqb0Run8.LE budLqb0Csw8 := by
    refine ⟨fun c us hok => ?_, fun df us hok => ?_⟩
    · dsimp only [budLqb0Csw8]; split
      · trivial
      · exact hok
    · dsimp only [budLqb0Csw8]; split
      · trivial
      · exact hok
  refine ⟨.decl hWfB (.defn envLqb0Run_csw_none hHooks hTyWf hBodyWf hTyHC hBodyHC
      (fun c us hne hok => by simp only [budLqb0Csw8, hne, ↓reduceIte] at hok; exact hok)
      (fun df us hne hok => by
        have hne' : df ≠ vCallSafeWithinDefEq := hne
        simp only [budLqb0Csw8, hne', ↓reduceIte] at hok; exact hok)
      (fun us hlen _ => by
        have hnil : us = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil
        have hv0 : (fun i => ([] : List Nat).getD i 0) = (fun _ => 0) := by funext i; rfl
        rw [hv0]; exact hBodyTy)),
    .decl (d := .defn vNameCallSafeWithin 0 vCallSafeWithinType (vCallSafeWithinBody {}))
      hWfU trivial hHooks
      (.defn envLqb0Run_csw_none hTySort hBodyTy.toIsDefEq hTyWf hBodyWf),
    VEnv.le_trans (VEnv.le_addConstRaw envLqb0Run_csw_none) (VEnv.le_addDefEq _ _),
    hStepLeB⟩

private theorem envFaithfulLqb0_wf_bundle :
    WFStd3B (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 ∧
    WFStd3StdHooks envFaithfulLqb0 ∧
    envLqb0Csw.LE envFaithfulLqb0 ∧
    budLqb0Csw8.LE budFaithfulLqb0_8 := by
  obtain ⟨_, _, hBaseToCoreE, hBaseToCoreB, _⟩ := envLqb0Core_wf_bundle
  obtain ⟨_, _, hCoreToRunE, hCoreToRunB⟩ := envLqb0Run_wf
  obtain ⟨hWfB, hWfU, hRunToCswE, hRunToCswB⟩ := envLqb0Csw_wf
  have hBaseToCswE : envLqb0Base.LE envLqb0Csw :=
    VEnv.le_trans hBaseToCoreE (VEnv.le_trans hCoreToRunE hRunToCswE)
  have hBaseToCswB : budLqb0Base8.LE budLqb0Csw8 :=
    ⟨fun c us h => hRunToCswB.1 c us (hCoreToRunB.1 c us (hBaseToCoreB.1 c us h)),
     fun df us h => hRunToCswB.2 df us (hCoreToRunB.2 df us (hBaseToCoreB.2 df us h))⟩
  have hSys := envLqb0Base_hasSystemT_bud8.mono hBaseToCswB hBaseToCswE hWfU.closed
  have hEx0 := envLqb0Base_hasExists_bud8
  have hEx : VEnvHasExists budLqb0Csw8 envLqb0Csw :=
    { exists_const := hBaseToCswE.1 _ _ hEx0.exists_const
    , rec_const := hBaseToCswE.1 _ _ hEx0.rec_const
    , ok_exists1 := hBaseToCswB.1 _ _ hEx0.ok_exists1
    , ok_rec1 := hBaseToCswB.1 _ _ hEx0.ok_rec1 }
  have hTyWf : vCallSafeType.WF 0 0 := VExpr.wf_of_wfBool (by decide)
  have hBodyWf : (vCallSafeBody {}).WF 0 0 := VExpr.wf_of_wfBool (by decide)
  have hBodyTy : HasTypeB (fun k => k ≤ 8) budLqb0Csw8 envLqb0Csw 0 (fun _ => 0) []
      (vCallSafeBody {}) vCallSafeType := by
    let Γ3 := [VExpr.const vNameNat [], .const vNameNat [], .const vNameNat []]
    let Γ4 := VExpr.const vNameNat [] :: Γ3
    have hCswC : HasTypeB (fun k => k ≤ 8) budLqb0Csw8 envLqb0Csw 0 (fun _ => 0) Γ4
        (.const vNameCallSafeWithin []) vCallSafeWithinType := by
      have h0 := IsDefEqB.constDF (InBound := fun k => k ≤ 8) (bud := budLqb0Csw8)
        (env := envLqb0Csw) (U := 0) (v := fun _ => 0) (Γ := Γ4) (c := vNameCallSafeWithin)
        (ci := ⟨0, vCallSafeWithinType⟩)
        (by simp [envLqb0Csw, VEnv.addDefEq, VEnv.addConstRaw]) rfl rfl
        (fun _ h => by cases h) (fun _ h => by cases h) .nil (by simp [budLqb0Csw8])
      dsimp only [VConstant.type] at h0
      rwa [instL_nil
        (VExpr.wf_of_wfBool (by decide : vCallSafeWithinType.wfBool 0 0 = true))] at h0
    have hWithin : HasTypeB (fun k => k ≤ 8) budLqb0Csw8 envLqb0Csw 0 (fun _ => 0) Γ4
        (VExpr.apps (.const vNameCallSafeWithin []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
        (.sort .zero) := by
      have hb3 : HasTypeB (fun k => k ≤ 8) budLqb0Csw8 envLqb0Csw 0 (fun _ => 0) Γ4
          (.bvar 3) (.const vNameNat []) := .bvar (.succ (.succ (.succ .zero)))
      exact .appDF (.appDF (.appDF (.appDF hCswC hb3) (bvar2_closed trivial))
        (bvar1_closed trivial)) (bvar0_closed trivial)
    have hPred : HasTypeB (fun k => k ≤ 8) budLqb0Csw8 envLqb0Csw 0 (fun _ => 0) Γ3
        (.lam (.const vNameNat [])
          (VExpr.apps (.const vNameCallSafeWithin []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0]))
        (.forallE (.const vNameNat []) (.sort .zero)) :=
      .lamDF (by decide) (hNatTyB hSys) hWithin
    have hExC : HasTypeB (fun k => k ≤ 8) budLqb0Csw8 envLqb0Csw 0 (fun _ => 0) Γ3
        (.const vNameExists [.succ .zero])
        (.forallE (.sort (.succ .zero))
          (.forallE (.forallE (.bvar 0) (.sort .zero)) (.sort .zero))) := by
      have h0 := IsDefEqB.constDF (InBound := fun k => k ≤ 8) (bud := budLqb0Csw8)
        (env := envLqb0Csw) (U := 0) (v := fun _ => 0) (Γ := Γ3)
        (ls1 := [.succ .zero]) (ls2 := [.succ .zero])
        hEx.exists_const rfl rfl
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (.cons (fun _ => rfl) .nil)
        (by simpa [VLevel.eval] using hEx.ok_exists1)
      simpa [HasTypeB, VExpr.instL, VLevel.inst] using h0
    have hEx1 := IsDefEqB.appDF hExC (hNatTyB hSys)
    simp [VExpr.inst] at hEx1
    have hExApp := IsDefEqB.appDF hEx1 hPred
    exact .lamDF (by decide) (hNatTyB hSys) (.lamDF (by decide) (hNatTyB hSys)
      (.lamDF (by decide) (hNatTyB hSys) hExApp))
  have hTySort : envLqb0Csw.HasType 0 [] vCallSafeType (.sort (.succ .zero)) := by
    have hProp : HasTypeB (fun k => k ≤ 8) budLqb0Csw8 envLqb0Csw 0 (fun _ => 0) []
        (.sort .zero) (.sort (.succ .zero)) :=
      .sortDF trivial trivial (fun _ => rfl) (by decide)
    exact (hNatArrowTyB0 hSys (hNatArrowTyB0 hSys (hNatArrowTyB0 hSys hProp))).toIsDefEq
  have hHooks : RespectsStdHooks (.defn vNameCallSafe 0 vCallSafeType (vCallSafeBody {})) :=
    respectsStdHooks_of_root_ne (root := "Accel")
      (fun c hc => by simp only [declDeclaredNames, List.mem_singleton] at hc; subst hc; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hTyHC : vCallSafeType.hasConst (fun n => (envLqb0Csw.constants n).isNone) = false := by
    simp [vCallSafeType, VExpr.hasConst, hSys.nat_const]
  have hCswConst : envLqb0Csw.constants vNameCallSafeWithin = some ⟨0, vCallSafeWithinType⟩ := by
    simp [envLqb0Csw, VEnv.addDefEq, VEnv.addConstRaw]
  have hBodyHC :
      (vCallSafeBody {}).hasConst (fun n => (envLqb0Csw.constants n).isNone) = false := by
    have hCswEq : lkNameToVName ({} : LkAccelNames).callSafeWithinName = vNameCallSafeWithin := rfl
    have hNatEq : lkNameToVName ({} : LkAccelNames).natName = vNameNat := rfl
    simp [vCallSafeBody, VExpr.apps, VExpr.hasConst, hCswEq, hNatEq,
      hSys.nat_const, hEx.exists_const, hCswConst]
  have hStepLeB : budLqb0Csw8.LE budFaithfulLqb0_8 := by
    refine ⟨fun c us hok => ?_, fun df us hok => ?_⟩
    · dsimp only [budFaithfulLqb0_8]; split
      · trivial
      · exact hok
    · dsimp only [budFaithfulLqb0_8]; split
      · trivial
      · exact hok
  refine ⟨.decl hWfB (.defn envLqb0Csw_cs_none hHooks hTyWf hBodyWf hTyHC hBodyHC
      (fun c us hne hok => by simp only [budFaithfulLqb0_8, hne, ↓reduceIte] at hok; exact hok)
      (fun df us hne hok => by
        have hne' : df ≠ vCallSafeDefEq := hne
        simp only [budFaithfulLqb0_8, hne', ↓reduceIte] at hok; exact hok)
      (fun us hlen _ => by
        have hnil : us = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil
        have hv0 : (fun i => ([] : List Nat).getD i 0) = (fun _ => 0) := by funext i; rfl
        rw [hv0]; exact hBodyTy)),
    .decl (d := .defn vNameCallSafe 0 vCallSafeType (vCallSafeBody {})) hWfU trivial hHooks
      (.defn envLqb0Csw_cs_none hTySort hBodyTy.toIsDefEq hTyWf hBodyWf),
    VEnv.le_trans (VEnv.le_addConstRaw envLqb0Csw_cs_none) (VEnv.le_addDefEq _ _),
    hStepLeB⟩

theorem envFaithfulLqb0_wfStd3B8 :
    WFStd3B (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 :=
  envFaithfulLqb0_wf_bundle.1

theorem envFaithfulLqb0_wfStd3StdHooks : WFStd3StdHooks envFaithfulLqb0 :=
  envFaithfulLqb0_wf_bundle.2.1

private theorem envLqb0Core_le_faithful : envLqb0Core.LE envFaithfulLqb0 :=
  VEnv.le_trans envLqb0Run_wf.2.2.1
    (VEnv.le_trans envLqb0Csw_wf.2.2.1 envFaithfulLqb0_wf_bundle.2.2.1)

private theorem budLqb0Core8_le_faithful : budLqb0Core8.LE budFaithfulLqb0_8 :=
  ⟨fun c us h => envFaithfulLqb0_wf_bundle.2.2.2.1 c us
      (envLqb0Csw_wf.2.2.2.1 c us (envLqb0Run_wf.2.2.2.1 c us h)),
   fun df us h => envFaithfulLqb0_wf_bundle.2.2.2.2 df us
      (envLqb0Csw_wf.2.2.2.2 df us (envLqb0Run_wf.2.2.2.2 df us h))⟩

private theorem envLqb0Base_le_faithful : envLqb0Base.LE envFaithfulLqb0 :=
  VEnv.le_trans envLqb0Core_wf_bundle.2.2.1 envLqb0Core_le_faithful

private theorem budLqb0Base8_le_faithful : budLqb0Base8.LE budFaithfulLqb0_8 :=
  ⟨fun c us h => budLqb0Core8_le_faithful.1 c us (envLqb0Core_wf_bundle.2.2.2.1.1 c us h),
   fun df us h => budLqb0Core8_le_faithful.2 df us (envLqb0Core_wf_bundle.2.2.2.1.2 df us h)⟩

private theorem envFaithfulLqb0_hasSystemT :
    VEnvHasSystemT budFaithfulLqb0_8 envFaithfulLqb0 :=
  envLqb0Base_hasSystemT_bud8.mono budLqb0Base8_le_faithful envLqb0Base_le_faithful
    envFaithfulLqb0_wfStd3StdHooks.closed

private theorem envFaithfulLqb0_hasRes : VEnvHasRes budFaithfulLqb0_8 envFaithfulLqb0 :=
  envLqb0Base_hasRes_bud8.mono budLqb0Base8_le_faithful envLqb0Base_le_faithful

/-! ## 3. Computational Faithfulness Proof & `exists_faithful_lqb0_{bounded8,unbounded}` -/

private theorem envFaithfulLqb0_runSafeLqb0_isOk_defEq (prog inBuf scrLen fuel : Nat) :
    IsDefEqB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
      (vRunSafeLqb0IsOk {} prog inBuf scrLen fuel)
      (vBoolCtor (runSafeLqb0 prog inBuf scrLen fuel).isOk)
      (.const vNameBool []) := by
  have hS := envFaithfulLqb0_hasSystemT
  have hR := envFaithfulLqb0_hasRes
  have hPairCl : vProdNatNat.ClosedN 0 := ⟨⟨trivial, trivial⟩, trivial⟩
  have hResCl : vResPairNatNat.ClosedN 0 := ⟨trivial, hPairCl⟩
  have hPairTy : HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
      vProdNatNat (.sort (.succ .zero)) := hProdTyB hS (hNatTyB hS) (hNatTyB hS)
  have hResTy : HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
      vResPairNatNat (.sort (.succ .zero)) := hResPairTyB hS hR
  -- Step 1: By `SDefEnv.sound` + `lqb0DefEnv_sem_runSafeLqb0Core`, `s_runSafeLqb0Core p i s f`
  -- is defeq to `Prod.mk Nat (Prod Nat Nat) eTag ePair` with `eTag ≡ trNatLit tag`!
  have hCoreRel := lqb0DefEnv.sound hS lqb0DefEnv_allAccelFresh
    budLqb0Core8_le_faithful envLqb0Core_le_faithful .zero
  have hAppRel :=
    (((hCoreRel.2 (trNatLit prog) prog (hTrNatLitB hS prog)).2
      (trNatLit inBuf) inBuf (hTrNatLitB hS inBuf)).2
      (trNatLit scrLen) scrLen (hTrNatLitB hS scrLen)).2
      (trNatLit fuel) fuel (hTrNatLitB hS fuel)
  rw [show SRef.get .zero lqb0DefEnv.sem = lqb0DefEnv.sem.1 from rfl,
    lqb0DefEnv_sem_runSafeLqb0Core] at hAppRel
  obtain ⟨eTag, ePair, hCoreEq, hTagEq, hPairRel⟩ := hAppRel
  -- Step 2: Unfold `Accel.runSafeLqb0` and apply 4 beta steps + 1 dispatch beta step!
  have hRunUnf : IsDefEqB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
      (.const vNameRunSafeLqb0 []) vRunSafeLqb0Body vRunSafeLqb0Type := by
    have h0 := IsDefEqB.extra (InBound := fun k => k ≤ 8) (bud := budFaithfulLqb0_8)
      (env := envFaithfulLqb0) (U := 0) (v := fun _ => 0) (Γ := []) (ls := VLevel.params 0)
      (df := vRunSafeLqb0DefEq)
      (envFaithfulLqb0_wf_bundle.2.2.1.2 _ (envLqb0Csw_wf.2.2.1.2 _ (Or.inr rfl))) rfl
      (fun _ h => by cases h)
      (envFaithfulLqb0_wf_bundle.2.2.2.2 _ _
        (envLqb0Csw_wf.2.2.2.2 _ _ (by simp [budLqb0Run8])))
    dsimp only [vRunSafeLqb0DefEq] at h0
    rw [VExpr.instL_id (U := 0) (e := .const vNameRunSafeLqb0 []) (fun _ h => by cases h),
      VExpr.instL_id (U := 0)
        (VExpr.wf_of_wfBool (by decide : vRunSafeLqb0Body.wfBool 0 0 = true)).1,
      VExpr.instL_id (U := 0)
        (VExpr.wf_of_wfBool (by decide : vRunSafeLqb0Type.wfBool 0 0 = true)).1]
      at h0
    exact h0
  -- 4-argument beta reduction of `vRunSafeLqb0Body` on `[prog, inBuf, scrLen, fuel]`:
  let coreApp := VExpr.apps (.const (accelName "s_runSafeLqb0Core") [])
    [trNatLit prog, trNatLit inBuf, trNatLit scrLen, trNatLit fuel]
  have hCoreTy : HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
      coreApp tyRunRes.toVExpr := IsDefEqB.refl_l hCoreEq
  have hDispLam : HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
      (.lam tyRunRes.toVExpr vDispatchResBody) (.forallE tyRunRes.toVExpr vResPairNatNat) :=
    .lamDF (by decide) (tyRunRes.toVExpr_hasTypeB hS) (vDispatchResBody_hasTypeB hS hR)
  have hRunAppEq : IsDefEqB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
      (VExpr.apps (.const vNameRunSafeLqb0 [])
        [trNatLit prog, trNatLit inBuf, trNatLit scrLen, trNatLit fuel])
      (vDispatchResBody.inst coreApp 0) vResPairNatNat := by
    have hApp4 : IsDefEqB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
        (VExpr.apps (.const vNameRunSafeLqb0 [])
          [trNatLit prog, trNatLit inBuf, trNatLit scrLen, trNatLit fuel])
        (VExpr.apps vRunSafeLqb0Body
          [trNatLit prog, trNatLit inBuf, trNatLit scrLen, trNatLit fuel])
        vResPairNatNat := by
      have h1 := IsDefEqB.appDF hRunUnf (hTrNatLitB hS prog)
      have h2 := IsDefEqB.appDF h1 (hTrNatLitB hS inBuf)
      have h3 := IsDefEqB.appDF h2 (hTrNatLitB hS scrLen)
      have h4 := IsDefEqB.appDF h3 (hTrNatLitB hS fuel)
      simp [inst_closed0 hResCl] at h4; exact h4
    -- Now peel the 4 outer lambdas of `vRunSafeLqb0Body` using `IsDefEqB.beta`!
    have hCoreC : ∀ Γ, HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) Γ
        (.const (accelName "s_runSafeLqb0Core") [])
        (STy.arrow .nat (.arrow .nat (.arrow .nat (.arrow .nat tyRunRes)))).toVExpr := fun Γ => by
      have h0 := IsDefEqB.constDF (InBound := fun k => k ≤ 8) (bud := budFaithfulLqb0_8)
        (env := envFaithfulLqb0) (U := 0) (v := fun _ => 0) (Γ := Γ)
        (envLqb0Core_le_faithful.1 _ _ (envLqb0Core_wf_bundle.2.2.2.2 .zero).1) rfl rfl
        (fun _ h => by cases h) (fun _ h => by cases h) .nil
        (budLqb0Core8_le_faithful.1 _ _ (envLqb0Core_wf_bundle.2.2.2.2 .zero).2)
      dsimp only [SRef.name] at h0
      rwa [instL_nil
        (STy.arrow .nat (.arrow .nat (.arrow .nat (.arrow .nat tyRunRes)))).toVExpr_wf] at h0
    have hB1 : HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0)
        [.const vNameNat [], .const vNameNat [], .const vNameNat [], .const vNameNat []]
        (.app (.lam tyRunRes.toVExpr vDispatchResBody)
          (VExpr.apps (.const (accelName "s_runSafeLqb0Core") [])
            [.bvar 3, .bvar 2, .bvar 1, .bvar 0]))
        vResPairNatNat := by
      have hb3 : HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0)
          [.const vNameNat [], .const vNameNat [], .const vNameNat [], .const vNameNat []]
          (.bvar 3) (.const vNameNat []) := .bvar (.succ (.succ (.succ .zero)))
      have hc1 := IsDefEqB.appDF (hCoreC _) hb3
      simp [inst_closed0 (STy.arrow .nat (.arrow .nat (.arrow .nat tyRunRes))).toVExpr_wf.2] at hc1
      have hc2 := IsDefEqB.appDF hc1 (bvar2_closed trivial)
      simp [inst_closed0 (STy.arrow .nat (.arrow .nat tyRunRes)).toVExpr_wf.2] at hc2
      have hc3 := IsDefEqB.appDF hc2 (bvar1_closed trivial)
      simp [inst_closed0 (STy.arrow .nat tyRunRes).toVExpr_wf.2] at hc3
      have hc4 := IsDefEqB.appDF hc3 (bvar0_closed trivial)
      simp [inst_closed0 tyRunRes.toVExpr_wf.2] at hc4
      have hDL := IsDefEqB.lamDF (Γ := [.const vNameNat [], .const vNameNat [], .const vNameNat [],
          .const vNameNat []]) (by decide) (tyRunRes.toVExpr_hasTypeB hS)
        (vDispatchResBody_hasTypeB hS hR)
      have ha := IsDefEqB.appDF hDL hc4; rwa [inst_closed0 hResCl] at ha
    have hPCl : (trNatLit prog).ClosedN 0 :=
      (IsDefEqB.closedN hS.closed (hTrNatLitB (Γ := []) hS prog)).1
    have hICl : (trNatLit inBuf).ClosedN 0 :=
      (IsDefEqB.closedN hS.closed (hTrNatLitB (Γ := []) hS inBuf)).1
    have hSCl : (trNatLit scrLen).ClosedN 0 :=
      (IsDefEqB.closedN hS.closed (hTrNatLitB (Γ := []) hS scrLen)).1
    have hBeta1 := IsDefEqB.beta (u := .succ .zero) (by decide) (hNatTyB hS)
      (.lamDF (by decide) (hNatTyB hS) (.lamDF (by decide) (hNatTyB hS)
        (.lamDF (by decide) (hNatTyB hS) hB1))) (hTrNatLitB hS prog)
    simp [VExpr.inst, VExpr.apps, inst_closed0 hResCl, liftN_closed0 hPCl] at hBeta1
    have hSub1 := IsDefEqB.subst hS.closed
      (.succ (.succ (.succ (.zero (hTrNatLitB (Γ := []) hS prog))))) hB1
    simp [VExpr.inst, VExpr.apps, inst_closed0 hResCl, liftN_closed0 hPCl] at hSub1
    have hSub2 := IsDefEqB.subst hS.closed
      (.succ (.succ (.zero (hTrNatLitB (Γ := []) hS inBuf)))) hSub1
    simp [VExpr.inst, inst_closed0 hResCl, inst_closed0 hPCl, liftN_closed0 hICl] at hSub2
    have hSub3 := IsDefEqB.subst hS.closed
      (.succ (.zero (hTrNatLitB (Γ := []) hS scrLen))) hSub2
    simp [VExpr.inst, inst_closed0 hResCl, inst_closed0 hPCl, inst_closed0 hICl,
      liftN_closed0 hSCl] at hSub3
    have hBt2 := IsDefEqB.beta (u := .succ .zero) (by decide) (hNatTyB hS)
      (.lamDF (by decide) (hNatTyB hS) (.lamDF (by decide) (hNatTyB hS) hSub1))
      (hTrNatLitB hS inBuf)
    simp [VExpr.inst, inst_closed0 hResCl, inst_closed0 hPCl, liftN_closed0 hICl] at hBt2
    have hBt3 := IsDefEqB.beta (u := .succ .zero) (by decide) (hNatTyB hS)
      (.lamDF (by decide) (hNatTyB hS) hSub2) (hTrNatLitB hS scrLen)
    simp [VExpr.inst, inst_closed0 hResCl, inst_closed0 hPCl, inst_closed0 hICl,
      liftN_closed0 hSCl] at hBt3
    have hBt4 := IsDefEqB.beta (u := .succ .zero) (by decide) (hNatTyB hS) hSub3
      (hTrNatLitB hS fuel)
    simp [VExpr.inst, VExpr.liftN_zero, inst_closed0 hResCl, inst_closed0 hPCl,
      inst_closed0 hICl, inst_closed0 hSCl] at hBt4
    have hBt5 := IsDefEqB.beta (u := .succ .zero) (by decide) (tyRunRes.toVExpr_hasTypeB hS)
      (vDispatchResBody_hasTypeB hS hR) hCoreTy
    rw [inst_closed0 hResCl] at hBt5
    have h1 := IsDefEqB.appDF (.appDF (.appDF hBeta1 (hTrNatLitB hS inBuf))
      (hTrNatLitB hS scrLen)) (hTrNatLitB hS fuel)
    simp [inst_closed0 hResCl] at h1
    have h2 := IsDefEqB.appDF (.appDF hBt2 (hTrNatLitB hS scrLen)) (hTrNatLitB hS fuel)
    simp [inst_closed0 hResCl] at h2
    have h3 := IsDefEqB.appDF hBt3 (hTrNatLitB hS fuel)
    simp [inst_closed0 hResCl] at h3
    exact .trans hApp4 (.trans h1 (.trans h2 (.trans h3 (.trans hBt4 hBt5))))
  -- Step 3: Reduce `vDispatchResBody.inst coreApp 0` via `vProdFst/Snd_red` and `vNatRec_red`!
  have hStepFn : HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
      (.lam (.const vNameNat []) (.lam vResPairNatNat
        (vNatRec vResPairNatNat (.app (.const vNameResStuck []) vProdNatNat)
          (.lam (.const vNameNat []) (.lam vResPairNatNat
            (.app (.const vNameResOutOfFuel []) vProdNatNat))) (.bvar 1))))
      (.forallE (.const vNameNat []) (.forallE vResPairNatNat vResPairNatNat)) :=
    .lamDF (by decide) (hNatTyB hS) (.lamDF (by decide) (hResPairTyB hS hR)
      (vNatRec_hasTypeB hS hResCl (hResPairTyB hS hR) (hResStuckPairB hS hR)
        (.lamDF (by decide) (hNatTyB hS) (.lamDF (by decide) (hResPairTyB hS hR)
          (hResOofPairB hS hR)))
        (bvar1_closed trivial)))
  have hFstCore : IsDefEqB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
      (vProdFst (.const vNameNat []) vProdNatNat coreApp)
      (trNatLit (encRes (runSafeLqb0 prog inBuf scrLen fuel)).1) (.const vNameNat []) := by
    have hMkCong : IsDefEqB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
        (vProdFst (.const vNameNat []) vProdNatNat coreApp)
        (vProdFst (.const vNameNat []) vProdNatNat
          (VExpr.apps (.const vNameProdMk [.zero, .zero])
            [.const vNameNat [], vProdNatNat, eTag, ePair])) (.const vNameNat []) := by
      -- Congruence of `vProdFst` in its pair argument via `IsDefEqB.appDF` on `Prod.rec`:
      have hRec : HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
          (.const vNameProd.mkRec [.succ .zero, .zero, .zero])
          (vProdRecType.instL [.succ .zero, .zero, .zero]) :=
        .constDF hS.prodRec_const rfl rfl
          (fun l hl => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl <;> trivial)
          (fun l hl => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl <;> trivial)
          (.cons (fun _ => rfl) (.cons (fun _ => rfl) (.cons (fun _ => rfl) .nil)))
          (by simpa [VLevel.eval] using hS.ok_prodRec100)
      rw [vProdRecType_instL100] at hRec; dsimp only [VExpr.foralls, List.foldr] at hRec
      have h1 := IsDefEqB.appDF hRec (hNatTyB hS); simp [VExpr.inst, VExpr.apps] at h1
      have h2 := IsDefEqB.appDF h1 hPairTy; simp [VExpr.inst, liftN_closed0 hPairCl] at h2
      let mot := VExpr.lam tyRunRes.toVExpr (.const vNameNat [])
      have hMotCl : mot.ClosedN 0 := ⟨tyRunRes.toVExpr_wf.2, trivial⟩
      have hMot : HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
          mot (.forallE tyRunRes.toVExpr (.sort (.succ .zero))) :=
        .lamDF (by decide) (tyRunRes.toVExpr_hasTypeB hS) (hNatTyB hS)
      have h3 := IsDefEqB.appDF h2 hMot
      simp [VExpr.inst, inst_closed0 hPairCl, liftN_closed0 hMotCl] at h3
      have hF : HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
          (.lam (.const vNameNat []) (.lam vProdNatNat (.bvar 1)))
          (.forallE (.const vNameNat []) (.forallE vProdNatNat (.const vNameNat []))) :=
        .lamDF (by decide) (hNatTyB hS)
          (.lamDF (by decide) (hProdTyB hS (hNatTyB hS) (hNatTyB hS)) (bvar1_closed trivial))
      have h4 := IsDefEqB.appDF h3 (.defeq (by decide)
        (hProdMinorConv hS trivial hPairCl trivial (hNatTyB hS) hPairTy (hNatTyB hS)) hF)
      simp [VExpr.inst, inst_closed0 hPairCl, inst_closed0 hMotCl] at h4
      have h5 := IsDefEqB.appDF h4 hCoreEq
      simp [VExpr.inst, VExpr.liftN_zero, inst_closed0 hMotCl] at h5
      exact .defeq (by decide)
        (hConstMotBeta hS.closed trivial (tyRunRes.toVExpr_hasTypeB hS) (hNatTyB hS) hCoreTy) h5
    exact .trans hMkCong (.trans (vProdFst_red hS trivial hPairCl (hNatTyB hS) hPairTy
      (IsDefEqB.refl_l hTagEq) hPairRel.hasTypeB) hTagEq)
  have hSndCore : HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
      (vProdSnd (.const vNameNat []) vProdNatNat coreApp) vProdNatNat :=
    vProdSnd_hasTypeB hS trivial hPairCl (hNatTyB hS) hPairTy hCoreTy
  -- Rewrite `vDispatchResBody.inst coreApp 0` using `Nat.rec` congruence on `hFstCore`:
  have hDispEq : vDispatchResBody.inst coreApp 0 =
      vNatRec vResPairNatNat
        (VExpr.apps (.const vNameResOk [])
          [vProdNatNat, vProdSnd (.const vNameNat []) vProdNatNat coreApp])
        (.lam (.const vNameNat []) (.lam vResPairNatNat
          (vNatRec vResPairNatNat (.app (.const vNameResStuck []) vProdNatNat)
            (.lam (.const vNameNat []) (.lam vResPairNatNat
              (.app (.const vNameResOutOfFuel []) vProdNatNat))) (.bvar 1))))
        (vProdFst (.const vNameNat []) vProdNatNat coreApp) := by
    have hCoreCl : coreApp.ClosedN 0 := (IsDefEqB.closedN hS.closed hCoreTy).1
    simp [vDispatchResBody, vNatRec, vProdFst, vProdSnd, vProdRec, vResPairNatNat, vProdNatNat,
      VExpr.apps, VExpr.inst, liftN_closed0 hCoreCl]
  have hNatCong : IsDefEqB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
      (vDispatchResBody.inst coreApp 0)
      (vNatRec vResPairNatNat
        (VExpr.apps (.const vNameResOk [])
          [vProdNatNat, vProdSnd (.const vNameNat []) vProdNatNat coreApp])
        (.lam (.const vNameNat []) (.lam vResPairNatNat
          (vNatRec vResPairNatNat (.app (.const vNameResStuck []) vProdNatNat)
            (.lam (.const vNameNat []) (.lam vResPairNatNat
              (.app (.const vNameResOutOfFuel []) vProdNatNat))) (.bvar 1))))
        (trNatLit (encRes (runSafeLqb0 prog inBuf scrLen fuel)).1))
      vResPairNatNat := by
    rw [hDispEq]
    have hRec : HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
        (.const vNameNat.mkRec [.succ .zero]) (vNatRecType.instL [.succ .zero]) :=
      .constDF hS.natRec_const rfl rfl
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (.cons (fun _ => rfl) .nil) (by simpa [VLevel.eval] using hS.ok_natRec1)
    rw [vNatRecType_instL1] at hRec; dsimp only [VExpr.foralls, List.foldr] at hRec
    let mot := VExpr.lam (.const vNameNat []) vResPairNatNat
    have hMotCl : mot.ClosedN 0 := ⟨trivial, VExpr.closedN_mono (Nat.zero_le 1) hResCl⟩
    have hMot : HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) [] mot
        (.forallE (.const vNameNat []) (.sort (.succ .zero))) :=
      .lamDF (by decide) (hNatTyB hS) (hasTypeB_weaken_closed hS.closed hResTy hResCl trivial)
    have h1 := IsDefEqB.appDF hRec hMot; simp [VExpr.inst, liftN_closed0 hMotCl] at h1
    have h2 := IsDefEqB.appDF h1 (.defeq (by decide)
      (.symm (hConstMotBeta hS.closed hResCl (hNatTyB hS) hResTy (hNatZeroB hS)))
      (hResOkPairB hS hR hSndCore))
    simp [VExpr.inst, inst_closed0 hMotCl] at h2
    have h3 := IsDefEqB.appDF h2
      (.defeq (by decide) (hNatStepConv hS hResCl hResTy) hStepFn)
    simp [VExpr.inst, inst_closed0 hMotCl] at h3
    have h4 := IsDefEqB.appDF h3 hFstCore
    simp [VExpr.inst, VExpr.liftN_zero, inst_closed0 hMotCl] at h4
    exact .defeq (by decide)
      (hConstMotBeta hS.closed hResCl (hNatTyB hS) hResTy (IsDefEqB.refl_l hFstCore)) h4
  -- Step 4: Apply `Res.isOk` congruence + `vNatRec_red` + `vResIsOk_red` on the 3 cases!
  have hIsOkCong : ∀ {r1 r2 : VExpr},
      IsDefEqB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
        r1 r2 vResPairNatNat →
      IsDefEqB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
        (.app (.app (.const vNameResIsOk []) vProdNatNat) r1)
        (.app (.app (.const vNameResIsOk []) vProdNatNat) r2) (.const vNameBool []) := by
    intro r1 r2 hr
    have hIsOkC : HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
        (.const vNameResIsOk []) vResIsOkType :=
      .constDF hR.isOk_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil hR.ok_isOk
    have h1 := IsDefEqB.appDF hIsOkC hPairTy
    simp [VExpr.inst, liftN_closed0 hPairCl] at h1
    exact .appDF h1 hr
  obtain ⟨hNatZ, hNatS⟩ := vNatRec_red hS hResCl hResTy (hResOkPairB hS hR hSndCore) hStepFn
  obtain ⟨hInZ, hInS⟩ := vNatRec_red hS hResCl hResTy (hResStuckPairB hS hR)
    (.lamDF (by decide) (hNatTyB hS) (.lamDF (by decide) (hResPairTyB hS hR) (hResOofPairB hS hR)))
  obtain ⟨hResOkRed, hResStRed, hResOofRed⟩ := vResIsOk_red hS hR hPairCl hPairTy
  have hStepBeta : ∀ k ih (hk : HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0
      (fun _ => 0) [] k (.const vNameNat []))
      (hih : HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
        ih vResPairNatNat),
      IsDefEqB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
        (.app (.app (.lam (.const vNameNat []) (.lam vResPairNatNat
          (vNatRec vResPairNatNat (.app (.const vNameResStuck []) vProdNatNat)
            (.lam (.const vNameNat []) (.lam vResPairNatNat
              (.app (.const vNameResOutOfFuel []) vProdNatNat))) (.bvar 1)))) k) ih)
        (vNatRec vResPairNatNat (.app (.const vNameResStuck []) vProdNatNat)
          (.lam (.const vNameNat []) (.lam vResPairNatNat
            (.app (.const vNameResOutOfFuel []) vProdNatNat))) k)
        vResPairNatNat := by
    intro k ih hk hih
    have hkCl : k.ClosedN 0 := (IsDefEqB.closedN hS.closed hk).1
    have hInBody : HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0)
        [vResPairNatNat, .const vNameNat []]
        (vNatRec vResPairNatNat (.app (.const vNameResStuck []) vProdNatNat)
          (.lam (.const vNameNat []) (.lam vResPairNatNat
            (.app (.const vNameResOutOfFuel []) vProdNatNat))) (.bvar 1))
        vResPairNatNat :=
      vNatRec_hasTypeB hS hResCl (hResPairTyB hS hR) (hResStuckPairB hS hR)
        (.lamDF (by decide) (hNatTyB hS) (.lamDF (by decide) (hResPairTyB hS hR)
          (hResOofPairB hS hR)))
        (bvar1_closed trivial)
    have hB1 := IsDefEqB.beta (u := .succ .zero) (by decide) (hNatTyB hS)
      (.lamDF (by decide) (hResPairTyB hS hR) hInBody) hk
    simp [VExpr.inst, vNatRec, vResPairNatNat, vProdNatNat, VExpr.apps, liftN_closed0 hkCl] at hB1
    have hInSub := IsDefEqB.subst hS.closed (.succ (.zero hk)) hInBody
    simp [VExpr.inst, vNatRec, vResPairNatNat, vProdNatNat, VExpr.apps,
      liftN_closed0 hkCl] at hInSub
    have hB2 := IsDefEqB.beta (u := .succ .zero) (by decide) hResTy hInSub hih
    simp [VExpr.inst, vResPairNatNat, vProdNatNat, VExpr.apps, inst_closed0 hkCl] at hB2
    have hA1 := IsDefEqB.appDF hB1 hih; simp [VExpr.inst] at hA1
    exact .trans hA1 hB2
  have hBase := hIsOkCong (.trans hRunAppEq hNatCong)
  cases hResVal : runSafeLqb0 prog inBuf scrLen fuel with
  | ok p =>
    rw [hResVal] at hBase
    exact .trans hBase (.trans (hIsOkCong hNatZ) (hResOkRed _ hSndCore))
  | stuck =>
    rw [hResVal] at hBase
    have h0 := hNatS (trNatLit 0) (hTrNatLitB hS 0)
    have h1 := hStepBeta (trNatLit 0) _ (hTrNatLitB hS 0)
      (vNatRec_hasTypeB hS hResCl hResTy (hResOkPairB hS hR hSndCore) hStepFn (hTrNatLitB hS 0))
    exact .trans hBase (.trans (hIsOkCong (.trans h0 (.trans h1 hInZ))) hResStRed)
  | outOfFuel =>
    rw [hResVal] at hBase
    have h0 := hNatS (trNatLit 1) (hTrNatLitB hS 1)
    have h1 := hStepBeta (trNatLit 1) _ (hTrNatLitB hS 1)
      (vNatRec_hasTypeB hS hResCl hResTy (hResOkPairB hS hR hSndCore) hStepFn (hTrNatLitB hS 1))
    have h2 := hInS (trNatLit 0) (hTrNatLitB hS 0)
    have hOof1 := IsDefEqB.beta (Γ := []) (u := .succ .zero) (by decide) (hNatTyB hS)
      (.lamDF (by decide) (hResPairTyB hS hR) (hResOofPairB hS hR)) (hTrNatLitB hS 0)
    simp [VExpr.inst, vResPairNatNat, vProdNatNat, VExpr.apps] at hOof1
    have hIhTy := vNatRec_hasTypeB hS hResCl hResTy (hResStuckPairB hS hR)
      (.lamDF (by decide) (hNatTyB hS) (.lamDF (by decide) (hResPairTyB hS hR)
        (hResOofPairB hS hR)))
      (hTrNatLitB hS 0)
    have hOof2 := IsDefEqB.beta (u := .succ .zero) (by decide) hResTy (hResOofPairB hS hR) hIhTy
    simp [VExpr.inst, vResPairNatNat, vProdNatNat, VExpr.apps] at hOof2
    have hOofA := IsDefEqB.appDF hOof1 hIhTy; simp [VExpr.inst] at hOofA
    exact .trans hBase
      (.trans (hIsOkCong (.trans h0 (.trans h1 (.trans h2 (.trans hOofA hOof2))))) hResOofRed)

/-- Concrete bounded (`Sort 0..8`, `<= std3`) `VEnvFaithfulLqb0` witness on `envFaithfulLqb0`! -/
theorem envFaithfulLqb0_faithful_bud8 :
    VEnvFaithfulLqb0 (fun k => k ≤ 8) {} budFaithfulLqb0_8 envFaithfulLqb0 := by
  have hS := envFaithfulLqb0_hasSystemT
  have hEx0 := envLqb0Base_hasExists_bud8
  have hEx : VEnvHasExists budFaithfulLqb0_8 envFaithfulLqb0 :=
    { exists_const := envLqb0Base_le_faithful.1 _ _ hEx0.exists_const
    , rec_const := envLqb0Base_le_faithful.1 _ _ hEx0.rec_const
    , ok_exists1 := budLqb0Base8_le_faithful.1 _ _ hEx0.ok_exists1
    , ok_rec1 := budLqb0Base8_le_faithful.1 _ _ hEx0.ok_rec1 }
  have hNat0 := envLqb0Base_hasNat_bud8
  have hNat : VEnvHasNat budFaithfulLqb0_8 envFaithfulLqb0 :=
    { nat_const := envLqb0Base_le_faithful.1 _ _ hNat0.nat_const
    , zero_const := envLqb0Base_le_faithful.1 _ _ hNat0.zero_const
    , succ_const := envLqb0Base_le_faithful.1 _ _ hNat0.succ_const
    , rec_const := envLqb0Base_le_faithful.1 _ _ hNat0.rec_const
    , ok_nat := budLqb0Base8_le_faithful.1 _ _ hNat0.ok_nat
    , ok_zero := budLqb0Base8_le_faithful.1 _ _ hNat0.ok_zero
    , ok_succ := budLqb0Base8_le_faithful.1 _ _ hNat0.ok_succ
    , ok_rec0 := budLqb0Base8_le_faithful.1 _ _ hNat0.ok_rec0 }
  have hCswUnf : IsDefEqB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
      (.const vNameCallSafeWithin []) (vCallSafeWithinBody {}) vCallSafeWithinType := by
    have h0 := IsDefEqB.extra (InBound := fun k => k ≤ 8) (bud := budFaithfulLqb0_8)
      (env := envFaithfulLqb0) (U := 0) (v := fun _ => 0) (Γ := []) (ls := VLevel.params 0)
      (df := vCallSafeWithinDefEq)
      (envFaithfulLqb0_wf_bundle.2.2.1.2 _ (Or.inr rfl)) rfl (fun _ h => by cases h)
      (envFaithfulLqb0_wf_bundle.2.2.2.2 _ _ (by simp [budLqb0Csw8]))
    dsimp only [vCallSafeWithinDefEq] at h0
    rw [VExpr.instL_id (U := 0) (e := .const vNameCallSafeWithin []) (fun _ h => by cases h),
      VExpr.instL_id (U := 0)
        (VExpr.wf_of_wfBool (by decide : (vCallSafeWithinBody {}).wfBool 0 0 = true)).1,
      VExpr.instL_id (U := 0)
        (VExpr.wf_of_wfBool (by decide : vCallSafeWithinType.wfBool 0 0 = true)).1] at h0
    exact h0
  have hCsUnf : IsDefEqB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
      (.const vNameCallSafe []) (vCallSafeBody {}) vCallSafeType := by
    have h0 := IsDefEqB.extra (InBound := fun k => k ≤ 8) (bud := budFaithfulLqb0_8)
      (env := envFaithfulLqb0) (U := 0) (v := fun _ => 0) (Γ := []) (ls := VLevel.params 0)
      (df := vCallSafeDefEq) (Or.inr rfl) rfl (fun _ h => by cases h)
      (by simp [budFaithfulLqb0_8])
    dsimp only [vCallSafeDefEq] at h0
    rw [VExpr.instL_id (U := 0) (e := .const vNameCallSafe []) (fun _ h => by cases h),
      VExpr.instL_id (U := 0)
        (VExpr.wf_of_wfBool (by decide : (vCallSafeBody {}).wfBool 0 0 = true)).1,
      VExpr.instL_id (U := 0)
        (VExpr.wf_of_wfBool (by decide : vCallSafeType.wfBool 0 0 = true)).1] at h0
    exact h0
  exact
    { natName_eq := rfl
    , has_eq := by rw [envLqb0Base_le_faithful.1 _ _ envLqb0Base_eq_const]; rfl
    , has_bool := hS.hasBool
    , has_nat := hNat
    , has_exists := hEx
    , callSafeWithin_unfold := hCswUnf
    , callSafe_unfold := hCsUnf
    , runSafeLqb0_isOk_defEq := envFaithfulLqb0_runSafeLqb0_isOk_defEq }

/-- Concrete unbounded (`∀ u`, `VBudget.top`) `VEnvFaithfulLqb0` witness on `envFaithfulLqb0`! -/
theorem envFaithfulLqb0_faithful_top :
    VEnvFaithfulLqb0 (fun _ => True) {} VBudget.top envFaithfulLqb0 := by
  have h := envFaithfulLqb0_faithful_bud8
  exact
    { natName_eq := h.natName_eq
    , has_eq := h.has_eq
    , has_bool := ⟨h.has_bool.bool_const, h.has_bool.false_const, h.has_bool.true_const,
        h.has_bool.rec_const, h.has_bool.iota_false, h.has_bool.iota_true,
        trivial, trivial, trivial, trivial, trivial, trivial⟩
    , has_nat := ⟨h.has_nat.nat_const, h.has_nat.zero_const, h.has_nat.succ_const,
        h.has_nat.rec_const, trivial, trivial, trivial, trivial⟩
    , has_exists := ⟨h.has_exists.exists_const, h.has_exists.rec_const, trivial, trivial⟩
    , callSafeWithin_unfold := isDefEq_to_isDefEqB_unbounded h.callSafeWithin_unfold.toIsDefEq
    , callSafe_unfold := isDefEq_to_isDefEqB_unbounded h.callSafe_unfold.toIsDefEq
    , runSafeLqb0_isOk_defEq := fun p i s f =>
        isDefEq_to_isDefEqB_unbounded (h.runSafeLqb0_isOk_defEq p i s f).toIsDefEq }

/-- **Deliverable 1a (`exists_faithful_lqb0_bounded8`, unconditional `<= std3`, `0` hypotheses!):**
Constructive non-vacuity witness inhabiting BOTH `WFStd3B (fun k => k ≤ 8)` AND unmodified
`VEnvFaithfulLqb0 (fun k => k ≤ 8)`! -/
theorem exists_faithful_lqb0_bounded8 :
    ∃ (ns : LkAccelNames) (bud : VBudget) (env : SpecVEnv),
      WFStd3B (fun k => k ≤ 8) bud env ∧ VEnvFaithfulLqb0 (fun k => k ≤ 8) ns bud env :=
  ⟨{}, budFaithfulLqb0_8, envFaithfulLqb0, envFaithfulLqb0_wfStd3B8, envFaithfulLqb0_faithful_bud8⟩

/-- **Deliverable 1b (`exists_faithful_lqb0_unbounded`, `<= std3`):**
Constructive non-vacuity witness inhabiting BOTH `WFStd3StdHooks` AND unmodified unbounded
`VEnvFaithfulLqb0 (fun _ => True) ns VBudget.top`! -/
theorem exists_faithful_lqb0_unbounded :
    ∃ (ns : LkAccelNames) (env : SpecVEnv),
      WFStd3StdHooks env ∧ VEnvFaithfulLqb0 (fun _ => True) ns VBudget.top env :=
  ⟨{}, envFaithfulLqb0, envFaithfulLqb0_wfStd3StdHooks, envFaithfulLqb0_faithful_top⟩

/-! ## 4. Concrete Positive & Negative `CallSafeWithin` Witnesses on `envFaithfulLqb0` -/

/-- Minimal safe `LQB0` program (`ret r0`), `CallSafeWithin` at `fuel = 4`. -/
@[expose] def progRet0 : Nat :=
  encodeMod0
    { outLen := 0, maxDepth := 1, fns := [{ numArgs := 6, numRegs := 6, code := [mkRet 0] }] }

/-- Minimal trapping `LQB0` program (`trap`), `runSafeLqb0 = .stuck`. -/
@[expose] def progTrap : Nat :=
  encodeMod0
    { outLen := 0, maxDepth := 1, fns := [{ numArgs := 6, numRegs := 6, code := [mkTrap] }] }

@[expose] def emptyInBuf : Nat := encodeBytesNat []

theorem progRet0_runSafe_ok :
    runSafeLqb0 progRet0 emptyInBuf 0 4 = .ok (0, emptyInBuf) := rfl

theorem progTrap_runSafe_stuck :
    runSafeLqb0 progTrap emptyInBuf 0 4 = .stuck := rfl

theorem progTrap_not_callSafeWithin : ¬ CallSafeWithin progTrap emptyInBuf 0 4 := by
  intro hw
  have hs := callSafeWithin_to_callSafe hw
  exact runSafeLqb0_ne_stuck hs 4 progTrap_runSafe_stuck

private theorem vCallSafeWithinApp_defEq_eq_isOk (p i s f : Nat) :
    IsDefEqB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
      (vCallSafeWithinApp {} p i s f)
      (VExpr.apps (.const vNameEq [.succ .zero])
        [.const vNameBool [], vRunSafeLqb0IsOk {} p i s f, .const vNameBoolTrue []])
      (.sort .zero) := by
  have hS := envFaithfulLqb0_hasSystemT
  have hR := envFaithfulLqb0_hasRes
  have hF := envFaithfulLqb0_faithful_bud8
  have hUnf := hF.callSafeWithin_unfold
  have hApp4 : IsDefEqB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
      (vCallSafeWithinApp {} p i s f)
      (VExpr.apps (vCallSafeWithinBody {})
        [trNatLit p, trNatLit i, trNatLit s, trNatLit f]) (.sort .zero) :=
    .appDF (.appDF (.appDF (.appDF hUnf (hTrNatLitB hS p)) (hTrNatLitB hS i)) (hTrNatLitB hS s))
      (hTrNatLitB hS f)
  -- Type inner body in `[Nat, Nat, Nat, Nat]` and apply 4 beta steps:
  let Γ4 := [VExpr.const vNameNat [], .const vNameNat [], .const vNameNat [], .const vNameNat []]
  have hEqB : HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) Γ4
      (VExpr.apps (.const vNameEq [.succ .zero])
        [.const vNameBool [],
         .app (.app (.const vNameResIsOk []) vProdNatNat)
           (VExpr.apps (.const vNameRunSafeLqb0 []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0]),
         .const vNameBoolTrue []]) (.sort .zero) := by
    have hRunC : HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) Γ4
        (.const vNameRunSafeLqb0 []) vRunSafeLqb0Type := by
      have h0 := IsDefEqB.constDF (InBound := fun k => k ≤ 8) (bud := budFaithfulLqb0_8)
        (env := envFaithfulLqb0) (U := 0) (v := fun _ => 0) (Γ := Γ4) (c := vNameRunSafeLqb0)
        (ci := ⟨0, vRunSafeLqb0Type⟩)
        (envFaithfulLqb0_wf_bundle.2.2.1.1 _ _
          (envLqb0Csw_wf.2.2.1.1 _ _ (by simp [envLqb0Run, VEnv.addDefEq, VEnv.addConstRaw])))
        rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil
        (envFaithfulLqb0_wf_bundle.2.2.2.1 _ _
          (envLqb0Csw_wf.2.2.2.1 _ _ (by simp [budLqb0Run8])))
      dsimp only [VConstant.type] at h0
      rwa [instL_nil
        (VExpr.wf_of_wfBool (by decide : vRunSafeLqb0Type.wfBool 0 0 = true))] at h0
    have hResCl : vResPairNatNat.ClosedN 0 := ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩
    have hb3 : HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) Γ4
        (.bvar 3) (.const vNameNat []) := .bvar (.succ (.succ (.succ .zero)))
    have hRunApp := IsDefEqB.appDF (.appDF (.appDF (.appDF hRunC hb3)
      (bvar2_closed trivial)) (bvar1_closed trivial)) (bvar0_closed trivial)
    simp [inst_closed0 hResCl] at hRunApp
    have hIsOkC : HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) Γ4
        (.const vNameResIsOk []) vResIsOkType :=
      .constDF hR.isOk_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil hR.ok_isOk
    have hIsOk1 := IsDefEqB.appDF hIsOkC (hProdTyB hS (hNatTyB hS) (hNatTyB hS))
    simp [VExpr.inst, VExpr.liftN_zero] at hIsOk1
    have hIsOkApp := IsDefEqB.appDF hIsOk1 hRunApp
    have hEqC : HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) Γ4
        (.const vNameEq [.succ .zero]) (vEqType.instL [.succ .zero]) :=
      .constDF (envLqb0Base_le_faithful.1 _ _ envLqb0Base_eq_const) rfl rfl
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (.cons (fun _ => rfl) .nil)
        (by simpa [VLevel.eval] using budLqb0Base8_le_faithful.1 _ _ budLqb0Base8_ok_eq1)
    exact .appDF (.appDF (.appDF hEqC (hBoolTyB hS)) hIsOkApp) (hBoolTrueB hS)
  have hPCl : (trNatLit p).ClosedN 0 := (IsDefEqB.closedN hS.closed (hTrNatLitB (Γ := []) hS p)).1
  have hICl : (trNatLit i).ClosedN 0 := (IsDefEqB.closedN hS.closed (hTrNatLitB (Γ := []) hS i)).1
  have hSCl : (trNatLit s).ClosedN 0 := (IsDefEqB.closedN hS.closed (hTrNatLitB (Γ := []) hS s)).1
  have hSub1 := IsDefEqB.subst hS.closed
    (.succ (.succ (.succ (.zero (hTrNatLitB (Γ := []) hS p))))) hEqB
  simp [VExpr.inst, VExpr.apps, vProdNatNat, liftN_closed0 hPCl] at hSub1
  have hSub2 := IsDefEqB.subst hS.closed
    (.succ (.succ (.zero (hTrNatLitB (Γ := []) hS i)))) hSub1
  simp [VExpr.inst, inst_closed0 hPCl, liftN_closed0 hICl] at hSub2
  have hSub3 := IsDefEqB.subst hS.closed
    (.succ (.zero (hTrNatLitB (Γ := []) hS s))) hSub2
  simp [VExpr.inst, inst_closed0 hPCl, inst_closed0 hICl, liftN_closed0 hSCl] at hSub3
  have hBt1 := IsDefEqB.beta (u := .succ .zero) (by decide) (hNatTyB hS)
    (.lamDF (by decide) (hNatTyB hS) (.lamDF (by decide) (hNatTyB hS)
      (.lamDF (by decide) (hNatTyB hS) hEqB))) (hTrNatLitB hS p)
  simp [VExpr.inst, VExpr.apps, vProdNatNat, liftN_closed0 hPCl] at hBt1
  have hBt2 := IsDefEqB.beta (u := .succ .zero) (by decide) (hNatTyB hS)
    (.lamDF (by decide) (hNatTyB hS) (.lamDF (by decide) (hNatTyB hS) hSub1)) (hTrNatLitB hS i)
  simp [VExpr.inst, inst_closed0 hPCl, liftN_closed0 hICl] at hBt2
  have hBt3 := IsDefEqB.beta (u := .succ .zero) (by decide) (hNatTyB hS)
    (.lamDF (by decide) (hNatTyB hS) hSub2) (hTrNatLitB hS s)
  simp [VExpr.inst, inst_closed0 hPCl, inst_closed0 hICl, liftN_closed0 hSCl] at hBt3
  have hBt4 := IsDefEqB.beta (u := .succ .zero) (by decide) (hNatTyB hS) hSub3 (hTrNatLitB hS f)
  simp [VExpr.inst, VExpr.liftN_zero, inst_closed0 hPCl, inst_closed0 hICl,
    inst_closed0 hSCl] at hBt4
  exact .trans hApp4 (.trans (.appDF (.appDF (.appDF hBt1 (hTrNatLitB hS i)) (hTrNatLitB hS s))
    (hTrNatLitB hS f)) (.trans (.appDF (.appDF hBt2 (hTrNatLitB hS s)) (hTrNatLitB hS f))
    (.trans (.appDF hBt3 (hTrNatLitB hS f)) hBt4)))

/-- **Positive Non-Vacuity Witness (`nv_faithful_lqb0_safe_inhabited`):**
On safe `progRet0`, `Eq.refl.{1} Bool Bool.true` genuinely inhabits `CallSafeWithin progRet0 ...`
in BOTH bounded `HasTypeB (≤ 8)` AND unbounded `envFaithfulLqb0.HasType`! -/
theorem nv_faithful_lqb0_safe_inhabited :
    let t := VExpr.apps (.const vNameEqRefl [.succ .zero])
      [.const vNameBool [], .const vNameBoolTrue []]
    HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) [] t
      (vCallSafeWithinApp {} progRet0 emptyInBuf 0 4) ∧
    envFaithfulLqb0.HasType 0 [] t (vCallSafeWithinApp {} progRet0 emptyInBuf 0 4) := by
  have hS := envFaithfulLqb0_hasSystemT
  have hReflC : HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
      (.const vNameEqRefl [.succ .zero]) (vEqReflType.instL [.succ .zero]) :=
    .constDF (envLqb0Base_le_faithful.1 _ _ envLqb0Base_eqRefl_const) rfl rfl
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (.cons (fun _ => rfl) .nil)
      (by simpa [VLevel.eval] using budLqb0Base8_le_faithful.1 _ _ budLqb0Base8_ok_eqRefl1)
  have hReflPf : HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
      (VExpr.apps (.const vNameEqRefl [.succ .zero]) [.const vNameBool [], .const vNameBoolTrue []])
      (VExpr.apps (.const vNameEq [.succ .zero])
        [.const vNameBool [], .const vNameBoolTrue [], .const vNameBoolTrue []]) :=
    .appDF (.appDF hReflC (hBoolTyB hS)) (hBoolTrueB hS)
  have hIsOkEq := envFaithfulLqb0_runSafeLqb0_isOk_defEq progRet0 emptyInBuf 0 4
  rw [progRet0_runSafe_ok] at hIsOkEq
  have hEqC : HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
      (.const vNameEq [.succ .zero]) (vEqType.instL [.succ .zero]) :=
    .constDF (envLqb0Base_le_faithful.1 _ _ envLqb0Base_eq_const) rfl rfl
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (.cons (fun _ => rfl) .nil)
      (by simpa [VLevel.eval] using budLqb0Base8_le_faithful.1 _ _ budLqb0Base8_ok_eq1)
  have hEqCong := IsDefEqB.appDF (.appDF (.appDF hEqC (hBoolTyB hS)) hIsOkEq) (hBoolTrueB hS)
  have hTyConv := IsDefEqB.trans (vCallSafeWithinApp_defEq_eq_isOk progRet0 emptyInBuf 0 4) hEqCong
  have hB : HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
      (VExpr.apps (.const vNameEqRefl [.succ .zero]) [.const vNameBool [], .const vNameBoolTrue []])
      (vCallSafeWithinApp {} progRet0 emptyInBuf 0 4) :=
    .defeq (by decide) (.symm hTyConv) hReflPf
  exact ⟨hB, hB.toIsDefEq⟩

/-- **Negative Witness (Bounded `≤ 8`, unconditional `<= std3`):**
On trapping `progTrap`, `CallSafeWithin progTrap ...` is uninhabited in `envFaithfulLqb0`! -/
theorem nv_faithful_lqb0_trap_uninhabited_bounded :
    ¬ ∃ t, HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) [] t
      (vCallSafeWithinApp {} progTrap emptyInBuf 0 4) := by
  rintro ⟨t, ht⟩
  have hadeq := lkVEnvCallSafeAdequateB8_of_consistency (lkenv := {})
    envFaithfulLqb0_wfStd3B8 envFaithfulLqb0_faithful_bud8
  have hTr : TrExprS envFaithfulLqb0 {} [] .empty
      (lkMkCallSafeWithinType {} progTrap emptyInBuf 0 4)
      (vCallSafeWithinApp {} progTrap emptyInBuf 0 4) :=
    .app (.app (.app (.app (.const rfl) .lit) .lit) .lit) .lit
  exact progTrap_not_callSafeWithin (hadeq.within_adequate progTrap emptyInBuf 0 4 t _ hTr ht)

/-- **Negative Witness (Unbounded `∀ u`, parametric over `H : OmegaInaccessible`):**
On trapping `progTrap`, `CallSafeWithin progTrap ...` is uninhabited in `envFaithfulLqb0`! -/
theorem nv_faithful_lqb0_trap_uninhabited_unbounded (H : OmegaInaccessible) :
    ¬ ∃ t, envFaithfulLqb0.HasType 0 [] t (vCallSafeWithinApp {} progTrap emptyInBuf 0 4) := by
  rintro ⟨t, ht⟩
  have hadeq := lkVEnvCallSafeAdequate_unbounded (lkenv := {}) H
    envFaithfulLqb0_wfStd3StdHooks envFaithfulLqb0_faithful_top
  have hTr : TrExprS envFaithfulLqb0 {} [] .empty
      (lkMkCallSafeWithinType {} progTrap emptyInBuf 0 4)
      (vCallSafeWithinApp {} progTrap emptyInBuf 0 4) :=
    .app (.app (.app (.app (.const rfl) .lit) .lit) .lit) .lit
  exact progTrap_not_callSafeWithin
    (hadeq.within_adequate progTrap emptyInBuf 0 4 t _
      envFaithfulLqb0_wfStd3StdHooks.toWFStd3 hTr ht)

/-! ## 5. Concrete `lkenv|_h` Sub-Env Non-Vacuity & `sorryAx` Mutation Refutation (Deliverable 2) -/

@[expose] def lkTrueIndVal : LkInductiveVal :=
  { toConstantVal := ⟨lkStrName1 "True", [], .sort .zero⟩
    numParams := 0, numIndices := 0, all := [lkStrName1 "True"]
    ctors := [lkStrName2 "True" "intro"], numNested := 0
    isRec := false, isUnsafe := false, isImpredicative := true, isK := false
    hasProjections := false, hasEta := false, hasLargeElim := true }

@[expose] def lkTrueIntroCtorVal : LkConstructorVal :=
  { toConstantVal := ⟨lkStrName2 "True" "intro", [], .const (lkStrName1 "True") []⟩
    induct := lkStrName1 "True", cidx := 0, numParams := 0, numFields := 0, isUnsafe := false }

@[expose] def lkFalseIndVal : LkInductiveVal :=
  { toConstantVal := ⟨lkStrName1 "False", [], .sort .zero⟩
    numParams := 0, numIndices := 0, all := [lkStrName1 "False"]
    ctors := [], numNested := 0
    isRec := false, isUnsafe := false, isImpredicative := true, isK := false
    hasProjections := false, hasEta := false, hasLargeElim := true }

@[expose] def lkSorryAxPollutedVal : LkAxiomVal :=
  { toConstantVal := ⟨lkStrName1 "sorryAx", [lkStrName1 "u"],
      .forallE (lkStrName1 "α") (.sort (.param (lkStrName1 "u"))) (.bvar 0) .default⟩
    isUnsafe := false }

@[expose] def lkBoomAxVal : LkAxiomVal :=
  { toConstantVal := ⟨lkStrName1 "boom", [], .const (lkStrName1 "False") []⟩
    isUnsafe := false }

@[expose] def lkBadOpaqueVal : LkOpaqueVal :=
  { toConstantVal := ⟨lkStrName1 "badOpaque", [], .sort .zero⟩
    value := .sort .zero, isUnsafe := false, all := [lkStrName1 "badOpaque"] }

@[expose] def lkBadPartialVal : LkDefinitionVal :=
  { toConstantVal := ⟨lkStrName1 "badPartial", [], .sort .zero⟩
    value := .sort .zero, hints := .opaqueHint, safety := .partialDef
    all := [lkStrName1 "badPartial"] }

/-- Realistic `sorryAx`-polluted kernel `LkEnv` containing `sorryAx`, `boom : False`, `badOpaque`,
and `badPartial` alongside clean `True` and `True.intro`. -/
@[expose] def lkenvPolluted : LkEnv :=
  { constants :=
      [ (lkStrName1 "sorryAx", .axInfo lkSorryAxPollutedVal)
      , (lkStrName1 "boom", .axInfo lkBoomAxVal)
      , (lkStrName1 "badOpaque", .opaqueInfo lkBadOpaqueVal)
      , (lkStrName1 "badPartial", .defnInfo lkBadPartialVal)
      , (lkStrName1 "False", .inductInfo lkFalseIndVal)
      , (lkStrName1 "True", .inductInfo lkTrueIndVal)
      , (lkStrName2 "True" "intro", .ctorInfo lkTrueIntroCtorVal) ] }

@[expose] def hCleanTrueIntro : LkExpr := .const (lkStrName2 "True" "intro") []

private theorem lkName_str1_ne_str2 (a b c : String) : lkStrName1 a ≠ lkStrName2 b c := by
  intro h; unfold lkStrName1 lkStrName2 at h; injection h with h1 _; cases h1

private theorem lkName_str1_ne {a b : String} (hne : a ≠ b) : lkStrName1 a ≠ lkStrName1 b := by
  intro h; unfold lkStrName1 at h; injection h with _ hb
  exact hne (String.toUTF8_toList_inj hb)

/-- **Deliverable 2a (`nv_sorryAx_polluted_subEnv_trEnvStd3`, `<= std3`):**
Even though `lkenvPolluted` contains `sorryAx`, `boom : False`, `badOpaque`, and `badPartial`
(and is NOT globally translatable to any `WFStd3StdHooks` `VEnv` under `OmegaInaccessible`),
restricting `lkenvPolluted` via `lkenvSub := lkEnvRestrictClosedStd3 lkenvPolluted hCleanTrueIntro`
strips ALL four bad declarations (`find? = none`), satisfies `LkEnvClosedSafeStd3 lkenvSub`, and
**genuinely translates (`TrEnvStd3 lkenvSub envFaithfulLqb0`) to `WFStd3StdHooks`**! -/
theorem nv_sorryAx_polluted_subEnv_trEnvStd3 :
    let lkenvSub := lkEnvRestrictClosedStd3 lkenvPolluted hCleanTrueIntro
    lkenvPolluted.find? (lkStrName1 "sorryAx") = some (.axInfo lkSorryAxPollutedVal) ∧
    lkenvPolluted.find? (lkStrName1 "boom") = some (.axInfo lkBoomAxVal) ∧
    (∀ (_ : OmegaInaccessible), ¬ ∃ env, WFStd3StdHooks env ∧ TrEnvStd3 lkenvPolluted env) ∧
    LkExprClosedStd3 lkenvPolluted hCleanTrueIntro ∧
    LkEnvClosedSafeStd3 lkenvSub ∧
    lkenvSub.find? (lkStrName1 "sorryAx") = none ∧
    lkenvSub.find? (lkStrName1 "boom") = none ∧
    lkenvSub.find? (lkStrName1 "badOpaque") = none ∧
    lkenvSub.find? (lkStrName1 "badPartial") = none ∧
    TrEnvStd3 lkenvSub envFaithfulLqb0 ∧
    WFStd3StdHooks envFaithfulLqb0 ∧
    TrExprS envFaithfulLqb0 lkenvSub [] .empty hCleanTrueIntro (.const vNameTrueIntro []) := by
  have hFindSorry :
      lkenvPolluted.find? (lkStrName1 "sorryAx") = some (.axInfo lkSorryAxPollutedVal) := by
    simp [lkenvPolluted, LkEnv.find?]
  have hFindBoom : lkenvPolluted.find? (lkStrName1 "boom") = some (.axInfo lkBoomAxVal) := by
    simp [lkenvPolluted, LkEnv.find?,
      beq_false_of_ne (lkName_str1_ne (by decide : "sorryAx" ≠ "boom"))]
  have hFindTrue : lkenvPolluted.find? (lkStrName1 "True") = some (.inductInfo lkTrueIndVal) := by
    simp [lkenvPolluted, LkEnv.find?,
      beq_false_of_ne (lkName_str1_ne (by decide : "sorryAx" ≠ "True")),
      beq_false_of_ne (lkName_str1_ne (by decide : "boom" ≠ "True")),
      beq_false_of_ne (lkName_str1_ne (by decide : "badOpaque" ≠ "True")),
      beq_false_of_ne (lkName_str1_ne (by decide : "badPartial" ≠ "True")),
      beq_false_of_ne (lkName_str1_ne (by decide : "False" ≠ "True"))]
  have hFindIntro :
      lkenvPolluted.find? (lkStrName2 "True" "intro") = some (.ctorInfo lkTrueIntroCtorVal) := by
    simp [lkenvPolluted, LkEnv.find?,
      beq_false_of_ne (lkName_str1_ne_str2 "sorryAx" "True" "intro"),
      beq_false_of_ne (lkName_str1_ne_str2 "boom" "True" "intro"),
      beq_false_of_ne (lkName_str1_ne_str2 "badOpaque" "True" "intro"),
      beq_false_of_ne (lkName_str1_ne_str2 "badPartial" "True" "intro"),
      beq_false_of_ne (lkName_str1_ne_str2 "False" "True" "intro"),
      beq_false_of_ne (lkName_str1_ne_str2 "True" "True" "intro")]
  have hFindFalse :
      lkenvPolluted.find? (lkStrName1 "False") = some (.inductInfo lkFalseIndVal) := by
    simp [lkenvPolluted, LkEnv.find?,
      beq_false_of_ne (lkName_str1_ne (by decide : "sorryAx" ≠ "False")),
      beq_false_of_ne (lkName_str1_ne (by decide : "boom" ≠ "False")),
      beq_false_of_ne (lkName_str1_ne (by decide : "badOpaque" ≠ "False")),
      beq_false_of_ne (lkName_str1_ne (by decide : "badPartial" ≠ "False"))]
  -- Reachable cone from `hCleanTrueIntro` is strictly `{True.intro, True}`!
  have hReachSub : ∀ nm, LkExprReachesConst lkenvPolluted hCleanTrueIntro nm →
      nm = lkStrName2 "True" "intro" ∨ nm = lkStrName1 "True" := by
    intro nm ⟨nm0, hmem0, hreach⟩
    simp only [hCleanTrueIntro, lkExprConsts, List.mem_singleton] at hmem0; subst hmem0
    have hstepClosed : ∀ a b, (a = lkStrName2 "True" "intro" ∨ a = lkStrName1 "True") →
        LkConstStep lkenvPolluted a b →
        (b = lkStrName2 "True" "intro" ∨ b = lkStrName1 "True") := by
      intro a b ha ⟨ci, hfa, hdep⟩
      rcases ha with rfl | rfl
      · rw [hFindIntro] at hfa; injection hfa with hci; subst hci
        rcases hdep with hdir | ⟨e, he, hce⟩
        · simp [lkConstInfoDirectNames, lkTrueIntroCtorVal] at hdir; exact Or.inr hdir
        · simp [lkConstInfoDeclExprs, lkTrueIntroCtorVal] at he
          subst he; simp [lkExprConsts] at hce; exact Or.inr hce
      · rw [hFindTrue] at hfa; injection hfa with hci; subst hci
        rcases hdep with hdir | ⟨e, he, hce⟩
        · simp [lkConstInfoDirectNames, lkTrueIndVal] at hdir
          rcases hdir with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · simp [lkConstInfoDeclExprs, lkTrueIndVal] at he; subst he
          simp [lkExprConsts] at hce
    have hgo : ∀ a b, LkConstReach lkenvPolluted a b →
        (a = lkStrName2 "True" "intro" ∨ a = lkStrName1 "True") →
        (b = lkStrName2 "True" "intro" ∨ b = lkStrName1 "True") := by
      intro a b hr
      induction hr with
      | refl => exact id
      | step hst _ ih => intro ha; exact ih (hstepClosed _ _ ha hst)
    exact hgo _ _ hreach (Or.inl rfl)
  -- `LkExprClosedStd3 lkenvPolluted hCleanTrueIntro` holds!
  have hNotQ1 : ¬ lkNameIsQuotPrimitive (lkStrName1 "True") := by
    rintro (h | h | h | h)
    · exact lkName_str1_ne (by decide : "True" ≠ "Quot") h
    · exact lkName_str1_ne_str2 "True" "Quot" "mk" h
    · exact lkName_str1_ne_str2 "True" "Quot" "lift" h
    · exact lkName_str1_ne_str2 "True" "Quot" "ind" h
  have hNotQ2 : ¬ lkNameIsQuotPrimitive (lkStrName2 "True" "intro") := by
    rintro (h | h | h | h)
    · exact lkName_str1_ne_str2 "Quot" "True" "intro" h.symm
    · injection h with h1 _; exact lkName_str1_ne (by decide : "True" ≠ "Quot") h1
    · injection h with h1 _; exact lkName_str1_ne (by decide : "True" ≠ "Quot") h1
    · injection h with h1 _; exact lkName_str1_ne (by decide : "True" ≠ "Quot") h1
  have hStd3 : LkExprClosedStd3 lkenvPolluted hCleanTrueIntro := by
    refine ⟨by decide, fun nm hreach => ?_⟩
    rcases hReachSub nm hreach with rfl | rfl
    · refine ⟨.ctorInfo lkTrueIntroCtorVal, hFindIntro, ⟨by decide, hNotQ2, hNotQ2⟩, fun e he => ?_⟩
      simp [lkConstInfoDeclExprs, lkTrueIntroCtorVal] at he; subst he; decide
    · refine ⟨.inductInfo lkTrueIndVal, hFindTrue, ⟨by decide, hNotQ1, hNotQ1⟩, fun e he => ?_⟩
      simp [lkConstInfoDeclExprs, lkTrueIndVal] at he; subst he; decide
  have hSafeSub := lkEnvRestrictClosedStd3_closedSafeStd3 hStd3
  -- Ambient `lkenvPolluted` CANNOT globally translate to any `WFStd3StdHooks` `VEnv`!
  have hNoGlobal : ∀ (_ : OmegaInaccessible),
      ¬ ∃ env, WFStd3StdHooks env ∧ TrEnvStd3 lkenvPolluted env := by
    intro H ⟨env, hwf, htr⟩
    obtain ⟨vcF, hFc, _, hFuv, hFtr, _⟩ := htr.consts_tr (lkStrName1 "False") _ hFindFalse
    obtain ⟨vcB, hBc, _, hBuv, hBtr, _⟩ := htr.consts_tr (lkStrName1 "boom") _ hFindBoom
    have hFalseDecl : env.constants stdFalseName = some ⟨0, .sort .zero⟩ := by
      cases vcF with | mk u ty =>
        cases hFtr with | sort hl =>
          cases hl
          simp only [lkNameToVName, lkStrName1] at hFc hFuv
          subst hFuv; exact hFc
    have hBoomTerm : env.HasType 0 [] (.const (lkNameToVName (lkStrName1 "boom")) [])
        (.const stdFalseName []) := by
      cases vcB with | mk u ty =>
        cases hBtr with | const hls =>
          cases hls
          simp only at hBuv; subst hBuv
          exact .constDF hBc rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil
    exact venv_wfStd3_consistent_unbounded H hwf hFalseDecl ⟨_, hBoomTerm⟩
  -- Bad declarations are stripped from `lkenvSub`:
  have hNoSorry := lkEnvRestrictClosedStd3_no_sorryAx hStd3 hFindSorry
  have hNoBoom : (lkEnvRestrictClosedStd3 lkenvPolluted hCleanTrueIntro).find? (lkStrName1 "boom") =
      none := lkEnvRestrictTo_find?_of_not_mem fun hr => by
    rcases hReachSub _ hr with h | h
    · exact lkName_str1_ne_str2 "boom" "True" "intro" h
    · exact lkName_str1_ne (by decide : "boom" ≠ "True") h
  have hNoOpq :
      (lkEnvRestrictClosedStd3 lkenvPolluted hCleanTrueIntro).find?
        (lkStrName1 "badOpaque") = none :=
    lkEnvRestrictTo_find?_of_not_mem fun hr => by
      rcases hReachSub _ hr with h | h
      · exact lkName_str1_ne_str2 "badOpaque" "True" "intro" h
      · exact lkName_str1_ne (by decide : "badOpaque" ≠ "True") h
  have hNoPart :
      (lkEnvRestrictClosedStd3 lkenvPolluted hCleanTrueIntro).find?
        (lkStrName1 "badPartial") = none :=
    lkEnvRestrictTo_find?_of_not_mem fun hr => by
      rcases hReachSub _ hr with h | h
      · exact lkName_str1_ne_str2 "badPartial" "True" "intro" h
      · exact lkName_str1_ne (by decide : "badPartial" ≠ "True") h
  -- Genuine `TrEnvStd3 lkenvSub envFaithfulLqb0`!
  have hTrSub :
      TrEnvStd3 (lkEnvRestrictClosedStd3 lkenvPolluted hCleanTrueIntro) envFaithfulLqb0 := by
    have hTrueC : envFaithfulLqb0.constants vNameTrue = some ⟨0, .sort .zero⟩ :=
      envLqb0Base_le_faithful.1 _ _ envLqb0Base_true_const
    have hIntroC : envFaithfulLqb0.constants vNameTrueIntro = some ⟨0, .const vNameTrue []⟩ :=
      envLqb0Base_le_faithful.1 _ _ envLqb0Base_trueIntro_const
    refine
      { env_wf := envFaithfulLqb0_wfStd3StdHooks.toWFStd3.toWF
      , env_wfStd3 := envFaithfulLqb0_wfStd3StdHooks.toWFStd3
      , consts_tr := fun nm ci hfind => by
          obtain ⟨hreach, hfind0⟩ := lkEnvRestrictTo_find?_some_iff.mp hfind
          rcases hReachSub nm hreach with rfl | rfl
          · rw [hFindIntro] at hfind0; injection hfind0 with hci; subst hci
            refine ⟨⟨0, .const vNameTrue []⟩, hIntroC, .nil, rfl, .const rfl,
              .zero, .constDF hTrueC rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil⟩
          · rw [hFindTrue] at hfind0; injection hfind0 with hci; subst hci
            refine ⟨⟨0, .sort .zero⟩, hTrueC, .nil, rfl, .sort rfl,
              .succ .zero, .sortDF trivial trivial (fun _ => rfl)⟩
      , quot_tr := fun hq => by
          simp [lkEnvRestrictClosedStd3, lkEnvRestrictTo, lkenvPolluted] at hq
      , defns_tr := fun nm dv hfind _ => by
          unfold LkEnv.findDefn? at hfind
          cases hf : (lkEnvRestrictClosedStd3 lkenvPolluted hCleanTrueIntro).find? nm with
          | none => simp [hf] at hfind
          | some ci =>
            rw [hf] at hfind
            obtain ⟨hreach, hfind0⟩ := lkEnvRestrictTo_find?_some_iff.mp hf
            rcases hReachSub nm hreach with rfl | rfl
            · rw [hFindIntro] at hfind0; injection hfind0 with hci; subst hci; simp at hfind
            · rw [hFindTrue] at hfind0; injection hfind0 with hci; subst hci; simp at hfind }
  exact ⟨hFindSorry, hFindBoom, hNoGlobal, hStd3, hSafeSub, hNoSorry, hNoBoom, hNoOpq, hNoPart,
    hTrSub, envFaithfulLqb0_wfStd3StdHooks, .const rfl⟩

/-! ### Concrete Non-Vacuity Inhabitants of `LkSubEnvProjB` & `LkSubEnvProjUnbounded` -/

/-- **Concrete Bounded Sub-Env Projection Inhabitant (`subEnvProjB8Concrete`):**
Non-vacuously inhabits `LkSubEnvProjB (fun k => k ≤ 8) {}` on the domain
`Dom lkenvSub := TrEnvStd3 lkenvSub envFaithfulLqb0` using `budFaithfulLqb0_8` and
`envFaithfulLqb0` (compiled 43-defn System-T `Lqb0` interpreter). -/
@[expose] def subEnvProjB8Concrete : LkSubEnvProjB (fun k => k ≤ 8) {} where
  Dom lkenvSub := TrEnvStd3 lkenvSub envFaithfulLqb0
  budOf _ _ _ := budFaithfulLqb0_8
  envOf _ _ _ := envFaithfulLqb0
  sub_tr _ _ hdom := hdom
  sub_wfB _ _ _ := envFaithfulLqb0_wfStd3B8
  sub_faithful _ _ _ := envFaithfulLqb0_faithful_bud8

/-- **Concrete Unbounded Sub-Env Projection Inhabitant (`subEnvProjUnboundedConcrete`):**
Non-vacuously inhabits `LkSubEnvProjUnbounded {}` on `Dom lkenvSub := TrEnvStd3 lkenvSub
envFaithfulLqb0` using `envFaithfulLqb0`. -/
@[expose] def subEnvProjUnboundedConcrete : LkSubEnvProjUnbounded {} where
  Dom lkenvSub := TrEnvStd3 lkenvSub envFaithfulLqb0
  envOf _ _ _ := envFaithfulLqb0
  sub_tr _ _ hdom := hdom
  sub_wfHooks _ _ _ := envFaithfulLqb0_wfStd3StdHooks
  sub_faithful _ _ _ := envFaithfulLqb0_faithful_top

/-- Concrete non-vacuity witness on `lkenvPolluted` (containing `sorryAx`, `boom : False`,
`badOpaque`, `badPartial`): `lkenvPolluted|_{True.intro}` lies in `subEnvProjB8Concrete.Dom` and
`subEnvProjUnboundedConcrete.Dom`, and BOTH `lkTrSubEnvGateB8` and `lkTrSubEnvGate` genuinely
accept `True.intro : True`! -/
theorem nv_subEnvProj_polluted_dom_and_accept :
    subEnvProjB8Concrete.Dom (lkEnvRestrictClosedStd3 lkenvPolluted hCleanTrueIntro) ∧
    subEnvProjUnboundedConcrete.Dom (lkEnvRestrictClosedStd3 lkenvPolluted hCleanTrueIntro) ∧
    lkTrSubEnvGateB8 subEnvProjB8Concrete lkenvPolluted hCleanTrueIntro
      (.const (lkStrName1 "True") []) ∧
    lkTrSubEnvGate subEnvProjUnboundedConcrete lkenvPolluted hCleanTrueIntro
      (.const (lkStrName1 "True") []) := by
  have hS := nv_sorryAx_polluted_subEnv_trEnvStd3.{0}
  have hStd3 : LkExprClosedStd3 lkenvPolluted hCleanTrueIntro := hS.2.2.2.1
  have hDom : TrEnvStd3 (lkEnvRestrictClosedStd3 lkenvPolluted hCleanTrueIntro) envFaithfulLqb0 :=
    hS.2.2.2.2.2.2.2.2.2.1
  have hIntroC : envFaithfulLqb0.constants vNameTrueIntro = some ⟨0, .const vNameTrue []⟩ :=
    envLqb0Base_le_faithful.1 _ _ envLqb0Base_trueIntro_const
  have hTyB : HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) []
      (.const vNameTrueIntro []) (.const vNameTrue []) :=
    .constDF hIntroC rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil
      (budLqb0Base8_le_faithful.1 _ _ budLqb0Base8_ok_trueIntro)
  exact ⟨hDom, hDom,
    ⟨hStd3, hDom, .const vNameTrueIntro [], .const vNameTrue [], .const rfl, .const rfl, hTyB⟩,
    ⟨hStd3, hDom, .const vNameTrueIntro [], .const vNameTrue [],
      .const rfl, .const rfl, hTyB.toIsDefEq⟩⟩

@[expose] def lkEqIndVal : LkInductiveVal :=
  { toConstantVal :=
      ⟨lkStrName1 "Eq", [lkStrName1 "u"],
       .forallE (lkStrName1 "α") (.sort (.param (lkStrName1 "u")))
         (.forallE (lkStrName1 "a") (.bvar 0)
           (.forallE (lkStrName1 "b") (.bvar 1) (.sort .zero) .default) .default)
         .implicit⟩
    numParams := 2, numIndices := 1, all := [lkStrName1 "Eq"]
    ctors := [lkStrName2 "Eq" "refl"], numNested := 0
    isRec := false, isUnsafe := false, isImpredicative := true, isK := true
    hasProjections := false, hasEta := false, hasLargeElim := false }

@[expose] def lkEqReflCtorVal : LkConstructorVal :=
  { toConstantVal :=
      ⟨lkStrName2 "Eq" "refl", [lkStrName1 "u"],
       .forallE (lkStrName1 "α") (.sort (.param (lkStrName1 "u")))
         (.forallE (lkStrName1 "a") (.bvar 0)
           (.app (.app (.app (.const (lkStrName1 "Eq") [.param (lkStrName1 "u")]) (.bvar 1))
             (.bvar 0)) (.bvar 0)) .default) .implicit⟩
    induct := lkStrName1 "Eq", cidx := 0, numParams := 2, numFields := 0, isUnsafe := false }

@[expose] def lkBoolIndVal : LkInductiveVal :=
  { toConstantVal := ⟨lkStrName1 "Bool", [], .sort (.succ .zero)⟩
    numParams := 0, numIndices := 0, all := [lkStrName1 "Bool"]
    ctors := [lkStrName2 "Bool" "false", lkStrName2 "Bool" "true"], numNested := 0
    isRec := false, isUnsafe := false, isImpredicative := false, isK := false
    hasProjections := false, hasEta := false, hasLargeElim := true }

@[expose] def lkBoolFalseCtorVal : LkConstructorVal :=
  { toConstantVal := ⟨lkStrName2 "Bool" "false", [], .const (lkStrName1 "Bool") []⟩
    induct := lkStrName1 "Bool", cidx := 0, numParams := 0, numFields := 0, isUnsafe := false }

@[expose] def lkBoolTrueCtorVal : LkConstructorVal :=
  { toConstantVal := ⟨lkStrName2 "Bool" "true", [], .const (lkStrName1 "Bool") []⟩
    induct := lkStrName1 "Bool", cidx := 1, numParams := 0, numFields := 0, isUnsafe := false }

/-- Polluted ambient `LkEnv` extending `lkenvPolluted` (still containing `sorryAx`, `boom : False`,
`badOpaque`, and `badPartial`) with clean `Eq`, `Eq.refl`, `Bool`, `Bool.false`, and `Bool.true`. -/
@[expose] def lkenvPollutedRefl : LkEnv :=
  { constants :=
      lkenvPolluted.constants ++
      [ (lkStrName1 "Eq", .inductInfo lkEqIndVal)
      , (lkStrName2 "Eq" "refl", .ctorInfo lkEqReflCtorVal)
      , (lkStrName1 "Bool", .inductInfo lkBoolIndVal)
      , (lkStrName2 "Bool" "false", .ctorInfo lkBoolFalseCtorVal)
      , (lkStrName2 "Bool" "true", .ctorInfo lkBoolTrueCtorVal) ] }

/-- Clean closed proof term `@Eq.refl.{1} Bool Bool.true` inhabiting `CallSafeWithin progRet0`! -/
@[expose] def hCleanEqReflBoolTrue : LkExpr :=
  .app (.app (.const (lkStrName2 "Eq" "refl") [.succ .zero]) (.const (lkStrName1 "Bool") []))
    (.const (lkStrName2 "Bool" "true") [])

private theorem lkName_str2_ne_of_fst {a b c d : String} (h : a ≠ c) :
    lkStrName2 a b ≠ lkStrName2 c d := by
  intro heq; unfold lkStrName2 at heq; injection heq with h1 _
  exact lkName_str1_ne h h1

private theorem lkName_str2_ne_of_snd {a b c d : String} (h : b ≠ d) :
    lkStrName2 a b ≠ lkStrName2 c d := by
  intro heq; unfold lkStrName2 at heq; injection heq with _ h2
  exact h (String.toUTF8_toList_inj h2)

private theorem lkName_not_quotPrim_str1 {s : String} (h : s ≠ "Quot") :
    ¬ lkNameIsQuotPrimitive (lkStrName1 s) := by
  rintro (h1 | h2 | h3 | h4)
  · exact lkName_str1_ne h h1
  · exact lkName_str1_ne_str2 _ _ _ h2
  · exact lkName_str1_ne_str2 _ _ _ h3
  · exact lkName_str1_ne_str2 _ _ _ h4

private theorem lkName_not_quotPrim_str2 {a b : String} (h : a ≠ "Quot") :
    ¬ lkNameIsQuotPrimitive (lkStrName2 a b) := by
  rintro (h1 | h2 | h3 | h4)
  · exact lkName_str1_ne_str2 _ _ _ h1.symm
  · exact lkName_str2_ne_of_fst h h2
  · exact lkName_str2_ne_of_fst h h3
  · exact lkName_str2_ne_of_fst h h4

/-- **Concrete Positive `CallSafeWithin` Sub-Env Gate Acceptance on a `sorryAx`-Polluted Env:**
Even though `lkenvPollutedRefl` declares `sorryAx`, `boom : False`, `badOpaque`, and `badPartial`,
restricting along `hCleanEqReflBoolTrue` strips `sorryAx`, lies in `subEnvProjB8Concrete.Dom` and
`subEnvProjUnboundedConcrete.Dom`, and **genuinely accepts** `CallSafeWithin progRet0 emptyInBuf
0 4` in BOTH `lkTrSubEnvGateB8` and `lkTrSubEnvGate`! -/
theorem nv_subEnvProj_polluted_callSafeWithin_accept :
    let lkenvSub := lkEnvRestrictClosedStd3 lkenvPollutedRefl hCleanEqReflBoolTrue
    lkenvPollutedRefl.find? (lkStrName1 "sorryAx") = some (.axInfo lkSorryAxPollutedVal) ∧
    lkenvSub.find? (lkStrName1 "sorryAx") = none ∧
    subEnvProjB8Concrete.Dom lkenvSub ∧
    lkTrSubEnvGateB8 subEnvProjB8Concrete lkenvPollutedRefl hCleanEqReflBoolTrue
      (lkMkCallSafeWithinType {} progRet0 emptyInBuf 0 4) ∧
    lkTrSubEnvGate subEnvProjUnboundedConcrete lkenvPollutedRefl hCleanEqReflBoolTrue
      (lkMkCallSafeWithinType {} progRet0 emptyInBuf 0 4) := by
  have hFindSorry :
      lkenvPollutedRefl.find? (lkStrName1 "sorryAx") = some (.axInfo lkSorryAxPollutedVal) := by
    simp [lkenvPollutedRefl, lkenvPolluted, LkEnv.find?]
  have hFindEq : lkenvPollutedRefl.find? (lkStrName1 "Eq") = some (.inductInfo lkEqIndVal) := by
    simp [lkenvPollutedRefl, lkenvPolluted, LkEnv.find?,
      beq_false_of_ne (lkName_str1_ne (by decide : "sorryAx" ≠ "Eq")),
      beq_false_of_ne (lkName_str1_ne (by decide : "boom" ≠ "Eq")),
      beq_false_of_ne (lkName_str1_ne (by decide : "badOpaque" ≠ "Eq")),
      beq_false_of_ne (lkName_str1_ne (by decide : "badPartial" ≠ "Eq")),
      beq_false_of_ne (lkName_str1_ne (by decide : "False" ≠ "Eq")),
      beq_false_of_ne (lkName_str1_ne (by decide : "True" ≠ "Eq")),
      beq_false_of_ne (lkName_str1_ne_str2 "Eq" "True" "intro").symm]
  have hFindEqRefl :
      lkenvPollutedRefl.find? (lkStrName2 "Eq" "refl") = some (.ctorInfo lkEqReflCtorVal) := by
    simp [lkenvPollutedRefl, lkenvPolluted, LkEnv.find?,
      beq_false_of_ne (lkName_str1_ne_str2 "sorryAx" "Eq" "refl"),
      beq_false_of_ne (lkName_str1_ne_str2 "boom" "Eq" "refl"),
      beq_false_of_ne (lkName_str1_ne_str2 "badOpaque" "Eq" "refl"),
      beq_false_of_ne (lkName_str1_ne_str2 "badPartial" "Eq" "refl"),
      beq_false_of_ne (lkName_str1_ne_str2 "False" "Eq" "refl"),
      beq_false_of_ne (lkName_str1_ne_str2 "True" "Eq" "refl"),
      beq_false_of_ne (lkName_str2_ne_of_fst (by decide : "True" ≠ "Eq")),
      beq_false_of_ne (lkName_str1_ne_str2 "Eq" "Eq" "refl")]
  have hFindBool :
      lkenvPollutedRefl.find? (lkStrName1 "Bool") = some (.inductInfo lkBoolIndVal) := by
    simp [lkenvPollutedRefl, lkenvPolluted, LkEnv.find?,
      beq_false_of_ne (lkName_str1_ne (by decide : "sorryAx" ≠ "Bool")),
      beq_false_of_ne (lkName_str1_ne (by decide : "boom" ≠ "Bool")),
      beq_false_of_ne (lkName_str1_ne (by decide : "badOpaque" ≠ "Bool")),
      beq_false_of_ne (lkName_str1_ne (by decide : "badPartial" ≠ "Bool")),
      beq_false_of_ne (lkName_str1_ne (by decide : "False" ≠ "Bool")),
      beq_false_of_ne (lkName_str1_ne (by decide : "True" ≠ "Bool")),
      beq_false_of_ne (lkName_str1_ne_str2 "Bool" "True" "intro").symm,
      beq_false_of_ne (lkName_str1_ne (by decide : "Eq" ≠ "Bool")),
      beq_false_of_ne (lkName_str1_ne_str2 "Bool" "Eq" "refl").symm]
  have hFindBoolFalse :
      lkenvPollutedRefl.find? (lkStrName2 "Bool" "false") =
        some (.ctorInfo lkBoolFalseCtorVal) := by
    simp [lkenvPollutedRefl, lkenvPolluted, LkEnv.find?,
      beq_false_of_ne (lkName_str1_ne_str2 "sorryAx" "Bool" "false"),
      beq_false_of_ne (lkName_str1_ne_str2 "boom" "Bool" "false"),
      beq_false_of_ne (lkName_str1_ne_str2 "badOpaque" "Bool" "false"),
      beq_false_of_ne (lkName_str1_ne_str2 "badPartial" "Bool" "false"),
      beq_false_of_ne (lkName_str1_ne_str2 "False" "Bool" "false"),
      beq_false_of_ne (lkName_str1_ne_str2 "True" "Bool" "false"),
      beq_false_of_ne (lkName_str2_ne_of_fst (by decide : "True" ≠ "Bool")),
      beq_false_of_ne (lkName_str1_ne_str2 "Eq" "Bool" "false"),
      beq_false_of_ne (lkName_str2_ne_of_fst (by decide : "Eq" ≠ "Bool")),
      beq_false_of_ne (lkName_str1_ne_str2 "Bool" "Bool" "false")]
  have hFindBoolTrue :
      lkenvPollutedRefl.find? (lkStrName2 "Bool" "true") =
        some (.ctorInfo lkBoolTrueCtorVal) := by
    simp [lkenvPollutedRefl, lkenvPolluted, LkEnv.find?,
      beq_false_of_ne (lkName_str1_ne_str2 "sorryAx" "Bool" "true"),
      beq_false_of_ne (lkName_str1_ne_str2 "boom" "Bool" "true"),
      beq_false_of_ne (lkName_str1_ne_str2 "badOpaque" "Bool" "true"),
      beq_false_of_ne (lkName_str1_ne_str2 "badPartial" "Bool" "true"),
      beq_false_of_ne (lkName_str1_ne_str2 "False" "Bool" "true"),
      beq_false_of_ne (lkName_str1_ne_str2 "True" "Bool" "true"),
      beq_false_of_ne (lkName_str2_ne_of_fst (by decide : "True" ≠ "Bool")),
      beq_false_of_ne (lkName_str1_ne_str2 "Eq" "Bool" "true"),
      beq_false_of_ne (lkName_str2_ne_of_fst (by decide : "Eq" ≠ "Bool")),
      beq_false_of_ne (lkName_str1_ne_str2 "Bool" "Bool" "true"),
      beq_false_of_ne (lkName_str2_ne_of_snd (by decide : "false" ≠ "true"))]
  let inCone (nm : LkName) : Prop :=
    nm = lkStrName1 "Eq" ∨ nm = lkStrName2 "Eq" "refl" ∨
    nm = lkStrName1 "Bool" ∨ nm = lkStrName2 "Bool" "false" ∨ nm = lkStrName2 "Bool" "true"
  have hStepClosed : ∀ a b, inCone a → LkConstStep lkenvPollutedRefl a b → inCone b := by
    intro a b ha ⟨ci, hfa, hdep⟩
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · rw [hFindEq] at hfa; injection hfa with hci; subst hci
      rcases hdep with hdir | ⟨e, he, hce⟩
      · simp [lkConstInfoDirectNames, lkEqIndVal] at hdir
        rcases hdir with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · simp [lkConstInfoDeclExprs, lkEqIndVal] at he; subst he
        simp [lkExprConsts] at hce
    · rw [hFindEqRefl] at hfa; injection hfa with hci; subst hci
      rcases hdep with hdir | ⟨e, he, hce⟩
      · simp [lkConstInfoDirectNames, lkEqReflCtorVal] at hdir; exact Or.inl hdir
      · simp [lkConstInfoDeclExprs, lkEqReflCtorVal] at he; subst he
        simp [lkExprConsts] at hce; exact Or.inl hce
    · rw [hFindBool] at hfa; injection hfa with hci; subst hci
      rcases hdep with hdir | ⟨e, he, hce⟩
      · simp [lkConstInfoDirectNames, lkBoolIndVal] at hdir
        rcases hdir with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
      · simp [lkConstInfoDeclExprs, lkBoolIndVal] at he; subst he
        simp [lkExprConsts] at hce
    · rw [hFindBoolFalse] at hfa; injection hfa with hci; subst hci
      rcases hdep with hdir | ⟨e, he, hce⟩
      · simp [lkConstInfoDirectNames, lkBoolFalseCtorVal] at hdir
        exact Or.inr (Or.inr (Or.inl hdir))
      · simp [lkConstInfoDeclExprs, lkBoolFalseCtorVal] at he; subst he
        simp [lkExprConsts] at hce; exact Or.inr (Or.inr (Or.inl hce))
    · rw [hFindBoolTrue] at hfa; injection hfa with hci; subst hci
      rcases hdep with hdir | ⟨e, he, hce⟩
      · simp [lkConstInfoDirectNames, lkBoolTrueCtorVal] at hdir
        exact Or.inr (Or.inr (Or.inl hdir))
      · simp [lkConstInfoDeclExprs, lkBoolTrueCtorVal] at he; subst he
        simp [lkExprConsts] at hce; exact Or.inr (Or.inr (Or.inl hce))
  have hReachSub : ∀ nm, LkExprReachesConst lkenvPollutedRefl hCleanEqReflBoolTrue nm →
      inCone nm := by
    intro nm ⟨nm0, hmem0, hreach⟩
    have h0 : inCone nm0 := by
      simp [hCleanEqReflBoolTrue, lkExprConsts] at hmem0
      rcases hmem0 with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    have hgo : ∀ a b, LkConstReach lkenvPollutedRefl a b → inCone a → inCone b := by
      intro a b hr
      induction hr with
      | refl => exact id
      | step hst _ ih => intro ha; exact ih (hStepClosed _ _ ha hst)
    exact hgo _ _ hreach h0
  have hStd3 : LkExprClosedStd3 lkenvPollutedRefl hCleanEqReflBoolTrue := by
    refine ⟨by decide, fun nm hreach => ?_⟩
    rcases hReachSub nm hreach with rfl | rfl | rfl | rfl | rfl
    · refine ⟨.inductInfo lkEqIndVal, hFindEq,
        ⟨by decide, lkName_not_quotPrim_str1 (by decide), lkName_not_quotPrim_str1 (by decide)⟩,
        fun e he => ?_⟩
      simp [lkConstInfoDeclExprs, lkEqIndVal] at he; subst he
      simp [lkExprClosedInLParams, lkExprLevelParamsScoped, lkLevelParamsScoped,
        LkConstInfo.levelParams, LkConstInfo.toConstantVal, lkEqIndVal, LkExpr.structHasFVar,
        LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar, LkExpr.structLooseBVarRange,
        LkLevel.structHasMVar]
    · refine ⟨.ctorInfo lkEqReflCtorVal, hFindEqRefl,
        ⟨by decide, lkName_not_quotPrim_str2 (by decide), lkName_not_quotPrim_str2 (by decide)⟩,
        fun e he => ?_⟩
      simp [lkConstInfoDeclExprs, lkEqReflCtorVal] at he; subst he
      simp [lkExprClosedInLParams, lkExprLevelParamsScoped, lkLevelParamsScoped,
        LkConstInfo.levelParams, LkConstInfo.toConstantVal, lkEqReflCtorVal, LkExpr.structHasFVar,
        LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar, LkExpr.structLooseBVarRange,
        LkLevel.structHasMVar]
    · refine ⟨.inductInfo lkBoolIndVal, hFindBool,
        ⟨by decide, lkName_not_quotPrim_str1 (by decide), lkName_not_quotPrim_str1 (by decide)⟩,
        fun e he => ?_⟩
      simp [lkConstInfoDeclExprs, lkBoolIndVal] at he; subst he; decide
    · refine ⟨.ctorInfo lkBoolFalseCtorVal, hFindBoolFalse,
        ⟨by decide, lkName_not_quotPrim_str2 (by decide), lkName_not_quotPrim_str2 (by decide)⟩,
        fun e he => ?_⟩
      simp [lkConstInfoDeclExprs, lkBoolFalseCtorVal] at he; subst he; decide
    · refine ⟨.ctorInfo lkBoolTrueCtorVal, hFindBoolTrue,
        ⟨by decide, lkName_not_quotPrim_str2 (by decide), lkName_not_quotPrim_str2 (by decide)⟩,
        fun e he => ?_⟩
      simp [lkConstInfoDeclExprs, lkBoolTrueCtorVal] at he; subst he; decide
  have hNoSorry := lkEnvRestrictClosedStd3_no_sorryAx hStd3 hFindSorry
  have hEqC : envFaithfulLqb0.constants vNameEq = some ⟨1, vEqType⟩ :=
    envLqb0Base_le_faithful.1 _ _ envLqb0Base_eq_const
  have hEqReflC : envFaithfulLqb0.constants vNameEqRefl = some ⟨1, vEqReflType⟩ :=
    envLqb0Base_le_faithful.1 _ _ envLqb0Base_eqRefl_const
  have hBoolS := envFaithfulLqb0_hasSystemT.hasBool
  have hSortU : envFaithfulLqb0.HasType 1 [] (.sort (.param 0)) (.sort (.succ (.param 0))) :=
    .sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl)
  have hEqIsTy : envFaithfulLqb0.IsType 1 [] vEqType :=
    ⟨_, .forallEDF hSortU (.forallEDF (.bvar .zero) (.forallEDF (.bvar (.succ .zero))
      (.sortDF trivial trivial (fun _ => rfl))))⟩
  have hEqReflIsTy : envFaithfulLqb0.IsType 1 [] vEqReflType := by
    let Γ2 : List VExpr := [.bvar 0, .sort (.param 0)]
    have hEqAt : envFaithfulLqb0.HasType 1 Γ2 (.const vNameEq [.param 0]) vEqType := by
      have h0 := VEnv.IsDefEq.constDF (env := envFaithfulLqb0) (U := 1) (Γ := Γ2)
        (c := vNameEq) (ci := ⟨1, vEqType⟩) (ls1 := [.param 0]) (ls2 := [.param 0])
        hEqC rfl rfl
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; exact Nat.zero_lt_one)
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; exact Nat.zero_lt_one)
        (.cons (fun _ => rfl) .nil)
      simpa [VEnv.HasType, vEqType, VExpr.instL, VLevel.inst] using h0
    have hEqApp : envFaithfulLqb0.HasType 1 Γ2
        (VExpr.apps (.const vNameEq [.param 0]) [.bvar 1, .bvar 0, .bvar 0]) (.sort .zero) := by
      have h1 := VEnv.IsDefEq.appDF hEqAt (.bvar (.succ .zero))
      have h2 := VEnv.IsDefEq.appDF h1 (.bvar .zero)
      have h3 := VEnv.IsDefEq.appDF h2 (.bvar .zero)
      simpa [VEnv.HasType, VExpr.apps, VExpr.inst, VExpr.liftN] using h3
    exact ⟨_, .forallEDF hSortU (.forallEDF (.bvar .zero) hEqApp)⟩
  have hBoolTy : envFaithfulLqb0.HasType 0 [] (.const vNameBool []) (.sort (.succ .zero)) :=
    .constDF hBoolS.bool_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil
  have hTrSub :
      TrEnvStd3 (lkEnvRestrictClosedStd3 lkenvPollutedRefl hCleanEqReflBoolTrue)
        envFaithfulLqb0 := by
    refine
      { env_wf := envFaithfulLqb0_wfStd3StdHooks.toWFStd3.toWF
      , env_wfStd3 := envFaithfulLqb0_wfStd3StdHooks.toWFStd3
      , consts_tr := fun nm ci hfind => by
          obtain ⟨hreach, hfind0⟩ := lkEnvRestrictTo_find?_some_iff.mp hfind
          rcases hReachSub nm hreach with rfl | rfl | rfl | rfl | rfl
          · rw [hFindEq] at hfind0; injection hfind0 with hci; subst hci
            refine ⟨⟨1, vEqType⟩, hEqC, .cons (fun _ h => nomatch h) .nil, rfl, ?_, hEqIsTy⟩
            exact .forallE
              (.sort (by simp [lkLevelToVLevel, lkLookupParamIdx, LkConstInfo.toConstantVal,
                lkEqIndVal]))
              (.forallE (.bvar rfl) (.forallE (.bvar rfl) (.sort rfl)))
          · rw [hFindEqRefl] at hfind0; injection hfind0 with hci; subst hci
            refine ⟨⟨1, vEqReflType⟩, hEqReflC, .cons (fun _ h => nomatch h) .nil, rfl, ?_,
              hEqReflIsTy⟩
            exact .forallE
              (.sort (by simp [lkLevelToVLevel, lkLookupParamIdx, LkConstInfo.toConstantVal,
                lkEqReflCtorVal]))
              (.forallE (.bvar rfl)
                (.app (.app (.app (.const (by simp [lkLevelsToVLevels, lkLevelToVLevel,
                  lkLookupParamIdx, LkConstInfo.toConstantVal, lkEqReflCtorVal]))
                  (.bvar rfl)) (.bvar rfl)) (.bvar rfl)))
          · rw [hFindBool] at hfind0; injection hfind0 with hci; subst hci
            exact ⟨⟨0, .sort (.succ .zero)⟩, hBoolS.bool_const, .nil, rfl, .sort rfl,
              .succ (.succ .zero), .sortDF trivial trivial (fun _ => rfl)⟩
          · rw [hFindBoolFalse] at hfind0; injection hfind0 with hci; subst hci
            exact ⟨⟨0, .const vNameBool []⟩, hBoolS.false_const, .nil, rfl, .const rfl,
              .succ .zero, hBoolTy⟩
          · rw [hFindBoolTrue] at hfind0; injection hfind0 with hci; subst hci
            exact ⟨⟨0, .const vNameBool []⟩, hBoolS.true_const, .nil, rfl, .const rfl,
              .succ .zero, hBoolTy⟩
      , quot_tr := fun hq => by
          simp [lkEnvRestrictClosedStd3, lkEnvRestrictTo, lkenvPollutedRefl, lkenvPolluted] at hq
      , defns_tr := fun nm dv hfind _ => by
          unfold LkEnv.findDefn? at hfind
          cases hf : (lkEnvRestrictClosedStd3 lkenvPollutedRefl hCleanEqReflBoolTrue).find? nm with
          | none => simp [hf] at hfind
          | some ci =>
            rw [hf] at hfind
            obtain ⟨hreach, hfind0⟩ := lkEnvRestrictTo_find?_some_iff.mp hf
            rcases hReachSub nm hreach with rfl | rfl | rfl | rfl | rfl
            · rw [hFindEq] at hfind0; injection hfind0 with hci; subst hci; simp at hfind
            · rw [hFindEqRefl] at hfind0; injection hfind0 with hci; subst hci; simp at hfind
            · rw [hFindBool] at hfind0; injection hfind0 with hci; subst hci; simp at hfind
            · rw [hFindBoolFalse] at hfind0; injection hfind0 with hci; subst hci; simp at hfind
            · rw [hFindBoolTrue] at hfind0; injection hfind0 with hci; subst hci; simp at hfind }
  have hTrH : TrExprS envFaithfulLqb0
      (lkEnvRestrictClosedStd3 lkenvPollutedRefl hCleanEqReflBoolTrue) [] .empty
      hCleanEqReflBoolTrue
      (VExpr.apps (.const vNameEqRefl [.succ .zero])
        [.const vNameBool [], .const vNameBoolTrue []]) :=
    .app (.app (.const rfl) (.const rfl)) (.const rfl)
  have hTrTy : TrExprS envFaithfulLqb0
      (lkEnvRestrictClosedStd3 lkenvPollutedRefl hCleanEqReflBoolTrue) [] .empty
      (lkMkCallSafeWithinType {} progRet0 emptyInBuf 0 4)
      (vCallSafeWithinApp {} progRet0 emptyInBuf 0 4) :=
    .app (.app (.app (.app (.const rfl) .lit) .lit) .lit) .lit
  exact ⟨hFindSorry, hNoSorry, hTrSub,
    ⟨hStd3, hTrSub, _, _, hTrH, hTrTy, nv_faithful_lqb0_safe_inhabited.1⟩,
    ⟨hStd3, hTrSub, _, _, hTrH, hTrTy, nv_faithful_lqb0_safe_inhabited.2⟩⟩

/-- **Negative Rejection Witness (Bounded `≤ 8`):** No proof term in ANY ambient `lkenv`
(even `sorryAx`-polluted `lkenvPollutedRefl`!) can pass `lkTrSubEnvGateB8 subEnvProjB8Concrete`
at trapping `progTrap`! -/
theorem nv_subEnvProj_trap_rejected_bounded (lkenv : LkEnv) (h : LkExpr) :
    ¬ lkTrSubEnvGateB8 subEnvProjB8Concrete lkenv h
      (lkMkCallSafeWithinType {} progTrap emptyInBuf 0 4) := fun hgate =>
  progTrap_not_callSafeWithin
    ((lkVEnvCallSafeAdequate_of_subEnv_projection_bounded subEnvProjB8Concrete lkenv).sound_within
      progTrap emptyInBuf 0 4 h hgate)

/-- **Negative Rejection Witness (Unbounded `∀ u` under `OmegaInaccessible`):** No proof term in
ANY ambient `lkenv` can pass `lkTrSubEnvGate subEnvProjUnboundedConcrete` at trapping `progTrap`! -/
theorem nv_subEnvProj_trap_rejected_unbounded (H : OmegaInaccessible) (lkenv : LkEnv)
    (h : LkExpr) :
    ¬ lkTrSubEnvGate subEnvProjUnboundedConcrete lkenv h
      (lkMkCallSafeWithinType {} progTrap emptyInBuf 0 4) := fun hgate =>
  progTrap_not_callSafeWithin
    ((lkVEnvCallSafeAdequate_of_subEnv_projection H subEnvProjUnboundedConcrete lkenv).sound_within
      progTrap emptyInBuf 0 4 h hgate)

/-! ### Mutation Refutation: Dropping `LkExprClosedStd3` from `lkTrSpecGate` Breaks Soundness! -/

/-- Mutated `lkTrSpecGate` dropping `LkExprClosedStd3 lkenv h`. -/
@[expose] def lkTrSpecGateNoStd3 (env : SpecVEnv) (lkenv : LkEnv) (h ty : LkExpr) : Prop :=
  ∃ h' ty',
    TrExprS env lkenv [] .empty h h' ∧
    TrExprS env lkenv [] .empty ty ty' ∧
    env.HasType 0 [] h' ty'

/-- Mutated accelerated kernel dropping `LkExprClosedStd3` from both `lkTrSpecGate` and
`dispatchesNative`. -/
@[expose] def mutatedTrSpecGateNoStd3Kernel (ns : LkAccelNames) (isPinned : LkEnv → Prop)
    (envSpec : SpecVEnv) : LkAccelKernelModel where
  ns := ns
  dispatchesNative env _lctx delta e prog inBuf scrLen :=
    delta = true ∧
    ∃ (fuel : Nat) (h : LkExpr),
      e = lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h ∧
      lkExprIsGround e = true ∧
      lkExprIsGround h = true ∧
      isPinned env ∧
      lkTrSpecGateNoStd3 envSpec env h (lkMkCallSafeWithinType ns prog inBuf scrLen fuel)
  reducesTo _ _ _ _ _ := False

/-- Non-`std3` `VEnv.WF` extension of `envFaithfulLqb0` declaring `sorryAx : ∀ α : Sort u, α`. -/
@[expose] def vNameSorryAx : VName := VName.mkStr1 "sorryAx"

@[expose] def vSorryAxType : VExpr := .forallE (.sort (.param 0)) (.bvar 0)

@[expose] def envFaithfulWithSorryAx : SpecVEnv :=
  envFaithfulLqb0.addConstRaw vNameSorryAx ⟨1, vSorryAxType⟩

/-- Parametric `sorryAx` gate-mutation refutation for ANY ambient `LkEnv` `env` and ANY trapping
`(prog, inBuf, scrLen, fuel)` (`runSafeLqb0 ... = .stuck`): dropping `LkExprClosedStd3` from
`lkTrSpecGate` admits `sorryAx` in `envFaithfulWithSorryAx` (`VEnv.WF`, non-`WFStd3`), genuinely
typing `CallSafeWithin prog inBuf scrLen fuel` via `VEnv.HasType 0 []` and refuting BOTH
`LkKernelStd3Sound` AND `LkWhnfAccelTopSpec` (for any pinning predicate satisfied by `env`,
including concrete `LkEnvPinnedOn`)! -/
theorem mutation_trSpecGate_no_std3_refuted_of (env : LkEnv) (prog inBuf scrLen fuel : Nat)
    (hStuck : runSafeLqb0 prog inBuf scrLen fuel = .stuck) :
    envFaithfulWithSorryAx.WF ∧
    (¬ LkKernelStd3Sound {} env (lkTrSpecGateNoStd3 envFaithfulWithSorryAx env)) ∧
    (∀ (isPinned : LkEnv → Prop), isPinned env →
      ¬ LkWhnfAccelTopSpec
        (mutatedTrSpecGateNoStd3Kernel {} isPinned envFaithfulWithSorryAx)) := by
  -- 1. `envFaithfulWithSorryAx.WF` holds via `VEnv.AddDecl.ax` (only `WFStd3` rejects it!)
  have hSorryFresh : envFaithfulLqb0.constants vNameSorryAx = none := by
    have hne : ∀ s, vNameSorryAx ≠ accelName s := fun s h => by
      have hr1 : vNameRoot vNameSorryAx = some "sorryAx".toUTF8.toList := rfl
      have hr2 : vNameRoot (accelName s) = some "Accel".toUTF8.toList := rfl
      rw [h, hr2] at hr1; injection hr1 with heq
      exact (by decide : "Accel" ≠ "sorryAx") (String.toUTF8_toList_inj heq)
    dsimp only [envFaithfulLqb0, envLqb0Csw, envLqb0Run, VEnv.addDefEq, VEnv.addConstRaw,
      vNameCallSafe, vNameCallSafeWithin, vNameRunSafeLqb0]
    simp only [hne "CallSafe", hne "CallSafeWithin", hne "runSafeLqb0", ↓reduceIte]
    have hBaseNone : envLqb0Base.constants vNameSorryAx = none :=
      envLqb0Base_const_none_of_root (rk := "sorryAx") rfl
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    have hgo : ∀ {sig : List SConst} (ds : SDefEnv sig),
        (∀ nm ∈ ds.names, vNameRoot nm = some "Accel".toUTF8.toList) →
        (ds.toVEnv envLqb0Base).constants vNameSorryAx = none := by
      intro sig ds hrt
      induction ds with
      | base => exact hBaseNone
      | defn prev nm τ body ih =>
        have hneNm : vNameSorryAx ≠ nm := fun h => by
          have hr1 : vNameRoot vNameSorryAx = some "sorryAx".toUTF8.toList := rfl
          have hr2 := hrt nm List.mem_cons_self
          rw [h, hr2] at hr1; injection hr1 with heq
          exact (by decide : "Accel" ≠ "sorryAx") (String.toUTF8_toList_inj heq)
        simp only [SDefEnv.toVEnv, VEnv.addDefEq, VEnv.addConstRaw, hneNm, ↓reduceIte]
        exact ih fun c hc => hrt c (List.mem_cons_of_mem nm hc)
    exact hgo lqb0DefEnv lqb0DefEnv_allAccelFresh.2
  have hSorryTyWf : vSorryAxType.WF 1 0 := VExpr.wf_of_wfBool (by decide)
  have hSorrySort : envFaithfulLqb0.HasType 1 [] vSorryAxType
      (.sort (.imax (VLevel.param 0).succ (VLevel.param 0))) :=
    .forallEDF (.sortDF (l1 := .param 0) (l2 := .param 0) Nat.zero_lt_one Nat.zero_lt_one
      (fun _ => rfl)) (.bvar .zero)
  have hWf : envFaithfulWithSorryAx.WF :=
    .decl envFaithfulLqb0_wfStd3StdHooks.toWFStd3.toWF
      (.ax hSorryFresh hSorrySort hSorryTyWf)
  -- 2. Genuine `VEnv.HasType` derivation of `sorryAx.{0} (CallSafeWithin prog ...)`!
  let tyLk := lkMkCallSafeWithinType {} prog inBuf scrLen fuel
  let hSorryLk : LkExpr := .app (.const (lkStrName1 "sorryAx") [.zero]) tyLk
  let tyV := vCallSafeWithinApp {} prog inBuf scrLen fuel
  let hSorryV : VExpr := .app (.const vNameSorryAx [.zero]) tyV
  have hLe : envFaithfulLqb0.LE envFaithfulWithSorryAx := VEnv.le_addConstRaw hSorryFresh
  have hTyProp : envFaithfulWithSorryAx.HasType 0 [] tyV (.sort .zero) :=
    VEnv.IsDefEq.mono_env hLe
      (IsDefEqB.refl_l (vCallSafeWithinApp_defEq_eq_isOk prog inBuf scrLen fuel)).toIsDefEq
  have hSorryC : envFaithfulWithSorryAx.HasType 0 [] (.const vNameSorryAx [.zero])
      (.forallE (.sort .zero) (.bvar 0)) := by
    have h0 := VEnv.IsDefEq.constDF (env := envFaithfulWithSorryAx) (U := 0) (Γ := [])
      (c := vNameSorryAx) (ci := ⟨1, vSorryAxType⟩) (ls1 := [.zero]) (ls2 := [.zero])
      (by simp [envFaithfulWithSorryAx, VEnv.addConstRaw]) rfl rfl
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (.cons (fun _ => rfl) .nil)
    simpa [VEnv.HasType, VExpr.instL, VLevel.inst, vSorryAxType] using h0
  have hSorryHasTy : envFaithfulWithSorryAx.HasType 0 [] hSorryV tyV := by
    have h := VEnv.IsDefEq.appDF hSorryC hTyProp
    simpa [VEnv.HasType, VExpr.inst, VExpr.liftN_zero] using h
  have hTrTy : TrExprS envFaithfulWithSorryAx env [] .empty tyLk tyV :=
    .app (.app (.app (.app (.const rfl) .lit) .lit) .lit) .lit
  have hTrH : TrExprS envFaithfulWithSorryAx env [] .empty hSorryLk hSorryV :=
    .app (.const rfl) hTrTy
  have hGate : lkTrSpecGateNoStd3 envFaithfulWithSorryAx env hSorryLk tyLk :=
    ⟨hSorryV, tyV, hTrH, hTrTy, hSorryHasTy⟩
  -- 3. Refute BOTH `LkKernelStd3Sound` AND `LkWhnfAccelTopSpec`!
  refine ⟨hWf, fun hSnd =>
      runSafeLqb0_ne_stuck
        (callSafeWithin_to_callSafe (hSnd.sound_within prog inBuf scrLen fuel hSorryLk hGate))
        fuel hStuck,
    fun isPinned hPin hTop => ?_⟩
  have hGroundH : lkExprIsGround hSorryLk = true :=
    lkExprIsGround_app (by decide)
      (lkExprIsGround_app
        (lkExprIsGround_app
          (lkExprIsGround_app
            (lkExprIsGround_app (lkExprIsGround_const_nil _) (lkExprIsGround_lit _))
            (lkExprIsGround_lit _))
          (lkExprIsGround_lit _))
        (lkExprIsGround_lit _))
  have hGroundE :
      lkExprIsGround (lkMkRunSafeLqb0WpApp {} prog inBuf scrLen fuel hSorryLk) = true :=
    lkMkRunSafeLqb0WpApp_isGround {} prog inBuf scrLen fuel hGroundH
  have hDisp : (mutatedTrSpecGateNoStd3Kernel {} isPinned envFaithfulWithSorryAx).dispatchesNative
      env [] true (lkMkRunSafeLqb0WpApp {} prog inBuf scrLen fuel hSorryLk)
      prog inBuf scrLen :=
    ⟨rfl, fuel, hSorryLk, rfl, hGroundE, hGroundH, hPin, hGate⟩
  have hSafe := (hTop.native_only_when_callSafe env [] true
    (lkMkRunSafeLqb0WpApp {} prog inBuf scrLen fuel hSorryLk) prog inBuf scrLen hDisp).2.2
  exact runSafeLqb0_ne_stuck hSafe fuel hStuck

/-- **Deliverable 2b (`mutation_trSpecGate_no_std3_refuted`, `<= std3`):**
Dropping `LkExprClosedStd3` from `lkTrSpecGate` admits `sorryAx` in the `VEnv.WF` (non-`WFStd3`)
extension `envFaithfulWithSorryAx` of `envFaithfulLqb0`, genuinely typing
`hSorry : CallSafeWithin progTrap emptyInBuf 0 4` in empty context `[]` via `VEnv.HasType`, and
formally refuting BOTH `LkKernelStd3Sound` AND `LkWhnfAccelTopSpec`! -/
theorem mutation_trSpecGate_no_std3_refuted :
    envFaithfulWithSorryAx.WF ∧
    (¬ LkKernelStd3Sound {} lkenvPolluted
      (lkTrSpecGateNoStd3 envFaithfulWithSorryAx lkenvPolluted)) ∧
    (∀ (isPinned : LkEnv → Prop), isPinned lkenvPolluted →
      ¬ LkWhnfAccelTopSpec
        (mutatedTrSpecGateNoStd3Kernel {} isPinned envFaithfulWithSorryAx)) :=
  mutation_trSpecGate_no_std3_refuted_of lkenvPolluted progTrap emptyInBuf 0 4
    progTrap_runSafe_stuck

end

/-! ## `#assert_std3` Axiom Hygiene Guards -/

#assert_std3 envFaithfulLqb0_wfStd3B8
#assert_std3 envFaithfulLqb0_wfStd3StdHooks
#assert_std3 envFaithfulLqb0_faithful_bud8
#assert_std3 envFaithfulLqb0_faithful_top
#assert_std3 exists_faithful_lqb0_bounded8
#assert_std3 exists_faithful_lqb0_unbounded
#assert_std3 nv_faithful_lqb0_safe_inhabited
#assert_std3 nv_faithful_lqb0_trap_uninhabited_bounded
#assert_std3 nv_faithful_lqb0_trap_uninhabited_unbounded
#assert_std3 nv_sorryAx_polluted_subEnv_trEnvStd3
#assert_std3 subEnvProjB8Concrete
#assert_std3 subEnvProjUnboundedConcrete
#assert_std3 nv_subEnvProj_polluted_dom_and_accept
#assert_std3 nv_subEnvProj_polluted_callSafeWithin_accept
#assert_std3 nv_subEnvProj_trap_rejected_bounded
#assert_std3 nv_subEnvProj_trap_rejected_unbounded
#assert_std3 mutation_trSpecGate_no_std3_refuted_of
#assert_std3 mutation_trSpecGate_no_std3_refuted

end LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Witness
