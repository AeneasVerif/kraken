/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BvDecideQbe.Tactic
public import BvDecideQbe.TacticImpl
public import BvDecideQbeTest.TestCommon
public import LeanQbe.T.Examples.Native.BvSolveInKernelTrig4
public meta import BvDecideQbe.Tactic
public meta import BvDecideQbe.BvSolveRunExec
public meta import BvDecideQbe.TacticImpl
public meta import BvDecideQbeTest.TestCommon
public meta import LeanQbe.T.Examples.Native.BvSolveInKernelTrig4

/-!
# Zero-Axiom In-Kernel-Reduction Proof-Term Tests (`BvDecideQbeTest.InKernelTermTest`)

Verifies `BvDecideQbe.BvSolveRunExec.mkBvSolveInKernelWitness` and the opt-in option
`bv_decide_qbe.inKernel` (`false` by default):
1. Default `bv_decide_qbe.inKernel` is `false`.
2. On `UnitTest` BitVec UNSAT problems (`thm_a1`, `thm_a2`, `thm_a3`, `thm_d6`) plus standalone
   `bv_add_comm_8`, both direct `mkBvSolveInKernelWitness` and `solveBVProgArrayWithStats` under
   `bv_decide_qbe.inKernel = true` (including `tryDirectRunExec := true` and `2×` workspace
   doubling from `initWorkBytes := 1024`) mint `0` axioms (`axNm == .anonymous`, `0` `_native_obs`,
   `0` `_interp_obs`, `0` `_leanqbe.bv_solve.ax`).
3. `Expr.foldConsts` confirms `0` `_native_obs` / `_interp_obs` / `LeanQbeAttest` /
   `_leanqbe.bv_solve.ax` constants in every synthesized proof term, and confirms presence of
   `bvSolve_qbe3WpSingleton_of_packed_len`, `bvSolveBufPost_packed_of_evalNativeBinRc_eq_20`, and
   `unsat_of_bv_solve_buf_packed`.
4. `inferType` matches `e.Unsat`, `hwp` passes full `Lean.Meta.check`, `hrc` is exact
   `Eq.refl (UInt64.ofNat 20)`, and abstracting ONLY `hrc` into a local hypothesis yields a
   vanilla-Lean-4-kernel-checked theorem (`Lean.addDecl`) whose `collectAxioms` is strictly
   `<= std3` (`[propext, Classical.choice, Quot.sound]`).
5. End-to-end `bvDecideQbe'` goal elaboration under `bv_decide_qbe.inKernel = true` closes real
   `thm_a1`, `e2e_bv_add_xor_8`, and `thm_a2` goals with `0` minted axioms and preserves SAT CEX
   decoding on `bv_add_sat_8`.
-/

set_option autoImplicit false

public meta section

namespace BvDecideQbeTest.InKernelTermTest

open Lean
open Lean.Meta
open Lean.Meta.Tactic.BVDecide
open Std.Tactic.BVDecide
open LeanQbe.T.Native
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.Native.BvSolveInKernelBridge
open LeanQbe.T.Examples.Native.BvSolveInKernelTrig4
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open BvDecideQbe
open BvDecideQbe.BvSolveBridge
open BvDecideQbe.BvSolveRunExec
open BvDecideQbeTest.TestCommon

-- Compile-time verification that `BvSolveRunExec`'s bare names match `BvSolveInKernelBridge`
-- and `BvSolveInKernelTrig4`.
example : ``bvSolve_qbe3WpSingleton_of_packed_len = bvSolveQbe3WpPackedLenName := rfl
example : ``bvSolveBufPost_packed_of_evalNativeBinRc_eq_20 =
    bvSolveBufPostInKernelPackedName := rfl
example : ``bvSolveBufPost_packed_of_evalNativeBinRc4_eq_20 =
    bvSolveBufPostInKernelTrig4PackedName := rfl
example : ``_root_.LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf =
    bvSolveEvalNativeBinRc4Name := rfl

private def exprConsts (e : Expr) : NameSet :=
  e.foldConsts {} fun c acc => acc.insert c

private def isForbiddenAttestConst (c : Name) : Bool :=
  let s := c.toString
  s.contains "_native_obs" || s.contains "_interp_obs" ||
    s.contains "LeanQbeAttest" || s.contains "_leanqbe.bv_solve.ax"

private def assertNoAttestConsts (label : String) (e : Expr) : MetaM Unit := do
  let bad := (exprConsts e).toList.filter isForbiddenAttestConst
  unless bad.isEmpty do
    throwError "{label}: unexpected attest/obs constants in inKernel proof: {bad}"

private def expectedHrcExpr : Expr :=
  mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``UInt64 [])
    (mkApp (mkConst ``UInt64.ofNat []) (mkRawNatLit 20))

/-- Verify every piece of an in-kernel `e.Unsat` proof term: `0` attest constants, `inferType`
matches `BVLogicalExpr.Unsat reflectedExpr`, `hwp` passes `Meta.check`, `hrc` is exact
`Eq.refl (UInt64.ofNat 20)`, and abstracting `hrc` passes full vanilla Lean 4 `Lean.addDecl` with
`collectAxioms <= std3`. -/
private def verifyInKernelUnsatProof (label : String) (exprDef : Name) (prf : Expr) :
    MetaM Name := do
  assertNoAttestConsts label prf
  let consts := exprConsts prf
  assertTrue s!"{label}: uses unsat_of_bv_solve_buf_packed"
    (consts.contains ``unsat_of_bv_solve_buf_packed)
  assertTrue s!"{label}: uses bvSolveBufPost_packed_of_evalNativeBinRc4_eq_20"
    (consts.contains ``bvSolveBufPost_packed_of_evalNativeBinRc4_eq_20)

  let reflectedExpr := mkConst exprDef
  let expectedTy := mkApp (mkConst ``BVLogicalExpr.Unsat) reflectedExpr
  let prfTy ← inferType prf
  assertTrue s!"{label}: inferType matches e.Unsat" (← isDefEq prfTy expectedTy)

  -- Destructure `unsat_of_bv_solve_buf_packed` (9 args) and `hPost` (8 args).
  let fn := prf.getAppFn
  let args := prf.getAppArgs
  assertTrue s!"{label}: head is unsat_of_bv_solve_buf_packed (9 args)"
    (fn.isConstOf ``unsat_of_bv_solve_buf_packed && args.size == 9)
  let hPost := args[5]!
  let hPostFn := hPost.getAppFn
  let hPostArgs := hPost.getAppArgs
  assertTrue s!"{label}: hPost head is bvSolveBufPost_packed_of_evalNativeBinRc4_eq_20 (8 args)"
    (hPostFn.isConstOf ``bvSolveBufPost_packed_of_evalNativeBinRc4_eq_20 && hPostArgs.size == 8)

  let nE := hPostArgs[1]!
  let cfgNatE := hPostArgs[2]!
  let workCapE := hPostArgs[4]!
  let hwp := hPostArgs[5]!
  let hrc := hPostArgs[6]!

  -- `hwp` is hoisted as a bare `.const hwpNm []` backed by `bvSolve_qbe3WpSingleton_of_packed_len`
  -- so `lk_sf_v2_native_bin_cb` hits `lk_env_const_proof_fastpath` (`~200 ns`).
  let some (hwpNm, []) := hwp.const?
    | throwError "{label}: expected hoisted bare const hwp, got {hwp}"
  let some (.thmInfo hwpCi) := (← getEnv).find? hwpNm
    | throwError "{label}: hoisted hwp {hwpNm} not found as theorem in env"
  assertTrue s!"{label}: hoisted hwp value head is bvSolve_qbe3WpSingleton_of_packed_len"
    (hwpCi.value.getAppFn.isConstOf ``bvSolve_qbe3WpSingleton_of_packed_len)
  Meta.check hwp
  assertTrue s!"{label}: hrc is Eq.refl (UInt64.ofNat 20)" (hrc == expectedHrcExpr)

  -- Substitute ONLY `hrc` with a bound hypothesis `(hrc : evalNativeBinRc.bv_solve_bytes_buf ... = 20)`
  -- and check the resulting theorem in vanilla Lean 4's kernel (axioms audited in batch below).
  let evalE := mkAppN (mkConst ``_root_.LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf [])
    #[nE, cfgNatE, workCapE, hwp]
  let rc20E := mkApp (mkConst ``UInt64.ofNat) (mkRawNatLit 20)
  let hrcTy := mkApp3 (mkConst ``Eq [1]) (mkConst ``UInt64) evalE rc20E
  let (thmTy, thmVal) ← withLocalDeclD `hrc hrcTy fun hrcFVar => do
    let hPost' := mkAppN hPostFn (hPostArgs.set! 6 hrcFVar)
    let prf' := mkAppN fn (args.set! 5 hPost')
    return (← mkForallFVars #[hrcFVar] expectedTy, ← mkLambdaFVars #[hrcFVar] prf')
  let thmNm ← Lean.mkAuxDeclName `_inkernel_check_thm
  Lean.addDecl <| .thmDecl {
    name := thmNm
    levelParams := []
    type := thmTy
    value := thmVal
  }
  return thmNm

private def addReflectedExprDef (bv : BVLogicalExpr) : MetaM Name := do
  let exprDef ← Lean.mkAuxDeclName `_inkernel_expr_def
  Lean.addDecl <| .defnDecl {
    name := exprDef
    levelParams := []
    type := mkConst ``BVLogicalExpr
    value := toExpr bv
    hints := .abbrev
    safety := .safe
  }
  return exprDef

/-- `BVLogicalExpr` fixtures: `UnitTest` UNSAT problems (`thm_a1`, `thm_a2`, `thm_a3`, `thm_d6`)
plus standalone `bv_add_comm_8`. -/
private def bvThmA1 : BVLogicalExpr :=
  let x : BVExpr 32 := .var 0
  let y : BVExpr 32 := .var 1
  let z : BVExpr 32 := .var 2
  .not (.literal (.bin
    (.bin (.bin (.bin x .and y) .or (.bin x .and (.un .not y))) .xor z)
    .eq (.bin x .xor z)))

private def bvAddComm8 : BVLogicalExpr :=
  let x : BVExpr 8 := .var 0
  let y : BVExpr 8 := .var 1
  .not (.literal (.bin (.bin x .add y) .eq (.bin y .add x)))

private def bvThmA2 : BVLogicalExpr :=
  let x : BVExpr 32 := .var 0
  let y : BVExpr 32 := .var 1
  .not (.literal (.bin
    (.bin (.bin x .xor y) .add (.shiftLeft (.bin x .and y) (.const 1#32)))
    .eq (.bin x .add y)))

private def bvThmA3 : BVLogicalExpr :=
  let x : BVExpr 32 := .var 0
  let y : BVExpr 32 := .var 1
  let negAnd := BVExpr.bin (.un .not (.bin x .and y)) .add (.const 1#32)
  .not (.literal (.bin (.bin (.bin x .or y) .add negAnd) .eq (.bin x .xor y)))

private def bvThmD6 : BVLogicalExpr :=
  let x0 : BVExpr 4 := .var 0
  let x1 : BVExpr 4 := .var 1
  let h0 : BVLogicalExpr := .literal (.bin x0 .ult (.const 2#4))
  let h1 : BVLogicalExpr := .literal (.bin x1 .ult (.const 2#4))
  let hne : BVLogicalExpr := .not (.literal (.bin x0 .eq x1))
  let concl : BVLogicalExpr := .literal (.bin (.bin x0 .xor x1) .eq (.const 1#4))
  .gate .and h0 (.gate .and h1 (.gate .and hne (.not concl)))

private def testDirectAndOptionInKernel (name : String) (bv : BVLogicalExpr)
    (initWork : UInt64 := 0) : MetaM (Array Name) := do
  let some enc := BvDecideQbe.encodeForProver bv
    | throwError "{name}: encodeForProver failed"
  let work0 := if initWork == 0 then estimateWorkSize enc.stats else initWork
  let ax0 := countBvSolveAxioms (← getEnv)
  let att0 := countAttestObsAxioms (← getEnv)

  -- 1. Opt-in `bv_decide_qbe.inKernel = true` via `solveBVProgArrayWithStats`
  --    (with `tryDirectRunExec := true` to prove `runExec` is bypassed!).
  let out ← withOptions (bv_decide_qbe.inKernel.set · true) <|
    solveBVProgArrayWithStats enc.words work0 defaultMaxWorkBytes defaultFuel
      (tryDirectRunExec := true)
  assertTrue s!"{name}: inKernel solve minted 0 _leanqbe.bv_solve.ax"
    (countBvSolveAxioms (← getEnv) == ax0)
  assertTrue s!"{name}: inKernel solve minted 0 attest obs axioms"
    (countAttestObsAxioms (← getEnv) == att0)
  let wit ← match out.result with
    | .unsat w => pure w
    | _ => throwError "{name}: expected .unsat in inKernel mode"
  if initWork == 1024 then
    assertTrue s!"{name}: retry escalation attempts >= 2 (got {out.attempts})" (out.attempts >= 2)

  let exprDef ← addReflectedExprDef bv
  let (axNm, prf) ← wit.buildUnsatProof (mkConst exprDef) none
  assertTrue s!"{name}: hook witness axNm == .anonymous (got {axNm})" (axNm == .anonymous)
  assertTrue s!"{name}: hook buildUnsatProof minted 0 _leanqbe.bv_solve.ax"
    (countBvSolveAxioms (← getEnv) == ax0)
  assertTrue s!"{name}: hook buildUnsatProof minted 0 attest obs axioms"
    (countAttestObsAxioms (← getEnv) == att0)
  let thmHook ← verifyInKernelUnsatProof s!"{name}[hook]" exprDef prf

  -- 2. Direct `mkBvSolveInKernelWitness` construction using discovered `workBytesUsed`.
  let directWit := mkBvSolveInKernelWitness enc.words out.workBytesUsed (encodeU64LE defaultFuel)
  let (directAxNm, directPrf) ← directWit.buildUnsatProof (mkConst exprDef) none
  assertTrue s!"{name}: direct witness axNm == .anonymous (got {directAxNm})"
    (directAxNm == .anonymous)
  assertTrue s!"{name}: direct buildUnsatProof minted 0 attest obs axioms"
    (countAttestObsAxioms (← getEnv) == att0)
  let thmDirect ← verifyInKernelUnsatProof s!"{name}[direct]" exprDef directPrf
  return #[thmHook, thmDirect]

private def testEndToEndGoalInKernel (label : String) (prop : Expr) : MetaM Unit := do
  let ax0 := countBvSolveAxioms (← getEnv)
  let att0 := countAttestObsAxioms (← getEnv)
  let mvar ← mkFreshExprMVar prop
  let cfgNoPre : Lean.Elab.Tactic.BVDecide.BVDecideConfig :=
    { embeddedConstraintSubst := false, andFlattening := false }
  let tacticCtx := mkQbeTacticContext cfgNoPre
  let res ← withOptions (bv_decide_qbe.inKernel.set · true) <|
    withBvSolveRunExecHook BvSolveRunExec.bvSolveRunExecProverHook <|
      runPlainGrindM <|
        bvDecideQbe' (.mvarIdTarget mvar.mvarId!) tacticCtx {}
  assertTrue s!"{label}: minted 0 _leanqbe.bv_solve.ax" (countBvSolveAxioms (← getEnv) == ax0)
  assertTrue s!"{label}: minted 0 attest obs axioms" (countAttestObsAxioms (← getEnv) == att0)
  match res with
  | .ok cres =>
    match cres.proveResult? with
    | some pr =>
      assertTrue s!"{label}: proveResult.auxAxiomName == .anonymous"
        (pr.auxAxiomName == .anonymous)
    | none => throwError "{label}: expected proveResult? = some _"
    let pf ← instantiateMVars mvar
    assertTrue s!"{label}: goal mvar assigned with no lingering mvars" (!pf.hasMVar)
    assertTrue s!"{label}: goal proof type matches prop" (← isDefEq (← inferType pf) prop)
    assertNoAttestConsts label pf
    let consts := exprConsts pf
    assertTrue s!"{label}: goal proof uses bvSolveBufPost_packed_of_evalNativeBinRc4_eq_20"
      (consts.contains ``bvSolveBufPost_packed_of_evalNativeBinRc4_eq_20)
  | .error _ => throwError "{label}: unexpected SAT counterexample on UNSAT goal"

/-- Exact `<= std3` axiom check across `thmNames` without duplicating the full import environment
in memory: audits `thmNames[0]` via `Lean.collectAxioms`, then checks every remaining theorem via
in-memory `collectAxiomsCore` (falling back to `Lean.collectAxioms` for any new unresolved decl). -/
private def assertZeroSolverAxiomsLowMem (thmNames : Array Name) : CoreM Unit := do
  if thmNames.isEmpty then return
  let first := thmNames[0]!
  assertZeroSolverAxioms first
  withoutExporting do
    let c0 ← collectAxiomsCore first
    let mut audited : NameSet := c0.unresolved.foldl (init := {}) fun s u => s.insert u
    for nm in thmNames.extract 1 thmNames.size do
      let c ← collectAxiomsCore nm
      for ax in c.axioms do
        if !stdAxioms.contains ax then
          throwError "expected 0 solver axioms (<= std3) in {nm}, found {ax}"
      if c.unresolved.any (!audited.contains ·) then
        assertZeroSolverAxioms nm
        for u in c.unresolved do
          audited := audited.insert u

private def runAll : MetaM Unit := do
  -- 1. Verify default option is `false` (100% backwards-compatible default path).
  assertTrue "default bv_decide_qbe.inKernel == false"
    (!bv_decide_qbe.inKernel.get (← getOptions))

  -- 2. Direct + opt-in hook checks on real BitVec UNSAT problems (including 2× work doubling).
  let mut kernelThms : Array Name := #[]
  kernelThms := kernelThms ++ (← testDirectAndOptionInKernel "thm_a1" bvThmA1)
  kernelThms := kernelThms ++ (← testDirectAndOptionInKernel "bv_add_comm_8" bvAddComm8
    (initWork := 1024))
  kernelThms := kernelThms ++ (← testDirectAndOptionInKernel "thm_a2" bvThmA2)
  kernelThms := kernelThms ++ (← testDirectAndOptionInKernel "thm_a3" bvThmA3)
  kernelThms := kernelThms ++ (← testDirectAndOptionInKernel "thm_d6" bvThmD6)
  -- Exact `<= std3` axiom audit across all 10 kernel-checked theorems (`0` obs axioms).
  assertZeroSolverAxiomsLowMem kernelThms

  -- 3. End-to-end `bvDecideQbe'` goal checks under `bv_decide_qbe.inKernel = true`.
  let bv32Ty := mkApp (mkConst ``BitVec) (mkNatLit 32)
  let propThmA1 ← withLocalDeclD `x bv32Ty fun x =>
    withLocalDeclD `y bv32Ty fun y =>
    withLocalDeclD `z bv32Ty fun z => do
      let xAndY ← mkAppM ``HAnd.hAnd #[x, y]
      let notY ← mkAppM ``Complement.complement #[y]
      let xAndNotY ← mkAppM ``HAnd.hAnd #[x, notY]
      let orE ← mkAppM ``HOr.hOr #[xAndY, xAndNotY]
      let lhs ← mkAppM ``HXor.hXor #[orE, z]
      let rhs ← mkAppM ``HXor.hXor #[x, z]
      mkForallFVars #[x, y, z] (← mkEq lhs rhs)
  testEndToEndGoalInKernel "e2e_thm_a1" propThmA1

  let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let propAddXor8 ← withLocalDeclD `x bv8Ty fun x =>
    withLocalDeclD `y bv8Ty fun y => do
      let one := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit 1)
      let xXorY ← mkAppM ``HXor.hXor #[x, y]
      let xAndY ← mkAppM ``HAnd.hAnd #[x, y]
      let shl ← mkAppM ``HShiftLeft.hShiftLeft #[xAndY, one]
      let lhs ← mkAppM ``HAdd.hAdd #[xXorY, shl]
      let rhs ← mkAppM ``HAdd.hAdd #[x, y]
      mkForallFVars #[x, y] (← mkEq lhs rhs)
  testEndToEndGoalInKernel "e2e_bv_add_xor_8" propAddXor8

  let propThmA2 ← withLocalDeclD `x bv32Ty fun x =>
    withLocalDeclD `y bv32Ty fun y => do
      let one := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit 1)
      let xXorY ← mkAppM ``HXor.hXor #[x, y]
      let xAndY ← mkAppM ``HAnd.hAnd #[x, y]
      let shl ← mkAppM ``HShiftLeft.hShiftLeft #[xAndY, one]
      let lhs ← mkAppM ``HAdd.hAdd #[xXorY, shl]
      let rhs ← mkAppM ``HAdd.hAdd #[x, y]
      mkForallFVars #[x, y] (← mkEq lhs rhs)
  testEndToEndGoalInKernel "e2e_thm_a2" propThmA2

  -- 4. SAT counterexample still works under `bv_decide_qbe.inKernel = true` with 0 axioms.
  let propSat8 ← withLocalDeclD `x bv8Ty fun x => do
    let one := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit 1)
    let zero := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit 0)
    let sum ← mkAppM ``HAdd.hAdd #[x, one]
    mkForallFVars #[x] (mkNot (← mkEq sum zero))
  let ax0 := countBvSolveAxioms (← getEnv)
  let att0 := countAttestObsAxioms (← getEnv)
  let satMvar ← mkFreshExprMVar propSat8
  let satRes ← withOptions (bv_decide_qbe.inKernel.set · true) <|
    withBvSolveRunExecHook BvSolveRunExec.bvSolveRunExecProverHook <|
      runPlainGrindM <|
        bvDecideQbe' (.mvarIdTarget satMvar.mvarId!) (mkQbeTacticContext {}) {}
  match satRes with
  | .error cex =>
    assertTrue "inKernel SAT emits 0 axioms"
      (countBvSolveAxioms (← getEnv) == ax0 && countAttestObsAxioms (← getEnv) == att0)
    assertTrue "inKernel SAT CEX x == 255#8"
      (cex.equations.size == 1 && cex.equations[0]!.2.bv.toNat == 255)
  | .ok _ => throwError "inKernel SAT check: expected counterexample, got UNSAT"

  IO.println
    "InKernelTermTest: ALL PASSED (5 direct+hook UNSAT, 3 e2e goals, 1 SAT CEX, 0 obs axioms)"

#eval withBvSolveRunExecHook BvSolveRunExec.bvSolveRunExecProverHook runAll

end BvDecideQbeTest.InKernelTermTest

end
