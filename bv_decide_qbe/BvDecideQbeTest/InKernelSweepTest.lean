/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BvDecideQbe.Tactic
public import BvDecideQbe.TacticImpl
public import BvDecideQbeTest.Adders
public import BvDecideQbeTest.AdderCircuits
public import BvDecideQbeTest.TestCommon
public import LeanQbe.T.Examples.Native.BvSolveInKernelTrig4
public meta import BvDecideQbe.Tactic
public meta import BvDecideQbe.BvSolveRunExec
public meta import BvDecideQbe.TacticImpl
public meta import BvDecideQbe.Cut
public meta import BvDecideQbeTest.Adders
public meta import BvDecideQbeTest.AdderCircuits
public meta import BvDecideQbeTest.TestCommon
public meta import LeanQbe.T.Examples.Native.BvSolveInKernelTrig4

/-!
# Comprehensive `bv_decide_qbe.inKernel = true` Sweep, Axiom & Performance Parity Suite

Exercises opt-in zero-axiom `bv_decide_qbe.inKernel = true` (`MR 138`) across diverse real
BitVec theorems drawn from `BvDecideQbeTest/*` and compares wall-clock performance and axiom
footprint directly against default `bv_decide_qbe.inKernel = false`:

1. **Reflected `BVLogicalExpr` Sweep (`22` real circuits/identities, `4..64`-bit):**
   - Ripple-carry (`bvRcaAdd`), carry-lookahead (`bvClaAdd`), carry-select (`bvCselAdd`),
     carry-skip (`bvCskipAdd`), Kogge-Stone (`bvKoggeStoneAdd`), Brent-Kung (`bvBrentKungAdd`),
     Sklansky (`bvSklanskyAdd`), Han-Carlson (`bvHanCarlsonAdd`), 3-operand CSA + prefix
     (`bvCsaKoggeStoneAdd`, `bvCsaBrentKungAdd`), `UnitTest` `a1`/`a2`/`a3`/`d6`, DeMorgan +
     shift/xor, mul commutativity & distributivity, two's-complement subtraction, plus `2×`
     workspace-doubling retry (`initWork := 1024`) on a 16-bit prefix adder.
   - Measures exact wall-clock time (`inKernel = true` vs `inKernel = false`) on identical inputs.
2. **End-to-End Tactic Goal Sweep (`bvDecideQbe'` + `+uf` CEGAR + `bvCutQbe`):**
   - Real Lean `BitVec` / `UInt32` / `Bool` propositions (`6..64`-bit), preprocessing-only goals,
     multi-round `+uf` CEGAR congruence goals, `bvCutQbe` cutpoint goals, and `fuel = 1` timeout.
   - Abstracts ONLY the `hrc := Eq.refl (UInt64.ofNat 20)` subterms inside every synthesized
     proof into local `(hrc_i : evalNativeBinRc ... = 20)` hypotheses and kernel-checks
     EVERY resulting theorem via `Lean.addDecl`.
3. **SAT Counterexample Rejection Sweep (`5` SAT goals/circuits):**
   - End-to-end `bvDecideQbe'` SAT goals + mutated non-equivalent adders (`bvClaBugCarry`,
     `bvCsaBrentKungBug`, `bvKoggeStoneBugRare`), asserting valid counterexamples & `0` axioms.
4. **Programmatic `<= std3` Axiom Audit:**
   - Asserts EVERY `bv_decide_qbe.inKernel = true` theorem depends strictly on `<= std3`
     (`propext`, `Classical.choice`, `Quot.sound`) with `0` `_native_obs` / `_interp_obs` /
     `_leanqbe.*` / custom axioms.
-/

set_option autoImplicit false

public meta section

namespace BvDecideQbeTest.InKernelSweepTest

open Lean
open Lean.Meta
open Lean.Meta.Tactic.BVDecide
open Std.Tactic.BVDecide
open BvDecideQbe
open BvDecideQbe.BvSolveBridge
open BvDecideQbe.BvSolveRunExec
open BvDecideQbeTest.Adders
open BvDecideQbeTest.AdderCircuits
open BvDecideQbeTest.TestCommon
open LeanQbe.T.Native
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.Native.BvSolveInKernelBridge
open LeanQbe.T.Examples.Native.BvSolveInKernelTrig4
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb

private structure ReflectedCase where
  name : String
  bits : Nat
  expr : BVLogicalExpr
  initWork : UInt64 := 0

private structure SweepRow where
  name : String
  bits : Nat
  words : Nat
  inKernelUs : Nat
  defaultUs : Nat
  workCap : Nat
  attempts : Nat

private def bvNotEq {w : Nat} (lhs rhs : BVExpr w) : BVLogicalExpr :=
  .not (.literal (.bin lhs .eq rhs))

private def bvSub {w : Nat} (a b : BVExpr w) : BVExpr w :=
  .bin a .add (.bin (.un .not b) .add (.const (BitVec.ofNat w 1)))

private def exprConsts (e : Expr) : NameSet :=
  e.foldConsts {} fun c s => s.insert c

private def isForbiddenAttestConst (c : Name) : Bool :=
  let s := c.toString
  (s.splitOn "_native_obs").length > 1 || (s.splitOn "_interp_obs").length > 1 ||
    (s.splitOn "LeanQbeAttest").length > 1 || (s.splitOn "_leanqbe.bv_solve.ax").length > 1

private def assertNoAttestConsts (label : String) (e : Expr) : MetaM Unit := do
  for c in (exprConsts e).toList do
    if isForbiddenAttestConst c then
      throwError "{label}: forbidden attest/axiom constant `{c}` in inKernel proof term"

/-- Count locally minted `_leanqbe.bv_solve.ax` constants in `env.constants.map₂` (`O(|local|)`). -/
private def countLocalBvSolveAxioms (env : Environment) : Nat :=
  env.constants.map₂.foldl (init := 0) fun acc name _ =>
    if (name.toString.splitOn "_leanqbe.bv_solve.ax").length > 1 then acc + 1 else acc

/-- Count locally minted `LeanQbeAttest` (`_interp_obs`/`_native_obs`) axioms in `map₂`. -/
private def countLocalAttestObsAxioms (env : Environment) : Nat :=
  env.constants.map₂.foldl (init := 0) fun acc name ci =>
    let s := name.toString
    if ci.isAxiom &&
        ((s.splitOn "_interp_obs").length > 1 || (s.splitOn "_native_obs").length > 1) then
      acc + 1
    else acc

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

private def expectedHrcExpr : Expr :=
  mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``UInt64 [])
    (mkApp (mkConst ``UInt64.ofNat []) (mkRawNatLit 20))

private def mkHrcTypeFor (nE cfgNatE workCapE hwp : Expr) : Expr :=
  let evalE := mkAppN (mkConst ``_root_.LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf [])
    #[nE, cfgNatE, workCapE, hwp]
  let rc20E := mkApp (mkConst ``UInt64.ofNat) (mkRawNatLit 20)
  mkApp3 (mkConst ``Eq [1]) (mkConst ``UInt64) evalE rc20E

private partial def collectInKernelPosts (e : Expr)
    (seen : Std.HashSet Expr) (acc : Array Expr) : Std.HashSet Expr × Array Expr :=
  if seen.contains e then (seen, acc)
  else
    let seen := seen.insert e
    let fn := e.getAppFn
    if fn.isConstOf ``bvSolveBufPost_packed_of_evalNativeBinRc4_eq_20 &&
        e.getAppNumArgs == 8 then
      (seen, acc.push e)
    else
      match e with
      | .app f a =>
        let (seen, acc) := collectInKernelPosts f seen acc
        collectInKernelPosts a seen acc
      | .lam _ ty bd _ | .forallE _ ty bd _ =>
        let (seen, acc) := collectInKernelPosts ty seen acc
        collectInKernelPosts bd seen acc
      | .letE _ ty val bd _ =>
        let (seen, acc) := collectInKernelPosts ty seen acc
        let (seen, acc) := collectInKernelPosts val seen acc
        collectInKernelPosts bd seen acc
      | .proj _ _ s | .mdata _ s => collectInKernelPosts s seen acc
      | _ => (seen, acc)

/-- Validate EVERY `bvSolveBufPost_packed_of_evalNativeBinRc4_eq_20` subterm in `prf`, verify
each `hwp` is hoisted as a bare `.const` backed by `bvSolve_qbe3WpSingleton_of_packed_len`,
abstract ONLY `hrc := Eq.refl (UInt64.ofNat 20)` into bound hypotheses, and register the
resulting theorem in vanilla Lean 4's kernel (`Lean.addDecl`). -/
private def kernelCheckAbstractedProof (label : String) (expectedTy prf : Expr)
    (requireAtLeastOne : Bool := true) : MetaM Name := do
  assertNoAttestConsts label prf
  let (_, posts) := collectInKernelPosts prf {} #[]
  if requireAtLeastOne then
    assertTrue s!"{label}: expected >= 1 inKernel hPost subterm (got {posts.size})"
      (posts.size >= 1)
  let mut declInfos : Array (Name × (Array Expr → MetaM Expr)) := #[]
  let mut idx := 0
  for hPost in posts do
    let args := hPost.getAppArgs
    assertTrue s!"{label}: hPost has no loose bvars" (!hPost.hasLooseBVars)
    let nE := args[1]!
    let cfgNatE := args[2]!
    let workCapE := args[4]!
    let hwp := args[5]!
    let hrc := args[6]!
    let some (hwpNm, []) := hwp.const?
      | throwError "{label}: expected hoisted bare const hwp, got {hwp}"
    let some (.thmInfo hwpCi) := (← getEnv).find? hwpNm
      | throwError "{label}: hoisted hwp {hwpNm} not found as theorem in env"
    assertTrue s!"{label}: hoisted hwp value head is bvSolve_qbe3WpSingleton_of_packed_len"
      (hwpCi.value.getAppFn.isConstOf ``bvSolve_qbe3WpSingleton_of_packed_len)
    Meta.check hwp
    assertTrue s!"{label}: hrc is Eq.refl (UInt64.ofNat 20)" (hrc == expectedHrcExpr)
    let hrcTy := mkHrcTypeFor nE cfgNatE workCapE hwp
    declInfos := declInfos.push (Name.mkSimple s!"hrc_{idx}", fun _ => pure hrcTy)
    idx := idx + 1
  let (thmTy, thmVal) ← withLocalDeclsD declInfos fun fvars => do
    let mut replMap : Std.HashMap Expr Expr := {}
    for hPost in posts, fv in fvars do
      let fn := hPost.getAppFn
      let args := hPost.getAppArgs
      replMap := replMap.insert hPost (mkAppN fn (args.set! 6 fv))
    let prf' := prf.replace fun sub => replMap[sub]?
    return (← mkForallFVars fvars expectedTy, ← mkLambdaFVars fvars prf')
  let thmNm ← Lean.mkAuxDeclName `_inkernel_sweep_thm
  Lean.addDecl <| .thmDecl {
    name := thmNm
    levelParams := []
    type := thmTy
    value := thmVal
  }
  return thmNm

private def addReflectedExprDef (bv : BVLogicalExpr) : MetaM Name := do
  let exprDef ← Lean.mkAuxDeclName `_inkernel_sweep_expr
  Lean.addDecl <| .defnDecl {
    name := exprDef
    levelParams := []
    type := mkConst ``BVLogicalExpr
    value := toExpr bv
    hints := .abbrev
    safety := .safe
  }
  return exprDef

private def reflectedBenchCases : List ReflectedCase :=
  let x4 : BVExpr 4 := .var 0; let y4 : BVExpr 4 := .var 1; let z4 : BVExpr 4 := .var 2
  let x8 : BVExpr 8 := .var 0; let y8 : BVExpr 8 := .var 1; let z8 : BVExpr 8 := .var 2
  let x16 : BVExpr 16 := .var 0; let y16 : BVExpr 16 := .var 1; let z16 : BVExpr 16 := .var 2
  let x32 : BVExpr 32 := .var 0; let y32 : BVExpr 32 := .var 1; let z32 : BVExpr 32 := .var 2
  let x64 : BVExpr 64 := .var 0; let y64 : BVExpr 64 := .var 1
  [ { name := "rca_eq_add_8", bits := 8
    , expr := bvNotEq (bvRcaAdd x8 y8) (.bin x8 .add y8) }
  , { name := "cla_eq_add_8", bits := 8
    , expr := bvNotEq (bvClaAdd x8 y8 4) (.bin x8 .add y8) }
  , { name := "csel_eq_add_8", bits := 8
    , expr := bvNotEq (bvCselAdd x8 y8 4) (.bin x8 .add y8) }
  , { name := "cskip_eq_add_8", bits := 8
    , expr := bvNotEq (bvCskipAdd x8 y8 4) (.bin x8 .add y8) }
  , { name := "kogge_stone_eq_add_16", bits := 16
    , expr := bvNotEq (bvKoggeStoneAdd x16 y16) (.bin x16 .add y16) }
  , { name := "brent_kung_eq_add_16_dbl", bits := 16, initWork := 1024
    , expr := bvNotEq (bvBrentKungAdd x16 y16) (.bin x16 .add y16) }
  , { name := "sklansky_eq_add_16", bits := 16
    , expr := bvNotEq (bvSklanskyAdd x16 y16) (.bin x16 .add y16) }
  , { name := "han_carlson_eq_add_16", bits := 16
    , expr := bvNotEq (bvHanCarlsonAdd x16 y16) (.bin x16 .add y16) }
  , { name := "csa_kogge_stone_8", bits := 8
    , expr := bvNotEq (bvCsaKoggeStoneAdd x8 y8 z8) (.bin (.bin x8 .add y8) .add z8) }
  , { name := "csa_brent_kung_16", bits := 16
    , expr := bvNotEq (bvCsaBrentKungAdd x16 y16 z16) (.bin (.bin x16 .add y16) .add z16) }
  , { name := "rca_eq_add_32", bits := 32
    , expr := bvNotEq (bvRcaAdd x32 y32) (.bin x32 .add y32) }
  , { name := "kogge_stone_eq_add_32", bits := 32
    , expr := bvNotEq (bvKoggeStoneAdd x32 y32) (.bin x32 .add y32) }
  , { name := "rca_eq_cla_32", bits := 32
    , expr := bvNotEq (bvRcaAdd x32 y32) (bvClaAdd x32 y32 4) }
  , { name := "brent_kung_eq_add_64", bits := 64
    , expr := bvNotEq (bvBrentKungAdd x64 y64) (.bin x64 .add y64) }
  , { name := "unit_a1_xor_and_or_32", bits := 32
    , expr := bvNotEq
        (.bin (.bin (.bin x32 .and y32) .or (.bin x32 .and (.un .not y32))) .xor z32)
        (.bin x32 .xor z32) }
  , { name := "unit_a2_add_xor_carry_64", bits := 64
    , expr := bvNotEq
        (.bin (.bin x64 .xor y64) .add (.shiftLeft (.bin x64 .and y64) (.const 1#64)))
        (.bin x64 .add y64) }
  , { name := "unit_a3_or_sub_and_64", bits := 64
    , expr := bvNotEq (bvSub (.bin x64 .or y64) (.bin x64 .and y64)) (.bin x64 .xor y64) }
  , { name := "demorgan_shift_64", bits := 64
    , expr :=
        let dm1 := bvNotEq (.un .not (.bin x64 .and y64)) (.bin (.un .not x64) .or (.un .not y64))
        let sh := bvNotEq (.shiftRight (.shiftLeft x64 (.const 3#64)) (.const 3#64))
          (.bin x64 .and (.const 0x1fffffffffffffff#64))
        .gate .or dm1 sh }
  , { name := "mul_comm_6", bits := 6
    , expr :=
        let x6 : BVExpr 6 := .var 0; let y6 : BVExpr 6 := .var 1
        bvNotEq (.bin x6 .mul y6) (.bin y6 .mul x6) }
  , { name := "mul_distrib_4", bits := 4
    , expr := bvNotEq (.bin x4 .mul (.bin y4 .add z4))
        (.bin (.bin x4 .mul y4) .add (.bin x4 .mul z4)) }
  , { name := "sub_twos_comp_32", bits := 32
    , expr := bvNotEq (bvSub (.bin x32 .add y32) y32) x32 }
  , { name := "unit_d6_multi_var_4", bits := 4
    , expr :=
        let h0 : BVLogicalExpr := .literal (.bin x4 .ult (.const 2#4))
        let h1 : BVLogicalExpr := .literal (.bin y4 .ult (.const 2#4))
        let hne : BVLogicalExpr := .not (.literal (.bin x4 .eq y4))
        let concl : BVLogicalExpr := .literal (.bin (.bin x4 .xor y4) .eq (.const 1#4))
        .gate .and h0 (.gate .and h1 (.gate .and hne (.not concl))) }
  ]

private def runReflectedCasePair (tc : ReflectedCase) : MetaM (SweepRow × Name) := do
  let some enc := BvDecideQbe.encodeForProver tc.expr
    | throwError "{tc.name}: encodeForProver failed"
  let work0 := if tc.initWork == 0 then estimateWorkSize enc.stats else tc.initWork
  let exprDef ← addReflectedExprDef tc.expr
  let exprConst := mkConst exprDef
  let expectedTy := mkApp (mkConst ``BVLogicalExpr.Unsat) exprConst

  -- 1. Default mode (`bv_decide_qbe.inKernel = false`) parity & timing check.
  let savedDef ← saveState
  let tDef0 ← IO.monoNanosNow
  let outDef ← withOptions (bv_decide_qbe.inKernel.set · false) <|
    solveBVProgArrayWithStats enc.words work0 defaultMaxWorkBytes defaultFuel
      (tryDirectRunExec := true)
  let witDef ← match outDef.result with
    | .unsat w => pure w
    | _ => throwError "{tc.name}: expected .unsat in default mode"
  let (_, prfDef) ← witDef.buildUnsatProof exprConst none
  let tDef1 ← IO.monoNanosNow
  assertTrue s!"{tc.name}: default inferType matches e.Unsat"
    (← isDefEq (← inferType prfDef) expectedTy)
  restoreState savedDef

  -- 2. Opt-in `bv_decide_qbe.inKernel = true` zero-axiom check & timing.
  let ax0 := countLocalBvSolveAxioms (← getEnv)
  let att0 := countLocalAttestObsAxioms (← getEnv)
  let tIn0 ← IO.monoNanosNow
  let outIn ← withOptions (bv_decide_qbe.inKernel.set · true) <|
    solveBVProgArrayWithStats enc.words work0 defaultMaxWorkBytes defaultFuel
      (tryDirectRunExec := true)
  let witIn ← match outIn.result with
    | .unsat w => pure w
    | _ => throwError "{tc.name}: expected .unsat in inKernel mode"
  let (axNm, prfIn) ← witIn.buildUnsatProof exprConst none
  let tIn1 ← IO.monoNanosNow
  assertTrue s!"{tc.name}: inKernel axNm == .anonymous (got {axNm})" (axNm == .anonymous)
  assertTrue s!"{tc.name}: inKernel minted 0 _leanqbe.bv_solve.ax"
    (countLocalBvSolveAxioms (← getEnv) == ax0)
  assertTrue s!"{tc.name}: inKernel minted 0 attest obs axioms"
    (countLocalAttestObsAxioms (← getEnv) == att0)
  if tc.initWork == 1024 then
    assertTrue s!"{tc.name}: workspace doubling attempts >= 2 (got {outIn.attempts})"
      (outIn.attempts >= 2)
  assertTrue s!"{tc.name}: inKernel inferType matches e.Unsat"
    (← isDefEq (← inferType prfIn) expectedTy)
  let thmNm ← kernelCheckAbstractedProof s!"refl[{tc.name}]" expectedTy prfIn true
  let row : SweepRow := {
    name := tc.name
    bits := tc.bits
    words := enc.words.size
    inKernelUs := (tIn1 - tIn0) / 1000
    defaultUs := (tDef1 - tDef0) / 1000
    workCap := outIn.workBytesUsed
    attempts := outIn.attempts
  }
  return (row, thmNm)

private def adderUnfoldDecls : Array Name :=
  #[``rcaAdd, ``rcaSlice, ``fullAdder1, ``bit1,
    ``claAdd, ``claSlice, ``claGP, ``gpOp1,
    ``koggeStoneAdd, ``koggeStoneLoop, ``prefixStepUnmasked,
    ``brentKungAdd, ``brentKungSlice, ``bkUpLoop, ``bkDownLoop,
    ``bkUpMask, ``bkDownMask, ``prefixStepMask, ``mkMask, ``mkMaskGo,
    ``csaKoggeStone, ``csaAdd3, ``csaCompress, ``injectCin, ``muxBV, ``mux1]

private def unfoldAdderGoal (g : MVarId) : MetaM MVarId := do
  let (_, g) ← g.intros
  let mut thms ← Meta.getSimpTheorems
  for nm in adderUnfoldDecls do
    if let some eqns ← Meta.getEqnsFor? nm then
      for eqn in eqns do
        thms ← thms.addConst eqn
    else
      thms ← thms.addDeclToUnfold nm
  let ctx ← Simp.mkContext {} (simpTheorems := #[thms])
    (congrTheorems := ← Meta.getSimpCongrTheorems)
  let simprocs ← Simp.getSimprocs
  let (res?, _) ← Meta.simpTarget g ctx #[simprocs]
  match res? with
  | some g' => return g'
  | none => throwError "unfoldAdderGoal: simp closed goal unexpectedly"

private def runEndToEndGoalPair (label : String) (bits : Nat) (prop : Expr)
    (bvCfg : Lean.Elab.Tactic.BVDecide.BVDecideConfig :=
      { embeddedConstraintSubst := false, andFlattening := false, acNf := false })
    (requireInKernelPost : Bool := true) (unfoldAdders : Bool := false) :
    MetaM (SweepRow × Name) := do
  let tacticCtx := mkQbeTacticContext bvCfg
  let qbeCtx := mkQbeContext bvCfg (resolveQbeFeatures .enhanced {})

  -- 1. Default mode (`inKernel = false`) parity & timing (rolled back so env stays 0-axiom).
  let savedDef ← saveState
  let mvarDef ← mkFreshExprMVar prop
  let gDef ← if unfoldAdders then unfoldAdderGoal mvarDef.mvarId! else pure mvarDef.mvarId!
  let tDef0 ← IO.monoNanosNow
  let resDef ← withOptions (bv_decide_qbe.inKernel.set · false) <|
    withBvSolveRunExecHook BvSolveRunExec.bvSolveRunExecProverHook <|
      runPlainGrindM <| bvDecideQbe' (.mvarIdTarget gDef) tacticCtx qbeCtx
  let tDef1 ← IO.monoNanosNow
  match resDef with
  | .ok _ =>
    let pfDef ← instantiateMVars mvarDef
    assertTrue s!"{label}: default proof assigned" (!pfDef.hasMVar)
  | .error _ => throwError "{label}: unexpected SAT in default mode"
  restoreState savedDef

  -- 2. Opt-in `bv_decide_qbe.inKernel = true` zero-axiom check & kernel verification.
  let ax0 := countLocalBvSolveAxioms (← getEnv)
  let att0 := countLocalAttestObsAxioms (← getEnv)
  let mvarIn ← mkFreshExprMVar prop
  let gIn ← if unfoldAdders then unfoldAdderGoal mvarIn.mvarId! else pure mvarIn.mvarId!
  let tIn0 ← IO.monoNanosNow
  let resIn ← withOptions (bv_decide_qbe.inKernel.set · true) <|
    withBvSolveRunExecHook BvSolveRunExec.bvSolveRunExecProverHook <|
      runPlainGrindM <| bvDecideQbe' (.mvarIdTarget gIn) tacticCtx qbeCtx
  let tIn1 ← IO.monoNanosNow
  assertTrue s!"{label}: inKernel minted 0 _leanqbe.bv_solve.ax"
    (countLocalBvSolveAxioms (← getEnv) == ax0)
  assertTrue s!"{label}: inKernel minted 0 attest obs axioms"
    (countLocalAttestObsAxioms (← getEnv) == att0)
  let (workCap, attempts) ← match resIn with
    | .ok cres =>
      match cres.proveResult? with
      | some pr =>
        assertTrue s!"{label}: proveResult.auxAxiomName == .anonymous"
          (pr.auxAxiomName == .anonymous)
        pure (pr.workBytesUsed, pr.attempts)
      | none =>
        if requireInKernelPost then
          throwError "{label}: expected solver proveResult? = some _"
        pure (0, 0)
    | .error _ => throwError "{label}: unexpected SAT in inKernel mode"
  let pfIn ← instantiateMVars mvarIn
  assertTrue s!"{label}: inKernel proof has no lingering mvars" (!pfIn.hasMVar)
  assertTrue s!"{label}: inKernel proof type matches prop" (← isDefEq (← inferType pfIn) prop)
  let thmNm ← kernelCheckAbstractedProof s!"e2e[{label}]" prop pfIn requireInKernelPost
  let row : SweepRow := {
    name := s!"e2e:{label}"
    bits := bits
    words := 0
    inKernelUs := (tIn1 - tIn0) / 1000
    defaultUs := (tDef1 - tDef0) / 1000
    workCap := workCap
    attempts := attempts
  }
  return (row, thmNm)

private def runBvCutGoalInKernel (label : String) (prop : Expr)
    (unfoldAdders : Bool := false) : MetaM Name := do
  let ax0 := countLocalBvSolveAxioms (← getEnv)
  let att0 := countLocalAttestObsAxioms (← getEnv)
  let mvar ← mkFreshExprMVar prop
  let gCut ← if unfoldAdders then unfoldAdderGoal mvar.mvarId! else pure mvar.mvarId!
  let bvCfg : Lean.Elab.Tactic.BVDecide.BVDecideConfig :=
    { embeddedConstraintSubst := false, andFlattening := false, acNf := false }
  let qbeCtx := mkQbeContext bvCfg (resolveQbeFeatures .enhanced {} (inCut := true))
  withOptions (bv_decide_qbe.inKernel.set · true) <|
    withBvSolveRunExecHook BvSolveRunExec.bvSolveRunExecProverHook <|
      bvCutQbe gCut bvCfg none qbeCtx #[]
  assertTrue s!"{label}: bvCutQbe inKernel minted 0 _leanqbe.bv_solve.ax"
    (countLocalBvSolveAxioms (← getEnv) == ax0)
  assertTrue s!"{label}: bvCutQbe inKernel minted 0 attest obs axioms"
    (countLocalAttestObsAxioms (← getEnv) == att0)
  let pf ← instantiateMVars mvar
  assertTrue s!"{label}: bvCutQbe inKernel proof has no mvars" (!pf.hasMVar)
  assertTrue s!"{label}: bvCutQbe inKernel type matches prop" (← isDefEq (← inferType pf) prop)
  kernelCheckAbstractedProof s!"cut[{label}]" prop pf (requireAtLeastOne := false)

private def checkSatReflectedInKernel (label : String) (bv : BVLogicalExpr) : MetaM Unit := do
  let some enc := BvDecideQbe.encodeForProver bv
    | throwError "{label}: encodeForProver failed"
  let ax0 := countLocalBvSolveAxioms (← getEnv)
  let att0 := countLocalAttestObsAxioms (← getEnv)
  let out ← withOptions (bv_decide_qbe.inKernel.set · true) <|
    solveBVProgArrayWithStats enc.words (estimateWorkSize enc.stats) defaultMaxWorkBytes
      defaultFuel (tryDirectRunExec := true)
  assertTrue s!"{label}: SAT emitted 0 _leanqbe.bv_solve.ax"
    (countLocalBvSolveAxioms (← getEnv) == ax0)
  assertTrue s!"{label}: SAT emitted 0 attest obs axioms"
    (countLocalAttestObsAxioms (← getEnv) == att0)
  match out.result with
  | .sat _ => pure ()
  | _ => throwError "{label}: expected .sat in inKernel mode"

private def checkSatGoalInKernel (label : String) (prop : Expr)
    (expectCexCheck : CounterExample → Bool) : MetaM Unit := do
  let ax0 := countLocalBvSolveAxioms (← getEnv)
  let att0 := countLocalAttestObsAxioms (← getEnv)
  let mvar ← mkFreshExprMVar prop
  let res ← withOptions (bv_decide_qbe.inKernel.set · true) <|
    withBvSolveRunExecHook BvSolveRunExec.bvSolveRunExecProverHook <|
      runPlainGrindM <| bvDecideQbe' (.mvarIdTarget mvar.mvarId!) (mkQbeTacticContext {}) {}
  assertTrue s!"{label}: SAT emitted 0 _leanqbe.bv_solve.ax"
    (countLocalBvSolveAxioms (← getEnv) == ax0)
  assertTrue s!"{label}: SAT emitted 0 attest obs axioms"
    (countLocalAttestObsAxioms (← getEnv) == att0)
  match res with
  | .error cex =>
    assertTrue s!"{label}: SAT counterexample check failed" (expectCexCheck cex)
  | .ok _ => throwError "{label}: expected SAT counterexample, got UNSAT"

private def buildEndToEndProps : MetaM (List (String × Nat × Expr ×
    Lean.Elab.Tactic.BVDecide.BVDecideConfig × Bool × Bool)) := do
  let cfgSolve : Lean.Elab.Tactic.BVDecide.BVDecideConfig :=
    { embeddedConstraintSubst := false, andFlattening := false, acNf := false }
  let cfgUf : Lean.Elab.Tactic.BVDecide.BVDecideConfig :=
    { embeddedConstraintSubst := false, andFlattening := false, acNf := false, uf := true }
  let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let bv16 := mkApp (mkConst ``BitVec) (mkNatLit 16)
  let bv32 := mkApp (mkConst ``BitVec) (mkNatLit 32)
  let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)

  -- 1. Real 8-bit RCA adder equivalence (`BvDecideQbeTest.Adders.rcaAdd`).
  let propRca8 ← withLocalDeclD `a bv8 fun a => withLocalDeclD `b bv8 fun b => do
    let lhs ← mkAppM ``rcaAdd #[a, b]
    let rhs ← mkAppM ``HAdd.hAdd #[a, b]
    mkForallFVars #[a, b] (← mkEq lhs rhs)

  -- 2. Real 8-bit CLA adder equivalence (`BvDecideQbeTest.Adders.claAdd`).
  let propCla8 ← withLocalDeclD `a bv8 fun a => withLocalDeclD `b bv8 fun b => do
    let lhs ← mkAppM ``claAdd #[a, b]
    let rhs ← mkAppM ``HAdd.hAdd #[a, b]
    mkForallFVars #[a, b] (← mkEq lhs rhs)

  -- 3. Real 8-bit CSA+KoggeStone 3-operand adder (`csaKoggeStone`).
  let propCsaKs8 ← withLocalDeclD `a bv8 fun a => withLocalDeclD `b bv8 fun b =>
      withLocalDeclD `c bv8 fun c => do
    let lhs ← mkAppM ``csaKoggeStone #[a, b, c]
    let ab ← mkAppM ``HAdd.hAdd #[a, b]
    let rhs ← mkAppM ``HAdd.hAdd #[ab, c]
    mkForallFVars #[a, b, c] (← mkEq lhs rhs)

  -- 4. Real 16-bit Brent-Kung prefix adder (`brentKungAdd`).
  let propBk16 ← withLocalDeclD `a bv16 fun a => withLocalDeclD `b bv16 fun b => do
    let lhs ← mkAppM ``brentKungAdd #[a, b]
    let rhs ← mkAppM ``HAdd.hAdd #[a, b]
    mkForallFVars #[a, b] (← mkEq lhs rhs)

  -- 5. 64-bit adder XOR+carry identity (`UnitTest.thm_b1`).
  let propB1_64 ← withLocalDeclD `x bv64 fun x => withLocalDeclD `y bv64 fun y => do
    let xXorY ← mkAppM ``HXor.hXor #[x, y]
    let xAndY ← mkAppM ``HAnd.hAnd #[x, y]
    let one64 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 1)
    let shl ← mkAppM ``HShiftLeft.hShiftLeft #[xAndY, one64]
    let lhs ← mkAppM ``HAdd.hAdd #[xXorY, shl]
    let rhs ← mkAppM ``HAdd.hAdd #[x, y]
    mkForallFVars #[x, y] (← mkEq lhs rhs)

  -- 6. 64-bit DeMorgan + subtraction identity.
  let propSub64 ← withLocalDeclD `x bv64 fun x => withLocalDeclD `y bv64 fun y => do
    let sub ← mkAppM ``HSub.hSub #[x, y]
    let lhs ← mkAppM ``HAdd.hAdd #[sub, y]
    mkForallFVars #[x, y] (← mkEq lhs x)

  -- 7. 32-bit `UInt32` adder identity (`UnitTest.thm_uint32`).
  let u32 := mkConst ``UInt32
  let propU32 ← withLocalDeclD `a u32 fun a => withLocalDeclD `b u32 fun b => do
    let aXorB ← mkAppM ``HXor.hXor #[a, b]
    let aAndB ← mkAppM ``HAnd.hAnd #[a, b]
    let oneU ← mkNumeral u32 1
    let shl ← mkAppM ``HShiftLeft.hShiftLeft #[aAndB, oneU]
    let lhs ← mkAppM ``HAdd.hAdd #[aXorB, shl]
    let rhs ← mkAppM ``HAdd.hAdd #[a, b]
    mkForallFVars #[a, b] (← mkEq lhs rhs)

  -- 8. 6-bit multiplication commutativity (pure Kissat, `acNf := false`).
  let bv6 := mkApp (mkConst ``BitVec) (mkNatLit 6)
  let propMul6 ← withLocalDeclD `a bv6 fun a => withLocalDeclD `b bv6 fun b => do
    let lhs ← mkAppM ``HMul.hMul #[a, b]
    let rhs ← mkAppM ``HMul.hMul #[b, a]
    mkForallFVars #[a, b] (← mkEq lhs rhs)

  -- 9. Multi-variable `Bool` + `BitVec 16` conditional sum.
  let boolTy := mkConst ``Bool
  let propBoolBv16 ← withLocalDeclD `p boolTy fun p => withLocalDeclD `q boolTy fun q =>
      withLocalDeclD `x bv16 fun x => withLocalDeclD `y bv16 fun y => do
    let pq ← mkAppM ``and #[p, q]
    let hTy ← mkEq pq (mkConst ``Bool.true)
    withLocalDeclD `h hTy fun h => do
      let c1 ← mkAppM ``cond #[p, x, y]
      let c2 ← mkAppM ``cond #[q, y, x]
      let lhs ← mkAppM ``HAdd.hAdd #[c1, c2]
      let rhs ← mkAppM ``HAdd.hAdd #[x, y]
      mkForallFVars #[p, q, x, y, h] (← mkEq lhs rhs)

  -- 10. Multi-variable 64-bit `<` transitivity (`UnitTest.thm_b5` shape).
  let propLt64 ← withLocalDeclD `a bv64 fun a => withLocalDeclD `b bv64 fun b =>
      withLocalDeclD `c bv64 fun c => do
    let h1Ty ← mkAppM ``LT.lt #[a, b]
    let h2Ty ← mkAppM ``LT.lt #[b, c]
    let concl ← mkAppM ``LT.lt #[a, c]
    withLocalDeclD `h1 h1Ty fun h1 => withLocalDeclD `h2 h2Ty fun h2 =>
      mkForallFVars #[a, b, c, h1, h2] concl

  -- 11. `+uf` CEGAR congruence (`UnitTest.thm_cegar_e1`).
  let fn32 := mkForall `v .default bv32 bv32
  let propUf32 ← withLocalDeclD `f fn32 fun f => withLocalDeclD `x bv32 fun x =>
      withLocalDeclD `y bv32 fun y => do
    let xr ← mkAppM ``HXor.hXor #[x, y]
    let z32 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit 0)
    let hTy ← mkEq xr z32
    withLocalDeclD `h hTy fun h => do
      let concl ← mkEq (mkApp f x) (mkApp f y)
      mkForallFVars #[f, x, y, h] concl

  -- 12. `+uf` CEGAR 2-function chain (`UnitTest.thm_cegar_chain`).
  let fn8 := mkForall `v .default bv8 bv8
  let propUfChain8 ← withLocalDeclD `f fn8 fun f => withLocalDeclD `g fn8 fun g =>
      withLocalDeclD `x bv8 fun x => withLocalDeclD `y bv8 fun y => do
    let xr ← mkAppM ``HXor.hXor #[x, y]
    let z8 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit 0)
    let hTy ← mkEq xr z8
    withLocalDeclD `h hTy fun h => do
      let concl ← mkEq (mkApp f (mkApp g x)) (mkApp f (mkApp g y))
      mkForallFVars #[f, g, x, y, h] concl

  -- 13. Preprocessing-only goal (`x ^^^ x = 0#32`, 0 solver calls, 0 axioms).
  let propPreproc ← withLocalDeclD `x bv32 fun x => do
    let xr ← mkAppM ``HXor.hXor #[x, x]
    let z32 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit 0)
    mkForallFVars #[x] (← mkEq xr z32)

  return [
    ("rca_add_8", 8, propRca8, cfgSolve, true, true),
    ("cla_add_8", 8, propCla8, cfgSolve, true, true),
    ("csa_ks_add3_8", 8, propCsaKs8, cfgSolve, true, true),
    ("brent_kung_16", 16, propBk16, cfgSolve, true, true),
    ("unit_b1_xor_carry_64", 64, propB1_64, cfgSolve, true, false),
    ("sub_add_cancel_64", 64, propSub64, cfgSolve, true, false),
    ("unit_uint32_add", 32, propU32, cfgSolve, true, false),
    ("mul_comm_6", 6, propMul6, cfgSolve, true, false),
    ("bool_bv_mux_16", 16, propBoolBv16, cfgSolve, true, false),
    ("lt_trans_64", 64, propLt64, cfgSolve, true, false),
    ("cegar_uf_32", 32, propUf32, cfgUf, true, false),
    ("cegar_uf_chain_8", 8, propUfChain8, cfgUf, true, false),
    ("preproc_xor_self_32", 32, propPreproc, {}, false, false)
  ]

private def runAll : MetaM Unit := do
  -- 0. Verify default option is `false`.
  assertTrue "default bv_decide_qbe.inKernel == false"
    (!bv_decide_qbe.inKernel.get (← getOptions))

  -- Warm one-time `Std3Guard` cache so timing table reflects steady-state solve+certify parity.
  let tW0 ← IO.monoMsNow
  let warmExpr : BVLogicalExpr :=
    bvNotEq (.bin (.var (w := 8) 0) .add (.var (w := 8) 1))
      (.bin (.var (w := 8) 1) .add (.var (w := 8) 0))
  let some warmEnc := BvDecideQbe.encodeForProver warmExpr
    | throwError "warm encode failed"
  let _ ← withOptions (bv_decide_qbe.inKernel.set · true) <|
    solveBVProgArrayWithStats warmEnc.words (estimateWorkSize warmEnc.stats)
      defaultMaxWorkBytes defaultFuel (tryDirectRunExec := true)
  let tW1 ← IO.monoMsNow

  -- 1. Reflected `BVLogicalExpr` sweep (22 real BitVec circuits & identities).
  let mut rows : Array SweepRow := #[]
  let mut kernelThms : Array Name := #[]
  for tc in reflectedBenchCases do
    let (row, thmNm) ← runReflectedCasePair tc
    rows := rows.push row
    kernelThms := kernelThms.push thmNm
  let tRefl1 ← IO.monoMsNow

  -- 2. End-to-end tactic goal sweep (13 goals: adders, UInt32, mul, Bool+BV, +uf CEGAR, preproc).
  let e2eProps ← buildEndToEndProps
  for (lbl, bits, prop, cfg, reqPost, unfoldA) in e2eProps do
    let (row, thmNm) ← runEndToEndGoalPair lbl bits prop cfg reqPost unfoldA
    rows := rows.push row
    kernelThms := kernelThms.push thmNm
  let tE2e1 ← IO.monoMsNow

  -- 3. `bvCutQbe` cutpoint goal under `inKernel = true`.
  let bv8Cut := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let propCut8 ← withLocalDeclD `a bv8Cut fun a => withLocalDeclD `b bv8Cut fun b => do
    let lhs ← mkAppM ``rcaAdd #[a, b]
    let rhs ← mkAppM ``claAdd #[a, b]
    mkForallFVars #[a, b] (← mkEq lhs rhs)
  let thmCut ← runBvCutGoalInKernel "rca_eq_cla_8" propCut8 (unfoldAdders := true)
  kernelThms := kernelThms.push thmCut

  -- 4. Fuel = 1 timeout under `inKernel = true` emits 0 axioms.
  let x8 : BVExpr 8 := .var 0; let y8 : BVExpr 8 := .var 1; let z8 : BVExpr 8 := .var 2
  let some encDist8 := BvDecideQbe.encodeForProver
      (bvNotEq (.bin x8 .mul (.bin y8 .add z8))
        (.bin (.bin x8 .mul y8) .add (.bin x8 .mul z8)))
    | throwError "encode bv8DistUnsat failed"
  let axT0 := countLocalBvSolveAxioms (← getEnv)
  let attT0 := countLocalAttestObsAxioms (← getEnv)
  let outTimeout ← withOptions (bv_decide_qbe.inKernel.set · true) <|
    solveBVProgArrayWithStats encDist8.words (2 * 1024 * 1024) (2 * 1024 * 1024) 1
      (tryDirectRunExec := true)
  assertTrue "inKernel fuel=1 timeout returns .timeout in 1 attempt"
    ((outTimeout.result matches .timeout) && outTimeout.attempts == 1)
  assertTrue "inKernel fuel=1 timeout emits 0 axioms"
    (countLocalBvSolveAxioms (← getEnv) == axT0 && countLocalAttestObsAxioms (← getEnv) == attT0)

  -- 5. SAT counterexample rejection sweep (5 real SAT problems, 0 axioms).
  let x16 : BVExpr 16 := .var 0; let y16 : BVExpr 16 := .var 1
  checkSatReflectedInKernel "sat_cla_bug_8"
    (bvNotEq (bvClaBugCarry x8 y8 4) (.bin x8 .add y8))
  checkSatReflectedInKernel "sat_csa_bk_bug_8"
    (bvNotEq (bvCsaBrentKungBug x8 y8 z8) (.bin (.bin x8 .add y8) .add z8))
  checkSatReflectedInKernel "sat_ks_bug_rare_16"
    (bvNotEq (bvKoggeStoneBugRare x16 y16) (.bin x16 .add y16))

  let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let propSat8 ← withLocalDeclD `x bv8 fun x => do
    let one := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit 1)
    let zero := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit 0)
    let sum ← mkAppM ``HAdd.hAdd #[x, one]
    mkForallFVars #[x] (mkNot (← mkEq sum zero))
  checkSatGoalInKernel "sat_e2e_add1_ne_0_8" propSat8 fun cex =>
    cex.equations.size == 1 && cex.equations[0]!.2.bv.toNat == 255

  let bv32 := mkApp (mkConst ``BitVec) (mkNatLit 32)
  let propSatXor32 ← withLocalDeclD `x bv32 fun x => withLocalDeclD `y bv32 fun y => do
    let lhs ← mkAppM ``HAdd.hAdd #[x, y]
    let rhs ← mkAppM ``HXor.hXor #[x, y]
    mkForallFVars #[x, y] (← mkEq lhs rhs)
  checkSatGoalInKernel "sat_e2e_add_eq_xor_32" propSatXor32 fun cex =>
    cex.equations.size == 2

  -- 6. Strict `<= std3` axiom audit across ALL 36 kernel-checked `inKernel = true` theorems
  --    (`assertZeroSolverAxiomsLowMem` + zero local solver/attest axioms in `map₂`).
  let tAx0 ← IO.monoMsNow
  assertTrue "final env has 0 local _leanqbe.bv_solve.ax axioms"
    (countLocalBvSolveAxioms (← getEnv) == 0)
  assertTrue "final env has 0 local _interp_obs/_native_obs axioms"
    (countLocalAttestObsAxioms (← getEnv) == 0)
  assertZeroSolverAxiomsLowMem kernelThms
  let tAx1 ← IO.monoMsNow

  -- 7. Emit compact empirical timing summary table.
  let mut totInUs : Nat := 0
  let mut totDefUs : Nat := 0
  IO.println "=== INKERNEL SWEEP TIMING TABLE (inKernel=true vs default=false, 0 obs axioms) ==="
  for r in rows do
    totInUs := totInUs + r.inKernelUs
    totDefUs := totDefUs + r.defaultUs
    IO.println s!"  {r.name} ({r.bits}b, w={r.words}): inKernel={r.inKernelUs}us \
      default={r.defaultUs}us work={r.workCap}B att={r.attempts} axioms=<=std3"
  IO.println s!"  PHASES: warm={tW1 - tW0}ms refl={tRefl1 - tW1}ms e2e={tE2e1 - tRefl1}ms \
    axiom_audit={tAx1 - tAx0}ms"
  IO.println s!"  TOTAL ({rows.size} timed cases, {kernelThms.size} kernel-audited thms, 5 SAT): \
    inKernel={totInUs / 1000}ms default={totDefUs / 1000}ms"
  IO.println "InKernelSweepTest: ALL PASSED"

#eval withBvSolveRunExecHook BvSolveRunExec.bvSolveRunExecProverHook runAll

end BvDecideQbeTest.InKernelSweepTest

end
