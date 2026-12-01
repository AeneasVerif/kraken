module

public import BvDecideQbe.Config
public import BvDecideQbe.FFI
public import BvDecideQbe.Encode
public import BvDecideQbe.CecEncode
public import BvDecideQbe.CecHints
public import BvDecideQbe.CecFFI
public import BvDecideQbe.Counterexample
public import Std.Tactic.BVDecide.Reflect
public import Lean.Meta.Tactic.BVDecide.Prover.Basic
public import Lean.Meta.Tactic.BVDecide.Counterexample
public import Lean.Meta.Tactic.BVDecide.Reflect

/-!
# Trust-Pure `UnsatProver` (`Step 2`)

1. Encodes `bvExpr` via `BvDecideQbe.encodeForProver` and sizes the scratch workspace upfront via
   `estimateWorkSize` (with `2x` retry on `.workTooSmall` inside `FFI.solveBVProgArrayWithStats`
   up to `1 GiB`).
2. Calls **ONLY** the verified in-process `bv_solve_bytes` entry point via
   `FFI.solveBVProgArrayWithStats` (no public injectable `solveFn`, no `solveDimacsBackend`
   fallback).
3. On `.unsat witness`: guards no `FVar`/`MVar`, adds `_expr_def : BVLogicalExpr` via `Lean.addDecl`
   ONLY (no `compileDecl`), invokes `witness.addAxiomWithWsExpr` to emit `_leanqbe.bv_solve.ax` and
   reuse the single `wsExpr`, proves `BVProg.parseWords witness.words = some _expr_def` by pure
   kernel `Eq.refl`, applies `BVProg.unsat_of_bv_solve_words`, and closes via `satExpr.proveFalse`.
4. On `.sat model`: decodes via `Counterexample.lean` (`evalEfficient`-validated) and returns
   counterexample equations (zero axioms emitted).
-/

set_option autoImplicit false

public section

namespace BvDecideQbe

open Lean
open Lean.Meta
open Lean.Meta.Tactic.BVDecide
open Std.Sat
open Std.Tactic.BVDecide

private def bvProgUnsatOfWordsName : Name :=
  `LeanQbe.T.Examples.Bitblast.Ref.BVProg.unsat_of_bv_solve_words

register_option bv_decide_qbe.mode : String := {
  defValue := "enhanced"
  descr := "Preset mode for `bv_decide_qbe`: \"enhanced\" (default) or \"upstream\"."
}

register_option bv_decide_qbe.backend : String := {
  defValue := "aot"
  descr := "Solver execution backend for `bv_decide_qbe`: \"aot\" (default) or \"jit\"."
}

register_option bv_decide_qbe.arisca : Bool := {
  defValue := false
  descr := "Enable in-process verified ARiSCA algebraic miter dispatch for `bv_decide_qbe`."
}

register_option bv_decide_qbe.cec : Bool := {
  defValue := false
  descr := "Enable in-process verified CEC v2 CEX pre-filter (`libcec_qbe`) for `bv_decide_qbe`."
}

/-- Parse a `bv_decide_qbe.mode` string (`"enhanced"` or `"upstream"`), throwing a clean error
on invalid values. -/
def parseQbeMode (raw : String) : CoreM QbeMode :=
  match raw with
  | "enhanced" => return .enhanced
  | "upstream" => return .upstream
  | _ =>
    throwError "Invalid value `{raw}` for option `bv_decide_qbe.mode` \
      (expected \"enhanced\" or \"upstream\")"

/-- Resolve the active `QbeMode`, validating `bv_decide_qbe.mode` and preferring explicit `mode?`.
-/
def resolveQbeMode (mode? : Option QbeMode) : CoreM QbeMode := do
  let envMode ← parseQbeMode (bv_decide_qbe.mode.get (← getOptions))
  return mode?.getD envMode

/-- Parse a `bv_decide_qbe.backend` string (`"aot"` or `"jit"`), throwing a clean error
on invalid values. -/
def parseSolverBackend (raw : String) : CoreM SolverBackend :=
  match raw with
  | "aot" => return .aot
  | "jit" => return .jit
  | _ =>
    throwError "Invalid value `{raw}` for option `bv_decide_qbe.backend` \
      (expected \"aot\" or \"jit\")"

/-- Resolve the active `SolverBackend`, validating `bv_decide_qbe.backend` and preferring
explicit `backend?`. -/
def resolveSolverBackend (backend? : Option SolverBackend) : CoreM SolverBackend := do
  let envBackend ← parseSolverBackend (bv_decide_qbe.backend.get (← getOptions))
  return backend?.getD envBackend

/-- Configuration for `BvDecideQbe`'s trust-pure `UnsatProver`. -/
structure QbeContext where
  fuel : UInt64 := defaultFuel
  initWorkOverride? : Option Nat := none
  maxWorkBytes : Nat := BvDecideQbe.maxWorkBytes
  axiomDeclRange? : Option Syntax := none
  acNf : Bool := false
  features : QbeFeatures := {}

/-- Construct a `QbeContext` from an effective `BVDecideConfig` and resolved `QbeFeatures`. -/
def mkQbeContext (cfg : Lean.Elab.Tactic.BVDecide.BVDecideConfig)
    (features : QbeFeatures := {}) (axiomDeclRange? : Option Syntax := none) : QbeContext :=
  {
    fuel := fuelOfTimeout cfg.timeout
    axiomDeclRange? := axiomDeclRange?
    acNf := cfg.acNf
    features := features
  }

/-- Metadata returned when `unsatProver` closes a goal. -/
structure ProveResult where
  auxAxiomName : Name
  exprDefName : Name
  workBytesUsed : Nat
  attempts : Nat
  deriving Repr, BEq, Inhabited

/-- Format and throw a `CounterExample` error using `explainCounterExampleQuality`. -/
def throwCounterExample {α : Type} (cex : CounterExample) : MetaM α :=
  cex.goal.withContext do
    let err ← explainCounterExampleQuality cex
    throwError (← addMessageContextFull err)

/-- Add `_expr_def` (`Lean.addDecl` only, NO `compileDecl`), commit `witness.addAxiom`,
prove `BVProg.parseWords witness.words = some _expr_def` by pure kernel `Eq.refl`,
and close via `BVProg.unsat_of_bv_solve_words` + `satExpr.proveFalse`. -/
def mkUnsatProof (reflectionResult : ReflectionResult) (witness : UnsatWitness)
    (axiomDeclRange? : Option Syntax := none) : ReifyM (Name × Name × Expr) := do
  let expr ← instantiateMVars reflectionResult.satExpr.expr
  if expr.hasFVar then
    throwError
      m!"Tactic `bv_decide_qbe` failed: reflected expr has free variables:{indentExpr expr}"
  if expr.hasMVar then
    throwError
      m!"Tactic `bv_decide_qbe` failed: reflected expr has metavariables:{indentExpr expr}"
  let exprDefName ← Lean.mkAuxDeclName `_expr_def
  withTraceNode `Meta.Tactic.sat (fun _ => return "Adding _expr_def without compilation") do
    Lean.addDecl <| .defnDecl {
      name := exprDefName
      levelParams := []
      type := mkConst ``BVLogicalExpr
      value := expr
      hints := .abbrev
      safety := .safe
    }
  let (auxAxiomName, wsExpr) ← witness.addAxiomWithWsExpr axiomDeclRange?
  let bvLogTy := mkConst ``BVLogicalExpr
  let optBvLogTy := mkApp (mkConst ``Option [0]) bvLogTy
  let reflectedExpr := mkConst exprDefName
  let someExpr := mkApp2 (mkConst ``Option.some [0]) bvLogTy reflectedExpr
  let hparse := mkApp2 (mkConst ``Eq.refl [1]) optBvLogTy someExpr
  let unsatPrf := mkApp4 (mkConst bvProgUnsatOfWordsName)
    wsExpr reflectedExpr (mkConst auxAxiomName) hparse
  let falsePrf ←
    withTraceNode `Meta.Tactic.sat (fun _ => return "Kernel-checking BVProg.parseWords") do
      reflectionResult.satExpr.proveFalse unsatPrf
  return (auxAxiomName, exprDefName, falsePrf)

/-- Timing and AIG metrics returned by `probeBVExprCec`. -/
structure CecTimingReport where
  nPi : Nat
  aigGates : Nat
  nOut : Nat
  hintsBytes : Nat
  nMerged : Nat
  nOps : Nat
  bitblastNs : Nat
  hintGenNs : Nat
  cecVerifyNs : Nat
  workBytesUsed : Nat
  attempts : Nat
  status : BvDecideQbe.CecFFI.CecStatus
  deriving Repr, BEq, Inhabited

/-- Unpack word-packed `OP_CEX_PI` bits `[0 .. totalBits)` into 1-based byte-per-atom `model`
matching `Counterexample.decodeSlotValue` (`model[atomBase[k] + j]`). -/
def unpackCecCexModel (totalAtomBits : Nat) (cexWs : Array UInt32) : ByteArray := Id.run do
  let mut model := ByteArray.mk (Array.replicate (totalAtomBits + 1) 0)
  for k in [:totalAtomBits] do
    let w := cexWs.getD (k >>> 5) 0
    if ((w >>> (k &&& 31).toUInt32) &&& 1) != 0 then
      model := model.set! (1 + k) 1
  return model

/-- Run the 3-stage CEC pipeline (`bitblast -> CEH2 hints -> verified cec_check_bytes`) on
`bvExpr` + pre-encoded `enc : EncodedProverProg`, returning `CecTimingReport` plus an optional
counterexample `ByteArray` when `cec_check_bytes` returns `10` (`CEC_SAT`).
Strictly status-only: zero solver axioms are minted from `CEC2` encoding. -/
def runCecCheckWithTiming (bvExpr : BVLogicalExpr) (enc : EncodedProverProg)
    (maxWorkBytes : UInt64 := BvDecideQbe.maxWorkBytes.toUInt64) :
    IO (CecTimingReport × Option ByteArray) := do
  let t0 ← IO.monoNanosNow
  let prob := encodeBVExprToCec2 bvExpr enc.varTable enc.atomBase enc.stats.totalAtomBits
  let t1 ← IO.monoNanosNow
  let hintOut := produceCec2Hints prob
  let t2 ← IO.monoNanosNow
  let initCecWork :=
    BvDecideQbe.CecFFI.estimateCecWorkBytes prob.nPi prob.gates.size prob.outs.size
  let (status, workUsed, attempts) ←
    BvDecideQbe.CecFFI.checkCecBytesWithStats prob.bytes hintOut.bytes initCecWork maxWorkBytes
  let t3 ← IO.monoNanosNow
  let rep : CecTimingReport := {
    nPi := prob.nPi
    aigGates := prob.gates.size
    nOut := prob.outs.size
    hintsBytes := hintOut.bytes.size
    nMerged := hintOut.nMerged
    nOps := hintOut.nOps
    bitblastNs := t1 - t0
    hintGenNs := t2 - t1
    cecVerifyNs := t3 - t2
    workBytesUsed := workUsed
    attempts := attempts
    status := status
  }
  match status with
  | .sat =>
    let model? := hintOut.cexWords?.map (unpackCecCexModel enc.stats.totalAtomBits)
    return (rep, model?)
  | _ => return (rep, none)

/-- Encode `bvExpr` into `BVP1` and solve in-process via `FFI.solveBVProgArrayWithStats` (or
verified bundled ARiSCA dispatch when enabled) without emitting any axioms. When `features.cec` is
enabled, first runs `cec_check_bytes` strictly as an untrusted-encoder CEX pre-filter (`0` axioms
minted; validated CEX returned immediately, `.accept`/`.reject` falls through to `BVP1`). -/
def probeBVExpr (bvExpr : BVLogicalExpr) (ctx : QbeContext := {}) :
    ReifyM (Except (Array (Expr × Bool × BVExpr.PackedBitVec)) (UnsatWitness × Nat × Nat)) := do
  let some enc := BvDecideQbe.encodeForProver bvExpr
    | throwError "Tactic `bv_decide_qbe` failed: BVLogicalExpr exceeds BVP1 32-bit limits"
  let initWork := ctx.initWorkOverride?.getD (estimateWorkSize enc.stats).toNat
  if ctx.features.cec then
    if ctx.features.simCex then
      let atomsAssignment ← ReifyM.atomsAssignmentMap
      if let some (_, eqs) := findSimCounterExample bvExpr enc.varTable atomsAssignment then
        return .error eqs
    if ctx.fuel > 0 then
      let (rep, cexModel?) ←
        withTraceNode `Meta.Tactic.sat
            (fun _ => return "Pre-checking BVLogicalExpr via verified CEC v2") do
          (runCecCheckWithTiming bvExpr enc ctx.maxWorkBytes.toUInt64 :
            IO (CecTimingReport × Option ByteArray))
      trace[Meta.Tactic.sat]
        "CEC v2 status={repr rep.status} pi={rep.nPi} gates={rep.aigGates} outs={rep.nOut} \
         merged={rep.nMerged} bitblast_us={rep.bitblastNs / 1000} \
         hints_us={rep.hintGenNs / 1000} verify_us={rep.cecVerifyNs / 1000}"
      if rep.status == .sat then
        if let some model := cexModel? then
          let atomsAssignment ← ReifyM.atomsAssignmentMap
          match reconstructValidatedCounterExampleCore bvExpr enc.varTable enc.atomBase model
              atomsAssignment with
          | .error err =>
            throwError m!"Tactic `bv_decide_qbe` internal error: {err}"
          | .ok (_, eqs) =>
            return .error eqs
  let isAriscaMiter := ctx.features.arisca && (miterEqWidth? bvExpr).isSome
  if isAriscaMiter then
    -- Fast deterministic 64-pattern simulation CEX bailout on nonequivalent miters (< 1 ms).
    if ctx.features.simCex then
      let atomsAssignment ← ReifyM.atomsAssignmentMap
      if let some (_, eqs) := findSimCounterExample bvExpr enc.varTable atomsAssignment then
        return .error eqs
    -- Optional short Kissat probe before ARiSCA dispatch.
    let probeFuel :=
      if ctx.features.ariscaProbeMs == 0 || ctx.fuel == 0 then 0
      else min ctx.fuel (fuelOfMillis ctx.features.ariscaProbeMs)
    if probeFuel > 0 then
      let probeOutcome ←
        withTraceNode `Meta.Tactic.sat (fun _ => return "Short Kissat probe before ARiSCA") do
          (solveBVProgArrayWithStats enc.words initWork.toUInt64
            ctx.maxWorkBytes.toUInt64 probeFuel ctx.features.backend : IO SolveOutcome)
      match probeOutcome.result with
      | .unsat witness =>
        return .ok (witness, probeOutcome.workBytesUsed, probeOutcome.attempts)
      | .sat model =>
        let atomsAssignment ← ReifyM.atomsAssignmentMap
        match reconstructValidatedCounterExampleCore bvExpr enc.varTable enc.atomBase model
            atomsAssignment with
        | .error err =>
          throwError m!"Tactic `bv_decide_qbe` internal error: {err}"
        | .ok (_, eqs) =>
          return .error eqs
      | _ => pure ()
    -- Trusted in-process ARiSCA miter certification (`bv_solve_bytes_arisca`).
    if ctx.fuel > 0 then
      let ariscaRes ←
        withTraceNode `Meta.Tactic.sat (fun _ => return "Solving BVP1 miter via ARiSCA") do
          (solveBVProgArrayAriscaWithStats enc.words
            ctx.maxWorkBytes.toUInt64 : IO (Option (UnsatWitness × Nat × Nat)))
      if let some (witness, workUsed, attempts) := ariscaRes then
        return .ok (witness, workUsed, attempts)
  let outcome ←
    withTraceNode `Meta.Tactic.sat (fun _ => return "Solving BVP1 problem in-process") do
      (solveBVProgArrayWithStats enc.words initWork.toUInt64
        ctx.maxWorkBytes.toUInt64 ctx.fuel ctx.features.backend : IO SolveOutcome)
  match outcome.result with
  | .unsat witness =>
    return .ok (witness, outcome.workBytesUsed, outcome.attempts)
  | .sat model =>
    let atomsAssignment ← ReifyM.atomsAssignmentMap
    match reconstructValidatedCounterExampleCore bvExpr enc.varTable enc.atomBase model
        atomsAssignment with
    | .error err =>
      throwError m!"Tactic `bv_decide_qbe` internal error: {err}"
    | .ok (_, eqs) =>
      return .error eqs
  | .workTooSmall =>
    throwError m!"Tactic `bv_decide_qbe` failed: workspace limit ({ctx.maxWorkBytes} B) exceeded"
  | .timeout =>
    let mut err := m!"The SAT solver timed out while solving the problem.\n\
      Consider increasing the timeout with the `timeout` config option."
    if !ctx.acNf then
      err := err ++ m!"\nIf solving your problem relies inherently on using associativity or \
        commutativity, consider enabling the `acNf` config option."
    throwError err
  | .unknown =>
    throwError "Tactic `bv_decide_qbe` failed: solver returned unknown"

/-- Commit an `UnsatWitness` into a kernel proof and assign `goal`. -/
def commitUnsatWitness (goal : MVarId) (reflectionResult : ReflectionResult)
    (witness : UnsatWitness) (workBytesUsed attempts : Nat)
    (axiomDeclRange? : Option Syntax := none) : ReifyM ProveResult := do
  let (auxAxiomName, exprDefName, falsePrf) ←
    mkUnsatProof reflectionResult witness axiomDeclRange?
  goal.assign falsePrf
  return {
    auxAxiomName := auxAxiomName
    exprDefName := exprDefName
    workBytesUsed := workBytesUsed
    attempts := attempts
  }

/-- Trust-pure `UnsatProver` invoking `FFI.solveBVProgWithStats` in-process via `bv_solve_bytes`. -/
def unsatProver (ctx : QbeContext := {}) : UnsatProver ProveResult :=
  fun (goal : MVarId) (reflectionResult : ReflectionResult) => do
    match ← probeBVExpr reflectionResult.satExpr.bvExpr ctx with
    | .ok (witness, workUsed, attempts) =>
      let res ← commitUnsatWitness goal reflectionResult witness workUsed attempts
        ctx.axiomDeclRange?
      return .ok res
    | .error eqs =>
      let equations := eqs.filterMap fun (lhs, synth, rhs) =>
        if synth then none else some (lhs, rhs)
      return .error {
        goal := goal
        unusedHypotheses := reflectionResult.unusedHypotheses
        equations := equations
        functionAtoms := #[]
      }

end BvDecideQbe
