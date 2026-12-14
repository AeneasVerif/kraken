module

public import BvDecideQbe.Config
public import BvDecideQbe.FFI
public import BvDecideQbe.Encode
public import BvDecideQbe.CecEncode
public import BvDecideQbe.CecHints
public import BvDecideQbe.Counterexample
public import Std.Sync.Mutex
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
open Std.Internal.Sat
open Std.Tactic.BVDecide

private def bvProgUnsatOfPackedName : Name :=
  `BvDecideQbe.unsat_of_bv_solve_packed

register_option bv_decide_qbe.mode : String := {
  defValue := "enhanced"
  descr := "Preset mode for `bv_decide_qbe`: \"enhanced\" (default) or \"upstream\"."
}

register_option bv_decide_qbe.autoAcNf : Bool := {
  defValue := false
  descr := "Auto-enable `acNf` on plain `bv_decide_qbe` goals containing `BitVec` `*`."
}

register_option bv_decide_qbe.arisca : Bool := {
  defValue := false
  descr := "Enable in-process verified ARiSCA algebraic miter dispatch for `bv_decide_qbe`."
}

register_option bv_decide_qbe.cec : Bool := {
  defValue := false
  descr := "Enable verified CEC v2 equivalence & CEX dispatch (`runExec` `cecProc`)."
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

/-- Configuration for `BvDecideQbe`'s trust-pure `UnsatProver`. -/
structure QbeContext where
  fuel : UInt64 := defaultFuel
  initWorkOverride? : Option Nat := none
  maxWorkBytes : Nat := BvDecideQbe.maxWorkBytes
  maxKernelFraigGates : Nat := defaultMaxKernelFraigGates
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

/-- Optional `runExec`-backed ARiSCA certification hook (installed by
`BvDecideQbe.AriscaRunExec` to route `bv_decide_qbe.arisca` through `LeanQbe.Attest.runExec`
without minting per-goal `_leanqbe.bv_solve.ax` conclusion axioms). -/
abbrev AriscaRunExecHook :=
  Array Nat → UInt64 → MetaM (Option (UnsatWitness × Nat × Nat))

private initialize gAriscaRunExecHook :
    Std.Mutex (Nat × Option AriscaRunExecHook × Option AriscaRunExecHook) ←
  Std.Mutex.new (0, none, none)

/-- Install or clear the `runExec`-backed ARiSCA prover hook. -/
def setAriscaRunExecHook (h? : Option AriscaRunExecHook) : IO Unit :=
  gAriscaRunExecHook.atomically do
    let (depth, _, _) ← get
    set (depth, h?, h?)

private def getAriscaRunExecHook : IO (Option AriscaRunExecHook) :=
  gAriscaRunExecHook.atomically do
    return (← get).2.1

/-- Run `act` with `hook` installed as the `runExec` ARiSCA prover hook across concurrent
elaboration threads, restoring the prior hook only when the outermost active scope exits. -/
def withAriscaRunExecHook {m : Type → Type} [Monad m] [MonadLiftT IO m] [MonadFinally m]
    {α : Type} (hook : AriscaRunExecHook) (act : m α) : m α := do
  (gAriscaRunExecHook.atomically do
    let (depth, cur, saved) ← get
    let saved' := if depth == 0 then cur else saved
    set (depth + 1, some hook, saved') : IO Unit)
  try act
  finally
    (gAriscaRunExecHook.atomically do
      let (depth, cur, saved) ← get
      if depth <= 1 then
        set (0, saved, (none : Option AriscaRunExecHook))
      else
        set (depth - 1, cur, saved) : IO Unit)

/-- Optional `runExec`-backed CEC v2 certification hook (installed by `BvDecideQbe.CecFFI`
and `BvDecideQbe.AriscaRunExec` to route `cec_decide` / `bv_decide_qbe.cec` through
`LeanQbe.Attest.runExec` over `cecProc` without per-goal conclusion axioms). -/
abbrev CecRunExecHook :=
  Array Nat → UInt64 → Nat → MetaM CecSolveOutcome

private initialize gCecRunExecHook :
    Std.Mutex (Nat × Option CecRunExecHook × Option CecRunExecHook) ←
  Std.Mutex.new (0, none, none)

/-- Install or clear the `runExec`-backed CEC prover hook. -/
def setCecRunExecHook (h? : Option CecRunExecHook) : IO Unit :=
  gCecRunExecHook.atomically do
    let (depth, _, _) ← get
    set (depth, h?, h?)

private def getCecRunExecHook : IO (Option CecRunExecHook) :=
  gCecRunExecHook.atomically do
    return (← get).2.1

/-- Run `act` with `hook` installed as the `runExec` CEC prover hook across concurrent
elaboration threads, restoring the prior hook only when the outermost active scope exits. -/
def withCecRunExecHook {m : Type → Type} [Monad m] [MonadLiftT IO m] [MonadFinally m]
    {α : Type} (hook : CecRunExecHook) (act : m α) : m α := do
  (gCecRunExecHook.atomically do
    let (depth, cur, saved) ← get
    let saved' := if depth == 0 then cur else saved
    set (depth + 1, some hook, saved') : IO Unit)
  try act
  finally
    (gCecRunExecHook.atomically do
      let (depth, cur, saved) ← get
      if depth <= 1 then
        set (0, saved, (none : Option CecRunExecHook))
      else
        set (depth - 1, cur, saved) : IO Unit)

/-- Format and throw a `CounterExample` error using `explainCounterExampleQuality`. -/
def throwCounterExample {α : Type} (cex : CounterExample) : MetaM α :=
  cex.goal.withContext do
    let err ← explainCounterExampleQuality cex
    throwError (← addMessageContextFull err)

/-- Add `_expr_def` (`Lean.addDecl` only, NO `compileDecl`), commit `witness.addAxiomWithPacked`
over 2 `Nat` literals `(wordCount, packed)`, prove `parsePackedWords wc pk = some _expr_def` by
pure kernel `Eq.refl`, and close via `unsat_of_bv_solve_packed` + `satExpr.proveFalse`. -/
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
  let reflectedExpr := mkConst exprDefName
  if let some buildFn := witness.buildUnsatProof? then
    let (auxAxiomName, unsatPrf) ← buildFn reflectedExpr axiomDeclRange?
    let falsePrf ←
      withTraceNode `Meta.Tactic.sat (fun _ => return "Kernel-checking certified AIG proof") do
        reflectionResult.satExpr.proveFalse unsatPrf
    return (auxAxiomName, exprDefName, falsePrf)
  let (auxAxiomName, wcExpr, pkExpr) ← witness.addAxiomWithPacked axiomDeclRange?
  let bvLogTy := mkConst ``BVLogicalExpr
  let optBvLogTy := mkApp (mkConst ``Option [0]) bvLogTy
  let someExpr := mkApp2 (mkConst ``Option.some [0]) bvLogTy reflectedExpr
  let hparse := mkApp2 (mkConst ``Eq.refl [1]) optBvLogTy someExpr
  let unsatPrf := mkApp5 (mkConst bvProgUnsatOfPackedName)
    wcExpr pkExpr reflectedExpr (mkConst auxAxiomName) hparse
  let falsePrf ←
    withTraceNode `Meta.Tactic.sat
        (fun _ => return "Kernel-checking FastParse.parsePackedWords") do
      reflectionResult.satExpr.proveFalse unsatPrf
  return (auxAxiomName, exprDefName, falsePrf)

/-- Unpack word-packed `OP_CEX_PI` bits `[0 .. totalBits)` into 1-based byte-per-atom `model`
matching `Counterexample.decodeSlotValue` (`model[atomBase[k] + j]`). -/
def unpackCecCexModel (totalAtomBits : Nat) (cexWs : Array UInt32) : ByteArray := Id.run do
  let mut model := ByteArray.mk (Array.replicate (totalAtomBits + 1) 0)
  for k in [:totalAtomBits] do
    let w := cexWs.getD (k >>> 5) 0
    if ((w >>> (k &&& 31).toUInt32) &&& 1) != 0 then
      model := model.set! (1 + k) 1
  return model

/-- Pure-kernel CEC v2 fallback (`<= std3`, `0` custom axioms) used when `BvDecideQbe.CecFFI`
is not imported: certifies miters `<= maxKernelFraigGates` via `Cec.verifyBvpFraig` and
surfaces `evalEfficient`-validated counterexamples on non-equivalent miters. -/
private def solveBvpCecKernelOnly (words : Array Nat)
    (maxKernelFraigGates : Nat := defaultMaxKernelFraigGates) : IO CecSolveOutcome := do
  let t0 ← IO.monoNanosNow
  let some prob := encodeBvpWordsToCec2 words
    | return { result := .reject }
  let t1 ← IO.monoNanosNow
  let hintOut := produceCec2Hints prob
  let t2 ← IO.monoNanosNow
  let res : CecSolveResult :=
    if let some cexWs := hintOut.cexWords? then
      .sat (some cexWs)
    else if prob.gates.size <= maxKernelFraigGates then
      match hintOut.fraigProof? with
      | some (propFuel, proofSteps) =>
        .unsat (mkFraigProofWitness words propFuel proofSteps) true
      | none => .reject
    else
      .reject
  return {
    result := res
    nPi := prob.nPi
    aigGates := prob.gates.size
    nOut := prob.outs.size
    hintsBytes := hintOut.bytes.size
    nMerged := hintOut.nMerged
    nOps := hintOut.nOps
    bitblastNs := t1 - t0
    hintGenNs := t2 - t1
    cecVerifyNs := 0
    workBytesUsed := 0
    attempts := 1
  }

/-- Encode `bvExpr` into `BVP1` and solve in-process via `FFI.solveBVProgArrayWithStats` (or
`LeanQbe.Attest.runExec`-backed ARiSCA / CEC dispatch when enabled) without emitting any
axioms during probing. -/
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
      let cecOut ←
        if let some cecHook ← (getCecRunExecHook : IO _) then
          withTraceNode `Meta.Tactic.sat
              (fun _ => return "Solving BVLogicalExpr via certified CEC v2 (runExec)") do
            cecHook enc.words ctx.maxWorkBytes.toUInt64 ctx.maxKernelFraigGates
        else
          withTraceNode `Meta.Tactic.sat
              (fun _ => return "Solving BVLogicalExpr via kernel CEC v2") do
            (solveBvpCecKernelOnly enc.words ctx.maxKernelFraigGates : IO CecSolveOutcome)
      trace[Meta.Tactic.sat]
        "CEC v2 pi={cecOut.nPi} gates={cecOut.aigGates} outs={cecOut.nOut} \
         merged={cecOut.nMerged} bitblast_us={cecOut.bitblastNs / 1000} \
         hints_us={cecOut.hintGenNs / 1000} verify_us={cecOut.cecVerifyNs / 1000}"
      match cecOut.result with
      | .unsat witness _ =>
        return .ok (witness, cecOut.workBytesUsed, cecOut.attempts)
      | .sat (some cexWs) =>
        let model := unpackCecCexModel enc.stats.totalAtomBits cexWs
        let atomsAssignment ← ReifyM.atomsAssignmentMap
        match reconstructValidatedCounterExampleCore bvExpr enc.varTable enc.atomBase model
            atomsAssignment with
        | .error err =>
          throwError m!"Tactic `bv_decide_qbe` internal error: {err}"
        | .ok (_, eqs) =>
          return .error eqs
      | _ => pure ()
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
            ctx.maxWorkBytes.toUInt64 probeFuel : IO SolveOutcome)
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
    -- Trusted ARiSCA miter certification routed exclusively through `LeanQbe.Attest.runExec`
    -- (`BvDecideQbe.AriscaRunExec` over `shippedAriscaWasmUnit`).
    if ctx.fuel > 0 then
      if let some runExecHook ← (getAriscaRunExecHook : IO _) then
        let ariscaRes ←
          withTraceNode `Meta.Tactic.sat
              (fun _ => return "Solving BVP1 miter via ARiSCA (runExec)") do
            runExecHook enc.words ctx.maxWorkBytes.toUInt64
        if let some (witness, workUsed, attempts) := ariscaRes then
          return .ok (witness, workUsed, attempts)
      else
        throwError "Tactic `bv_decide_qbe` (`arisca := true`) requires \
          `import BvDecideQbe.AriscaRunExec`"
  let outcome ←
    withTraceNode `Meta.Tactic.sat (fun _ => return "Solving BVP1 problem in-process") do
      (solveBVProgArrayWithStats enc.words initWork.toUInt64
        ctx.maxWorkBytes.toUInt64 ctx.fuel : IO SolveOutcome)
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
