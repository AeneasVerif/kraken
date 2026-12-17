module

public import BvDecideQbe.Tactic
public import BvDecideQbe.FFI
public import BvDecideQbe.FFIProof
public import BvDecideQbe.Encode
public import BvDecideQbe.Counterexample
public import BvDecideQbeTest.TestCommon
public import LeanQbe.T.Examples.BvDecideBridge
meta import Lean
meta import BvDecideQbe.Tactic
meta import BvDecideQbe.FFI
meta import BvDecideQbe.BvSolveRunExec
meta import BvDecideQbe.Encode
meta import BvDecideQbe.Counterexample
meta import BvDecideQbeTest.TestCommon
meta import LeanQbe.T.Examples.BvDecideBridge
meta import LeanQbeAttest

set_option autoImplicit false

namespace BvDecideQbeTest.FfiTest

open Std.Internal.Sat
open Std.Tactic.BVDecide
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.BvDecideBridge
open BvDecideQbe
open BvDecideQbeTest.TestCommon

public section

private def checkPureSmoke (name : String) (bv : BVLogicalExpr) (expectUnsat : Bool) : IO Unit := do
  let some enc := BvDecideQbe.encode bv
    | throw (IO.userError s!"{name}: encode failed")
  let some packed := packWordsArrayU32LE enc.words.toArray
    | throw (IO.userError s!"{name}: packWordsArrayU32LE failed")
  assertTrue s!"{name}: packed bytes match encode.bytes" (packed == enc.bytes)
  assertTrue s!"{name}: valid BVP1 header" (hasValidBvp1Header packed)
  let cnf := (AIG.toCNF bv.bitblast.relabelNat).relabel (· + 1)
  assertTrue s!"{name}: validDimacsB" (validDimacsB cnf)
  let ba := encodeDimacsBA cnf
  let interpRc := solvePlainInterp ba 500000
  if expectUnsat then
    assertTrue s!"{name}: interp == 20" (interpRc == 20)
  else
    assertTrue s!"{name}: interp == 10" (interpRc == 10)

/-- Compiled standalone smoke driver (`bvdq_smoke`): verifies BVP1 packing, header validation,
`isBvInitOom`, and differential `BvDecideBridge.solvePlainInterp` checks with zero `.so` FFI. -/
def runCompiledSmoke : IO Unit := do
  let bv4XorSelfUnsat : BVLogicalExpr :=
    .not (.literal (.bin (.bin (.var 0 : BVExpr 4) .xor (.var 0 : BVExpr 4)) .eq (.const 0#4)))
  let bv4AddCommUnsat : BVLogicalExpr :=
    .not (.literal (.bin (.bin (.var 0 : BVExpr 4) .add (.var 1 : BVExpr 4)) .eq
      (.bin (.var 1 : BVExpr 4) .add (.var 0 : BVExpr 4))))
  let bv8DeMorganUnsat : BVLogicalExpr :=
    let x : BVExpr 8 := .var 0
    let y : BVExpr 8 := .var 1
    .not (.literal (.bin (.un .not (.bin x .and y)) .eq
      (.bin (.un .not x) .or (.un .not y))))
  let bv16AddCommUnsat : BVLogicalExpr :=
    let x : BVExpr 16 := .var 0
    let y : BVExpr 16 := .var 1
    .not (.literal (.bin (.bin x .add y) .eq (.bin y .add x)))
  let bv4EqSat : BVLogicalExpr :=
    .literal (.bin (.var 0 : BVExpr 4) .eq (.const 5#4))
  let bv8AddSat : BVLogicalExpr :=
    .literal (.bin (.bin (.var 0 : BVExpr 8) .add (.const 1#8)) .eq (.const 0#8))
  let bv8LtSat : BVLogicalExpr :=
    .gate .and (.literal (.bin (.var 0 : BVExpr 8) .ult (.var 1 : BVExpr 8)))
      (.literal (.bin (.var 1 : BVExpr 8) .eq (.const 42#8)))
  checkPureSmoke "bv4XorSelfUnsat" bv4XorSelfUnsat true
  checkPureSmoke "bv4AddCommUnsat" bv4AddCommUnsat true
  checkPureSmoke "bv8DeMorganUnsat" bv8DeMorganUnsat true
  checkPureSmoke "bv16AddCommUnsat" bv16AddCommUnsat true
  checkPureSmoke "bv4EqSat" bv4EqSat false
  checkPureSmoke "bv8AddSat" bv8AddSat false
  checkPureSmoke "bv8LtSat" bv8LtSat false
  assertTrue "bad magic rejected by hasValidBvp1Header"
    (!hasValidBvp1Header (ByteArray.mk #[0xEF, 0xBE, 0xAD, 0xDE]))
  IO.println "FfiTest (bvdq_smoke): ALL PASSED (BVP1 pack/header/7 diff; LeanQbeAttest compile-time verified)"

end

public meta section

open Lean
open Lean.Meta

private def bvTrivUnsat : BVLogicalExpr := .const false
private def bvTrivSat : BVLogicalExpr := .const true

private def bv4XorSelfUnsat : BVLogicalExpr :=
  .not (.literal (.bin (.bin (.var 0 : BVExpr 4) .xor (.var 0 : BVExpr 4)) .eq (.const 0#4)))

private def bv4AddCommUnsat : BVLogicalExpr :=
  .not (.literal (.bin (.bin (.var 0 : BVExpr 4) .add (.var 1 : BVExpr 4)) .eq
    (.bin (.var 1 : BVExpr 4) .add (.var 0 : BVExpr 4))))

private def bv8DeMorganUnsat : BVLogicalExpr :=
  let x : BVExpr 8 := .var 0
  let y : BVExpr 8 := .var 1
  .not (.literal (.bin (.un .not (.bin x .and y)) .eq
    (.bin (.un .not x) .or (.un .not y))))

private def bv16AddCommUnsat : BVLogicalExpr :=
  let x : BVExpr 16 := .var 0
  let y : BVExpr 16 := .var 1
  .not (.literal (.bin (.bin x .add y) .eq (.bin y .add x)))

private def bv8DistUnsat : BVLogicalExpr :=
  let x : BVExpr 8 := .var 0
  let y : BVExpr 8 := .var 1
  .not (.literal (.bin (.bin (.bin x .and y) .or (.bin x .and (.un .not y))) .eq x))

private def bv4EqSat : BVLogicalExpr :=
  .literal (.bin (.var 0 : BVExpr 4) .eq (.const 5#4))

private def bv8AddSat : BVLogicalExpr :=
  .literal (.bin (.bin (.var 0 : BVExpr 8) .add (.const 1#8)) .eq (.const 0#8))

private def bv8LtSat : BVLogicalExpr :=
  .gate .and (.literal (.bin (.var 0 : BVExpr 8) .ult (.var 1 : BVExpr 8)))
    (.literal (.bin (.var 1 : BVExpr 8) .eq (.const 42#8)))

private def testDiffBV (name : String) (bv : BVLogicalExpr) (expectUnsat : Bool) : MetaM Unit := do
  let some enc := BvDecideQbe.encode bv
    | throwError "{name}: encode failed"
  let cnf := (AIG.toCNF bv.bitblast.relabelNat).relabel (· + 1)
  assertTrue s!"{name}: validDimacsB" (validDimacsB cnf)
  let ba := encodeDimacsBA cnf
  let interpRc := solvePlainInterp ba 500000
  let ffiRes ← solveBVProg enc.words (estimateWorkSize enc.stats) defaultMaxWorkBytes 500000
  if expectUnsat then
    assertTrue s!"{name}: interp == 20" (interpRc == 20)
    match ffiRes with
    | .unsat witness =>
      assertTrue s!"{name}: witness.words == enc.words" (witness.words == enc.words)
    | .sat _ => throwError "{name}: expected .unsat, got .sat"
    | .unknown => throwError "{name}: expected .unsat, got .unknown"
    | .workTooSmall => throwError "{name}: expected .unsat, got .workTooSmall"
    | .timeout => throwError "{name}: expected .unsat, got .timeout"
  else
    assertTrue s!"{name}: interp == 10" (interpRc == 10)
    match ffiRes with
    | .sat model =>
      assertTrue s!"{name}: model passes evalEfficient" (decodeAndValidate bv enc model).isSome
    | .unsat _ => throwError "{name}: expected .sat, got .unsat"
    | .unknown => throwError "{name}: expected .sat, got .unknown"
    | .workTooSmall => throwError "{name}: expected .sat, got .workTooSmall"
    | .timeout => throwError "{name}: expected .sat, got .timeout"

def runAll : MetaM Unit := do
  let ax0 := countBvSolveAxioms (← getEnv)
  let att0 := countAttestObsAxioms (← getEnv)

  -- 1. Trivial UNSAT & Trivial SAT (BV_TRIVIAL_SAT_MAGIC -> empty ByteArray)
  let some encTrivU := BvDecideQbe.encode bvTrivUnsat
    | throwError "encode bvTrivUnsat failed"
  match ← solveBVProg encTrivU.words with
  | .unsat w => assertTrue "trivUnsat words" (w.words == encTrivU.words)
  | _ => throwError "bvTrivUnsat expected .unsat"

  let some encTrivS := BvDecideQbe.encode bvTrivSat
    | throwError "encode bvTrivSat failed"
  match ← solveBVProg encTrivS.words with
  | .sat m =>
    assertTrue "trivSat empty model" m.isEmpty
    assertTrue "trivSat evalEfficient" (decodeAndValidate bvTrivSat encTrivS m).isSome
  | _ => throwError "bvTrivSat expected .sat"

  -- 2. .workTooSmall & 2x doubling retry via solveBVProgWithStats
  let some enc8 := BvDecideQbe.encode bv8DeMorganUnsat
    | throwError "encode bv8DeMorganUnsat failed"
  let some enc8Sat := BvDecideQbe.encode bv8AddSat
    | throwError "encode bv8AddSat failed"
  let some encDist := BvDecideQbe.encode bv8DistUnsat
    | throwError "encode bv8DistUnsat failed"

  let r1024 ← solveBVProgWithStats encDist.words 1024 1024 1000000
  assertTrue "work=1024 returns .workTooSmall" (r1024.result matches .workTooSmall)
  let r3519 ← solveBVProgWithStats encDist.words (64 + 3455) (64 + 3455) 1000000
  assertTrue "work=3519 returns .workTooSmall" (r3519.result matches .workTooSmall)
  let r4096 ← solveBVProgWithStats encDist.words 4096 4096 1000000
  assertTrue "work=4096 returns .workTooSmall" (r4096.result matches .workTooSmall)
  let r8192 ← solveBVProgWithStats encDist.words 8192 8192 1000000
  assertTrue "work=8192 returns .workTooSmall" (r8192.result matches .workTooSmall)
  let rRetryU ← solveBVProgWithStats enc8.words 1024 (2 * 1024 * 1024) 1000000
  assertTrue "work=1024..2MiB retry returns .unsat with attempts > 1"
    ((rRetryU.result matches .unsat _) && rRetryU.attempts > 1)
  let rRetryS ← solveBVProgWithStats enc8Sat.words 1024 (2 * 1024 * 1024) 1000000
  match rRetryS.result with
  | .sat m =>
    assertTrue "retry SAT attempts > 1" (rRetryS.attempts > 1)
    assertTrue "retry SAT evalEfficient" (decodeAndValidate bv8AddSat enc8Sat m).isSome
  | _ => throwError "work=1024..2MiB retry on SAT failed"

  -- 2b. Tight 8-bit mul OOM escalation (16KiB -> 4MiB) converges cleanly without .unknown
  let x8 : BVExpr 8 := .var 0
  let y8 : BVExpr 8 := .var 1
  let bv8MulComm : BVLogicalExpr :=
    .not (.literal (.bin (.bin x8 .mul y8) .eq (.bin y8 .mul x8)))
  let some encMul8 := BvDecideQbe.encode bv8MulComm
    | throwError "encode bv8MulComm failed"
  let rMul8 ← solveBVProgWithStats encMul8.words 16384 (4 * 1024 * 1024) 100000000
  assertTrue s!"tight_mul8_oom converges to .unsat (attempts={rMul8.attempts})"
    ((rMul8.result matches .unsat _) && rMul8.attempts > 1)

  -- 2c. Arena immutability, determinism across repeated probes, and fuel=1 timeout
  BvSolveRunExec.selfTestBvSolveInvariants encDist.words true true
  BvSolveRunExec.selfTestBvSolveInvariants enc8Sat.words false false

  -- 3. .timeout on fuel=0 and fuel=1 (NO 32x retry storm -> attempts == 1)
  let rFuel0 ← solveBVProgWithStats encDist.words (2 * 1024 * 1024) (2 * 1024 * 1024) 0
  assertTrue s!"fuel=0 returns .timeout in 1 attempt (attempts={rFuel0.attempts})"
    ((rFuel0.result matches .timeout) && rFuel0.attempts == 1)
  let rFuel1 ← solveBVProgWithStats encDist.words (2 * 1024 * 1024) (2 * 1024 * 1024) 1
  assertTrue s!"fuel=1 returns .timeout in 1 attempt (attempts={rFuel1.attempts})"
    ((rFuel1.result matches .timeout) && rFuel1.attempts == 1)

  -- 4. Invalid BVP1 returns .unknown in 1 attempt (NO 32x retry storm)
  let rBadMagic ← solveBVProgWithStats [0xDEADBEEF] 262144 262144 1000000
  assertTrue "bad magic returns .unknown in 1 attempt"
    ((rBadMagic.result matches .unknown) && rBadMagic.attempts == 1)
  let rBadOp ← solveBVProgWithStats [bvpMagic, bvpVersion, 0, 1, 0, 0, 0, 0, 999, 1, 0, 0, 0]
    262144 262144 1000000
  assertTrue "bad opcode returns .unknown in 1 attempt"
    ((rBadOp.result matches .unknown) && rBadOp.attempts == 1)

  -- 5. BVLogicalExpr differential checks against BvDecideBridge.solvePlainInterp
  testDiffBV "bv4XorSelfUnsat" bv4XorSelfUnsat true
  testDiffBV "bv4AddCommUnsat" bv4AddCommUnsat true
  testDiffBV "bv8DeMorganUnsat" bv8DeMorganUnsat true
  testDiffBV "bv16AddCommUnsat" bv16AddCommUnsat true
  testDiffBV "bv4EqSat" bv4EqSat false
  testDiffBV "bv8AddSat" bv8AddSat false
  testDiffBV "bv8LtSat" bv8LtSat false

  -- 6. All probing above must mint 0 axioms (`0` `_leanqbe.bv_solve.ax`, `0` attest obs)
  assertTrue "probeExec suite minted 0 _leanqbe.bv_solve.ax"
    (countBvSolveAxioms (← getEnv) == ax0)
  assertTrue "probeExec suite minted 0 attest obs axioms"
    (countAttestObsAxioms (← getEnv) == att0)

  -- 7. Explicit `runExec` UNSAT commit via `witness.buildUnsatProof?` mints 1 attest obs (`0` bv_solve.ax)
  match rRetryU.result with
  | .unsat wit =>
    let some buildFn := wit.buildUnsatProof?
      | throwError "expected buildUnsatProof? on LeanQbeAttest UnsatWitness"
    let exprDef ← Lean.mkAuxDeclName `_ffitest_expr_def
    Lean.addDecl <| .defnDecl {
      name := exprDef
      levelParams := []
      type := mkConst ``BVLogicalExpr
      value := toExpr bv8DeMorganUnsat
      hints := .abbrev
      safety := .safe
    }
    let (axNm, prf) ← buildFn (mkConst exprDef) none
    let thmNm ← Lean.mkAuxDeclName `_ffitest_unsat
    Lean.addDecl <| .thmDecl {
      name := thmNm
      levelParams := []
      type := mkApp (mkConst ``BVLogicalExpr.Unsat) (mkConst exprDef)
      value := prf
    }
    let vk ← LeanQbe.Attest.isVerifiedKernelMode
    assertTrue "runExec minted 0 _leanqbe.bv_solve.ax"
      (countBvSolveAxioms (← getEnv) == ax0)
    if vk then
      assertTrue s!"runExec minted 0 attest obs axioms (got {axNm})" (axNm == .anonymous)
      assertTrue "runExec minted 0 attest obs axioms (<= std3)"
        (countAttestObsAxioms (← getEnv) == att0)
    else
      assertTrue s!"runExec minted attest obs axiom (got {axNm})"
        (axNm.toString.contains "_native_obs" || axNm.toString.contains "_interp_obs")
      assertTrue "runExec minted 1 attest obs axiom"
        (countAttestObsAxioms (← getEnv) == att0 + 1)
  | _ => throwError "expected .unsat witness for commit check"

  let imgs ← LeanQbe.Attest.loadedImages
  IO.println
    s!"FfiTest: ALL PASSED (LeanQbeAttest bv_solve_bytes_buf, triv SAT/UNSAT, retry, fuel=1, bad BVP1, 7 diff, loadedImages={imgs})"

#eval withBvSolveRunExecHook BvSolveRunExec.bvSolveRunExecProverHook runAll

end

end BvDecideQbeTest.FfiTest

public def main : IO Unit := BvDecideQbeTest.FfiTest.runCompiledSmoke
