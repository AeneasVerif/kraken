module

public import BvDecideQbe.JitRuntime
public import BvDecideQbe.JitSolvers
public import BvDecideQbe.Tactic
public import BvDecideQbe.FFI
public import BvDecideQbe.Encode
public import BvDecideQbe.Counterexample
public import BvDecideQbeTest.TestCommon
public import LeanQbe.T.Asm.JitImage
public import LeanQbe.T.Amd64.Asm.JitImage
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Driver
public import LeanQbe.T.Examples.LratBytes
public import LeanQbe.T.Examples.Kissat.Plain
public import LeanQbe.T.Examples.BvDecideBridge
meta import BvDecideQbe.JitRuntime
meta import BvDecideQbe.JitSolvers
meta import BvDecideQbe.Tactic
meta import BvDecideQbe.FFI
meta import BvDecideQbe.Encode
meta import BvDecideQbe.Counterexample
meta import BvDecideQbeTest.TestCommon
meta import LeanQbe.T.Asm.JitImage
meta import LeanQbe.T.Amd64.Asm.JitImage
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Examples.LratBytes
meta import LeanQbe.T.Examples.Kissat.Plain
meta import LeanQbe.T.Examples.BvDecideBridge

/-!
# Gate `G-J1` Live `#eval` JIT Runtime Tests (`BvDecideQbeTest.JitEvalTest`)

Exercises the header-free cached-RX JIT runtime live inside `#eval` (`precompileModules := true`):
1. Error handling (tampered digest, arch mismatch, empty text, missing entry, use-after-free).
2. Verified x86-64 kernel via `JitImage.ofAmd64`: CoW exclusivity, in-place reuse, and `< 1 us`
   cached call latency over `100,000` calls.
3. Live in-process `lratBytes` (`lrat_check_bytes`) assembly + execution (accept, reject,
   malformed DIMACS, tiny work buffer, input/work aliasing).
4. Live in-process `KissatPlain` (`kissat_solve_bytes`, 59 fns) assembly + differential checks
   against `solvePlainInterp` (UNSAT, SAT, `fuel = 0`).
5. `JitImage.toObj` / `JitImage.ofObj` -> `loadJitImageFromObj` roundtrip + RX cache hit stats.
-/

set_option autoImplicit false

public section

namespace BvDecideQbeTest.JitEvalTest

open Kraken.X64
open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Amd64 LeanQbe.T.Amd64.Asm
open LeanQbe.T.Examples.BvDecideBridge
open BvDecideQbe.JitRuntime BvDecideQbe.JitSolvers
open BvDecideQbeTest.TestCommon

private def expectOk {α : Type} (tag : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{tag}: unexpected error: {e}")

private def expectIOError {α : Type} (tag : String) (act : IO α) : IO Unit := do
  let ok ←
    try
      let _ ← act
      pure true
    catch _ =>
      pure false
  if ok then
    throw (IO.userError s!"{tag}: expected IO error, but succeeded")

private def putLeb (out : ByteArray) (n0 : Nat) : ByteArray := Id.run do
  let mut ba := out
  let mut n := n0
  repeat do
    let b0 : UInt8 := (n &&& 0x7f).toUInt8
    n := n >>> 7
    let b := if n != 0 then b0 ||| 0x80 else b0
    ba := ba.push b
    if n == 0 then break
  return ba

private def putLratLit (out : ByteArray) (lit : Int) : ByteArray :=
  if lit == 0 then
    out.push 0
  else
    let v : Nat := lit.natAbs
    let u : Nat := (v <<< 1) ||| (if lit < 0 then 1 else 0)
    putLeb out u

private def mkU64Buf (v : UInt64) (len : Nat := 8) : ByteArray := Id.run do
  let mut ba := ByteArray.mk (Array.replicate len 0)
  for i in [:8] do
    ba := ba.set! i ((v >>> (8 * i).toUInt64) &&& 0xff).toUInt8
  return ba

/-- Tiny verified x86-64 kernel: `add qword ptr [rdi], 1; ret`. -/
private def mkIncKernelImage : IO JitImage := do
  let memRdi := { base := some (.reg .rdi), idx := none, disp := .int64 0 }
  let dirs : List Directive := [
    .label "inc_u64",
    .instr (.regular .W64 .W64 (.add (.mem memRdi) (.imm (.int64 1)))),
    .instr (.regular .W64 .W64 .ret)
  ]
  expectOk "ofAmd64_inc_u64" (JitImage.ofAmd64 ["inc_u64"] dirs false)

/-- Test error handling, CoW exclusivity, in-place reuse, and `< 1 us` cached latency. -/
private def testKernelAndErrors : IO Unit := do
  let img ← mkIncKernelImage
  -- 1. Error paths
  expectIOError "tampered_digest" (loadJitImage { img with digest := img.digest ^^^ 1 })
  expectIOError "wrong_arch"
    (loadJitImage (JitImage.mkChecked .aarch64 img.text img.entries))
  expectIOError "empty_text"
    (loadJitImage (JitImage.mkChecked .x86_64 ByteArray.empty img.entries))
  withJitImage img fun h => do
    expectIOError "missing_sym" (h.resolve "no_such_symbol")
  let hFreed ← loadJitImage img
  hFreed.free
  assertTrue "freed handle reports not alive" (!(← hFreed.isAlive))
  expectIOError "resolve_after_free" (hFreed.resolve "inc_u64")

  -- 2. In-place exclusive mutation vs CoW shared buffer + cached latency
  let seed : UInt64 := (← IO.monoNanosNow).toUInt64 &&& 1
  let h ← loadJitImageCached img
  let ep ← h.resolve "inc_u64"
  let b0 := mkU64Buf (41 + seed) 8
  let p0 ← byteArrayPtr b0
  let b1 ← ep.call1Buf b0
  let p1 ← byteArrayPtr b1
  assertTrue "exclusive call1Buf mutates in-place" (p0 == p1)
  assertTrue "inc_u64 41 -> 42" (BvDecideQbe.JitSolvers.readU64LE b1 0 == 42 + seed)

  -- Shared buffer triggers CoW copy and preserves original
  let bShared := mkU64Buf (100 + seed) 8
  let bCopy ← ep.call1Buf bShared
  assertTrue "CoW copy incremented" (BvDecideQbe.JitSolvers.readU64LE bCopy 0 == 101 + seed)
  assertTrue "CoW original preserved" (BvDecideQbe.JitSolvers.readU64LE bShared 0 == 100 + seed)

  -- 3. Cached call latency microbenchmark (100,000 calls in precompiled native loop)
  let nCalls : Nat := 100000
  let bBench := mkU64Buf seed 8
  let pStart ← byteArrayPtr bBench
  let (b, dtNs) ← ep.benchCall1 bBench nCalls
  let pEnd ← byteArrayPtr b
  let nsPerCall := dtNs / nCalls
  assertTrue "100k cached calls exact count"
    (BvDecideQbe.JitSolvers.readU64LE b 0 == seed + nCalls.toUInt64)
  assertTrue "100k cached calls stayed in-place" (pStart == pEnd)
  assertTrue s!"cached call latency {nsPerCall} ns/call < 1000 ns" (nsPerCall < 1000)

  -- 4. ELF64 .o roundtrip + RX cache hit check
  let (_, hits0, _) ← jitCacheStats
  let h2 ← loadJitImageCached img
  let (_, hits1, _) ← jitCacheStats
  assertTrue "loadJitImageCached hit on identical image" (hits1 > hits0 && h2.base == h.base)
  let objBytes ← expectOk "toObj_inc" img.toObj
  let hObj ← loadJitImageFromObj objBytes
  try
    let epObj ← hObj.resolve "inc_u64"
    let bObj ← epObj.call1Buf (mkU64Buf (7 + seed) 8)
    assertTrue "ofObj loaded image executes" (BvDecideQbe.JitSolvers.readU64LE bObj 0 == 8 + seed)
  finally
    hObj.free
  IO.println s!"[JitEvalTest] kernel + errors + cache: PASS ({nsPerCall} ns/call cached)"

/-- Test live in-process `lratBytes` (`lrat_check_bytes`) inside `#eval`. -/
private def testLratEval : IO Unit := do
  let dirs ← expectOk "compile_lrat"
    (Driver.compileFns x64Isa x64LegalTarget LeanQbe.T.Examples.LratBytes.lratBytesModule.fns)
  let img ← expectOk "ofAmd64_lrat" (JitImage.ofAmd64 ["lrat_check_bytes"] dirs true)
  let lrat ← LratJit.load img true
  let cnf := "p cnf 1 2\n1 0\n-1 0\n".toUTF8
  -- Valid proof: add id=3 [1] [1], del [1], add id=4 [] [3, 2]
  let mut prfOk := ByteArray.empty
  prfOk := putLeb (prfOk.push 'a'.toNat.toUInt8) 6
  prfOk := (putLratLit prfOk 1).push 0
  prfOk := (putLeb prfOk 2).push 0
  prfOk := (putLeb (prfOk.push 'd'.toNat.toUInt8) 2).push 0
  prfOk := (putLeb (prfOk.push 'a'.toNat.toUInt8) 8).push 0
  prfOk := (putLeb (putLeb prfOk 6) 4).push 0
  let work := allocWorkBuf 4096
  let (ok1, work) ← lrat.check cnf prfOk work
  assertTrue "lrat valid proof accepted" ok1
  -- Invalid proof: add id=3 [] [1] (not a conflict)
  let prfBad := ByteArray.mk #['a'.toNat.toUInt8, 6, 0, 2, 0]
  let (ok2, work) ← lrat.check cnf prfBad work
  assertTrue "lrat invalid proof rejected" (!ok2)
  -- Empty proof rejected
  let (ok3, work) ← lrat.check cnf ByteArray.empty work
  assertTrue "lrat empty proof rejected" (!ok3)
  -- Tiny workspace (< 128B) cleanly returns false
  let (ok4, _) ← lrat.check cnf prfOk (allocWorkBuf 64)
  assertTrue "lrat work=64 returns false" (!ok4)
  -- Aliasing safety: pass `cnf` as both `cnf` and `work`
  let cnfCopy := ByteArray.mk cnf.data
  let (ok5, _) ← lrat.check cnf prfOk cnf
  assertTrue "lrat aliased small cnf returns false" (!ok5)
  assertTrue "lrat aliased cnf input preserved verbatim" (cnf == cnfCopy)
  -- Verify `work` reuse stayed valid
  let (ok6, _) ← lrat.check cnf prfOk work
  assertTrue "lrat reused work still accepts valid proof" ok6
  IO.println s!"[JitEvalTest] lratBytes ({img.text.size}B .text): PASS"

/-- Test live in-process `KissatPlain` (`kissat_solve_bytes`, 59 fns) inside `#eval`. -/
private def testKissatPlainEval : IO Unit := do
  let dirs ← expectOk "compile_plain"
    (Driver.compileFns x64Isa x64LegalTarget LeanQbe.T.Examples.Kissat.Plain.plainModule.fns)
  let img ← expectOk "ofAmd64_plain" (JitImage.ofAmd64 ["kissat_solve_bytes"] dirs true)
  let solver ← KissatPlainJit.load img true
  let cnfUnsat := "p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n".toUTF8
  let cnfSat := "p cnf 3 3\n1 2 0\n-1 3 0\n-2 3 0\n".toUTF8
  let work := allocWorkBuf 65536
  let (rU, work) ← solver.solve cnfUnsat work 500000
  let interpU := solvePlainInterp cnfUnsat 500000
  assertTrue s!"KissatPlain UNSAT ({repr rU} vs interp {interpU})" (rU == .unsat && interpU == 20)
  let (rS, work) ← solver.solve cnfSat work 500000
  let interpS := solvePlainInterp cnfSat 500000
  assertTrue s!"KissatPlain SAT ({repr rS} vs interp {interpS})" (rS == .sat && interpS == 10)
  let (r0, _) ← solver.solve cnfUnsat work 0
  assertTrue "KissatPlain fuel=0 returns unknown" (r0 == .unknown)
  IO.println s!"[JitEvalTest] KissatPlain ({img.text.size}B .text): PASS"

/-- Real BitVec theorem proved by `bv_decide_qbe` under `.jit` via
`config := { backend := .jit }`. -/
theorem thm_tactic_jit_cfg (x y z : BitVec 32) :
    (((x &&& y) ||| (x &&& ~~~y)) ^^^ z) = (x ^^^ z) := by
  bv_decide_qbe (config := { backend := .jit })

set_option bv_decide_qbe.backend "jit" in
/-- Real BitVec theorem proved by `bv_decide_qbe` via `set_option bv_decide_qbe.backend "jit"`. -/
theorem thm_tactic_jit_opt (x y : BitVec 64) :
    ((x ^^^ y) + ((x &&& y) <<< 1#64)) = (x + y) := by
  bv_decide_qbe

/-- Reference theorem proved by `bv_decide_qbe` under default `.aot` backend. -/
theorem thm_tactic_aot_ref (x y z : BitVec 32) :
    (((x &&& y) ||| (x &&& ~~~y)) ^^^ z) = (x ^^^ z) := by
  bv_decide_qbe (config := { backend := .aot })

/-- Verify `BvDecideQbe.solveBVProg` with `.jit` agrees 100% with `.aot` (UNSAT + SAT model). -/
private def testBackendParityEval : IO Unit := do
  let c0 ← BvDecideQbe.jitBackendCallCount
  let x8 : Std.Tactic.BVDecide.BVExpr 8 := .var 0
  let y8 : Std.Tactic.BVDecide.BVExpr 8 := .var 1
  let bvUnsat : Std.Tactic.BVDecide.BVLogicalExpr :=
    .not (.literal (.bin (.un .not (.bin x8 .and y8)) .eq
      (.bin (.un .not x8) .or (.un .not y8))))
  let bvSat : Std.Tactic.BVDecide.BVLogicalExpr :=
    .literal (.bin (.bin x8 .add (.const 1#8)) .eq (.const 0#8))
  let some encU := BvDecideQbe.encode bvUnsat
    | throw (IO.userError "encode bvUnsat failed")
  let some encS := BvDecideQbe.encode bvSat
    | throw (IO.userError "encode bvSat failed")
  let aotU ← BvDecideQbe.solveBVProg encU.words (BvDecideQbe.estimateWorkSize encU.stats)
    BvDecideQbe.defaultMaxWorkBytes 500000 .aot
  let jitU ← BvDecideQbe.solveBVProg encU.words (BvDecideQbe.estimateWorkSize encU.stats)
    BvDecideQbe.defaultMaxWorkBytes 500000 .jit
  assertTrue "backend parity UNSAT AOT == JIT"
    ((aotU matches .unsat _) && (jitU matches .unsat _))
  let aotS ← BvDecideQbe.solveBVProg encS.words (BvDecideQbe.estimateWorkSize encS.stats)
    BvDecideQbe.defaultMaxWorkBytes 500000 .aot
  let jitS ← BvDecideQbe.solveBVProg encS.words (BvDecideQbe.estimateWorkSize encS.stats)
    BvDecideQbe.defaultMaxWorkBytes 500000 .jit
  match aotS, jitS with
  | .sat mA, .sat mJ =>
    assertTrue "backend parity SAT model byte-identical" (mA == mJ)
    assertTrue "backend parity SAT model valid" (BvDecideQbe.decodeAndValidate bvSat encS mJ).isSome
  | _, _ =>
    throw (IO.userError "backend parity SAT mismatch between AOT and JIT")
  let c1 ← BvDecideQbe.jitBackendCallCount
  assertTrue s!"jitBackendCallCount incremented ({c0} -> {c1})" (c1 >= c0 + 2)
  IO.println s!"[JitEvalTest] SolverBackend (.jit vs .aot) + tactic goals: PASS (jitCalls={c1})"

def runEvalTests : IO Unit := do
  BvDecideQbe.selfTestJitObjSecurity
  testKernelAndErrors
  testLratEval
  testKissatPlainEval
  testBackendParityEval
  IO.println "JitEvalTest (#eval): ALL PASSED"

#eval runEvalTests

end BvDecideQbeTest.JitEvalTest

def main : IO Unit := BvDecideQbeTest.JitEvalTest.runEvalTests
