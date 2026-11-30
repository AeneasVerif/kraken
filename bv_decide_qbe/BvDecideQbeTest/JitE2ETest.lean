module

public import BvDecideQbe.JitRuntime
public import BvDecideQbe.JitSolvers
public import BvDecideQbe.FFI
public import BvDecideQbe.Encode
public import BvDecideQbe.Counterexample
public import BvDecideQbeTest.TestCommon
public import BvDecideQbeTest.JitLimbsTest
public import LeanQbe.T.Main
public import LeanQbe.T.Driver
public import LeanQbe.T.Asm.JitImage
public import LeanQbe.T.Amd64.Asm.JitImage
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.LratBytes
public import LeanQbe.T.Examples.Kissat.Plain
public import LeanQbe.T.Examples.Kissat.Src.Full
public import LeanQbe.T.Examples.Kissat.Build.Inl.Full
public import LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData
public import LeanQbe.T.Examples.BvDecideBridge

/-!
# Gate `G-J1` Full End-to-End JIT Execution & Differential Suite (`jit_e2e_test`)

Compiles, assembles (via verified `Amd64.Asm.JitImage.ofAmd64`, ZERO `as`/ZERO `cc`/ZERO linker),
maps W^X RX, and executes all four verified solver stacks live in-process:
1. `lratBytes` (`lrat_check_bytes`, 6 fns)
2. `KissatPlain` (`kissat_solve_bytes`, 59 fns)
3. `KissatFidelity` (`kissat_solve_bytes`, 418 fns, ~368 KB `.text`)
4. `bv_solve` (`bv_solve_bytes`, 482 fns, ~391 KB `.text`)

Also verifies:
- Differential parity against AOT `BvDecideQbe.FFI.solveBVProgWithStats` and `solvePlainInterp`.
- Cached call latency (`< 1 us` on tiny & 4 MiB exclusive calls) vs uncached `mmap+call+munmap`.
- Optional `--wx-deny-check` mode verifying graceful IO error under `MemoryDenyWriteExecute=yes`.
-/

set_option autoImplicit false

public section

namespace BvDecideQbeTest.JitE2ETest

open Std.Sat
open Std.Tactic.BVDecide
open Kraken.X64
open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Amd64 LeanQbe.T.Amd64.Asm
open LeanQbe.T.Examples.BvDecideBridge
open BvDecideQbe BvDecideQbe.JitRuntime BvDecideQbe.JitSolvers
open BvDecideQbeTest.TestCommon

private def expectOk {α : Type} (tag : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{tag}: unexpected error: {e}")

private def fmtHex64 (u : UInt64) : String :=
  String.ofList (Nat.toDigits 16 u.toNat)

private def fmtMs (ns : Nat) : String :=
  let us := ns / 1000
  let frac := us % 1000
  let pad := if frac < 10 then "00" else if frac < 100 then "0" else ""
  s!"{us / 1000}.{pad}{frac} ms"

private def timeIO {α : Type} (act : IO α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← act
  let t1 ← IO.monoNanosNow
  return (r, t1 - t0)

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

@[noinline] private def allocU64BufIO (v : UInt64) (len : Nat) : IO ByteArray :=
  return mkU64Buf v len

/-- Generate Pigeonhole Principle CNF PHP(pigeons, holes) in DIMACS ASCII. -/
private def mkPhpDimacs (pigeons holes : Nat) : ByteArray := Id.run do
  let nVars := pigeons * holes
  let varOf (p h : Nat) : Nat := p * holes + h + 1
  let mut clauses : Array String := #[]
  for p in [:pigeons] do
    let mut s := ""
    for h in [:holes] do
      s := s ++ s!"{varOf p h} "
    clauses := clauses.push (s ++ "0\n")
  for h in [:holes] do
    for p1 in [:pigeons] do
      for p2 in [p1 + 1 : pigeons] do
        clauses := clauses.push s!"-{varOf p1 h} -{varOf p2 h} 0\n"
  let header := s!"p cnf {nVars} {clauses.size}\n"
  let body := clauses.foldl (· ++ ·) ""
  return (header ++ body).toUTF8

/-- Verified tiny kernel `add qword ptr [rdi], 1; ret` via `JitImage.ofAmd64`. -/
private def mkIncKernelImage : IO JitImage := do
  let memRdi := { base := some (.reg .rdi), idx := none, disp := .int64 0 }
  let dirs : List Directive := [
    .label "inc_u64",
    .instr (.regular .W64 .W64 (.add (.mem memRdi) (.imm (.int64 1)))),
    .instr (.regular .W64 .W64 .ret)
  ]
  expectOk "ofAmd64_inc_u64" (JitImage.ofAmd64 ["inc_u64"] dirs false)

/-- Mode `--wx-deny-check`: verify `loadJitImage` fails gracefully with IO error (no trap). -/
private def runWxDenyCheck : IO Unit := do
  let img ← mkIncKernelImage
  let denied ←
    try
      let h ← loadJitImage img
      h.free
      pure false
    catch e =>
      IO.println s!"[wx-deny-check] graceful IO error as expected: {e}"
      pure true
  assertTrue "loadJitImage must return graceful IO error under MemoryDenyWriteExecute" denied

/-! ## 1. Cached vs Uncached Latency & 4 MiB Exclusivity Benchmarks -/

private def runLatencyBenchmarks : IO Unit := do
  let img ← mkIncKernelImage
  let seed : UInt64 := (← IO.monoNanosNow).toUInt64 &&& 1
  let (ep, key) ← resolveCachedEntry img "inc_u64"
  assertTrue "cache key matches digest & size"
    (key.digest == img.digest && key.codeSize == img.text.size && key.entryOff == 0)

  -- 1a. 100,000 cached calls (8 B exclusive)
  let nCached : Nat := 100000
  let b0 ← allocU64BufIO seed 8
  let p0 ← byteArrayPtr b0
  let ((bEnd, samePtr), dtCached) ← timeIO do
    let mut b := b0
    for _ in [:nCached] do
      b ← ep.call1Buf b
    let p1 ← byteArrayPtr b
    return (b, p0 == p1)
  let nsCached := dtCached / nCached
  assertTrue "100k cached count exact"
    (BvDecideQbe.JitSolvers.readU64LE bEnd 0 == seed + nCached.toUInt64)
  assertTrue "100k cached stayed in-place" samePtr
  assertTrue s!"cached latency {nsCached} ns/call < 1000 ns" (nsCached < 1000)

  -- 1b. 10,000 uncached load+call+free (8 B)
  let nUncached : Nat := 10000
  let bU0 ← allocU64BufIO seed 8
  let (bUEnd, dtUncached) ← timeIO do
    let mut b := bU0
    for _ in [:nUncached] do
      b ← withJitImage img fun h => do
        let e ← h.resolve "inc_u64"
        e.call1Buf b
    return b
  let nsUncached := dtUncached / nUncached
  assertTrue "10k uncached count exact"
    (BvDecideQbe.JitSolvers.readU64LE bUEnd 0 == seed + nUncached.toUInt64)

  -- 1c. 4 MiB exclusive cached calls (50 iterations)
  let sz4M : Nat := 4 * 1024 * 1024
  let n4M : Nat := 50
  let b4Init ← allocU64BufIO seed sz4M
  let p4Init ← byteArrayPtr b4Init
  let ((b4End, same4), dt4M) ← timeIO do
    let mut b := b4Init
    for _ in [:n4M] do
      b ← ep.call1Buf b
    let p4End ← byteArrayPtr b
    return (b, p4Init == p4End)
  let ns4M := dt4M / n4M
  assertTrue "4MiB cached count exact"
    (BvDecideQbe.JitSolvers.readU64LE b4End 0 == seed + n4M.toUInt64)
  assertTrue "4MiB cached stayed in-place" same4
  assertTrue s!"4MiB cached latency {ns4M} ns/call < 1000 ns" (ns4M < 1000)

  IO.println (s!"[bench] cached 8B ({nCached}x): {fmtMs dtCached} ({nsCached} ns/call) | " ++
    s!"uncached ({nUncached}x): {fmtMs dtUncached} ({nsUncached} ns/call) | " ++
    s!"cached 4MiB ({n4M}x): {ns4M} ns/call, in_place={same4}")

/-! ## 2. `lratBytes` (`lrat_check_bytes`) End-to-End JIT Suite -/

private def runLratSuite : IO Unit := do
  let ((img, lrat), dtBuild) ← timeIO do
    let dirs ← expectOk "compile_lrat"
      (Driver.compileFns x64Isa x64LegalTarget LeanQbe.T.Examples.LratBytes.lratBytesModule.fns)
    let img ← expectOk "ofAmd64_lrat" (JitImage.ofAmd64 ["lrat_check_bytes"] dirs true)
    let lrat ← LratJit.load img true
    return (img, lrat)

  let cnf1 := "p cnf 1 2\n1 0\n-1 0\n".toUTF8
  let mut prfNvOk := ByteArray.empty
  prfNvOk := putLeb (prfNvOk.push 'a'.toNat.toUInt8) 6
  prfNvOk := (putLratLit prfNvOk 1).push 0
  prfNvOk := (putLeb prfNvOk 2).push 0
  prfNvOk := (putLeb (prfNvOk.push 'd'.toNat.toUInt8) 2).push 0
  prfNvOk := (putLeb (prfNvOk.push 'a'.toNat.toUInt8) 8).push 0
  prfNvOk := (putLeb (putLeb prfNvOk 6) 4).push 0

  let mut work := allocWorkBuf 4096
  let (r1, w1) ← lrat.check cnf1 prfNvOk work
  work := w1
  assertTrue "lrat nv_accept -> true" r1

  let prfNvBad := ByteArray.mk #['a'.toNat.toUInt8, 6, 0, 2, 0]
  let (r2, w2) ← lrat.check cnf1 prfNvBad work
  work := w2
  assertTrue "lrat nv_reject -> false" (!r2)

  -- 2-variable 4-clause UNSAT with comments + CRLF
  let cnf2 := ("c leading comment\r\n  p \t cnf  2   4 \r\n" ++
    "1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\nc trailing").toUTF8
  let mut prf2 := ByteArray.empty
  prf2 := putLeb (prf2.push 'a'.toNat.toUInt8) 10
  prf2 := (putLratLit prf2 2).push 0
  prf2 := (putLeb (putLeb prf2 2) 4).push 0
  prf2 := (putLeb (putLeb (prf2.push 'd'.toNat.toUInt8) 2) 4).push 0
  prf2 := putLeb (prf2.push 'a'.toNat.toUInt8) 12
  prf2 := (putLratLit prf2 (-2)).push 0
  prf2 := (putLeb (putLeb prf2 6) 8).push 0
  prf2 := putLeb (prf2.push 'a'.toNat.toUInt8) 14
  prf2 := (putLeb (putLeb (prf2.push 0) 10) 12).push 0
  let (r3, w3) ← lrat.check cnf2 prf2 work
  work := w3
  assertTrue "lrat 2var_unsat_comments -> true" r3

  -- Tautology step followed by empty clause
  let mut prfTaut := ByteArray.empty
  prfTaut := putLeb (prfTaut.push 'a'.toNat.toUInt8) 6
  prfTaut := ((putLratLit (putLratLit prfTaut 1) (-1)).push 0).push 0
  prfTaut := putLeb (prfTaut.push 'a'.toNat.toUInt8) 8
  prfTaut := (putLeb (putLeb (prfTaut.push 0) 2) 4).push 0
  let (r4, w4) ← lrat.check cnf1 prfTaut work
  work := w4
  assertTrue "lrat tautology_step -> true" r4

  -- Too-small workspaces must cleanly return false
  for wsz in [0, 64, 127, 128, 160] do
    let (rSmall, _) ← lrat.check cnf2 prf2 (allocWorkBuf wsz.toUSize)
    assertTrue s!"lrat work={wsz} -> false" (!rSmall)

  -- Malformed DIMACS cases -> false
  let prfDummy := ByteArray.mk #['a'.toNat.toUInt8, 4, 0, 2, 0]
  for bad in ["", "p cnf 1\n", "p cnf 1 1\n-0 0\n", "p cnf 1 1\n2 0\n",
      "p cnf 1 2\n1 0\n", "p cnf 1 1\n1 0\n-1 0\n"] do
    let (rb, wb) ← lrat.check bad.toUTF8 prfDummy work
    work := wb
    assertTrue s!"lrat malformed dimacs '{bad}' -> false" (!rb)

  -- Malformed binary LRAT cases -> false
  let badPrfs : List (String × ByteArray) := [
    ("empty", ByteArray.empty),
    ("bad_tag", ByteArray.mk #['x'.toNat.toUInt8, 6, 0, 2, 4, 0]),
    ("odd_id", ByteArray.mk #['a'.toNat.toUInt8, 7, 0, 2, 4, 0]),
    ("id_le_nc", ByteArray.mk #['a'.toNat.toUInt8, 4, 0, 2, 4, 0]),
    ("neg_zero_lit", ByteArray.mk #['a'.toNat.toUInt8, 6, 1, 0, 2, 4, 0]),
    ("oob_var", ByteArray.mk #['a'.toNat.toUInt8, 6, 4, 0, 2, 4, 0]),
    ("use_deleted", ByteArray.mk #['d'.toNat.toUInt8, 2, 0, 'a'.toNat.toUInt8, 6, 0, 2, 4, 0]),
    ("double_delete", ByteArray.mk #['d'.toNat.toUInt8, 2, 2, 0, 'a'.toNat.toUInt8, 6, 0, 4, 0])
  ]
  for (lbl, bp) in badPrfs do
    let (rb, wb) ← lrat.check cnf1 bp work
    work := wb
    assertTrue s!"lrat bad proof '{lbl}' -> false" (!rb)

  -- Repeat timing (1,000 cached checks)
  let nRep : Nat := 1000
  let (_, dtRep) ← timeIO do
    let mut w := work
    for _ in [:nRep] do
      let (ok, w') ← lrat.check cnf2 prf2 w
      assertTrue "lrat repeat accept" ok
      w := w'
  IO.println (s!"[G-J1] lratBytes ({img.text.size}B .text, digest=0x{fmtHex64 img.digest}, " ++
    s!"build={fmtMs dtBuild}, {nRep}x check={dtRep / nRep} ns/call): PASS")

/-! ## 3. `KissatPlain` (59 fns) vs `KissatFidelity` (418 fns) Differential JIT Suite -/

private def runKissatSuites : IO Unit := do
  -- Assemble KissatPlain (59 fns)
  let ((plainImg, plainJit), dtPlainBuild) ← timeIO do
    let dirs ← expectOk "compile_plain"
      (Driver.compileFns x64Isa x64LegalTarget LeanQbe.T.Examples.Kissat.Plain.plainModule.fns)
    let img ← expectOk "ofAmd64_plain" (JitImage.ofAmd64 ["kissat_solve_bytes"] dirs true)
    let j ← KissatPlainJit.load img true
    return (img, j)

  -- Assemble KissatFidelity (418 fns, ~368 KB .text) via verified hints
  let ((fidImg, fidJit), dtFidBuild) ← timeIO do
    let kissatFns :=
      (LeanQbe.T.Examples.Kissat.Src.Full.kissatModule.inlinePlan
        LeanQbe.T.Examples.Kissat.Build.Inl.Full.fullPlan).fns
    let (dirs, _) ← expectOk "compile_fid"
      (LeanQbe.T.compileModule x64Isa x64LegalTarget 8 [] [] 0
        kissatFns LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData.kissatHints)
    let img ← expectOk "ofAmd64_fid" (JitImage.ofAmd64 ["kissat_solve_bytes"] dirs true)
    let j ← KissatFidelityJit.load img true
    return (img, j)

  let cnfCorpus : List (String × ByteArray × JitSolveRc × Bool) := [
    ("triv_unsat", "p cnf 1 2\n1 0\n-1 0\n".toUTF8, .unsat, true),
    ("2var_unsat", "p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n".toUTF8, .unsat, true),
    ("php_3_2_unsat", mkPhpDimacs 3 2, .unsat, true),
    ("php_4_3_unsat", mkPhpDimacs 4 3, .unsat, false),
    ("php_5_4_unsat", mkPhpDimacs 5 4, .unsat, false),
    ("triv_sat", "p cnf 1 1\n1 0\n".toUTF8, .sat, true),
    ("3sat_sat", "p cnf 3 3\n1 2 0\n-1 3 0\n-2 3 0\n".toUTF8, .sat, true),
    ("unit_chain_sat",
      "p cnf 5 6\n1 0\n-1 2 0\n-2 3 0\n-3 4 0\n-4 5 0\n1 -3 5 0\n".toUTF8, .sat, true)
  ]

  let mut workPlain := allocWorkBuf (256 * 1024)
  let mut workFid := allocWorkBuf (2 * 1024 * 1024)
  for (name, cnf, want, checkInterp) in cnfCorpus do
    let (rP, wp) ← plainJit.solve cnf workPlain 5000000
    workPlain := wp
    let (rF, wf) ← fidJit.solve cnf workFid 5000000
    workFid := wf
    assertTrue s!"KissatPlain {name}: got {repr rP}, want {repr want}" (rP == want)
    assertTrue s!"KissatFidelity {name}: got {repr rF}, want {repr want}" (rF == want)
    if checkInterp then
      let rI := JitSolveRc.ofUInt64 (solvePlainInterp cnf 500000)
      assertTrue s!"interp {name}: got {repr rI}, want {repr want}" (rI == want)

  -- Fuel=0 -> unknown on both
  let (rP0, wp0) ← plainJit.solve (mkPhpDimacs 3 2) workPlain 0
  workPlain := wp0
  let (rF0, wf0) ← fidJit.solve (mkPhpDimacs 3 2) workFid 0
  workFid := wf0
  assertTrue "KissatPlain fuel=0 -> unknown" (rP0 == .unknown)
  assertTrue "KissatFidelity fuel=0 -> unknown" (rF0 == .unknown)

  -- Repeat cached solve timing on PHP(4,3)
  let php43 := mkPhpDimacs 4 3
  let nRep : Nat := 100
  let (_, dtFidRep) ← timeIO do
    let mut w := workFid
    for _ in [:nRep] do
      let (r, w') ← fidJit.solve php43 w 5000000
      assertTrue "fid repeat php43 unsat" (r == .unsat)
      w := w'

  IO.println (s!"[G-J1] KissatPlain ({plainImg.text.size}B .text, " ++
    s!"digest=0x{fmtHex64 plainImg.digest}, build={fmtMs dtPlainBuild}): PASS")
  IO.println (s!"[G-J1] KissatFidelity ({fidImg.text.size}B .text, 418 fns, " ++
    s!"digest=0x{fmtHex64 fidImg.digest}, build={fmtMs dtFidBuild}, " ++
    s!"{nRep}x PHP(4,3)={dtFidRep / nRep / 1000} us/call): PASS")

/-! ## 4. `bv_solve` (482 fns) End-to-End JIT vs AOT `FFI.solveBVProg` Differential Suite -/

private def bvCorpus : List (String × BVLogicalExpr × Bool) := [
  ("bvTrivUnsat", .const false, true),
  ("bvTrivSat", .const true, false),
  ("bv4XorSelfUnsat",
    .not (.literal (.bin (.bin (.var 0 : BVExpr 4) .xor (.var 0 : BVExpr 4)) .eq (.const 0#4))),
    true),
  ("bv4AddCommUnsat",
    .not (.literal (.bin (.bin (.var 0 : BVExpr 4) .add (.var 1 : BVExpr 4)) .eq
      (.bin (.var 1 : BVExpr 4) .add (.var 0 : BVExpr 4)))),
    true),
  ("bv8DeMorganUnsat",
    let x : BVExpr 8 := .var 0; let y : BVExpr 8 := .var 1
    .not (.literal (.bin (.un .not (.bin x .and y)) .eq
      (.bin (.un .not x) .or (.un .not y)))),
    true),
  ("bv16AddCommUnsat",
    let x : BVExpr 16 := .var 0; let y : BVExpr 16 := .var 1
    .not (.literal (.bin (.bin x .add y) .eq (.bin y .add x))),
    true),
  ("bv8DistUnsat",
    let x : BVExpr 8 := .var 0; let y : BVExpr 8 := .var 1
    .not (.literal (.bin (.bin (.bin x .and y) .or (.bin x .and (.un .not y))) .eq x)),
    true),
  ("bv4EqSat",
    .literal (.bin (.var 0 : BVExpr 4) .eq (.const 5#4)),
    false),
  ("bv8AddSat",
    .literal (.bin (.bin (.var 0 : BVExpr 8) .add (.const 1#8)) .eq (.const 0#8)),
    false),
  ("bv8LtSat",
    .gate .and (.literal (.bin (.var 0 : BVExpr 8) .ult (.var 1 : BVExpr 8)))
      (.literal (.bin (.var 1 : BVExpr 8) .eq (.const 42#8))),
    false)
]

private def runBvSolveSuite : IO Unit := do
  let ((bvImg, bvJit), dtBuild) ← timeIO do
    let (dirs, _) ← expectOk "compile_bv_solve"
      (LeanQbe.T.compileModule x64Isa x64LegalTarget 8 [] [] 0
        LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData.fns
        LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData.hints)
    let img ← expectOk "ofAmd64_bv_solve" (JitImage.ofAmd64 ["bv_solve_bytes"] dirs true)
    let j ← BvSolveJit.load img true
    return (img, j)

  -- Differential check every BV formula against AOT `FFI.solveBVProg` AND `.jit` backend
  let jitCnt0 ← BvDecideQbe.jitBackendCallCount
  for (name, bv, expectUnsat) in bvCorpus do
    let some enc := BvDecideQbe.encode bv
      | throw (IO.userError s!"{name}: encode failed")
    let some progBA := packWordsU32LE enc.words
      | throw (IO.userError s!"{name}: packWordsU32LE failed")
    let initWork := estimateWorkSize enc.stats
    let aotRes ← solveBVProg enc.words initWork defaultMaxWorkBytes 500000 .aot
    let jitBackendRes ← solveBVProg enc.words initWork defaultMaxWorkBytes 500000 .jit
    let (jitRes, _, _) ← bvJit.solveWithRetry progBA initWork defaultMaxWorkBytes 500000
    if expectUnsat then
      assertTrue s!"{name}: AOT == .unsat" (aotRes matches .unsat _)
      assertTrue s!"{name}: FFI .jit == .unsat" (jitBackendRes matches .unsat _)
      assertTrue s!"{name}: JIT == .unsat" (jitRes matches .unsat)
    else
      match aotRes, jitBackendRes, jitRes with
      | .sat aotModel, .sat jitBModel, .sat jitModel =>
        assertTrue s!"{name}: AOT model valid" (decodeAndValidate bv enc aotModel).isSome
        assertTrue s!"{name}: FFI .jit model valid" (decodeAndValidate bv enc jitBModel).isSome
        assertTrue s!"{name}: JIT model valid" (decodeAndValidate bv enc jitModel).isSome
        assertTrue s!"{name}: FFI .jit model byte-identical to AOT" (jitBModel == aotModel)
        assertTrue s!"{name}: JIT model byte-identical to AOT" (jitModel == aotModel)
      | _, _, _ =>
        throw (IO.userError s!"{name}: SAT mismatch between AOT and JIT")
  let jitCnt1 ← BvDecideQbe.jitBackendCallCount
  assertTrue s!"FFI .jit backend executed all {bvCorpus.length} formulas"
    (jitCnt1 >= jitCnt0 + bvCorpus.length)

  -- Edge-case differential parity: .workTooSmall, 2x retry, fuel=0/1 timeout, bad BVP1
  let some (_, bvDist, _) := bvCorpus.find? (·.1 == "bv8DistUnsat")
    | throw (IO.userError "missing bv8DistUnsat")
  let some encDist := BvDecideQbe.encode bvDist
    | throw (IO.userError "encode bv8DistUnsat failed")
  let some progDist := packWordsU32LE encDist.words
    | throw (IO.userError "pack bv8DistUnsat failed")

  let (rSmall, _, _) ← bvJit.solveWithRetry progDist 1024 1024 1000000
  assertTrue "bv_solve JIT work=1024 -> .workTooSmall" (rSmall matches .workTooSmall)
  let (rRetry, _, attRetry) ← bvJit.solveWithRetry progDist 1024 (2 * 1024 * 1024) 1000000
  assertTrue s!"bv_solve JIT retry -> .unsat in >1 attempts (att={attRetry})"
    ((rRetry matches .unsat) && attRetry > 1)
  let (rF0, _, attF0) ← bvJit.solveWithRetry progDist (2 * 1024 * 1024) (2 * 1024 * 1024) 0
  assertTrue "bv_solve JIT fuel=0 -> .timeout in 1 attempt"
    ((rF0 matches .timeout) && attF0 == 1)
  let (rF1, _, attF1) ← bvJit.solveWithRetry progDist (2 * 1024 * 1024) (2 * 1024 * 1024) 1
  assertTrue "bv_solve JIT fuel=1 -> .timeout in 1 attempt"
    ((rF1 matches .timeout) && attF1 == 1)
  let some progBadMagic := packWordsU32LE [0xDEADBEEF]
    | throw (IO.userError "pack badMagic failed")
  let (rBad, _, attBad) ← bvJit.solveWithRetry progBadMagic 262144 262144 1000000
  assertTrue "bv_solve JIT bad magic -> .unknown in 1 attempt"
    ((rBad matches .unknown) && attBad == 1)

  -- ELF64 .o serialize + readback + live execution on the full 391 KB bv_solve image
  let objBytes ← expectOk "toObj_bv_solve" bvImg.toObj
  let hObj ← loadJitImageFromObj objBytes
  try
    let (rObj, _) ← bvSolveBytes hObj progDist (allocWorkBuf (512 * 1024)) 1000000
    assertTrue "bv_solve loaded from ELF64 .o -> .unsat" (rObj matches .unsat)
  finally
    hObj.free

  -- Repeat cached solve timing on bv8DeMorganUnsat
  let some (_, bvDM, _) := bvCorpus.find? (·.1 == "bv8DeMorganUnsat")
    | throw (IO.userError "missing bv8DeMorganUnsat")
  let some encDM := BvDecideQbe.encode bvDM
    | throw (IO.userError "encode bv8DeMorganUnsat failed")
  let some progDM := packWordsU32LE encDM.words
    | throw (IO.userError "pack bv8DeMorganUnsat failed")
  let nRep : Nat := 100
  let (_, dtRep) ← timeIO do
    let mut w := allocWorkBuf (256 * 1024)
    for _ in [:nRep] do
      let (r, w') ← bvJit.solve progDM w 500000
      assertTrue "bv_solve repeat DeMorgan unsat" (r matches .unsat)
      w := w'

  IO.println (s!"[G-J1] bv_solve ({bvImg.text.size}B .text, 482 fns, " ++
    s!"digest=0x{fmtHex64 bvImg.digest}, build={fmtMs dtBuild}, " ++
    s!"10/10 AOT-diff exact, {nRep}x DeMorgan={dtRep / nRep / 1000} us/call): PASS")

def runAll : IO Unit := do
  BvDecideQbe.selfTestJitObjSecurity
  runLatencyBenchmarks
  runLratSuite
  runKissatSuites
  runBvSolveSuite
  BvDecideQbeTest.JitLimbsTest.runLimbsTests
  let (cnt, hits, misses) ← jitCacheStats
  IO.println s!"[G-J1/G-J3] RX cache stats: cached={cnt}, hits={hits}, misses={misses}"
  IO.println "JitE2ETest (Gate G-J1 + G-J3): ALL PASSED"

end BvDecideQbeTest.JitE2ETest

def main (args : List String) : IO Unit := do
  if args.contains "--wx-deny-check" then
    BvDecideQbeTest.JitE2ETest.runWxDenyCheck
  else
    BvDecideQbeTest.JitE2ETest.runAll
