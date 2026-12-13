/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.NumOpt.Amd64.CheckerImg
import LeanQbe.T.Examples.NumOpt.Amd64.CscCheckerImg
import LeanQbe.T.Examples.NumOpt.Amd64.SolverImg
import LeanQbe.T.Examples.NumOpt.Amd64.Stage1.Stage1Img
import LeanQbe.T.Examples.NumOpt.Amd64.Stage1.Stage1CscImg
import LeanQbe.T.Examples.NumOpt.Src.Convex.Checker
import LeanQbe.T.Examples.NumOpt.Src.Stage1Untrusted.Solver
import LeanQbe.T.Examples.NumOpt.Src.Stage1Untrusted.CscSolver
import LeanQbe.T.Examples.NumOpt.Src.Convex.VerifiedSolver
import LeanQbe.T.InlinePlan
import Bench.NumOpt.Cases
import Common.ExecJit
import Common.MetaBench
import LeanQbe.T.Exec.InterpAdapter

/-!
# `Bench.NumOpt.NumOptBench`: Two-Stage Verified & Multi-Engine NumOpt Benchmark (`numopt_bench`)

Benchmarks all 14 synthetic Tier-1 / Tier-2 problems AND external `.bwn1` real academic paper
datasets (`leukemia`, `duke`, `colon_cancer`, `rcv1_1kx5k`, `gisette_1k`, `madelon`, ...) across:
- **Closed Kernel-Verified x86-64 W^X JIT Checker**: `bwenCheckerImg` (`bwen_check_bytes`,
  `31` fns, supports both `flags = 1` explicit dual and `flags = 0` primal-only external solvers).
- **Closed Kernel-Verified x86-64 W^X JIT Solver**: `bwenVerifiedSolverImg`
  (`bwen_vsolv_solve_and_check_bytes`, `47` fns, safeguarded monotone CCD + `warm_start == 2u`
  `0`-cycle fast certification + `P_hi <= P_lo` rollback gate).
- **Stage-1 Celer v2 W^X JIT**: `Src.Solver.bwenSolverMod` (`bwen_solve_and_check_bytes`) feeding
  `(beta_prop, theta_prop)` into Stage-2 `bwenVerifiedSolverImg` (`warm_start == 2u`) and
  `bwenCheckerImg`!
- **Host `g++ -O3` reference** (`bwen_ref check|solve|vsolv|twostage`) on the exact same buffers.
- **Verified `InterpVM`** (`bwenCheckerMod` and `bwenVerifiedSolverMod` on small/medium cases;
  `FastInterp` / `Pack64VM` is integer-only and does not support `.float .d`).
-/

set_option autoImplicit false

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec
open LeanQbe.T.Examples.NumOpt.Amd64.CheckerImg
open LeanQbe.T.Examples.NumOpt.Amd64.CscCheckerImg
open LeanQbe.T.Examples.NumOpt.Amd64.SolverImg
open LeanQbe.T.Examples.NumOpt.Amd64.Stage1.Stage1Img
open LeanQbe.T.Examples.NumOpt.Amd64.Stage1.Stage1CscImg
open Common.ExecJit Common.MetaBench
open Bench.NumOpt.Cases

private structure CliOpts where
  refBin? : Option String := none
  mode : String := "all"
  interpCheckMaxNp : Nat := 10000
  interpSolveMaxNp : Nat := 1000
  vsolvMaxNp : Nat := 100000
  enableInterp : Bool := true
  repsCheckOverride? : Option Nat := none
  repsSolveOverride? : Option Nat := none
  strictSolveParity : Bool := false
  tmpDir : System.FilePath := "/tmp/numopt_bench_ref"
  bwn1Files : Array String := #[]
  bwn1Dir? : Option String := none
  bwn1Filter? : Option String := none
  certBetaPath? : Option String := none
  bwn1Tol : Float := 1e-10
  bwn1MaxIters : UInt64 := 10000
  dumpStage1Path? : Option String := none
  dumpCscPath? : Option String := none
  useCscJit : Bool := false
  deriving Inhabited

private def parseSciFloat (raw : String) : IO Float := do
  let s := raw.trimAscii.toString.replace "E" "e"
  let parts := s.splitOn "e"
  match parts with
  | [mantStr] => parseFloatStr mantStr
  | [mantStr, expStr] =>
    let mant ← parseFloatStr mantStr
    let neg := expStr.startsWith "-"
    let digits :=
      if expStr.startsWith "-" || expStr.startsWith "+" then (expStr.drop 1).toString else expStr
    let some eNat := digits.toNat?
      | throw (IO.userError s!"invalid exponent in float '{raw}'")
    let scale := Float.pow 10.0 eNat.toFloat
    return if neg then mant / scale else mant * scale
  | _ => throw (IO.userError s!"cannot parse float '{raw}'")

private def parseCliOpts (args : List String) : IO CliOpts := do
  let mut opts : CliOpts := {}
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--ref" :: p :: tl =>
      opts := { opts with refBin? := some p }; rest := tl
    | "--mode" :: m :: tl =>
      unless m == "all" || m == "check" || m == "solve" || m == "vsolv" ||
          m == "twostage" || m == "csc-twostage" do
        throw (IO.userError
          s!"unknown --mode '{m}' (expected all|check|solve|vsolv|twostage|csc-twostage)")
      opts := { opts with mode := m }; rest := tl
    | "--interp-check-max" :: nStr :: tl =>
      let some v := nStr.toNat?
        | throw (IO.userError s!"invalid --interp-check-max '{nStr}'")
      opts := { opts with interpCheckMaxNp := v }; rest := tl
    | "--interp-solve-max" :: nStr :: tl =>
      let some v := nStr.toNat?
        | throw (IO.userError s!"invalid --interp-solve-max '{nStr}'")
      opts := { opts with interpSolveMaxNp := v }; rest := tl
    | "--vsolv-max-np" :: nStr :: tl =>
      let some v := nStr.toNat?
        | throw (IO.userError s!"invalid --vsolv-max-np '{nStr}'")
      opts := { opts with vsolvMaxNp := v }; rest := tl
    | "--reps-check" :: rStr :: tl =>
      let some v := rStr.toNat?
        | throw (IO.userError s!"invalid --reps-check '{rStr}'")
      opts := { opts with repsCheckOverride? := some (max 1 v) }; rest := tl
    | "--reps-solve" :: rStr :: tl =>
      let some v := rStr.toNat?
        | throw (IO.userError s!"invalid --reps-solve '{rStr}'")
      opts := { opts with repsSolveOverride? := some (max 1 v) }; rest := tl
    | "--no-interp" :: tl =>
      opts := { opts with enableInterp := false }; rest := tl
    | "--strict-solve-parity" :: tl =>
      opts := { opts with strictSolveParity := true }; rest := tl
    | "--tmp-dir" :: d :: tl =>
      opts := { opts with tmpDir := d }; rest := tl
    | "--bwn1" :: f :: tl =>
      opts := { opts with bwn1Files := opts.bwn1Files.push f }; rest := tl
    | "--bwn1-dir" :: d :: tl =>
      opts := { opts with bwn1Dir? := some d }; rest := tl
    | "--filter" :: sub :: tl =>
      opts := { opts with bwn1Filter? := some sub }; rest := tl
    | "--dump-stage1" :: outPath :: tl =>
      opts := { opts with dumpStage1Path? := some outPath }; rest := tl
    | "--dump-csc" :: outPath :: tl =>
      opts := { opts with dumpCscPath? := some outPath }; rest := tl
    | "--csc-jit" :: tl =>
      opts := { opts with useCscJit := true }; rest := tl
    | "--cert-beta" :: f :: tl =>
      opts := { opts with certBetaPath? := some f }; rest := tl
    | "--tol" :: tStr :: tl =>
      let t ← parseSciFloat tStr
      opts := { opts with bwn1Tol := t }; rest := tl
    | "--max-iters" :: mStr :: tl =>
      let some v := mStr.toNat?
        | throw (IO.userError s!"invalid --max-iters '{mStr}'")
      opts := { opts with bwn1MaxIters := UInt64.ofNat (max 1 v) }; rest := tl
    | "--help" :: _ | "-h" :: _ =>
      IO.println
        ("Usage: numopt_bench [--ref <bwen_ref>] " ++
         "[--mode all|check|solve|vsolv|twostage|csc-twostage] [--csc-jit] " ++
         "[--bwn1 <file.bwn1>] [--bwn1-dir <dir>] [--filter <substr>] " ++
         "[--cert-beta <beta.bin>] [--tol 1e-10] [--max-iters N] " ++
         "[--interp-check-max N] [--interp-solve-max N] [--vsolv-max-np N] " ++
         "[--no-interp] [--reps-check R] [--reps-solve R] [--strict-solve-parity]")
      IO.Process.exit 0
    | arg :: tl =>
      if arg.startsWith "-" then
        throw (IO.userError s!"unknown flag '{arg}'")
      opts := { opts with refBin? := some arg }; rest := tl
    | [] => break
  if opts.refBin?.isNone then
    let defaultRef : System.FilePath := "./bwen_ref"
    if ← defaultRef.pathExists then
      opts := { opts with refBin? := some defaultRef.toString }
  return opts

private def collectBwn1Paths (opts : CliOpts) : IO (Array String) := do
  let mut out := opts.bwn1Files
  if let some dirStr := opts.bwn1Dir? then
    let entries ← (System.FilePath.mk dirStr).readDir
    let mut found : Array String := #[]
    for e in entries do
      if e.fileName.endsWith ".bwn1" then
        let keep := match opts.bwn1Filter? with
          | none => true
          | some sub => (e.fileName.splitOn sub).length > 1
        if keep then
          found := found.push e.path.toString
    found := found.qsort (· < ·)
    out := out ++ found
  return out

private def fmtSci2 (x : Float) : String := Id.run do
  if x.isNaN then return "NaN"
  if x.isInf then return if x < 0.0 then "-Inf" else "+Inf"
  if x == 0.0 then return "0.00e+00"
  let neg := x < 0.0
  let mut a := Float.abs x
  let mut exp : Int := 0
  while a >= 10.0 do
    a := a / 10.0
    exp := exp + 1
  while a < 1.0 do
    a := a * 10.0
    exp := exp - 1
  let mut scaled := (Float.round (a * 100.0)).toUInt64.toNat
  if scaled >= 1000 then
    scaled := scaled / 10
    exp := exp + 1
  let d0 := scaled / 100
  let d12 := scaled % 100
  let frac := if d12 < 10 then s!"0{d12}" else s!"{d12}"
  let signStr := if neg then "-" else ""
  let expSign := if exp < 0 then "-" else "+"
  let expAbs := exp.natAbs
  let expStr := if expAbs < 10 then s!"0{expAbs}" else s!"{expAbs}"
  return s!"{signStr}{d0}.{frac}e{expSign}{expStr}"

private def fmtPct1 (num den : Nat) : String :=
  if den == 0 then "0.0%"
  else
    let scaled := (Float.round ((num.toFloat * 1000.0) / den.toFloat)).toUInt64.toNat
    s!"{scaled / 10}.{scaled % 10}%"

private def fmtRatio2 (r : Float) : String :=
  let scaled := (Float.round (r * 100.0)).toUInt64.toNat
  let frac := scaled % 100
  let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
  s!"{scaled / 100}.{fracStr}x"

private def loadInterpModule (mod : LeanQbe.T.Module)
    (fuel : Nat := 200_000_000) : IO CompiledProgram := do
  let t0 ← IO.monoNanosNow
  let ⟨fm, _⟩ ← ioBarrierEq (FlatModule.ofModule mod)
  let t1 ← IO.monoNanosNow
  return fm.toCompiledProgram (t1 - t0) none fuel

private structure RefRunResult where
  rc : UInt64
  bestMs : Float
  dLoBits : UInt64
  pHiBits : UInt64
  gapHiBits : UInt64
  itersOrErr : UInt64
  screened : UInt64
  deriving Repr, Inhabited

private def parseU64Token (label tok : String) : IO UInt64 := do
  match tok.toNat? with
  | some n => return UInt64.ofNat n
  | none => throw (IO.userError s!"bwen_ref: bad {label} token '{tok}'")

private def parseHexToken (label tok : String) : IO UInt64 := do
  match parseHexU64? tok with
  | some u => return u
  | none => throw (IO.userError s!"bwen_ref: bad hex {label} token '{tok}'")

private def runRefBin (refBin mode : String) (tmpDir : System.FilePath)
    (probBA in2BA : ByteArray) (reps : Nat) : IO RefRunResult := do
  IO.FS.createDirAll tmpDir
  let pPath := tmpDir / "prob.bin"
  let i2Path := tmpDir / "in2.bin"
  IO.FS.writeBinFile pPath probBA
  IO.FS.writeBinFile i2Path in2BA
  let out ← IO.Process.output {
    cmd := refBin
    args := #[mode, pPath.toString, i2Path.toString, toString (max 1 reps)]
  }
  unless out.exitCode == 0 do
    throw (IO.userError s!"{refBin} {mode} failed ({out.exitCode}): {out.stderr}")
  let toks := (out.stdout.trimAscii.toString.splitOn " ").filter (fun s => !s.isEmpty)
  unless toks.length == 7 do
    throw (IO.userError s!"{refBin} {mode}: expected 7 fields, got '{out.stdout.trimAscii}'")
  let rc ← parseU64Token "rc" toks[0]!
  let bestMs ← parseFloatStr toks[1]!
  let dLoBits ← parseHexToken "D_lo" toks[2]!
  let pHiBits ← parseHexToken "P_hi" toks[3]!
  let gapHiBits ← parseHexToken "gap_hi" toks[4]!
  let itersOrErr ← parseU64Token "iters_or_err" toks[5]!
  let screened ← parseU64Token "screened" toks[6]!
  return { rc, bestMs, dLoBits, pHiBits, gapHiBits, itersOrErr, screened }

private structure JitEntry where
  code : LeanQbe.Native.Code
  fn : Sym
  entryOff : Nat
  prog : CompiledProgram

private def runProgOnce (prog : CompiledProgram) (fn : Sym) (abi : NativeAbi)
    (inputs : Array ByteArray) : IO (UInt64 × ByteArray × BwenOutHeader × Float) := do
  match ← prog.runRaw fn abi inputs none with
  | .error e => throw (IO.userError s!"{fn} ({reprStr prog.engine}) failed: {reprStr e}")
  | .ok out =>
    let outBA := out.outputs[0]?.getD ByteArray.empty
    let some hdr := decodeBwenOutHeader outBA
      | throw (IO.userError s!"{fn}: output buffer too short ({outBA.size} B)")
    return (out.rc, outBA, hdr, out.telemetry.execNs.toFloat / 1e6)

private def runJitRoOnce (je : JitEntry) (abi : NativeAbi) (probRo : LeanQbe.Native.RoBuf)
    (in2BA : ByteArray) : IO (UInt64 × ByteArray × BwenOutHeader × Float) := do
  let (res, execNs) ← runCodeWithRo je.code je.entryOff abi #[probRo] #[in2BA] none
  let outBA := res.outputs[0]?.getD ByteArray.empty
  let some hdr := decodeBwenOutHeader outBA
    | throw (IO.userError s!"{je.fn}: output buffer too short ({outBA.size} B)")
  return (res.rc, outBA, hdr, execNs.toFloat / 1e6)

private def measureJitRoBestMs (je : JitEntry) (abi : NativeAbi) (probRo : LeanQbe.Native.RoBuf)
    (in2BA : ByteArray) (reps iters : Nat) (expectedRc : UInt64 := 1) : IO Float :=
  measureCodeWithRoBestMs je.code je.fn je.entryOff abi #[probRo] #[in2BA] reps iters expectedRc

private def headerBitParityCheck (a b : BwenOutHeader) : Bool :=
  a.status == b.status &&
  a.dLoBits == b.dLoBits &&
  a.pHiBits == b.pHiBits &&
  a.gapHiBits == b.gapHiBits &&
  a.screened == b.screened

private def headerRefBitParity (h : BwenOutHeader) (r : RefRunResult) : Bool :=
  h.status == r.rc &&
  h.dLoBits == r.dLoBits &&
  h.pHiBits == r.pHiBits &&
  h.gapHiBits == r.gapHiBits &&
  h.screened == r.screened

private def headerRefSolveParity (h : BwenOutHeader) (r : RefRunResult) : Bool :=
  headerRefBitParity h r && h.itersOrErr == r.itersOrErr

private structure PreparedCase where
  spec : BwenBenchCase
  probBA : ByteArray
  auxBA : ByteArray
  vsolvAuxBA : ByteArray
  warm2AuxBA : ByteArray
  certBA : ByteArray
  certPrimalBA : ByteArray
  solHdr : BwenOutHeader
  deriving Inhabited

private def prepareAllCases (s1Jit : CompiledProgram) : IO (Array PreparedCase) := do
  let mut out := Array.emptyWithCapacity allBenchCases.size
  for c in allBenchCases do
    let bp := c.buildProb
    let probBA := encodeBwenProbBytes bp
    unless probBA.size == c.probBytesSize do
      throw (IO.userError s!"{c.id}: prob size {probBA.size} != {c.probBytesSize}")
    let auxBA := encodeBwenAuxBytes c.tol c.maxIters c.andersonM
    let vsolvAuxBA := encodeBwenVsolvAuxBytes c.tol c.maxIters true 10
    let swLen := c.solverWorkBytes
    let solOutLen := c.solverOutSliceBytes
    let (rc, solWork, solHdr, _) ← runProgOnce s1Jit "bwen_solve_and_check_bytes"
      (NativeAbi.buf2Out swLen solOutLen) #[probBA, auxBA]
    unless rc == 1 && solHdr.status == 1 do
      throw (IO.userError s!"{c.id}: Stage-1 Celer v2 JIT extraction failed (rc={rc})")
    unless solWork.size == solOutLen do
      throw (IO.userError s!"{c.id}: solWork size {solWork.size} != {solOutLen}")
    let certBA := encodeBwenCertFromWork c.tol c.n c.p solWork
    let certPrimalBA := encodeBwenCertPrimalOnlyFromWork c.tol c.p solWork
    let warm2AuxBA := encodeBwenVsolvAuxFromWork c.tol c.maxIters c.n c.p solWork
    out := out.push {
      spec := c, probBA, auxBA, vsolvAuxBA, warm2AuxBA, certBA, certPrimalBA, solHdr
    }
  return out

private def runTable1Checker (opts : CliOpts) (cases : Array PreparedCase)
    (chkJit : JitEntry) (chkInterp? : Option CompiledProgram) : IO Unit := do
  IO.println "## Table 1: Closed Kernel-Verified Checker (`bwenCheckerImg` / `bwen_check_bytes`)"
  IO.println ""
  IO.println ("| Case | `n x p` | JIT `f=1` (ms) | JIT `f=0` (ms) | `g++ -O3` (ms) | JIT/`g++` " ++
    "| `InterpVM` (ms) | `gap_hi` | Parity |")
  IO.println "|---|---:|---:|---:|---:|---:|---:|---:|:---:|"
  let mut logRatioSum : Float := 0.0
  let mut ratioCount : Nat := 0
  let mut exactCount : Nat := 0
  for pc in cases do
    let c := pc.spec
    let cwLen := c.checkWorkBytes
    let abi := NativeAbi.buf2Out cwLen 64
    let reps := opts.repsCheckOverride?.getD c.checkReps
    let (jitHdr, pMsStr, jitMs) ← LeanQbe.Native.RoBuf.withLoaded pc.probBA fun probRo => do
      let (jitRc, _, jitHdr, _) ← runJitRoOnce chkJit abi probRo pc.certBA
      unless jitRc == 1 && jitHdr.status == 1 do
        throw (IO.userError s!"Table 1 {c.id}: JIT checker failed (rc={jitRc})")
      unless jitHdr.dLoBits == pc.solHdr.dLoBits && jitHdr.pHiBits == pc.solHdr.pHiBits &&
             jitHdr.gapHiBits == pc.solHdr.gapHiBits do
        throw (IO.userError s!"Table 1 {c.id}: checker/solver header mismatch")
      let (pRc, _, _, pMs) ← runJitRoOnce chkJit abi probRo pc.certPrimalBA
      let pMsStr := if pRc == 1 then fmtMs pMs else s!"FAIL({pRc})"
      let jitMs ← measureJitRoBestMs chkJit abi probRo pc.certBA reps c.checkIters 1
      return (jitHdr, pMsStr, jitMs)
    let mut refMsStr := "—"
    let mut ratioStr := "—"
    let mut parityOk := true
    let mut parityNote := "JIT=1"
    if let some refBin := opts.refBin? then
      let refReps := max 10 (reps * 2)
      let ref ← runRefBin refBin "check" opts.tmpDir pc.probBA pc.certBA refReps
      unless ref.rc == 1 do
        throw (IO.userError s!"Table 1 {c.id}: bwen_ref check returned rc={ref.rc}")
      let okRef := headerRefBitParity jitHdr ref && jitHdr.itersOrErr == ref.itersOrErr
      unless okRef do
        throw (IO.userError
          (s!"Table 1 {c.id}: bit mismatch JIT vs bwen_ref: " ++
           s!"D_lo={u64ToHex16 jitHdr.dLoBits}/{u64ToHex16 ref.dLoBits} " ++
           s!"P_hi={u64ToHex16 jitHdr.pHiBits}/{u64ToHex16 ref.pHiBits} " ++
           s!"gap={u64ToHex16 jitHdr.gapHiBits}/{u64ToHex16 ref.gapHiBits}"))
      refMsStr := fmtMs ref.bestMs
      if ref.bestMs > 0.0 then
        let r := jitMs / ref.bestMs
        ratioStr := fmtRatio2 r
        if r > 0.0 then
          logRatioSum := logRatioSum + Float.log r
          ratioCount := ratioCount + 1
      parityNote := "EXACT"
    let mut interpStr := "—"
    if let some chkInterp := chkInterp? then
      if c.n * c.p ≤ opts.interpCheckMaxNp then
        let (ivRc, _, ivHdr, ivMs) ←
          runProgOnce chkInterp "bwen_check_bytes" abi #[pc.probBA, pc.certBA]
        unless ivRc == 1 && headerBitParityCheck jitHdr ivHdr &&
               jitHdr.itersOrErr == ivHdr.itersOrErr do
          parityOk := false
          throw (IO.userError s!"Table 1 {c.id}: InterpVM bit mismatch vs JIT (rc={ivRc})")
        interpStr := fmtMs ivMs
        parityNote := if opts.refBin?.isSome then "EXACT(3)" else "EXACT(2)"
    if parityOk then exactCount := exactCount + 1
    IO.println (
      s!"| {c.label} | `{c.n}x{c.p}` | {fmtMs jitMs} | {pMsStr} | {refMsStr} | {ratioStr} " ++
      s!"| {interpStr} | `{fmtSci2 jitHdr.gapHi}` | {parityNote} |")
  if ratioCount > 0 then
    let geo := Float.exp (logRatioSum / ratioCount.toFloat)
    IO.println (s!"| **Geomean (`{ratioCount}` cases)** | | | | | " ++
      s!"**{fmtRatio2 geo}** | | | `{exactCount}/{cases.size}` |")
  IO.println ""

private def runTable2TwoStage (opts : CliOpts) (cases : Array PreparedCase)
    (s1Jit vsolvJit chkJit : JitEntry) : IO Unit := do
  IO.println ("## Table 2: Two-Stage Verified Pipeline " ++
    "(Stage-1 Celer v2 JIT -> Stage-2 Closed `bwenVerifiedSolverImg` `warm_start=2u`)")
  IO.println ""
  IO.println ("| Case | `n x p` | Stage-1 (ms) | Stage-2 `vsolv` (ms) | Stage-2 `chk` (ms) | " ++
    "Total JIT (ms) | `g++ -O3` (ms) | JIT/`g++` | `s1`/`s2` It | `gap_hi` | Screened |")
  IO.println "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|"
  let mut logRatioSum : Float := 0.0
  let mut ratioCount : Nat := 0
  let mut c80AaMs : Option Float := none
  let mut c80MonoMs : Option Float := none
  let mut c70AaMs : Option Float := none
  let mut c70MonoMs : Option Float := none
  for pc in cases do
    let c := pc.spec
    let reps := opts.repsSolveOverride?.getD c.solveReps
    let s1Abi := NativeAbi.buf2Out c.solverWorkBytes c.solverOutSliceBytes
    let s2Abi := NativeAbi.buf2Out c.vsolvWorkBytes 64
    let chkAbi := NativeAbi.buf2Out c.checkWorkBytes 64
    let s1Aux :=
      if opts.mode == "solve" then pc.auxBA
      else encodeBwenAuxBytes c.tol c.maxIters c.andersonM (proposalOnly := true)
    let (s1Hdr, s1Ms, s2Hdr, s2Ms, totMs, chkMs) ←
      LeanQbe.Native.RoBuf.withLoaded pc.probBA fun probRo => do
        let (s1Rc, s1Work, s1Hdr, _) ← runJitRoOnce s1Jit s1Abi probRo s1Aux
        unless s1Rc == 1 do
          throw (IO.userError s!"Table 2 {c.id}: Stage-1 solver failed (rc={s1Rc})")
        let warm2Aux :=
          if opts.mode == "solve" then pc.warm2AuxBA
          else encodeBwenVsolvAuxFromWork c.tol c.maxIters c.n c.p s1Work
        let (s2Rc, _, s2Hdr, _) ← runJitRoOnce vsolvJit s2Abi probRo warm2Aux
        unless s2Rc == 1 && s2Hdr.status == 1 do
          throw (IO.userError s!"Table 2 {c.id}: Stage-2 verified solver failed (rc={s2Rc})")
        unless s2Hdr.itersOrErr == 0 do
          throw (IO.userError
            (s!"Table 2 {c.id}: expected 0-cycle Stage-2 warm_start=2u, " ++
             s!"got iters={s2Hdr.itersOrErr}"))
        let nReps := max 1 reps
        let mut bestTotMs : Float := 1e30
        let mut bestS1Ms : Float := 0.0
        let mut bestS2Ms : Float := 0.0
        for _ in [0 : nReps] do
          let t0 ← IO.monoNanosNow
          let (r1Rc, r1Work, _, r1Ms) ← runJitRoOnce s1Jit s1Abi probRo s1Aux
          unless r1Rc == 1 do
            throw (IO.userError s!"Table 2 {c.id}: Stage-1 solver failed (rc={r1Rc})")
          let rWarm2 :=
            if opts.mode == "solve" then pc.warm2AuxBA
            else encodeBwenVsolvAuxFromWork c.tol c.maxIters c.n c.p r1Work
          let (r2Rc, _, r2Hdr, r2Ms) ← runJitRoOnce vsolvJit s2Abi probRo rWarm2
          unless r2Rc == 1 && r2Hdr.status == 1 do
            throw (IO.userError s!"Table 2 {c.id}: Stage-2 verified solver failed (rc={r2Rc})")
          let t1 ← IO.monoNanosNow
          let curTotMs := (t1 - t0).toFloat / 1e6
          if curTotMs < bestTotMs then
            bestTotMs := curTotMs
            bestS1Ms := r1Ms
            bestS2Ms := r2Ms
        let chkMs ← measureJitRoBestMs chkJit chkAbi probRo pc.certBA (max 3 reps) 1 1
        return (s1Hdr, bestS1Ms, s2Hdr, bestS2Ms, bestTotMs, chkMs)
    if c.id == "lasso_c80_aa" then c80AaMs := some totMs
    if c.id == "lasso_c80_mono" then c80MonoMs := some totMs
    if c.id == "lasso_c70_aa" then c70AaMs := some totMs
    if c.id == "lasso_c70_mono" then c70MonoMs := some totMs
    let mut refMsStr := "—"
    let mut ratioStr := "—"
    if let some refBin := opts.refBin? then
      let refMode := if opts.mode == "solve" then "solve" else "twostage"
      let ref ← runRefBin refBin refMode opts.tmpDir pc.probBA s1Aux reps
      unless ref.rc == 1 do
        throw (IO.userError s!"Table 2 {c.id}: bwen_ref {refMode} returned rc={ref.rc}")
      let cmpMs := if opts.mode == "solve" then s1Ms else totMs
      refMsStr := fmtMs ref.bestMs
      if ref.bestMs > 0.0 then
        let r := cmpMs / ref.bestMs
        ratioStr := fmtRatio2 r
        if r > 0.0 then
          logRatioSum := logRatioSum + Float.log r
          ratioCount := ratioCount + 1
    let scrPct := fmtPct1 s2Hdr.screened.toNat c.p
    IO.println (
      s!"| {c.label} | `{c.n}x{c.p}` | {fmtMs s1Ms} | {fmtMs s2Ms} | {fmtMs chkMs} | " ++
      s!"{fmtMs totMs} | {refMsStr} | {ratioStr} | {s1Hdr.itersOrErr}/{s2Hdr.itersOrErr} | " ++
      s!"`{fmtSci2 s2Hdr.gapHi}` | {scrPct} |")
  if ratioCount > 0 then
    let geo := Float.exp (logRatioSum / ratioCount.toFloat)
    IO.println (s!"| **Geomean (`{ratioCount}` cases)** | | | | | | | " ++
      s!"**{fmtRatio2 geo}** | | | |")
  if let (some aa, some mono) := (c80AaMs, c80MonoMs) then
    if aa > 0.0 then
      IO.println (s!"\n- Anderson `m=5` vs Monotone `m=0` (`200x2000 corr=0.80`, Two-Stage): " ++
        s!"{fmtMs aa} ms vs {fmtMs mono} ms ({fmtRatio2 (mono / aa)} speedup)")
  if let (some aa, some mono) := (c70AaMs, c70MonoMs) then
    if aa > 0.0 then
      IO.println (s!"- Anderson `m=5` vs Monotone `m=0` (`500x500 corr=0.70`, Two-Stage): " ++
        s!"{fmtMs aa} ms vs {fmtMs mono} ms ({fmtRatio2 (mono / aa)} speedup)")
  IO.println ""

private def runTable3VerifiedSolver (opts : CliOpts) (cases : Array PreparedCase)
    (vsolvJit : JitEntry) (vsolvInterp? : Option CompiledProgram) : IO Unit := do
  IO.println ("## Table 3: Standalone Closed Kernel-Verified Solver " ++
    "(`bwenVerifiedSolverImg`, Cold-Start Monotone)")
  IO.println ""
  IO.println ("| Case | `n x p` | JIT `vsolv` (ms) | `g++ -O3` (ms) | JIT/`g++` | " ++
    "`InterpVM` (ms) | Iters | `gap_hi` | Screened | Parity |")
  IO.println "|---|---:|---:|---:|---:|---:|---:|---:|---:|:---:|"
  let mut logRatioSum : Float := 0.0
  let mut ratioCount : Nat := 0
  for pc in cases do
    let c := pc.spec
    if c.n * c.p > opts.vsolvMaxNp then
      continue
    let abi := NativeAbi.buf2Out c.vsolvWorkBytes 64
    let reps := opts.repsSolveOverride?.getD c.solveReps
    let (jitHdr, jitMs) ← LeanQbe.Native.RoBuf.withLoaded pc.probBA fun probRo => do
      let (jitRc, _, jitHdr, _) ← runJitRoOnce vsolvJit abi probRo pc.vsolvAuxBA
      unless jitRc == 1 && jitHdr.status == 1 do
        throw (IO.userError s!"Table 3 {c.id}: cold-start verified solver failed (rc={jitRc})")
      let jitMs ← measureJitRoBestMs vsolvJit abi probRo pc.vsolvAuxBA reps 1 1
      return (jitHdr, jitMs)
    let mut refMsStr := "—"
    let mut ratioStr := "—"
    let mut parityNote := "CERT(1)"
    if let some refBin := opts.refBin? then
      let ref ← runRefBin refBin "vsolv" opts.tmpDir pc.probBA pc.vsolvAuxBA reps
      unless ref.rc == 1 do
        throw (IO.userError s!"Table 3 {c.id}: bwen_ref vsolv returned rc={ref.rc}")
      let exactRef := headerRefSolveParity jitHdr ref
      if !exactRef && opts.strictSolveParity then
        throw (IO.userError s!"Table 3 {c.id}: vsolv bit mismatch vs bwen_ref")
      parityNote := if exactRef then "EXACT" else s!"CERT(it:{jitHdr.itersOrErr}/{ref.itersOrErr})"
      refMsStr := fmtMs ref.bestMs
      if ref.bestMs > 0.0 then
        let r := jitMs / ref.bestMs
        ratioStr := fmtRatio2 r
        if r > 0.0 then
          logRatioSum := logRatioSum + Float.log r
          ratioCount := ratioCount + 1
    let mut interpStr := "—"
    if let some ivProg := vsolvInterp? then
      if c.n * c.p ≤ opts.interpSolveMaxNp then
        let (ivRc, _, ivHdr, ivMs) ←
          runProgOnce ivProg "bwen_vsolv_solve_and_check_bytes" abi #[pc.probBA, pc.vsolvAuxBA]
        unless ivRc == 1 && headerBitParityCheck jitHdr ivHdr &&
               jitHdr.itersOrErr == ivHdr.itersOrErr do
          throw (IO.userError s!"Table 3 {c.id}: InterpVM bit mismatch vs JIT (rc={ivRc})")
        interpStr := fmtMs ivMs
        parityNote := if opts.refBin?.isSome then "EXACT(3)" else "EXACT(2)"
    let scrPct := fmtPct1 jitHdr.screened.toNat c.p
    IO.println (
      s!"| {c.label} | `{c.n}x{c.p}` | {fmtMs jitMs} | {refMsStr} | {ratioStr} | " ++
      s!"{interpStr} | {jitHdr.itersOrErr} | `{fmtSci2 jitHdr.gapHi}` | {scrPct} | {parityNote} |")
  if ratioCount > 0 then
    let geo := Float.exp (logRatioSum / ratioCount.toFloat)
    IO.println (s!"| **Geomean (`{ratioCount}` cases)** | | | | **{fmtRatio2 geo}** | | | | | |")
  IO.println ""

private def runExternalBetaCert (opts : CliOpts) (probPath betaPath : String)
    (chkJit : JitEntry) : IO Unit := do
  let probBA ← IO.FS.readBinFile probPath
  let betaBA ← IO.FS.readBinFile betaPath
  let n := (Bench.NumOpt.Cases.readU64LE probBA 16).toNat
  let p := (Bench.NumOpt.Cases.readU64LE probBA 24).toNat
  unless betaBA.size == p * 8 do
    throw (IO.userError s!"--cert-beta: expected {p * 8} bytes for p={p}, got {betaBA.size}")
  let certBA := encodeBwenCertPrimalOnlyFromBetaBytes opts.bwn1Tol betaBA
  let abi := NativeAbi.buf2Out (bwenCheckWorkBytes n) 64
  let reps := opts.repsCheckOverride?.getD 5
  let (rc, hdr, jitMs) ← LeanQbe.Native.RoBuf.withLoaded probBA fun probRo => do
    let (rc, _, hdr, _) ← runJitRoOnce chkJit abi probRo certBA
    let jitMs ← measureJitRoBestMs chkJit abi probRo certBA reps 1 rc
    return (rc, hdr, jitMs)
  let mut refInfo := ""
  if let some refBin := opts.refBin? then
    let ref ← runRefBin refBin "check" opts.tmpDir probBA certBA (max 5 reps)
    let par := if headerRefBitParity hdr ref then "EXACT" else "DIFF"
    refInfo := s!", g++={fmtMs ref.bestMs} ms ({par})"
  let name := (System.FilePath.mk probPath).fileName.getD probPath
  let tag := if rc == 1 then "CERT" else s!"FAIL(err={hdr.itersOrErr})"
  IO.println ("## External Primal-Only Solver Certification (`bwenCheckerImg`, `flags = 0`)")
  IO.println ""
  IO.println (s!"- Dataset: `{name}` (`{n}x{p}`), beta=`{betaPath}`, tol=`{fmtSci2 opts.bwn1Tol}`")
  IO.println (s!"- Result: **{tag}**, `D_lo={fmtSci2 hdr.dLo}`, `P_hi={fmtSci2 hdr.pHi}`, " ++
    s!"`gap_hi={fmtSci2 hdr.gapHi}`, JIT=`{fmtMs jitMs} ms`{refInfo}")
  IO.println ""

private def runRealBwn1Bench (opts : CliOpts) (paths : Array String)
    (s1Jit vsolvJit chkJit : JitEntry) : IO Unit := do
  if let some betaPath := opts.certBetaPath? then
    let some p0 := paths[0]?
      | throw (IO.userError "--cert-beta requires at least one --bwn1 <prob.bwn1>")
    runExternalBetaCert opts p0 betaPath chkJit
    return
  IO.println ("## Table 4: Real Academic & External `.bwn1` Datasets — Two-Stage Verified " ++
    s!"Pipeline (tol = `{fmtSci2 opts.bwn1Tol}`)")
  IO.println ""
  IO.println ("| Dataset | `n x p` | Stage-1 (ms) | Stage-2 `vsolv` (ms) | `chk` `f=0` (ms) | " ++
    "Total JIT (ms) | `g++ -O3` (ms) | JIT/`g++` | `s1`/`s2` It | `gap_hi` | Screened | Cert |")
  IO.println "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|"
  let mut ratios : Array Float := #[]
  let mut certOk : Nat := 0
  for path in paths do
    let probBA ← IO.FS.readBinFile path
    let n := (Bench.NumOpt.Cases.readU64LE probBA 16).toNat
    let p := (Bench.NumOpt.Cases.readU64LE probBA 24).toNat
    let ng := (Bench.NumOpt.Cases.readU64LE probBA 32).toNat
    let auxBA := encodeBwenAuxBytes opts.bwn1Tol opts.bwn1MaxIters 5 (proposalOnly := true)
    let sw := bwenSolverWorkBytes n p ng 5
    let outSlice := bwenOutHdrBytes + (p + n) * 8
    let s1Abi := NativeAbi.buf2Out sw outSlice
    let s2Abi := NativeAbi.buf2Out (bwenVsolvWorkBytes n p ng) 64
    let chkAbi := NativeAbi.buf2Out (bwenCheckWorkBytes n) 64
    let reps := opts.repsSolveOverride?.getD 3
    let (s1Rc, s1Hdr, s1Ms, s2Rc, s2Hdr, s2Ms, chk0Str) ←
      LeanQbe.Native.RoBuf.withLoaded probBA fun probRo => do
        let (s1Rc, s1Work, s1Hdr, s1Ms0) ← runJitRoOnce s1Jit s1Abi probRo auxBA
        let mut s1Ms := s1Ms0
        for _ in [1 : reps] do
          let (_, _, _, msi) ← runJitRoOnce s1Jit s1Abi probRo auxBA
          if msi < s1Ms then s1Ms := msi
        let warm2Aux := encodeBwenVsolvAuxFromWork opts.bwn1Tol opts.bwn1MaxIters n p s1Work
        let (s2Rc, _, s2Hdr, s2Ms0) ← runJitRoOnce vsolvJit s2Abi probRo warm2Aux
        let mut s2Ms := s2Ms0
        for _ in [1 : reps] do
          let (_, _, _, msi) ← runJitRoOnce vsolvJit s2Abi probRo warm2Aux
          if msi < s2Ms then s2Ms := msi
        let primalCert := encodeBwenCertPrimalOnlyFromWork opts.bwn1Tol p s1Work
        let (chk0Rc, _, _, chk0Ms) ← runJitRoOnce chkJit chkAbi probRo primalCert
        let chk0Str := if chk0Rc == 1 then fmtMs chk0Ms else s!"F({chk0Rc})"
        return (s1Rc, s1Hdr, s1Ms, s2Rc, s2Hdr, s2Ms, chk0Str)
    let totMs := s1Ms + s2Ms
    let (refStr, ratioStr) ← match opts.refBin? with
      | none => pure ("—", "—")
      | some rb =>
        let ref ← runRefBin rb "twostage" opts.tmpDir probBA auxBA reps
        let ratio := totMs / (if ref.bestMs > 1e-9 then ref.bestMs else 1e-9)
        ratios := ratios.push ratio
        pure (fmtMs ref.bestMs, fmtRatio2 ratio)
    let name := (System.FilePath.mk path).fileName.getD path
    let certTag :=
      if s1Rc == 1 && s2Rc == 1 && s2Hdr.itersOrErr == 0 then "CERT(0-cyc)"
      else if s2Rc == 1 then s!"CERT({s2Hdr.itersOrErr})"
      else s!"FAIL({s1Rc}/{s2Rc})"
    if s2Rc == 1 then certOk := certOk + 1
    IO.println (
      s!"| {name} | `{n}x{p}` | {fmtMs s1Ms} | {fmtMs s2Ms} | {chk0Str} | {fmtMs totMs} | " ++
      s!"{refStr} | {ratioStr} | {s1Hdr.itersOrErr}/{s2Hdr.itersOrErr} | " ++
      s!"`{fmtSci2 s2Hdr.gapHi}` | {fmtPct1 s2Hdr.screened.toNat p} | {certTag} |")
  if !ratios.isEmpty then
    let mut logSum := 0.0
    for r in ratios do logSum := logSum + Float.log r
    let gm := Float.exp (logSum / ratios.size.toFloat)
    IO.println (s!"| **Geomean (`{ratios.size}` datasets)** | | | | | | | " ++
      s!"**{fmtRatio2 gm}** | | | | `{certOk}/{paths.size}` |")
  IO.println ""

private def runAdversarialChecks (opts : CliOpts) (smallCase : PreparedCase)
    (chkJit vsolvJit : CompiledProgram) (chkInterp? : Option CompiledProgram) : IO Unit := do
  let c := smallCase.spec
  let chkAbi := NativeAbi.buf2Out c.checkWorkBytes 64
  let badMagicProb := smallCase.probBA.set! 0 0x00
  let nanBetaCert := writeF64At smallCase.certBA 16 f64QNaN
  let origB0 := readF64LE smallCase.certBA 16
  let tightTolCert := writeF64At (writeF64At smallCase.certBA 0 0.0) 16 (origB0 + 0.01)
  let hostileCases : Array (String × ByteArray × ByteArray × UInt64) := #[
    ("corrupt_magic", badMagicProb, smallCase.certBA, bwenErrBadProb),
    ("nan_beta", smallCase.probBA, nanBetaCert, bwenErrPrimalInfeas),
    ("tight_tol_gap", smallCase.probBA, tightTolCert, bwenErrGapAboveTol)
  ]
  let mut summary : Array String := #[]
  for (tag, pBA, cBA, wantErr) in hostileCases do
    let (jitRc, _, jitHdr, _) ← runProgOnce chkJit "bwen_check_bytes" chkAbi #[pBA, cBA]
    unless jitRc == 0 && jitHdr.status == 0 && jitHdr.itersOrErr == wantErr do
      throw (IO.userError
        s!"Adversarial {tag}: JIT got rc={jitRc} err={jitHdr.itersOrErr} (expected 0/{wantErr})")
    if let some chkInterp := chkInterp? then
      let (ivRc, _, ivHdr, _) ← runProgOnce chkInterp "bwen_check_bytes" chkAbi #[pBA, cBA]
      unless ivRc == 0 && ivHdr.itersOrErr == wantErr do
        throw (IO.userError
          s!"Adversarial {tag}: InterpVM got rc={ivRc} err={ivHdr.itersOrErr}")
    if let some refBin := opts.refBin? then
      let ref ← runRefBin refBin "check" opts.tmpDir pBA cBA 1
      unless ref.rc == 0 && ref.itersOrErr == wantErr do
        throw (IO.userError
          s!"Adversarial {tag}: bwen_ref got rc={ref.rc} err={ref.itersOrErr}")
    summary := summary.push s!"{tag}(rc=0,err={wantErr})"
  -- Adversarial warm-start rollback on closed kernel-verified bwenVerifiedSolverImg
  let poisonBeta := Array.ofFn (n := c.p) fun i =>
    if i.val % 3 == 0 then f64QNaN else if i.val % 3 == 1 then 1e200 else -1e200
  let poisonAux := encodeBwenVsolvAuxBytes c.tol c.maxIters true 10 (some poisonBeta) none
  let vAbi := NativeAbi.buf2Out c.vsolvWorkBytes 64
  let (recRc, _, recHdr, _) ←
    runProgOnce vsolvJit "bwen_vsolv_solve_and_check_bytes" vAbi #[smallCase.probBA, poisonAux]
  unless recRc == 1 && recHdr.status == 1 && recHdr.itersOrErr > 0 do
    throw (IO.userError
      s!"Adversarial warm-start rollback failed: rc={recRc} iters={recHdr.itersOrErr}")
  summary := summary.push s!"poison_warmstart_rollback(rc=1,iters={recHdr.itersOrErr})"
  IO.println s!"Adversarial sanity checks: OK [{String.intercalate ", " summary.toList}]"

private def stage1B64Char (n : UInt8) : Char :=
  let d := n.toNat
  if d < 26 then Char.ofNat (65 + d)
  else if d < 52 then Char.ofNat (71 + d)
  else if d < 62 then Char.ofNat (d - 4)
  else if d == 62 then '+'
  else '/'

private def encodeB64Slice (bs : ByteArray) (off stop : Nat) : String := Id.run do
  let mut out := ""
  let mut j := off
  while j < stop do
    let b0 := bs.get! j
    let has1 := j + 1 < stop
    let has2 := j + 2 < stop
    let b1 := if has1 then bs.get! (j + 1) else 0
    let b2 := if has2 then bs.get! (j + 2) else 0
    out := out.push (stage1B64Char (b0 >>> 2))
    out := out.push (stage1B64Char (((b0 &&& 3) <<< 4) ||| (b1 >>> 4)))
    out := out.push (if has1 then stage1B64Char (((b1 &&& 15) <<< 2) ||| (b2 >>> 6)) else '=')
    out := out.push (if has2 then stage1B64Char (b2 &&& 63) else '=')
    j := j + 3
  return out

private def stage1InlPlan : LeanQbe.T.InlPlan :=
  let nextLeaves := ["f64_next_up", "f64_next_dn"]
  let poolLeaves := ["bwen_pool_dual_off", "bwen_pool_dual_k", "bwen_pool_cov_off",
    "bwen_pool_aa_off"]
  [ ("f64_add_lo", nextLeaves)
  , ("f64_add_hi", nextLeaves)
  , ("f64_sub_lo", nextLeaves)
  , ("f64_sub_hi", nextLeaves)
  , ("f64_mul_lo", nextLeaves)
  , ("f64_mul_hi", nextLeaves)
  , ("f64_div_lo", nextLeaves)
  , ("f64_div_hi", nextLeaves)
  , ("f64_sqrt_lo", nextLeaves)
  , ("f64_sqrt_hi", nextLeaves)
  , ("iv_norm_dot_err_hi", ["f64_mul_hi", "f64_add_hi"])
  , ("iv_norm_enclose_pair", ["iv_norm_dot_err_hi", "f64_sub_lo", "f64_add_hi"])
  , ("bwen_half_conj_hi", ["f64_mul_hi", "f64_mul_lo", "f64_sub_hi", "f64_div_hi"])
  , ("bwen_coord_conj_hi_p", ["f64_sub_hi"])
  , ("bwen_dual_lower", ["f64_mul_hi", "f64_sub_lo", "f64_add_hi", "f64_div_hi"])
  , ("bwen_coord_conj_rn", ["bwen_half_conj_rn"])
  , ("bwen_dual_from_v_stats", ["bwen_coord_conj_rn"])
  , ("bwen_ws_gap", poolLeaves)
  , ("bwen_sweep_ws_cov", ["bwen_pool_cov_off"])
  , ("bwen_expand_working_set", poolLeaves)
  , ("bwen_fast_screen", poolLeaves)
  , ("bwen_cov_sync_ws", ["bwen_pool_cov_off"])
  ]

private def pruneUnreachableMod (M : LeanQbe.T.Module) (entry : Sym) : LeanQbe.T.Module :=
  let calleesOf : List (Sym × List Sym) :=
    M.fns.map fun fn => (fn.name, (LeanQbe.T.Fn.ext fn).callees.map Prod.fst)
  let rec go (fuel : Nat) (work : List Sym) (seen : List Sym) : List Sym :=
    match fuel, work with
    | 0, _ | _, [] => seen
    | fuel' + 1, nm :: rest =>
      let cs := match calleesOf.find? (fun p => p.1 == nm) with
        | some (_, l) => l
        | none => []
      let fresh := cs.filter fun c => !(seen.contains c)
      go fuel' (fresh ++ rest) (fresh ++ seen)
  let keep := go (M.fns.length * M.fns.length + 1) [entry] [entry]
  { M with fns := M.fns.filter fun fn => keep.contains fn.name }

private def writeCodeImageLeanFile (outPath nsName defName docTitle cliFlag : String)
    (img : CodeImage) (compileMs : Float) : IO Unit := do
  let bs := img.text
  let mut lines : Array String := #[
    "/-",
    "Copyright (c) 2026 LeanQbe Contributors. All rights reserved.",
    "Released under Apache 2.0 license as described in the file LICENSE.",
    "-/",
    "module",
    "",
    "public import LeanQbe.T.Native.Spec",
    "",
    "/-!",
    s!"# {docTitle} (`{defName}`)",
    "",
    s!"Generated natively by `numopt_bench {cliFlag}` ({bs.size} B, " ++
      s!"{img.entries.length} entries).",
    "-/",
    "",
    "set_option autoImplicit false",
    "",
    s!"namespace {nsName}",
    "",
    "open LeanQbe.T.Native",
    "",
    "private def b64Val (c : UInt8) : UInt8 :=",
    "  if c >= 65 && c <= 90 then c - 65",
    "  else if c >= 97 && c <= 122 then c - 71",
    "  else if c >= 48 && c <= 57 then c + 4",
    "  else if c == 43 then 62",
    "  else if c == 47 then 63",
    "  else 0",
    "",
    "private def decodeBase64 (groups : Array (Array String)) : ByteArray := Id.run do",
    "  let mut total := 0",
    "  for g in groups do",
    "    for s in g do",
    "      total := total + (s.utf8ByteSize / 4) * 3",
    "  let mut out := ByteArray.emptyWithCapacity total",
    "  for g in groups do",
    "    for s in g do",
    "      let bs := s.toUTF8",
    "      let mut i := 0",
    "      while i + 3 < bs.size do",
    "        let c0 := bs.get! i",
    "        let c1 := bs.get! (i + 1)",
    "        let c2 := bs.get! (i + 2)",
    "        let c3 := bs.get! (i + 3)",
    "        let v0 := b64Val c0",
    "        let v1 := b64Val c1",
    "        let v2 := b64Val c2",
    "        let v3 := b64Val c3",
    "        out := out.push ((v0 <<< 2) ||| (v1 >>> 4))",
    "        if c2 != 61 then",
    "          out := out.push ((v1 <<< 4) ||| (v2 >>> 2))",
    "        if c3 != 61 then",
    "          out := out.push ((v2 <<< 6) ||| v3)",
    "        i := i + 4",
    "  return out",
    ""
  ]
  let mut rows : Array String := #[]
  let mut off := 0
  while off < bs.size do
    let stop := min bs.size (off + 69)
    rows := rows.push (encodeB64Slice bs off stop)
    off := stop
  let chunkLines := 400
  let numChunks := max 1 ((rows.size + chunkLines - 1) / chunkLines)
  let splitCount := if rows.size > 2000 then numChunks / 2 else 0
  let dataNs := nsName ++ "Data"
  if splitCount > 0 then
    let dataPath :=
      if outPath.endsWith ".lean" then s!"{outPath.dropEnd 5}Data.lean"
      else outPath ++ "Data.lean"
    let mut dLines : Array String := #[
      "/-",
      "Copyright (c) 2026 LeanQbe Contributors. All rights reserved.",
      "Released under Apache 2.0 license as described in the file LICENSE.",
      "-/",
      "module",
      "",
      "/-!",
      s!"# {docTitle} — Base64 Chunks 0..{splitCount - 1}",
      "",
      s!"Companion chunk leaf for `{nsName}`",
      s!"generated by `numopt_bench {cliFlag}`.",
      "-/",
      "",
      "set_option autoImplicit false",
      "",
      s!"namespace {dataNs}",
      ""
    ]
    for ci in [:splitCount] do
      let startRow := ci * chunkLines
      let endRow := min rows.size (startRow + chunkLines)
      dLines := dLines.push s!"public def textChunk{ci} : Array String := #["
      for ri in [startRow:endRow] do
        let sep := if ri + 1 < endRow then "," else ""
        dLines := dLines.push s!"  \"{rows[ri]!}\"{sep}"
      dLines := dLines.push "]"
      dLines := dLines.push ""
    dLines := dLines.push s!"end {dataNs}"
    IO.FS.writeFile dataPath (String.intercalate "\n" dLines.toList ++ "\n")
    lines := lines.insertIdx! 7 s!"import {dataNs}"
  let mut chunkNames : Array String := #[]
  for ci in [:numChunks] do
    if ci < splitCount then
      chunkNames := chunkNames.push s!"{dataNs}.textChunk{ci}"
    else
      let startRow := ci * chunkLines
      let endRow := min rows.size (startRow + chunkLines)
      let nm := s!"textChunk{ci}"
      chunkNames := chunkNames.push nm
      lines := lines.push s!"private def {nm} : Array String := #["
      for ri in [startRow:endRow] do
        let sep := if ri + 1 < endRow then "," else ""
        lines := lines.push s!"  \"{rows[ri]!}\"{sep}"
      lines := lines.push "]"
      lines := lines.push ""
  lines := lines.push s!"public def {defName} : CodeImage :="
  lines := lines.push "  { arch := .x86_64"
  lines := lines.push "    text := decodeBase64 #["
  for idx in [:chunkNames.size] do
    let sep := if idx + 1 < chunkNames.size then "," else ""
    lines := lines.push s!"      {chunkNames[idx]!}{sep}"
  lines := lines.push "    ]"
  lines := lines.push "    entries := ["
  let entriesArr := img.entries.toArray
  for idx in [:entriesArr.size] do
    let (nm, eOff) := entriesArr[idx]!
    let sep := if idx + 1 < entriesArr.size then "," else ""
    lines := lines.push s!"      (\"{nm}\", {eOff}){sep}"
  lines := lines.push "    ] }"
  lines := lines.push ""
  lines := lines.push s!"end {nsName}"
  IO.FS.writeFile outPath (String.intercalate "\n" lines.toList ++ "\n")
  IO.println (s!"Dumped {defName} ({bs.size} B, " ++
    s!"compile {fmtMs compileMs} ms) -> {outPath}")

private def dumpStage1ImgFile (outPath : String) : IO Unit := do
  let s1Mod :=
    pruneUnreachableMod
      (LeanQbe.T.Examples.NumOpt.Src.Solver.bwenSolverMod.inlinePlan stage1InlPlan)
      "bwen_solve_and_check_bytes"
  let (s1Img, _, _, s1Jit) ←
    loadX64ModuleProgram s1Mod "bwen_solve_and_check_bytes"
  writeCodeImageLeanFile outPath
    "LeanQbe.T.Examples.NumOpt.Amd64.Stage1.Stage1Img"
    "bwenStage1Img"
    "Pre-Compiled x86-64 `CodeImage` for Untrusted Stage-1 Solver"
    "--dump-stage1"
    s1Img (s1Jit.initNs.toFloat / 1e6)

private def stage1CscInlPlan : List (Sym × List Sym) :=
  let nextLeaves := ["f64_next_up", "f64_next_dn"]
  [ ("f64_add_lo", nextLeaves)
  , ("f64_add_hi", nextLeaves)
  , ("f64_sub_lo", nextLeaves)
  , ("f64_sub_hi", nextLeaves)
  , ("f64_mul_lo", nextLeaves)
  , ("f64_mul_hi", nextLeaves)
  , ("f64_div_lo", nextLeaves)
  , ("f64_div_hi", nextLeaves)
  , ("f64_sqrt_lo", nextLeaves)
  , ("f64_sqrt_hi", nextLeaves)
  , ("iv_norm_dot_err_hi", ["f64_mul_hi", "f64_add_hi"])
  , ("iv_norm_enclose_pair", ["iv_norm_dot_err_hi", "f64_sub_lo", "f64_add_hi"])
  , ("bwen_half_conj_hi", ["f64_mul_hi", "f64_mul_lo", "f64_sub_hi", "f64_div_hi"])
  , ("bwen_coord_conj_hi_p", ["f64_sub_hi"])
  ]

private def dumpStage1CscImgFile (outPath : String) : IO Unit := do
  let cscMod :=
    pruneUnreachableMod
      (LeanQbe.T.Examples.NumOpt.Src.CscSolver.bwenCscSolverMod.inlinePlan stage1CscInlPlan)
      "bwen2_solve_and_check_bytes"
  let (cscImg, _, _, cscJit) ←
    loadX64ModuleProgram cscMod "bwen2_solve_and_check_bytes"
  writeCodeImageLeanFile outPath
    "LeanQbe.T.Examples.NumOpt.Amd64.Stage1.Stage1CscImg"
    "bwenStage1CscImg"
    "Pre-Compiled x86-64 `CodeImage` for Untrusted Stage-1 Sparse CSC Solver"
    "--dump-csc"
    cscImg (cscJit.initNs.toFloat / 1e6)

private def runCscTwoStageBench (opts : CliOpts) (paths : Array String)
    (cscJit cscChkJit vsolvJit chkJit : JitEntry) : IO Unit := do
  if opts.useCscJit then
    IO.println ("## Table 4: Sparse CSC (`BWN2`) W^X JIT + Verified Sparse CSC Stage-2 " ++
      s!"Certification (tol = `{fmtSci2 opts.bwn1Tol}`)")
    IO.println ""
    IO.println ("| Dataset | `n x p` | Stage-1 CSC (ms) | Stage-2 CSC `chk` (ms) | " ++
      "Dense `chk` (ms) | Total (ms) | `g++ -O3` (ms) | JIT/`g++` | `csc` It | " ++
      "`gap_hi` | Scr% | Cert |")
    IO.println "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|"
  else
    IO.println ("## Table 5: Sparse CSC (`BWN2`) W^X JIT vs `g++ -O3` + Verified Sparse CSC " ++
      s!"Stage-2 Certification (tol = `{fmtSci2 opts.bwn1Tol}`)")
    IO.println ""
    IO.println ("| Dataset | `n x p` | `nnz%` | CSC JIT (ms) | `g++ -O3` CSC (ms) | JIT/`g++` | " ++
      "Stage-2 CSC `chk` (ms) | Dense `chk` (ms) | `csc` It | `gap_hi` | Cert |")
    IO.println "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|"
  let mut ratios : Array Float := #[]
  let mut certOk : Nat := 0
  for path in paths do
    let probBA ← IO.FS.readBinFile path
    let (bwn2BA, nnz) ← match bwn1ToBwn2 probBA with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"{path}: {e}")
    let n := (Bench.NumOpt.Cases.readU64LE bwn2BA 16).toNat
    let p := (Bench.NumOpt.Cases.readU64LE bwn2BA 24).toNat
    let ng := (Bench.NumOpt.Cases.readU64LE bwn2BA 32).toNat
    let densPct := 100.0 * nnz.toFloat / (max 1 (n * p)).toFloat
    let auxBA := encodeBwenAuxBytes opts.bwn1Tol opts.bwn1MaxIters 5
    let sw := bwen2SolverWorkBytes n p ng
    let outSlice := bwenOutHdrBytes + (p + n) * 8
    let cscAbi := NativeAbi.buf2Out sw outSlice
    let cscChkAbi := NativeAbi.buf2Out (bwenCscCheckWorkBytes n) 64
    let s2Abi := NativeAbi.buf2Out (bwenVsolvWorkBytes n p ng) 64
    let chkAbi := NativeAbi.buf2Out (bwenCheckWorkBytes n) 64
    let reps := opts.repsSolveOverride?.getD 3
    let (cscRc, cscWork, cscHdr, cscMs, cscChkRc, cscChkHdr, cscChkMs) ←
      LeanQbe.Native.RoBuf.withLoaded bwn2BA fun bwn2Ro => do
        let (rc0, w0, h0, ms0) ← runJitRoOnce cscJit cscAbi bwn2Ro auxBA
        let mut best := ms0
        for _ in [1 : reps] do
          let (_, _, _, msi) ← runJitRoOnce cscJit cscAbi bwn2Ro auxBA
          if msi < best then best := msi
        let expCert := encodeBwenCertExplicitFromWork opts.bwn1Tol n p w0
        let (s2cRc, _, s2cHdr, s2cMs0) ← runJitRoOnce cscChkJit cscChkAbi bwn2Ro expCert
        let mut bestChk := s2cMs0
        for _ in [1 : reps] do
          let (_, _, _, msi) ← runJitRoOnce cscChkJit cscChkAbi bwn2Ro expCert
          if msi < bestChk then bestChk := msi
        return (rc0, w0, h0, best, s2cRc, s2cHdr, bestChk)
    let (s2Rc, s2Hdr, s2Ms, denseChkStr) ←
      if cscChkRc == 1 then
        let denseStr ← LeanQbe.Native.RoBuf.withLoaded probBA fun probRo => do
          let primalCert := encodeBwenCertPrimalOnlyFromWork opts.bwn1Tol p cscWork
          let (dRc, _, _, dMs) ← runJitRoOnce chkJit chkAbi probRo primalCert
          return if dRc == 1 then fmtMs dMs else s!"F({dRc})"
        pure (cscChkRc, cscChkHdr, cscChkMs, denseStr)
      else
        LeanQbe.Native.RoBuf.withLoaded probBA fun probRo => do
          let warm2Aux := encodeBwenVsolvAuxFromWork opts.bwn1Tol opts.bwn1MaxIters n p cscWork
          let (s2Rc, _, s2Hdr, s2Ms0) ← runJitRoOnce vsolvJit s2Abi probRo warm2Aux
          let primalCert := encodeBwenCertPrimalOnlyFromWork opts.bwn1Tol p cscWork
          let (chkRc, _, _, chkMs) ← runJitRoOnce chkJit chkAbi probRo primalCert
          let chkStr := if chkRc == 1 then fmtMs chkMs else s!"F({chkRc})"
          return (s2Rc, s2Hdr, s2Ms0, chkStr)
    let (refStr, ratioStr) ← match opts.refBin? with
      | some refBin =>
        let ref ← runRefBin refBin "csc" opts.tmpDir bwn2BA auxBA reps
        let rat := cscMs / (if ref.bestMs > 1e-9 then ref.bestMs else 1e-9)
        ratios := ratios.push rat
        pure (fmtMs ref.bestMs, fmtRatio2 rat)
      | none => pure ("n/a", "n/a")
    let name := (System.FilePath.mk path).fileName.getD path
    let certStr := if cscChkRc == 1 && cscRc == 1 then
        "CERT(csc)"
      else if s2Rc == 1 && cscRc == 1 then
        if s2Hdr.itersOrErr == 0 then "CERT(0-cyc)" else s!"CERT({s2Hdr.itersOrErr})"
      else s!"FAIL(c={cscRc},s2={s2Rc})"
    if s2Rc == 1 && cscRc == 1 then certOk := certOk + 1
    let scrPct := 100.0 * cscHdr.screened.toFloat / (max 1 p).toFloat
    let totMs := cscMs + s2Ms
    if opts.useCscJit then
      IO.println (s!"| {name} | `{n}x{p}` | {fmtMs cscMs} | {fmtMs s2Ms} | {denseChkStr} | " ++
        s!"{fmtMs totMs} | {refStr} | {ratioStr} | {cscHdr.itersOrErr} | " ++
        s!"`{fmtSci2 s2Hdr.gapHi}` | {fmtRatio2 scrPct |>.dropEnd 1}% | {certStr} |")
    else
      IO.println (s!"| {name} | `{n}x{p}` | {fmtRatio2 densPct |>.dropEnd 1}% | {fmtMs cscMs} | " ++
        s!"{refStr} | {ratioStr} | {fmtMs s2Ms} | {denseChkStr} | " ++
        s!"{cscHdr.itersOrErr} | `{fmtSci2 s2Hdr.gapHi}` | {certStr} |")
  if !ratios.isEmpty then
    let mut sumLog := 0.0
    for r in ratios do sumLog := sumLog + Float.log r
    let geo := Float.exp (sumLog / ratios.size.toFloat)
    IO.println (s!"| **Geomean (`{ratios.size}` datasets)** | | | | | **{fmtRatio2 geo}** | " ++
      s!"| | | | `{certOk}/{paths.size}` |")
  IO.println ""

public def main (args : List String) : IO UInt32 := do
  let opts ← parseCliOpts args
  if let some outPath := opts.dumpStage1Path? then
    dumpStage1ImgFile outPath
    return 0
  if let some outPath := opts.dumpCscPath? then
    dumpStage1CscImgFile outPath
    return 0
  let (chkCode, chkEntry, chkJit) ← loadX64CodeImage bwenCheckerImg "bwen_check_bytes"
  let (vsolvCode, vsolvEntry, vsolvJit) ←
    loadX64CodeImage bwenVerifiedSolverImg "bwen_vsolv_solve_and_check_bytes"
  let s1Img := bwenStage1Img
  let (s1Code, s1Entry, s1Jit) ← loadX64CodeImage s1Img "bwen_solve_and_check_bytes"
  let chkEnt : JitEntry := ⟨chkCode, "bwen_check_bytes", chkEntry, chkJit⟩
  let vsolvEnt : JitEntry :=
    ⟨vsolvCode, "bwen_vsolv_solve_and_check_bytes", vsolvEntry, vsolvJit⟩
  let s1Ent : JitEntry := ⟨s1Code, "bwen_solve_and_check_bytes", s1Entry, s1Jit⟩
  let bwn1Paths ← collectBwn1Paths opts
  let chkInterp? ←
    if opts.enableInterp && bwn1Paths.isEmpty && (opts.mode == "all" || opts.mode == "check") then
      some <$> loadInterpModule LeanQbe.T.Examples.NumOpt.Src.Checker.bwenCheckerMod
    else
      pure none
  let vsolvInterp? ←
    if opts.enableInterp && bwn1Paths.isEmpty && (opts.mode == "all" || opts.mode == "vsolv") then
      some <$> loadInterpModule LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver.bwenVerifiedSolverMod
    else
      pure none
  let chkIvMs := match chkInterp? with | some p => fmtMs (p.initNs.toFloat / 1e6) | none => "off"
  let vsIvMs := match vsolvInterp? with | some p => fmtMs (p.initNs.toFloat / 1e6) | none => "off"
  let refStr := opts.refBin?.getD "none"
  IO.println ("# LeanQbe Two-Stage Verified NumOpt Benchmark " ++
    "(`bwenCheckerImg`, `bwenVerifiedSolverImg`, & Stage-1 Celer v2 JIT)")
  IO.println ""
  IO.println (s!"- Closed Verified Checker (`bwenCheckerImg`, 31 fns): " ++
    s!"{bwenCheckerImg.text.size} B, load {fmtMs (chkJit.initNs.toFloat / 1e6)} ms")
  IO.println (s!"- Closed Verified Solver (`bwenVerifiedSolverImg`, 47 fns): " ++
    s!"{bwenVerifiedSolverImg.text.size} B, load {fmtMs (vsolvJit.initNs.toFloat / 1e6)} ms")
  IO.println (s!"- Stage-1 Celer v2 JIT (`bwenStage1Img`): " ++
    s!"{s1Img.text.size} B, load {fmtMs (s1Jit.initNs.toFloat / 1e6)} ms")
  IO.println (s!"- InterpVM reify: checker={chkIvMs} ms, vsolv={vsIvMs} ms " ++
    "(FastInterp=UNSUPPORTED(f64))")
  IO.println s!"- Reference binary (`g++ -O3`): {refStr}"
  IO.println ""
  if !bwn1Paths.isEmpty then
    if opts.mode == "csc-twostage" || opts.useCscJit then
      let (cscCode, cscEntry, cscJit) ←
        loadX64CodeImage bwenStage1CscImg "bwen2_solve_and_check_bytes"
      let (cscChkCode, cscChkEntry, cscChkJit) ←
        loadX64CodeImage bwenCscCheckerImg "bwen_csc_check_bytes"
      let cscEnt : JitEntry := ⟨cscCode, "bwen2_solve_and_check_bytes", cscEntry, cscJit⟩
      let cscChkEnt : JitEntry :=
        ⟨cscChkCode, "bwen_csc_check_bytes", cscChkEntry, cscChkJit⟩
      IO.println (s!"- Stage-1 Sparse CSC JIT (`bwenStage1CscImg`): " ++
        s!"{bwenStage1CscImg.text.size} B, load {fmtMs (cscJit.initNs.toFloat / 1e6)} ms")
      IO.println (s!"- Closed Verified Sparse CSC Checker (`bwenCscCheckerImg`, 33 fns): " ++
        s!"{bwenCscCheckerImg.text.size} B, load {fmtMs (cscChkJit.initNs.toFloat / 1e6)} ms")
      IO.println ""
      runCscTwoStageBench opts bwn1Paths cscEnt cscChkEnt vsolvEnt chkEnt
      return 0
    runRealBwn1Bench opts bwn1Paths s1Ent vsolvEnt chkEnt
    return 0
  let prepared ← prepareAllCases s1Jit
  if opts.mode == "all" || opts.mode == "check" then
    runTable1Checker opts prepared chkEnt chkInterp?
  if opts.mode == "all" || opts.mode == "twostage" || opts.mode == "solve" then
    runTable2TwoStage opts prepared s1Ent vsolvEnt chkEnt
  if opts.mode == "all" || opts.mode == "vsolv" then
    runTable3VerifiedSolver opts prepared vsolvEnt vsolvInterp?
  if let some smallCase := prepared[0]? then
    runAdversarialChecks opts smallCase chkJit vsolvJit chkInterp?
  return 0
