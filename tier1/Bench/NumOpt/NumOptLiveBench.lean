/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.NumOpt.Src.Convex.Checker
import LeanQbe.T.Examples.NumOpt.Src.Stage1Untrusted.Solver
import Bench.NumOpt.Cases
import Common.ExecJit
import Common.MetaBench
import LeanQbe.T.Exec.InterpAdapter

/-!
# `Bench.NumOpt.NumOptBench`: Multi-Engine Certified NumOpt Benchmark (`numopt_bench`)

Benchmarks all 14 Tier-1 (BWEN / ElasticNet / Box-LASSO) and Tier-2 (Elitist L12 / Group /
Sparse-Group LASSO) problems across three engines:
- **LeanQbe x86-64 W^X JIT**: closed kernel-validated `bwenCheckerImg` (`bwen_check_bytes`) and
  `bwenSolverImg` (`bwen_solve_and_check_bytes`).
- **Host `g++ -O3` reference** (`bwen_ref check|solve`) run on the exact same binary buffers.
- **Verified `InterpVM`** (`bwenCheckerMod` on small/medium cases, `bwenSolverMod` on `20x40`).
  (`FastInterp` / `Pack64VM` is integer-only and does not support `.float .d`.)

Produces:
- **Table 1**: Standalone `bwen_check_bytes` latency & exact bit-for-bit parity on
  `(rc, D_lo, P_hi, gap_hi, screened)` using `(beta, theta)` extracted via `NativeAbi.buf2Out`.
- **Table 2**: Full multi-tier `bwen_solve_and_check_bytes` latency, `JIT / g++ -O3` ratio,
  iteration count, certified `gap_hi`, screened fraction, and Anderson `m=5` vs Monotone `m=0`.
- **Adversarial sanity check**: verifies `rc == 0` and exact `err_code` parity on corrupt header,
  non-finite primal `beta`, and unsatisfiable `tol = 0.0`.
-/

set_option autoImplicit false

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec
open Common.ExecJit Common.MetaBench
open Bench.NumOpt.Cases

private structure CliOpts where
  refBin? : Option String := none
  mode : String := "all"
  interpCheckMaxNp : Nat := 10000
  interpSolveMaxNp : Nat := 1000
  enableInterp : Bool := true
  repsCheckOverride? : Option Nat := none
  repsSolveOverride? : Option Nat := none
  strictSolveParity : Bool := false
  tmpDir : System.FilePath := "/tmp/numopt_bench_ref"
  bwn1Files : Array String := #[]
  bwn1Tol : Float := 1e-10
  scaleTol : Bool := false
  numaPin : Bool := true
  deriving Inhabited

private def parseCliOpts (args : List String) : IO CliOpts := do
  let mut opts : CliOpts := {}
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--ref" :: p :: tl =>
      opts := { opts with refBin? := some p }; rest := tl
    | "--mode" :: m :: tl =>
      unless m == "all" || m == "check" || m == "solve" do
        throw (IO.userError s!"unknown --mode '{m}' (expected all|check|solve)")
      opts := { opts with mode := m }; rest := tl
    | "--interp-check-max" :: nStr :: tl =>
      let some v := nStr.toNat?
        | throw (IO.userError s!"invalid --interp-check-max '{nStr}'")
      opts := { opts with interpCheckMaxNp := v }; rest := tl
    | "--interp-solve-max" :: nStr :: tl =>
      let some v := nStr.toNat?
        | throw (IO.userError s!"invalid --interp-solve-max '{nStr}'")
      opts := { opts with interpSolveMaxNp := v }; rest := tl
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
    | "--tol" :: tStr :: tl =>
      let t := if tStr == "1e-6" then 1e-6 else if tStr == "1e-8" then 1e-8 else 1e-10
      opts := { opts with bwn1Tol := t }; rest := tl
    | "--scale-tol" :: tl =>
      opts := { opts with scaleTol := true }; rest := tl
    | "--no-numa-pin" :: tl =>
      opts := { opts with numaPin := false }; rest := tl
    | "--help" :: _ | "-h" :: _ =>
      IO.println
        ("Usage: numopt_bench [--ref <bwen_ref>] [--mode all|check|solve] " ++
         "[--interp-check-max N] [--interp-solve-max N] [--no-interp] " ++
         "[--reps-check R] [--reps-solve R] [--strict-solve-parity] [<bwen_ref>]")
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

private structure LiveJitEntry where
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

/-- Zero-`mmap` execution via `RoBuf` + reusable `WorkBuf` (`Code.runWithRoAndWork`). -/
private def runLiveWorkOnce (je : LiveJitEntry) (abi : NativeAbi)
    (probRo : LeanQbe.Native.RoBuf) (in2BA : ByteArray) :
    IO (UInt64 × ByteArray × BwenOutHeader × Float) := do
  let wLen := abi.scratch[0]?.getD 64
  let rLen := (abi.outs[0]?.map Prod.snd).getD 64
  LeanQbe.Native.WorkBuf.withLoaded in2BA 0 fun in2W =>
    LeanQbe.Native.WorkBuf.withAlloc wLen fun outW => do
      let args : Array LeanQbe.Native.WorkArg :=
        #[.roPtr 0, .roLen 0, .workPtr 0, .imm in2BA.size.toUInt64, .workPtr 1, .imm wLen.toUInt64]
      let t0 ← IO.monoNanosNow
      let res ← je.code.runWithRoAndWork je.entryOff #[probRo] #[in2W, outW] #[] args #[]
      let t1 ← IO.monoNanosNow
      let outBA ← outW.read 0 rLen
      let some hdr := decodeBwenOutHeader outBA
        | throw (IO.userError s!"{je.fn}: output buffer too short ({outBA.size} B)")
      return (res.rc, outBA, hdr, (t1 - t0).toFloat / 1e6)

/-- Zero-`mmap` best-of-`reps` timing over `iters` inner calls using reusable `WorkBuf`s. -/
private def measureLiveWorkBestMs (je : LiveJitEntry) (abi : NativeAbi)
    (probRo : LeanQbe.Native.RoBuf) (in2BA : ByteArray) (reps iters : Nat)
    (expectedRc : UInt64 := 1) : IO Float := do
  let nReps := max 1 reps
  let nIters := max 1 iters
  let wLen := abi.scratch[0]?.getD 64
  LeanQbe.Native.WorkBuf.withLoaded in2BA 0 fun in2W =>
    LeanQbe.Native.WorkBuf.withAlloc wLen fun outW => do
      let args : Array LeanQbe.Native.WorkArg :=
        #[.roPtr 0, .roLen 0, .workPtr 0, .imm in2BA.size.toUInt64, .workPtr 1, .imm wLen.toUInt64]
      let warm ← je.code.runWithRoAndWork je.entryOff #[probRo] #[in2W, outW] #[] args #[]
      unless warm.rc == expectedRc do
        throw (IO.userError s!"{je.fn} warmup rc={warm.rc} (expected {expectedRc})")
      let mut bestNs : Nat := 10 ^ 18
      for _ in [0 : nReps] do
        let t0 ← IO.monoNanosNow
        let mut acc : UInt64 := 0
        for _ in [0 : nIters] do
          let res ← je.code.runWithRoAndWork je.entryOff #[probRo] #[in2W, outW] #[] args #[]
          unless res.rc == expectedRc do
            throw (IO.userError s!"{je.fn} unexpected rc={res.rc} (expected {expectedRc})")
          acc := acc + res.rc
        let t1 ← IO.monoNanosNow
        if acc == 0 && expectedRc != 0 then IO.eprintln "unreachable"
        let dt := t1 - t0
        if dt < bestNs then bestNs := dt
      return (Float.ofNat bestNs / 1e6) / Float.ofNat nIters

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
  certBA : ByteArray
  solHdr : BwenOutHeader
  deriving Inhabited

private def prepareAllCases (solJit : CompiledProgram) : IO (Array PreparedCase) := do
  let mut out := Array.emptyWithCapacity allBenchCases.size
  for c in allBenchCases do
    let bp := c.buildProb
    let probBA := encodeBwenProbBytes bp
    unless probBA.size == c.probBytesSize do
      throw (IO.userError s!"{c.id}: prob size {probBA.size} != {c.probBytesSize}")
    let auxBA := encodeBwenAuxBytes c.tol c.maxIters c.andersonM
    let swLen := c.solverWorkBytes
    let solOutLen := c.solverOutSliceBytes
    let (rc, solWork, solHdr, _) ← runProgOnce solJit "bwen_solve_and_check_bytes"
      (NativeAbi.buf2Out swLen solOutLen) #[probBA, auxBA]
    unless rc == 1 && solHdr.status == 1 do
      throw (IO.userError s!"{c.id}: JIT solver extraction failed (rc={rc})")
    unless solWork.size == solOutLen do
      throw (IO.userError s!"{c.id}: solWork size {solWork.size} != {solOutLen}")
    let certBA := encodeBwenCertFromWork c.tol c.n c.p solWork
    let wantCertLen := 16 + (c.p + c.n) * 8
    unless certBA.size == wantCertLen do
      throw (IO.userError s!"{c.id}: cert size {certBA.size} != {wantCertLen}")
    out := out.push { spec := c, probBA, auxBA, certBA, solHdr }
  return out

private def runTable1Checker (opts : CliOpts) (cases : Array PreparedCase)
    (chkJit : LiveJitEntry) (chkInterp? : Option CompiledProgram) : IO Unit := do
  IO.println "## Table 1: Standalone Verified Checker (`bwen_check_bytes`, Zero-Mmap `WorkBuf`)"
  IO.println ""
  IO.println ("| Case | `n x p` | JIT (ms) | `g++ -O3` (ms) | JIT/`g++` " ++
    "| `InterpVM` (ms) | `gap_hi` | Parity |")
  IO.println "|---|---:|---:|---:|---:|---:|---:|:---:|"
  let mut logRatioSum : Float := 0.0
  let mut ratioCount : Nat := 0
  let mut exactCount : Nat := 0
  for pc in cases do
    let c := pc.spec
    let cwLen := c.checkWorkBytes
    let abi := NativeAbi.buf2Out cwLen 64
    let reps := opts.repsCheckOverride?.getD c.checkReps
    let (jitHdr, jitMs) ← LeanQbe.Native.RoBuf.withLoaded pc.probBA fun probRo => do
      let (jitRc, _, jitHdr, _) ← runLiveWorkOnce chkJit abi probRo pc.certBA
      unless jitRc == 1 && jitHdr.status == 1 do
        throw (IO.userError s!"Table 1 {c.id}: JIT checker failed (rc={jitRc})")
      unless jitHdr.dLoBits == pc.solHdr.dLoBits && jitHdr.pHiBits == pc.solHdr.pHiBits &&
             jitHdr.gapHiBits == pc.solHdr.gapHiBits do
        throw (IO.userError s!"Table 1 {c.id}: checker/solver header mismatch")
      let jitMs ← measureLiveWorkBestMs chkJit abi probRo pc.certBA reps c.checkIters 1
      return (jitHdr, jitMs)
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
           s!"gap={u64ToHex16 jitHdr.gapHiBits}/{u64ToHex16 ref.gapHiBits} " ++
           s!"scr={jitHdr.screened}/{ref.screened}"))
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
      s!"| {c.label} | `{c.n}x{c.p}` | {fmtMs jitMs} | {refMsStr} | {ratioStr} " ++
      s!"| {interpStr} | `{fmtSci2 jitHdr.gapHi}` | {parityNote} |")
  if ratioCount > 0 then
    let geo := Float.exp (logRatioSum / ratioCount.toFloat)
    IO.println (s!"| **Geomean (`{ratioCount}` cases)** | | | | " ++
      s!"**{fmtRatio2 geo}** | | | `{exactCount}/{cases.size}` |")
  IO.println ""

private def runTable2Solver (opts : CliOpts) (cases : Array PreparedCase)
    (solJit : LiveJitEntry) (solInterp? : Option CompiledProgram) : IO Unit := do
  IO.println ("## Table 2: Full Multi-Tier Solver + Checker " ++
    "(`bwen_solve_and_check_bytes`, Zero-Mmap `WorkBuf`)")
  IO.println ""
  IO.println ("| Case | `n x p` | AA | JIT (ms) | `g++ -O3` (ms) | JIT/`g++` " ++
    "| `InterpVM` (ms) | Iters | `gap_hi` | Screened | Parity |")
  IO.println "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|"
  let mut logRatioSum : Float := 0.0
  let mut ratioCount : Nat := 0
  let mut exactCount : Nat := 0
  let mut c80AaMs : Option Float := none
  let mut c80MonoMs : Option Float := none
  let mut c70AaMs : Option Float := none
  let mut c70MonoMs : Option Float := none
  for pc in cases do
    let c := pc.spec
    let swLen := c.solverWorkBytes
    let abi := NativeAbi.buf2Out swLen 64
    let reps := opts.repsSolveOverride?.getD c.solveReps
    let (jitHdr, jitMs) ← LeanQbe.Native.RoBuf.withLoaded pc.probBA fun probRo => do
      let (jitRc, _, jitHdr, _) ← runLiveWorkOnce solJit abi probRo pc.auxBA
      unless jitRc == 1 && jitHdr.status == 1 do
        throw (IO.userError s!"Table 2 {c.id}: JIT solver failed (rc={jitRc})")
      let jitMs ← measureLiveWorkBestMs solJit abi probRo pc.auxBA reps 1 1
      return (jitHdr, jitMs)
    if c.id == "lasso_c80_aa" then c80AaMs := some jitMs
    if c.id == "lasso_c80_mono" then c80MonoMs := some jitMs
    if c.id == "lasso_c70_aa" then c70AaMs := some jitMs
    if c.id == "lasso_c70_mono" then c70MonoMs := some jitMs
    let mut refMsStr := "—"
    let mut ratioStr := "—"
    let mut parityNote := "CERT(1)"
    let mut isExact := true
    if let some refBin := opts.refBin? then
      let ref ← runRefBin refBin "solve" opts.tmpDir pc.probBA pc.auxBA reps
      unless ref.rc == 1 do
        throw (IO.userError s!"Table 2 {c.id}: bwen_ref solve returned rc={ref.rc}")
      let exactRef := headerRefSolveParity jitHdr ref
      if !exactRef then
        isExact := false
        if opts.strictSolveParity then
          throw (IO.userError
            (s!"Table 2 {c.id}: solve bit mismatch JIT vs bwen_ref: " ++
             s!"iters={jitHdr.itersOrErr}/{ref.itersOrErr} " ++
             s!"gap={u64ToHex16 jitHdr.gapHiBits}/{u64ToHex16 ref.gapHiBits} " ++
             s!"scr={jitHdr.screened}/{ref.screened}"))
        parityNote := s!"CERT(it:{jitHdr.itersOrErr}/{ref.itersOrErr})"
      else
        parityNote := "EXACT"
      refMsStr := fmtMs ref.bestMs
      if ref.bestMs > 0.0 then
        let r := jitMs / ref.bestMs
        ratioStr := fmtRatio2 r
        if r > 0.0 then
          logRatioSum := logRatioSum + Float.log r
          ratioCount := ratioCount + 1
    let mut interpStr := "—"
    if let some solInterp := solInterp? then
      if c.n * c.p ≤ opts.interpSolveMaxNp then
        let (ivRc, _, ivHdr, ivMs) ←
          runProgOnce solInterp "bwen_solve_and_check_bytes" abi #[pc.probBA, pc.auxBA]
        unless ivRc == 1 && headerBitParityCheck jitHdr ivHdr &&
               jitHdr.itersOrErr == ivHdr.itersOrErr do
          throw (IO.userError s!"Table 2 {c.id}: InterpVM bit mismatch vs JIT (rc={ivRc})")
        interpStr := fmtMs ivMs
        if isExact then
          parityNote := if opts.refBin?.isSome then "EXACT(3)" else "EXACT(2)"
    if isExact then exactCount := exactCount + 1
    let scrPct := fmtPct1 jitHdr.screened.toNat c.p
    IO.println (
      s!"| {c.label} | `{c.n}x{c.p}` | {c.andersonM} | {fmtMs jitMs} | {refMsStr} " ++
      s!"| {ratioStr} | {interpStr} | {jitHdr.itersOrErr} | `{fmtSci2 jitHdr.gapHi}` " ++
      s!"| {scrPct} | {parityNote} |")
  if ratioCount > 0 then
    let geo := Float.exp (logRatioSum / ratioCount.toFloat)
    IO.println (s!"| **Geomean (`{ratioCount}` cases)** | | | | | **{fmtRatio2 geo}** " ++
      s!"| | | | | `{exactCount}/{cases.size}` |")
  if let (some aa, some mono) := (c80AaMs, c80MonoMs) then
    if aa > 0.0 then
      IO.println (s!"\n- Anderson `m=5` vs Monotone `m=0` (`200x2000 corr=0.80`, JIT): " ++
        s!"{fmtMs aa} ms vs {fmtMs mono} ms ({fmtRatio2 (mono / aa)} speedup)")
  if let (some aa, some mono) := (c70AaMs, c70MonoMs) then
    if aa > 0.0 then
      IO.println (s!"- Anderson `m=5` vs Monotone `m=0` (`500x500 corr=0.70`, JIT): " ++
        s!"{fmtMs aa} ms vs {fmtMs mono} ms ({fmtRatio2 (mono / aa)} speedup)")
  IO.println ""

private def runAdversarialChecks (opts : CliOpts) (smallCase : PreparedCase)
    (chkJit : CompiledProgram) (chkInterp? : Option CompiledProgram) : IO Unit := do
  let c := smallCase.spec
  let abi := NativeAbi.buf2Out c.checkWorkBytes 64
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
    let (jitRc, _, jitHdr, _) ← runProgOnce chkJit "bwen_check_bytes" abi #[pBA, cBA]
    unless jitRc == 0 && jitHdr.status == 0 && jitHdr.itersOrErr == wantErr do
      throw (IO.userError
        s!"Adversarial {tag}: JIT got rc={jitRc} err={jitHdr.itersOrErr} (expected 0/{wantErr})")
    if let some chkInterp := chkInterp? then
      let (ivRc, _, ivHdr, _) ← runProgOnce chkInterp "bwen_check_bytes" abi #[pBA, cBA]
      unless ivRc == 0 && ivHdr.itersOrErr == wantErr do
        throw (IO.userError
          s!"Adversarial {tag}: InterpVM got rc={ivRc} err={ivHdr.itersOrErr}")
    if let some refBin := opts.refBin? then
      let ref ← runRefBin refBin "check" opts.tmpDir pBA cBA 1
      unless ref.rc == 0 && ref.itersOrErr == wantErr do
        throw (IO.userError
          s!"Adversarial {tag}: bwen_ref got rc={ref.rc} err={ref.itersOrErr}")
    summary := summary.push s!"{tag}(rc=0,err={wantErr})"
  IO.println s!"Adversarial sanity checks: OK [{String.intercalate ", " summary.toList}]"

private def detectSock0CpuList : IO (Nat × String) := do
  try
    let raw ← IO.FS.readFile "/sys/devices/system/node/node0/cpulist"
    let s := raw.trimAscii.toString
    if s.isEmpty then return (1, "")
    let mut cnt := 0
    for tok in s.splitOn "," do
      match tok.trimAscii.toString.splitOn "-" with
      | [a] => if a.toNat?.isSome then cnt := cnt + 1
      | [a, b] =>
        if let (some lo, some hi) := (a.toNat?, b.toNat?) then
          if hi >= lo then cnt := cnt + (hi - lo + 1)
      | _ => pure ()
    return (max 1 cnt, s)
  catch _ => return (1, "")

private def pinLiveToSock0 (cpuList : String) : IO Bool := do
  if cpuList.isEmpty then return false
  try
    let stat ← IO.FS.readFile "/proc/self/stat"
    let some pidTok := (stat.splitOn " ").head? | return false
    let out ← IO.Process.output { cmd := "taskset", args := #["-apc", cpuList, pidTok] }
    return out.exitCode == 0
  catch _ => return false

public def main (args : List String) : IO UInt32 := do
  let opts ← parseCliOpts args
  let (sock0Log, sock0List) ← detectSock0CpuList
  let pinned ← if opts.numaPin then pinLiveToSock0 sock0List else pure false
  let (bwenCheckerImg, chkCode, chkOff, chkJit) ←
    loadX64ModuleProgram LeanQbe.T.Examples.NumOpt.Src.Checker.bwenCheckerMod "bwen_check_bytes"
  let (bwenSolverImg, solCode, solOff, solJit) ←
    loadX64ModuleProgram LeanQbe.T.Examples.NumOpt.Src.Solver.bwenSolverMod
      "bwen_solve_and_check_bytes"
  let chkEnt : LiveJitEntry := ⟨chkCode, "bwen_check_bytes", chkOff, chkJit⟩
  let solEnt : LiveJitEntry := ⟨solCode, "bwen_solve_and_check_bytes", solOff, solJit⟩
  let chkInterp? ←
    if opts.enableInterp && (opts.mode == "all" || opts.mode == "check") then
      some <$> loadInterpModule LeanQbe.T.Examples.NumOpt.Src.Checker.bwenCheckerMod
    else
      pure none
  let solInterp? ←
    if opts.enableInterp && (opts.mode == "all" || opts.mode == "solve") then
      some <$> loadInterpModule LeanQbe.T.Examples.NumOpt.Src.Solver.bwenSolverMod
    else
      pure none
  let chkIvMs := match chkInterp? with | some p => fmtMs (p.initNs.toFloat / 1e6) | none => "off"
  let solIvMs := match solInterp? with | some p => fmtMs (p.initNs.toFloat / 1e6) | none => "off"
  let refStr := opts.refBin?.getD "none"
  let chkLoadMs := fmtMs (chkJit.initNs.toFloat / 1e6)
  let solLoadMs := fmtMs (solJit.initNs.toFloat / 1e6)
  IO.println ("# LeanQbe Verified NumOpt Benchmark " ++
    "(`bwen_check_bytes` & `bwen_solve_and_check_bytes`)")
  IO.println ""
  IO.println (s!"- JIT Checker (`bwenCheckerImg`): " ++
    s!"{bwenCheckerImg.text.size} B, load {chkLoadMs} ms")
  IO.println (s!"- JIT Solver (`bwenSolverImg`): " ++
    s!"{bwenSolverImg.text.size} B, load {solLoadMs} ms")
  IO.println (s!"- InterpVM reify: checker={chkIvMs} ms, solver={solIvMs} ms " ++
    "(FastInterp=UNSUPPORTED(f64))")
  IO.println s!"- Reference binary (`g++ -O3`): {refStr}"
  let pinStr := if pinned then s!"pinned({sock0List})" else "unpinned"
  IO.println s!"- C-NUMA Socket-0 policy: node0_cpus={sock0Log}, {pinStr}"
  IO.println ""
  if !opts.bwn1Files.isEmpty then
    IO.println ("## Table 3: Real Academic & External `.bwn1` Datasets " ++
      s!"(tol = {fmtSci2 opts.bwn1Tol})")
    IO.println ""
    IO.println ("| Dataset | `n x p` | JIT (ms) | `g++ -O3` (ms) | JIT/`g++` | " ++
      "Iters | `gap_hi` | Screened | Cert |")
    IO.println "|---|---:|---:|---:|---:|---:|---:|---:|:---:|"
    let mut ratios : Array Float := #[]
    for path in opts.bwn1Files do
      let probBA ← IO.FS.readBinFile path
      let n := (Bench.NumOpt.Cases.readU64LE probBA 16).toNat
      let p := (Bench.NumOpt.Cases.readU64LE probBA 24).toNat
      let ng := (Bench.NumOpt.Cases.readU64LE probBA 32).toNat
      let effTol := if opts.scaleTol then bwn1ScaleNormTol probBA opts.bwn1Tol else opts.bwn1Tol
      let auxBA := encodeBwenAuxBytes effTol 10000 5
      let sw := bwenSolverWorkBytes n p ng 5 + 8 * (8 * n + 10000)
      let abi := NativeAbi.buf2Out sw 64
      let reps := opts.repsSolveOverride?.getD 3
      let (jitRc, jitHdr, jitMs) ← LeanQbe.Native.RoBuf.withLoaded probBA fun probRo => do
        let (rc0, _, hdr0, ms0) ← runLiveWorkOnce solEnt abi probRo auxBA
        let mut best := ms0
        for _ in [1:reps] do
          let (_, _, _, msi) ← runLiveWorkOnce solEnt abi probRo auxBA
          if msi < best then best := msi
        return (rc0, hdr0, best)
      let (refStr, ratioStr) ← match opts.refBin? with
        | none => pure ("—", "—")
        | some rb =>
          let ref ← runRefBin rb "solve" opts.tmpDir probBA auxBA reps
          let ratio := jitMs / (if ref.bestMs > 1e-9 then ref.bestMs else 1e-9)
          ratios := ratios.push ratio
          pure (fmtMs ref.bestMs, fmtRatio2 ratio)
      let name := (System.FilePath.mk path).fileName.getD path
      let certTag := if jitRc == 1 then "CERT" else s!"FAIL({jitRc})"
      IO.println (s!"| {name} | `{n}x{p}` | {fmtMs jitMs} | {refStr} | {ratioStr} | " ++
        s!"{jitHdr.itersOrErr} | `{fmtSci2 (Float.ofBits jitHdr.gapHiBits)}` | " ++
        s!"{fmtPct1 jitHdr.screened.toNat p} | {certTag} |")
    if !ratios.isEmpty then
      let mut logSum := 0.0
      for r in ratios do logSum := logSum + Float.log r
      let gm := Float.exp (logSum / ratios.size.toFloat)
      IO.println (s!"| **Geomean (`{ratios.size}` real datasets)** | | | | " ++
        s!"**{fmtRatio2 gm}** | | | | |")
    IO.println ""
    return 0
  let prepared ← prepareAllCases solJit
  if opts.mode == "all" || opts.mode == "check" then
    runTable1Checker opts prepared chkEnt chkInterp?
  if opts.mode == "all" || opts.mode == "solve" then
    runTable2Solver opts prepared solEnt solInterp?
  if let some smallCase := prepared[0]? then
    runAdversarialChecks opts smallCase chkJit chkInterp?
  return 0
