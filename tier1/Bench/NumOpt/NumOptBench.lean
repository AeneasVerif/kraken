/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.NumOpt.Amd64.CheckerImg
import LeanQbe.T.Examples.NumOpt.Amd64.CscCheckerImg
import LeanQbe.T.Examples.NumOpt.Amd64.DualShardImg
import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512Img
import LeanQbe.T.Examples.NumOpt.Amd64.SolverImg
import LeanQbe.T.Examples.NumOpt.Amd64.Stage1.Stage1Img
import LeanQbe.T.Examples.NumOpt.Amd64.Stage1.Stage1Avx512Img
import LeanQbe.T.Examples.NumOpt.Amd64.Stage1.Stage1CscImg
import LeanQbe.T.Examples.NumOpt.Amd64.Stage1.Stage1F32Img
import LeanQbe.T.Examples.NumOpt.Src.Convex.Checker
import LeanQbe.T.Examples.NumOpt.Src.Convex.DualShard
import LeanQbe.T.Examples.NumOpt.Src.Convex.DualShardAvx512
import LeanQbe.T.Examples.NumOpt.Src.Stage1Untrusted.Solver
import LeanQbe.T.Examples.NumOpt.Src.Stage1Untrusted.CscSolver
import LeanQbe.T.Examples.NumOpt.Src.Stage1Untrusted.MixedPrecF32
import LeanQbe.T.Examples.NumOpt.Src.Convex.VerifiedSolver
import LeanQbe.T.InlinePlan
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.AsmV2.CodeImageBridge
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
open LeanQbe.T.Examples.NumOpt.Amd64.DualShardImg
open LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512Img
open LeanQbe.T.Examples.NumOpt.Amd64.SolverImg
open LeanQbe.T.Examples.NumOpt.Amd64.Stage1.Stage1Img
open LeanQbe.T.Examples.NumOpt.Amd64.Stage1.Stage1Avx512Img
open LeanQbe.T.Examples.NumOpt.Amd64.Stage1.Stage1CscImg
open LeanQbe.T.Examples.NumOpt.Amd64.Stage1.Stage1F32Img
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
  dumpStage1Avx512Path? : Option String := none
  dumpCscPath? : Option String := none
  dumpF32Path? : Option String := none
  forceAvx512? : Option Bool := none
  useCscJit : Bool := false
  autoCsc : Bool := true
  dsShardsOverride? : Option Nat := none
  scaleTol : Bool := false
  numaPin : Bool := true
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
          m == "twostage" || m == "csc-twostage" || m == "dualshard" ||
          m == "f32-twostage" do
        throw (IO.userError
          (s!"unknown --mode '{m}' (expected all|check|solve|vsolv|twostage|" ++
           "csc-twostage|dualshard|f32-twostage)"))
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
    | "--dump-stage1-avx512" :: outPath :: tl =>
      opts := { opts with dumpStage1Avx512Path? := some outPath }; rest := tl
    | "--dump-csc" :: outPath :: tl =>
      opts := { opts with dumpCscPath? := some outPath }; rest := tl
    | "--dump-f32" :: outPath :: tl =>
      opts := { opts with dumpF32Path? := some outPath }; rest := tl
    | "--force-avx2" :: tl =>
      opts := { opts with forceAvx512? := some false }; rest := tl
    | "--force-avx512" :: tl =>
      opts := { opts with forceAvx512? := some true }; rest := tl
    | "--csc-jit" :: tl =>
      opts := { opts with useCscJit := true }; rest := tl
    | "--no-auto-csc" :: tl =>
      opts := { opts with autoCsc := false }; rest := tl
    | "--shards" :: sStr :: tl =>
      let some v := sStr.toNat?
        | throw (IO.userError s!"invalid --shards '{sStr}'")
      opts := { opts with dsShardsOverride? := some (max 1 v) }; rest := tl
    | "--scale-tol" :: tl =>
      opts := { opts with scaleTol := true }; rest := tl
    | "--no-numa-pin" :: tl =>
      opts := { opts with numaPin := false }; rest := tl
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

private def hasCpuAvx512 : IO Bool := do
  try
    let txt ← IO.FS.readFile "/proc/cpuinfo"
    for line in txt.splitOn "\n" do
      if line.startsWith "flags" then
        let toks := line.splitOn " "
        let ok := toks.contains "avx512f" && toks.contains "avx512dq" && toks.contains "avx512vl"
        return ok
    return false
  catch _ =>
    return false

private structure DualShardEntries where
  code : LeanQbe.Native.Code
  singleOff : Nat
  workerOff : Nat
  reduceOff : Nat
  loadNs : Nat
  isAvx512 : Bool
  imgBytes : Nat

private def loadDualShardEntries (useAvx512 : Bool) : IO DualShardEntries := do
  let (img, sNm, wNm, rNm) :=
    if useAvx512 then
      (bwenDualShardAvx512Img,
       "bwen_dual_shard_v8_check_single_bytes",
       "bwen_dual_shard_v8_worker_bytes",
       "bwen_dual_shard_v8_reduce_bytes")
    else
      (bwenDualShardImg,
       "bwen_dual_shard_check_single_bytes",
       "bwen_dual_shard_worker_bytes",
       "bwen_dual_shard_reduce_bytes")
  let some singleOff := img.entry? sNm
    | throw (IO.userError s!"missing '{sNm}' in DualShard CodeImage")
  let some workerOff := img.entry? wNm
    | throw (IO.userError s!"missing '{wNm}' in DualShard CodeImage")
  let some reduceOff := img.entry? rNm
    | throw (IO.userError s!"missing '{rNm}' in DualShard CodeImage")
  let t0 ← IO.monoNanosNow
  let code ← LeanQbe.Native.Code.load .x86_64 img.text
  let t1 ← IO.monoNanosNow
  return {
    code, singleOff, workerOff, reduceOff,
    loadNs := t1 - t0, isAvx512 := useAvx512, imgBytes := img.text.size
  }

private def parseCpuListIds (raw : String) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for tok in raw.trimAscii.toString.splitOn "," do
    let t := tok.trimAscii.toString
    if !t.isEmpty then
      let parts := t.splitOn "-"
      match parts with
      | [a] =>
        if let some v := a.toNat? then out := out.push v
      | [a, b] =>
        if let (some lo, some hi) := (a.toNat?, b.toNat?) then
          for c in [lo : hi + 1] do out := out.push c
      | _ => pure ()
  return out

private def formatCpuList (cpus : Array Nat) : String := Id.run do
  if cpus.isEmpty then return ""
  let sorted := cpus.qsort (· < ·)
  let mut segs : Array String := #[]
  let mut lo := sorted[0]!
  let mut hi := lo
  for i in [1 : sorted.size] do
    let c := sorted[i]!
    if c == hi + 1 then
      hi := c
    else if c != hi then
      segs := segs.push (if lo == hi then toString lo else s!"{lo}-{hi}")
      lo := c; hi := c
  segs := segs.push (if lo == hi then toString lo else s!"{lo}-{hi}")
  return String.intercalate "," segs.toList

/-- Detect Socket-0 physical CPUs from `/sys/devices/system/node/node0/cpulist` + `/proc/cpuinfo`.
Returns `(sock0PhysCores, cpuListStr)`. -/
private def detectSock0Topology : IO (Nat × String) := do
  let node0Cpus ← try
    let raw ← IO.FS.readFile "/sys/devices/system/node/node0/cpulist"
    pure (parseCpuListIds raw)
  catch _ => pure #[]
  let physCpus ← try
    let txt ← IO.FS.readFile "/proc/cpuinfo"
    let mut phys : Array Nat := #[]
    let mut seen : Array (Int × Int) := #[]
    let mut curCpu : Option Nat := none
    let mut curPkg : Int := -1
    let mut curCore : Int := -1
    let flush := fun (c? : Option Nat) (pkg core : Int)
        (pArr : Array Nat) (sArr : Array (Int × Int)) =>
      match c? with
      | none => (pArr, sArr)
      | some c =>
        let onS0 := if node0Cpus.isEmpty then pkg <= 0 else node0Cpus.contains c
        if !onS0 then (pArr, sArr)
        else
          let key : Int × Int := if core >= 0 then (pkg, core) else (0, Int.ofNat c)
          if sArr.contains key then (pArr, sArr)
          else (pArr.push c, sArr.push key)
    for line in txt.splitOn "\n" do
      if line.trimAscii.toString.isEmpty then
        let (p', s') := flush curCpu curPkg curCore phys seen
        phys := p'; seen := s'
        curCpu := none; curPkg := -1; curCore := -1
      else
        let parts := line.splitOn ":"
        if parts.length >= 2 then
          let k := parts[0]!.trimAscii.toString
          let vStr := parts[1]!.trimAscii.toString
          if k == "processor" then curCpu := vStr.toNat?
          else if k == "physical id" then
            if let some v := vStr.toNat? then curPkg := Int.ofNat v
          else if k == "core id" then
            if let some v := vStr.toNat? then curCore := Int.ofNat v
    let (p', _) := flush curCpu curPkg curCore phys seen
    pure p'
  catch _ => pure #[]
  let chosen := if !physCpus.isEmpty then physCpus else node0Cpus
  if !chosen.isEmpty then
    return (chosen.size, formatCpuList chosen)
  return (1, "")

/-- Pin this process and all its threads (`IO.asTask` pool) to Socket-0 CPUs via `taskset -apc`. -/
private def pinProcessToSock0 (cpuList : String) : IO Bool := do
  if cpuList.isEmpty then return false
  try
    let stat ← IO.FS.readFile "/proc/self/stat"
    let some pidTok := (stat.splitOn " ").head? | return false
    let out ← IO.Process.output { cmd := "taskset", args := #["-apc", cpuList, pidTok] }
    return out.exitCode == 0
  catch _ => return false

private def effectiveShardCount (opts : CliOpts) (n p ng sock0Cores : Nat) : Nat :=
  let targetN := if ng == 0 then p else ng
  match opts.dsShardsOverride? with
  | some t => max 1 (min targetN (max 1 t))
  | none => wireshardPolicyThreads n p ng sock0Cores true

private def runProgOnce (prog : CompiledProgram) (fn : Sym) (abi : NativeAbi)
    (inputs : Array ByteArray) : IO (UInt64 × ByteArray × BwenOutHeader × Float) := do
  match ← prog.runRaw fn abi inputs none with
  | .error e => throw (IO.userError s!"{fn} ({reprStr prog.engine}) failed: {reprStr e}")
  | .ok out =>
    let outBA := out.outputs[0]?.getD ByteArray.empty
    let some hdr := decodeBwenOutHeader outBA
      | throw (IO.userError s!"{fn}: output buffer too short ({outBA.size} B)")
    return (out.rc, outBA, hdr, out.telemetry.execNs.toFloat / 1e6)

/-- Zero-`mmap` execution of a 6-arg `(prob, plen, in2, i2len, work, wlen)` JIT entry using
pre-mapped `probRo` (`RoBuf`) and reusable `in2Work` / `outWork` (`WorkBuf`s). -/
private def runJitWorkOnce (je : JitEntry) (probRo : LeanQbe.Native.RoBuf)
    (in2Work : LeanQbe.Native.WorkBuf) (in2Len : Nat)
    (outWork : LeanQbe.Native.WorkBuf) (outLen readLen : Nat) :
    IO (UInt64 × ByteArray × BwenOutHeader × Float) := do
  let args : Array LeanQbe.Native.WorkArg :=
    #[.roPtr 0, .roLen 0, .workPtr 0, .imm in2Len.toUInt64, .workPtr 1, .imm outLen.toUInt64]
  let t0 ← IO.monoNanosNow
  let res ← je.code.runWithRoAndWork je.entryOff #[probRo] #[in2Work, outWork] #[] args #[]
  let t1 ← IO.monoNanosNow
  let outBA ← outWork.read 0 readLen
  let some hdr := decodeBwenOutHeader outBA
    | throw (IO.userError s!"{je.fn}: output buffer too short ({outBA.size} B)")
  return (res.rc, outBA, hdr, (t1 - t0).toFloat / 1e6)

/-- Zero-`mmap` best-of-`reps` timing over `iters` inner calls on reusable `WorkBuf`s. -/
private def measureJitWorkBestMs (je : JitEntry) (probRo : LeanQbe.Native.RoBuf)
    (in2Work : LeanQbe.Native.WorkBuf) (in2Len : Nat)
    (outWork : LeanQbe.Native.WorkBuf) (outLen reps iters : Nat)
    (expectedRc : UInt64 := 1) : IO Float := do
  let nReps := max 1 reps
  let nIters := max 1 iters
  let args : Array LeanQbe.Native.WorkArg :=
    #[.roPtr 0, .roLen 0, .workPtr 0, .imm in2Len.toUInt64, .workPtr 1, .imm outLen.toUInt64]
  let warm ← je.code.runWithRoAndWork je.entryOff #[probRo] #[in2Work, outWork] #[] args #[]
  unless warm.rc == expectedRc do
    throw (IO.userError s!"{je.fn} warmup rc={warm.rc} (expected {expectedRc})")
  let mut bestNs : Nat := 10 ^ 18
  for _ in [0 : nReps] do
    let t0 ← IO.monoNanosNow
    let mut acc : UInt64 := 0
    for _ in [0 : nIters] do
      let res ← je.code.runWithRoAndWork je.entryOff #[probRo] #[in2Work, outWork] #[] args #[]
      unless res.rc == expectedRc do
        throw (IO.userError s!"{je.fn} unexpected rc={res.rc} (expected {expectedRc})")
      acc := acc + res.rc
    let t1 ← IO.monoNanosNow
    if acc == 0 && expectedRc != 0 then
      IO.eprintln "unreachable"
    let dt := t1 - t0
    if dt < bestNs then bestNs := dt
  return (Float.ofNat bestNs / 1e6) / Float.ofNat nIters

private def runJitRoOnce (je : JitEntry) (abi : NativeAbi) (probRo : LeanQbe.Native.RoBuf)
    (in2BA : ByteArray) : IO (UInt64 × ByteArray × BwenOutHeader × Float) := do
  let wLen := abi.scratch[0]?.getD 64
  let rLen := (abi.outs[0]?.map Prod.snd).getD 64
  LeanQbe.Native.WorkBuf.withLoaded in2BA 0 fun in2Work =>
    LeanQbe.Native.WorkBuf.withAlloc wLen fun outWork =>
      runJitWorkOnce je probRo in2Work in2BA.size outWork wLen rLen

private def measureJitRoBestMs (je : JitEntry) (abi : NativeAbi) (probRo : LeanQbe.Native.RoBuf)
    (in2BA : ByteArray) (reps iters : Nat) (expectedRc : UInt64 := 1) : IO Float := do
  let wLen := abi.scratch[0]?.getD 64
  LeanQbe.Native.WorkBuf.withLoaded in2BA 0 fun in2Work =>
    LeanQbe.Native.WorkBuf.withAlloc wLen fun outWork =>
      measureJitWorkBestMs je probRo in2Work in2BA.size outWork wLen reps iters expectedRc

/-- Run verified 1-pass AVX2 `bwenDualShardImg` (`T = 1` single-call fused fast path or
persistent-`WorkBuf` `IO.asTask` `T`-shard parallel worker + reducer) and measure best-of-`reps`. -/
private def runAndMeasureDualShard (ds : DualShardEntries) (probRo : LeanQbe.Native.RoBuf)
    (n p ng : Nat) (tol : Float) (betaThetaBA : ByteArray) (enableScreen : Bool)
    (reqShards reps iters : Nat) : IO (UInt64 × BwenOutHeader × Float × Nat) := do
  let targetN := if ng == 0 then p else ng
  let useShards := max 1 (min targetN reqShards)
  let nReps := max 1 reps
  let nIters := max 1 iters
  if useShards ≤ 1 then
    let flags : UInt64 := if enableScreen then 3 else 1
    let certBA := encodeBwenDualShardCert tol enableScreen betaThetaBA
    let wLen := bwenDualShardSingleWorkBytes n p flags
    let args : Array LeanQbe.Native.WorkArg :=
      #[.roPtr 0, .roLen 0, .workPtr 0, .imm certBA.size.toUInt64, .workPtr 1, .imm wLen.toUInt64]
    LeanQbe.Native.WorkBuf.withLoaded certBA 0 fun certWork =>
      LeanQbe.Native.WorkBuf.withAlloc wLen fun outWork => do
        let wRes ← ds.code.runWithRoAndWork ds.singleOff #[probRo] #[certWork, outWork] #[] args #[]
        let hdrBA ← outWork.read 0 64
        let some hdr := decodeBwenOutHeader hdrBA
          | throw (IO.userError "dual_shard single: output header too short")
        if wRes.rc != 1 then
          return (wRes.rc, hdr, 0.0, 1)
        let mut bestNs : Nat := 10 ^ 18
        for _ in [0 : nReps] do
          let t0 ← IO.monoNanosNow
          let mut acc : UInt64 := 0
          for _ in [0 : nIters] do
            let r ← ds.code.runWithRoAndWork ds.singleOff
              #[probRo] #[certWork, outWork] #[] args #[]
            unless r.rc == 1 do
              throw (IO.userError s!"dual_shard single unexpected rc={r.rc}")
            acc := acc + r.rc
          let t1 ← IO.monoNanosNow
          if acc == 0 then IO.eprintln "unreachable"
          let dt := t1 - t0
          if dt < bestNs then bestNs := dt
        return (wRes.rc, hdr, (Float.ofNat bestNs / 1e6) / Float.ofNat nIters, 1)
  else
    let colMode := (ng == 0)
    let modeFlag : UInt64 := if colMode then bwenDsFlagColMode else 0
    let ranges := dualShardRanges targetN useShards colMode
    let tCount := ranges.size
    let mut reqWorks : Array (LeanQbe.Native.WorkBuf × Nat × LeanQbe.Native.WorkBuf × Nat) :=
      Array.emptyWithCapacity tCount
    let redInLen := 24 + tCount * 64 + betaThetaBA.size
    let redOutLen := bwenDualShardReduceWorkBytes n
    let mut redInit := ByteArray.emptyWithCapacity redInLen
    redInit := pushF64LE redInit tol
    redInit := pushU64LE redInit (UInt64.ofNat tCount)
    redInit := pushU64LE redInit modeFlag
    redInit := pushZeros redInit (tCount * 64)
    redInit := redInit ++ betaThetaBA
    let redInWork ← LeanQbe.Native.WorkBuf.load redInit 0
    let redOutWork ← LeanQbe.Native.WorkBuf.alloc redOutLen
    try
      for (s0, s1) in ranges do
        let reqBA :=
          encodeBwenDualShardReq (UInt64.ofNat s0) (UInt64.ofNat s1) modeFlag 0.0 betaThetaBA
        let wLen := bwenDualShardWorkerWorkBytes (s1 - s0) modeFlag
        let rwBuf ← LeanQbe.Native.WorkBuf.load reqBA 0
        let owBuf ← LeanQbe.Native.WorkBuf.alloc wLen
        reqWorks := reqWorks.push (rwBuf, reqBA.size, owBuf, wLen)
      let redArgs : Array LeanQbe.Native.WorkArg :=
        #[.roPtr 0, .roLen 0, .workPtr 0, .imm redInLen.toUInt64,
          .workPtr 1, .imm redOutLen.toUInt64]
      let execOnce : IO (UInt64 × ByteArray) := do
        let mut tasks : Array (Task (Except IO.Error (UInt64 × ByteArray))) :=
          Array.emptyWithCapacity tCount
        for (rwBuf, rLen, owBuf, wLen) in reqWorks do
          let wArgs : Array LeanQbe.Native.WorkArg :=
            #[.roPtr 0, .roLen 0, .workPtr 0, .imm rLen.toUInt64, .workPtr 1, .imm wLen.toUInt64]
          let t ← IO.asTask (prio := .default) do
            let r ← ds.code.runWithRoAndWork ds.workerOff #[probRo] #[rwBuf, owBuf] #[] wArgs #[]
            let h ← owBuf.read 0 64
            return (r.rc, h)
          tasks := tasks.push t
        let mut allOk := true
        let mut firstErr? : Option IO.Error := none
        let mut shardHdrs : Array ByteArray := Array.replicate tCount ByteArray.empty
        for k in [:tCount] do
          let res ← IO.wait tasks[k]!
          match res with
          | .error e =>
            allOk := false
            if firstErr?.isNone then firstErr? := some e
          | .ok (wRc, wHdr) =>
            if wRc != 1 then
              allOk := false
            else
              shardHdrs := shardHdrs.set! k wHdr
        if let some e := firstErr? then
          throw e
        unless allOk do
          return (0, ByteArray.empty)
        for k in [:tCount] do
          redInWork.write (24 + k * 64) shardHdrs[k]!
        let rRes ← ds.code.runWithRoAndWork ds.reduceOff
          #[probRo] #[redInWork, redOutWork] #[] redArgs #[]
        let outHdr ← redOutWork.read 0 64
        return (rRes.rc, outHdr)
      let (wRc, hdrBA) ← execOnce
      let some hdr := decodeBwenOutHeader hdrBA
        | return (0, default, 0.0, tCount)
      if wRc != 1 then
        return (wRc, hdr, 0.0, tCount)
      let mut bestNs : Nat := 10 ^ 18
      for _ in [0 : nReps] do
        let t0 ← IO.monoNanosNow
        let mut acc : UInt64 := 0
        for _ in [0 : nIters] do
          let (rRc, _) ← execOnce
          unless rRc == 1 do
            throw (IO.userError s!"dual_shard {tCount}T unexpected rc={rRc}")
          acc := acc + rRc
        let t1 ← IO.monoNanosNow
        if acc == 0 then IO.eprintln "unreachable"
        let dt := t1 - t0
        if dt < bestNs then bestNs := dt
      return (wRc, hdr, (Float.ofNat bestNs / 1e6) / Float.ofNat nIters, tCount)
    finally
      for (rwBuf, _, owBuf, _) in reqWorks do
        rwBuf.free
        owBuf.free
      redInWork.free
      redOutWork.free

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

private def runTable1Checker (opts : CliOpts) (sock0Cores : Nat) (cases : Array PreparedCase)
    (chkJit : JitEntry) (dsEnts : DualShardEntries)
    (chkInterp? dsInterp? : Option CompiledProgram) : IO Unit := do
  IO.println ("## Table 1: Closed Kernel-Verified Checkers " ++
    "(`bwenCheckerImg` vs 1-Pass AVX2 + Sharded `bwenDualShardImg`, Zero-Mmap `WorkBuf`)")
  IO.println ""
  IO.println ("| Case | `n x p` | `chk` (ms) | `ds` 1P (ms) | `ds`+Scr (ms) | `ds` `T` (ms) | " ++
    "`g++ ds` (ms) | `ds`/`g++` | `chk`/`ds` | `InterpVM` | `gap_hi` | Parity |")
  IO.println "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|"
  let mut logRatioSum : Float := 0.0
  let mut ratioCount : Nat := 0
  let mut logSpdSum : Float := 0.0
  let mut spdCount : Nat := 0
  let mut exactCount : Nat := 0
  for pc in cases do
    let c := pc.spec
    let cwLen := c.checkWorkBytes
    let abi := NativeAbi.buf2Out cwLen 64
    let reps := opts.repsCheckOverride?.getD c.checkReps
    let btBA := pc.certBA.extract 16 pc.certBA.size
    let reqT := effectiveShardCount opts c.n c.p c.nGroups sock0Cores
    let (jitHdr, chkMs, dsHdr, ds1Ms, dsScrMs, dsTMs, usedT) ←
      LeanQbe.Native.RoBuf.withLoaded pc.probBA fun probRo => do
        let (jitRc, _, jitHdr, _) ← runJitRoOnce chkJit abi probRo pc.certBA
        unless jitRc == 1 && jitHdr.status == 1 do
          throw (IO.userError s!"Table 1 {c.id}: JIT checker failed (rc={jitRc})")
        unless jitHdr.dLoBits == pc.solHdr.dLoBits && jitHdr.pHiBits == pc.solHdr.pHiBits &&
               jitHdr.gapHiBits == pc.solHdr.gapHiBits do
          throw (IO.userError s!"Table 1 {c.id}: checker/solver header mismatch")
        let chkMs ← measureJitRoBestMs chkJit abi probRo pc.certBA reps c.checkIters 1
        let (dsRc, dsHdr, ds1Ms, _) ← runAndMeasureDualShard dsEnts probRo
          c.n c.p c.nGroups c.tol btBA false 1 reps c.checkIters
        unless dsRc == 1 && dsHdr.status == 1 do
          throw (IO.userError
            s!"Table 1 {c.id}: DualShard single failed (rc={dsRc}, err={dsHdr.itersOrErr})")
        let (scrRc, _, dsScrMs, _) ←
          runAndMeasureDualShard dsEnts probRo c.n c.p c.nGroups c.tol btBA true 1 reps c.checkIters
        unless scrRc == 1 do
          throw (IO.userError s!"Table 1 {c.id}: DualShard single+screen failed (rc={scrRc})")
        let (dsTMs, usedT) ←
          if reqT > 1 then
            let (shRc, shHdr, shMs, actT) ← runAndMeasureDualShard dsEnts probRo
              c.n c.p c.nGroups c.tol btBA false reqT reps c.checkIters
            unless shRc == 1 && shHdr.status == 1 do
              throw (IO.userError
                s!"Table 1 {c.id}: DualShard {reqT}T failed (rc={shRc}, err={shHdr.itersOrErr})")
            pure (shMs, actT)
          else
            pure (ds1Ms, 1)
        return (jitHdr, chkMs, dsHdr, ds1Ms, dsScrMs, dsTMs, usedT)
    let mut refMsStr := "—"
    let mut ratioStr := "—"
    let mut parityOk := true
    let mut parityNote := "JIT=1"
    if let some refBin := opts.refBin? then
      let refReps := max 10 (reps * 2)
      let refChk ← runRefBin refBin "check" opts.tmpDir pc.probBA pc.certBA refReps
      unless refChk.rc == 1 && headerRefBitParity jitHdr refChk do
        throw (IO.userError s!"Table 1 {c.id}: bwen_ref check mismatch (rc={refChk.rc})")
      let refDs ← runRefBin refBin "dualshard" opts.tmpDir pc.probBA pc.certBA refReps
      unless refDs.rc == 1 do
        throw (IO.userError s!"Table 1 {c.id}: bwen_ref dualshard returned rc={refDs.rc}")
      let okRef := headerRefBitParity dsHdr refDs && dsHdr.itersOrErr == refDs.itersOrErr
      unless okRef do
        throw (IO.userError
          (s!"Table 1 {c.id}: bit mismatch DualShard JIT vs bwen_ref: " ++
           s!"D_lo={u64ToHex16 dsHdr.dLoBits}/{u64ToHex16 refDs.dLoBits} " ++
           s!"P_hi={u64ToHex16 dsHdr.pHiBits}/{u64ToHex16 refDs.pHiBits} " ++
           s!"gap={u64ToHex16 dsHdr.gapHiBits}/{u64ToHex16 refDs.gapHiBits}"))
      refMsStr := fmtMs refDs.bestMs
      if refDs.bestMs > 0.0 then
        let r := ds1Ms / refDs.bestMs
        ratioStr := fmtRatio2 r
        if r > 0.0 then
          logRatioSum := logRatioSum + Float.log r
          ratioCount := ratioCount + 1
      parityNote := "EXACT"
    let bestDsMs := if usedT > 1 then dsTMs else ds1Ms
    let spd := if bestDsMs > 1e-9 then chkMs / bestDsMs else 1.0
    if spd > 0.0 then
      logSpdSum := logSpdSum + Float.log spd
      spdCount := spdCount + 1
    let mut interpStr := "—"
    if let some chkInterp := chkInterp? then
      if c.n * c.p ≤ opts.interpCheckMaxNp then
        let (ivRc, _, ivHdr, ivMs) ←
          runProgOnce chkInterp "bwen_check_bytes" abi #[pc.probBA, pc.certBA]
        unless ivRc == 1 && headerBitParityCheck jitHdr ivHdr &&
               jitHdr.itersOrErr == ivHdr.itersOrErr do
          parityOk := false
          throw (IO.userError s!"Table 1 {c.id}: InterpVM bit mismatch vs JIT (rc={ivRc})")
        if let some dsInterp := dsInterp? then
          let dsAbi := NativeAbi.buf2Out (bwenDualShardSingleWorkBytes c.n c.p 1) 64
          let (dIvRc, _, dIvHdr, _) ←
            runProgOnce dsInterp "bwen_dual_shard_check_single_bytes" dsAbi #[pc.probBA, pc.certBA]
          unless dIvRc == 1 && headerBitParityCheck dsHdr dIvHdr &&
                 dsHdr.itersOrErr == dIvHdr.itersOrErr do
            parityOk := false
            throw (IO.userError
              s!"Table 1 {c.id}: DualShard InterpVM bit mismatch vs JIT (rc={dIvRc})")
        interpStr := fmtMs ivMs
        parityNote := if opts.refBin?.isSome then "EXACT(3)" else "EXACT(2)"
    if parityOk then exactCount := exactCount + 1
    let dsTStr := if usedT > 1 then s!"{fmtMs dsTMs} ({usedT}T)" else "—"
    IO.println (
      s!"| {c.label} | `{c.n}x{c.p}` | {fmtMs chkMs} | {fmtMs ds1Ms} | {fmtMs dsScrMs} | " ++
      s!"{dsTStr} | {refMsStr} | {ratioStr} | {fmtRatio2 spd} | {interpStr} | " ++
      s!"`{fmtSci2 dsHdr.gapHi}` | {parityNote} |")
  if ratioCount > 0 || spdCount > 0 then
    let geoStr :=
      if ratioCount > 0 then
        s!"**{fmtRatio2 (Float.exp (logRatioSum / ratioCount.toFloat))}**"
      else "—"
    let spdStr :=
      if spdCount > 0 then s!"**{fmtRatio2 (Float.exp (logSpdSum / spdCount.toFloat))}**" else "—"
    IO.println (s!"| **Geomean (`{cases.size}` cases)** | | | | | | | " ++
      s!"{geoStr} | {spdStr} | | | `{exactCount}/{cases.size}` |")
  IO.println ""

private def runTable2TwoStage (opts : CliOpts) (sock0Cores : Nat) (cases : Array PreparedCase)
    (s1Jit vsolvJit : JitEntry) (dsEnts : DualShardEntries) : IO Unit := do
  IO.println ("## Table 2: Two-Stage Verified Pipeline " ++
    "(Stage-1 Celer v2 JIT -> Stage-2 `bwenDualShardImg` vs " ++
    "`bwenVerifiedSolverImg`, Zero-Mmap `WorkBuf`)")
  IO.println ""
  IO.println ("| Case | `n x p` | Stage-1 (ms) | S2 `vsolv` (ms) | S2 `ds` (ms) | " ++
    "Total `S1+ds` (ms) | `g++ ds` (ms) | JIT/`g++` | `s1` It | `gap_hi` | Screened |")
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
    let s1WorkLen := c.solverWorkBytes
    let s1ReadLen := c.solverOutSliceBytes
    let s2Abi := NativeAbi.buf2Out c.vsolvWorkBytes 64
    let s1Aux :=
      if opts.mode == "solve" then pc.auxBA
      else encodeBwenAuxBytes c.tol c.maxIters c.andersonM (proposalOnly := true)
    let reqT := effectiveShardCount opts c.n c.p c.nGroups sock0Cores
    let (s1Hdr, s1Ms, vsolvMs, dsHdr, dsMs, totMs) ←
      LeanQbe.Native.RoBuf.withLoaded pc.probBA fun probRo =>
        LeanQbe.Native.WorkBuf.withLoaded s1Aux 0 fun s1AuxW =>
          LeanQbe.Native.WorkBuf.withAlloc s1WorkLen fun s1OutW => do
            let (s1Rc, s1Work, s1Hdr, s1Ms0) ←
              runJitWorkOnce s1Jit probRo s1AuxW s1Aux.size s1OutW s1WorkLen s1ReadLen
            unless s1Rc == 1 do
              throw (IO.userError s!"Table 2 {c.id}: Stage-1 solver failed (rc={s1Rc})")
            let mut bestS1 := s1Ms0
            for _ in [1 : max 1 reps] do
              let (rcI, _, _, msI) ←
                runJitWorkOnce s1Jit probRo s1AuxW s1Aux.size s1OutW s1WorkLen s1ReadLen
              unless rcI == 1 do
                throw (IO.userError s!"Table 2 {c.id}: Stage-1 solver failed (rc={rcI})")
              if msI < bestS1 then bestS1 := msI
            let btBA := s1Work.extract bwenOutHdrBytes (bwenOutHdrBytes + (c.p + c.n) * 8)
            let (dsRc, dsHdr, dsMs, _) ←
              runAndMeasureDualShard dsEnts probRo c.n c.p c.nGroups c.tol btBA false reqT reps 1
            unless dsRc == 1 && dsHdr.status == 1 do
              throw (IO.userError s!"Table 2 {c.id}: Stage-2 DualShard failed (rc={dsRc})")
            let warm2Aux :=
              if opts.mode == "solve" then pc.warm2AuxBA
              else encodeBwenVsolvAuxFromWork c.tol c.maxIters c.n c.p s1Work
            let (s2Rc, _, s2Hdr, _) ← runJitRoOnce vsolvJit s2Abi probRo warm2Aux
            unless s2Rc == 1 && s2Hdr.status == 1 && s2Hdr.itersOrErr == 0 do
              throw (IO.userError
                s!"Table 2 {c.id}: Stage-2 vsolv failed (rc={s2Rc}, iters={s2Hdr.itersOrErr})")
            let vsolvMs ← measureJitRoBestMs vsolvJit s2Abi probRo warm2Aux (max 1 reps) 1 1
            return (s1Hdr, bestS1, vsolvMs, dsHdr, dsMs, bestS1 + dsMs)
    if c.id == "lasso_c80_aa" then c80AaMs := some totMs
    if c.id == "lasso_c80_mono" then c80MonoMs := some totMs
    if c.id == "lasso_c70_aa" then c70AaMs := some totMs
    if c.id == "lasso_c70_mono" then c70MonoMs := some totMs
    let mut refMsStr := "—"
    let mut ratioStr := "—"
    if let some refBin := opts.refBin? then
      let refMode := if opts.mode == "solve" then "solve" else "twostage-ds"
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
    let scrPct := fmtPct1 s1Hdr.screened.toNat c.p
    IO.println (
      s!"| {c.label} | `{c.n}x{c.p}` | {fmtMs s1Ms} | {fmtMs vsolvMs} | {fmtMs dsMs} | " ++
      s!"{fmtMs totMs} | {refMsStr} | {ratioStr} | {s1Hdr.itersOrErr} | " ++
      s!"`{fmtSci2 dsHdr.gapHi}` | {scrPct} |")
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
  let effTol := if opts.scaleTol then bwn1ScaleNormTol probBA opts.bwn1Tol else opts.bwn1Tol
  let certBA := encodeBwenCertPrimalOnlyFromBetaBytes effTol betaBA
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

private def runRealBwn1Bench (opts : CliOpts) (sock0Cores : Nat) (paths : Array String)
    (s1Jit vsolvJit chkJit : JitEntry) (dsEnts : DualShardEntries)
    (cscPair? : Option (JitEntry × JitEntry)) : IO Unit := do
  if let some betaPath := opts.certBetaPath? then
    let some p0 := paths[0]?
      | throw (IO.userError "--cert-beta requires at least one --bwn1 <prob.bwn1>")
    runExternalBetaCert opts p0 betaPath chkJit
    return
  IO.println ("## Table 4: Real Academic & External `.bwn1` Datasets — Track B Auto-Dispatch " ++
    "(`WorkBuf` + `bwenDualShardImg` 1P/Sharded + Auto-CSC `density ≤ 0.15`, " ++
    s!"tol = `{fmtSci2 opts.bwn1Tol}`)")
  IO.println ""
  IO.println ("| Dataset | `n x p` | Path | Stage-1 (ms) | S2 `ds`/`csc` (ms) | " ++
    "S2 `vsolv` (ms) | Total JIT (ms) | `g++ -O3` (ms) | JIT/`g++` | `s1` It | `gap_hi` | Cert |")
  IO.println "|---|---:|:---|---:|---:|---:|---:|---:|---:|---:|---:|:---:|"
  let mut ratios : Array Float := #[]
  let mut certOk : Nat := 0
  for path in paths do
    let probBA ← IO.FS.readBinFile path
    let n := (Bench.NumOpt.Cases.readU64LE probBA 16).toNat
    let p := (Bench.NumOpt.Cases.readU64LE probBA 24).toNat
    let ng := (Bench.NumOpt.Cases.readU64LE probBA 32).toNat
    let dens := bwn1Density probBA
    let reps := opts.repsSolveOverride?.getD 3
    let name := (System.FilePath.mk path).fileName.getD path
    let effTol := if opts.scaleTol then bwn1ScaleNormTol probBA opts.bwn1Tol else opts.bwn1Tol
    let useAutoCsc := opts.autoCsc && ng == 0 && dens ≤ 0.15 && cscPair?.isSome
    if useAutoCsc then
      let some (cscJit, cscChkJit) := cscPair? | unreachable!
      let (bwn2BA, _) ← match bwn1ToBwn2 probBA with
        | .ok r => pure r
        | .error e => throw (IO.userError s!"{path}: {e}")
      let auxBA := encodeBwenAuxBytes effTol opts.bwn1MaxIters 5
      let sw := bwen2SolverWorkBytes n p ng
      let outSlice := bwenOutHdrBytes + (p + n) * 8
      let cscChkW := bwenCscCheckWorkBytes n
      let (cscRc, cscHdr, s1Ms, s2Rc, s2Hdr, s2Ms) ←
        LeanQbe.Native.RoBuf.withLoaded bwn2BA fun bwn2Ro =>
          LeanQbe.Native.WorkBuf.withLoaded auxBA 0 fun auxW =>
            LeanQbe.Native.WorkBuf.withAlloc sw fun cscOutW => do
              let (rc0, w0, h0, ms0) ←
                runJitWorkOnce cscJit bwn2Ro auxW auxBA.size cscOutW sw outSlice
              let mut bestS1 := ms0
              for _ in [1 : reps] do
                let (_, _, _, msi) ←
                  runJitWorkOnce cscJit bwn2Ro auxW auxBA.size cscOutW sw outSlice
                if msi < bestS1 then bestS1 := msi
              let expCert := encodeBwenCertExplicitFromWork effTol n p w0
              LeanQbe.Native.WorkBuf.withLoaded expCert 0 fun certW =>
                LeanQbe.Native.WorkBuf.withAlloc cscChkW fun chkOutW => do
                  let (cRc, _, cHdr, cMs0) ←
                    runJitWorkOnce cscChkJit bwn2Ro certW expCert.size chkOutW cscChkW 64
                  let mut bestS2 := cMs0
                  for _ in [1 : reps] do
                    let (_, _, _, msi) ←
                      runJitWorkOnce cscChkJit bwn2Ro certW expCert.size chkOutW cscChkW 64
                    if msi < bestS2 then bestS2 := msi
                  return (rc0, h0, bestS1, cRc, cHdr, bestS2)
      let totMs := s1Ms + s2Ms
      let (refStr, ratioStr) ← match opts.refBin? with
        | none => pure ("—", "—")
        | some rb =>
          let ref ← runRefBin rb "csc" opts.tmpDir bwn2BA auxBA reps
          let ratio := totMs / (if ref.bestMs > 1e-9 then ref.bestMs else 1e-9)
          ratios := ratios.push ratio
          pure (fmtMs ref.bestMs, fmtRatio2 ratio)
      if s2Rc == 1 then certOk := certOk + 1
      let certTag := if cscRc == 1 && s2Rc == 1 then "CERT(csc)" else s!"FAIL({cscRc}/{s2Rc})"
      IO.println (
        s!"| {name} | `{n}x{p}` | `CSC` | {fmtMs s1Ms} | {fmtMs s2Ms} | — | {fmtMs totMs} | " ++
        s!"{refStr} | {ratioStr} | {cscHdr.itersOrErr} | `{fmtSci2 s2Hdr.gapHi}` | {certTag} |")
    else
      let auxBA := encodeBwenAuxBytes effTol opts.bwn1MaxIters 5 (proposalOnly := true)
      let sw := bwenSolverWorkBytes n p ng 5
      let outSlice := bwenOutHdrBytes + (p + n) * 8
      let s2VsolvLen := bwenVsolvWorkBytes n p ng
      let reqT := effectiveShardCount opts n p ng sock0Cores
      let (s1Rc, s1Hdr, s1Ms, dsRc, dsHdr, dsMs, usedT, vsolvMs) ←
        LeanQbe.Native.RoBuf.withLoaded probBA fun probRo =>
          LeanQbe.Native.WorkBuf.withLoaded auxBA 0 fun auxW =>
            LeanQbe.Native.WorkBuf.withAlloc sw fun s1OutW => do
              let (s1Rc, s1Work, s1Hdr, s1Ms0) ←
                runJitWorkOnce s1Jit probRo auxW auxBA.size s1OutW sw outSlice
              let mut bestS1 := s1Ms0
              for _ in [1 : reps] do
                let (_, _, _, msi) ← runJitWorkOnce s1Jit probRo auxW auxBA.size s1OutW sw outSlice
                if msi < bestS1 then bestS1 := msi
              let btBA := s1Work.extract bwenOutHdrBytes (bwenOutHdrBytes + (p + n) * 8)
              let (dsRc, dsHdr, dsMs, actT) ←
                runAndMeasureDualShard dsEnts probRo n p ng effTol btBA false reqT reps 1
              let warm2Aux := encodeBwenVsolvAuxFromWork effTol opts.bwn1MaxIters n p s1Work
              let (vRc, _, vHdr, vMs) ←
                LeanQbe.Native.WorkBuf.withLoaded warm2Aux 0 fun w2W =>
                  LeanQbe.Native.WorkBuf.withAlloc s2VsolvLen fun vOutW => do
                    let (r0, _, h0, m0) ←
                      runJitWorkOnce vsolvJit probRo w2W warm2Aux.size vOutW s2VsolvLen 64
                    let mut bestV := m0
                    for _ in [1 : reps] do
                      let (_, _, _, mi) ←
                        runJitWorkOnce vsolvJit probRo w2W warm2Aux.size vOutW s2VsolvLen 64
                      if mi < bestV then bestV := mi
                    return (r0, ByteArray.empty, h0, bestV)
              if dsRc == 1 then
                return (s1Rc, s1Hdr, bestS1, dsRc, dsHdr, dsMs, actT, vMs)
              else
                return (s1Rc, s1Hdr, bestS1, vRc, vHdr, vMs, 0, vMs)
      let totMs := s1Ms + dsMs
      let (refStr, ratioStr) ← match opts.refBin? with
        | none => pure ("—", "—")
        | some rb =>
          let ref ← runRefBin rb "twostage-ds" opts.tmpDir probBA auxBA reps
          let ratio := totMs / (if ref.bestMs > 1e-9 then ref.bestMs else 1e-9)
          ratios := ratios.push ratio
          pure (fmtMs ref.bestMs, fmtRatio2 ratio)
      let pathTag :=
        if usedT > 1 then s!"`DS-{usedT}T`" else if usedT == 1 then "`DS-1T`" else "`vsolv`"
      let certTag :=
        if s1Rc == 1 && dsRc == 1 && usedT ≥ 1 then s!"CERT({usedT}T)"
        else if dsRc == 1 then s!"CERT(fb:{dsHdr.itersOrErr})"
        else s!"FAIL({s1Rc}/{dsRc})"
      if dsRc == 1 then certOk := certOk + 1
      IO.println (
        s!"| {name} | `{n}x{p}` | {pathTag} | {fmtMs s1Ms} | {fmtMs dsMs} | {fmtMs vsolvMs} | " ++
        s!"{fmtMs totMs} | {refStr} | {ratioStr} | {s1Hdr.itersOrErr} | " ++
        s!"`{fmtSci2 dsHdr.gapHi}` | {certTag} |")
  if !ratios.isEmpty then
    let mut logSum := 0.0
    for r in ratios do logSum := logSum + Float.log r
    let gm := Float.exp (logSum / ratios.size.toFloat)
    IO.println (s!"| **Geomean (`{ratios.size}` datasets)** | | | | | | | | " ++
      s!"**{fmtRatio2 gm}** | | | `{certOk}/{paths.size}` |")
  IO.println ""

private def runAdversarialChecks (opts : CliOpts) (smallCase : PreparedCase)
    (chkJit vsolvJit : CompiledProgram) (dsEnts : DualShardEntries)
    (chkInterp? : Option CompiledProgram) : IO Unit := do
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
    -- Also verify bwenDualShardImg rejects the exact same hostile input!
    let dsWLen := bwenDualShardSingleWorkBytes c.n c.p 1
    let (dsRc, dsHdr) ← LeanQbe.Native.RoBuf.withLoaded pBA fun pRo =>
      LeanQbe.Native.WorkBuf.withLoaded cBA 0 fun cW =>
        LeanQbe.Native.WorkBuf.withAlloc dsWLen fun oW => do
          let args : Array LeanQbe.Native.WorkArg :=
            #[.roPtr 0, .roLen 0, .workPtr 0, .imm cBA.size.toUInt64,
              .workPtr 1, .imm dsWLen.toUInt64]
          let r ← dsEnts.code.runWithRoAndWork dsEnts.singleOff #[pRo] #[cW, oW] #[] args #[]
          let hBA ← oW.read 0 64
          let some h := decodeBwenOutHeader hBA
            | throw (IO.userError s!"Adversarial {tag}: DualShard header too short")
          return (r.rc, h)
    unless dsRc == 0 && dsHdr.status == 0 && dsHdr.itersOrErr == wantErr do
      throw (IO.userError
        (s!"Adversarial {tag} (DualShard): got rc={dsRc} err={dsHdr.itersOrErr} " ++
         s!"(expected 0/{wantErr})"))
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
  -- Hostile tampered shard gap rejected by bwen_dual_shard_reduce_bytes (rc=0, err=7 BAD_BUF)
  let btBA := smallCase.certBA.extract 16 smallCase.certBA.size
  let mid := c.p / 2
  let req0 := encodeBwenDualShardReq 0 (UInt64.ofNat mid) bwenDsFlagColMode 0.0 btBA
  let req1 := encodeBwenDualShardReq (UInt64.ofNat (mid + 1)) (UInt64.ofNat c.p)
    bwenDsFlagColMode 0.0 btBA
  let (tamperRc, tamperErr) ← LeanQbe.Native.RoBuf.withLoaded smallCase.probBA fun pRo => do
    let runW (req : ByteArray) : IO ByteArray :=
      LeanQbe.Native.WorkBuf.withLoaded req 0 fun rW =>
        LeanQbe.Native.WorkBuf.withAlloc bwenDsFixedWorkBytes fun oW => do
          let args : Array LeanQbe.Native.WorkArg :=
            #[.roPtr 0, .roLen 0, .workPtr 0, .imm req.size.toUInt64,
              .workPtr 1, .imm bwenDsFixedWorkBytes.toUInt64]
          let _ ← dsEnts.code.runWithRoAndWork dsEnts.workerOff #[pRo] #[rW, oW] #[] args #[]
          oW.read 0 64
    let h0 ← runW req0
    let h1 ← runW req1
    let badRed := encodeBwenDualShardReduce c.tol bwenDsFlagColMode #[h0, h1] btBA
    let rWLen := bwenDualShardReduceWorkBytes c.n
    LeanQbe.Native.WorkBuf.withLoaded badRed 0 fun rW =>
      LeanQbe.Native.WorkBuf.withAlloc rWLen fun oW => do
        let args : Array LeanQbe.Native.WorkArg :=
          #[.roPtr 0, .roLen 0, .workPtr 0, .imm badRed.size.toUInt64,
            .workPtr 1, .imm rWLen.toUInt64]
        let res ← dsEnts.code.runWithRoAndWork dsEnts.reduceOff #[pRo] #[rW, oW] #[] args #[]
        let hBA ← oW.read 0 64
        let err := (decodeBwenOutHeader hBA).map (·.itersOrErr) |>.getD 99
        return (res.rc, err)
  unless tamperRc == 0 && tamperErr == 7 do
    throw (IO.userError
      s!"Adversarial tampered_shard_gap: got rc={tamperRc} err={tamperErr} (expected 0/7)")
  summary := summary.push "tampered_shard_gap(rc=0,err=7)"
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
  let chunkLines := 288
  let numChunks := max 1 ((rows.size + chunkLines - 1) / chunkLines)
  let splitCount := if rows.size > 1700 then (numChunks + 1) / 2 else 0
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

private def pruneUnreachableModMulti (M : LeanQbe.T.Module) (entries : List Sym) :
    LeanQbe.T.Module :=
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
  let keep := go (M.fns.length * M.fns.length + 1) entries entries
  { M with fns := M.fns.filter fun fn => keep.contains fn.name }

private def compileX64ImgForTarget (lt : LeanQbe.T.LegalTarget) (mod : LeanQbe.T.Module)
    (exports : List Sym) : IO (CodeImage × Float) := do
  let t0 ← IO.monoNanosNow
  let hints := mod.fns.map (Fn.computeHints LeanQbe.T.Amd64.x64Isa lt)
  let res : Except String CodeImage := do
    let (dirs, _) ← LeanQbe.T.compileModule LeanQbe.T.Amd64.x64Isa lt 8 [] [] 0 mod.fns hints
    LeanQbe.T.Amd64.AsmV2.NativeBridge.assembleX64CodeImage .allRel32 exports dirs
  let img ← match res with
    | .ok i => pure i
    | .error e => throw (IO.userError s!"compileX64ImgForTarget failed: {e}")
  let t1 ← IO.monoNanosNow
  return (img, (t1 - t0).toFloat / 1e6)

private def dumpStage1Avx512ImgFile (outPath : String) : IO Unit := do
  let s1Mod :=
    pruneUnreachableMod
      (LeanQbe.T.Examples.NumOpt.Src.Solver.bwenSolverMod.inlinePlan stage1InlPlan)
      "bwen_solve_and_check_bytes"
  let (s1Img, ms) ←
    compileX64ImgForTarget LeanQbe.T.Amd64.x64Avx512LegalTarget s1Mod
      ["bwen_solve_and_check_bytes"]
  writeCodeImageLeanFile outPath
    "LeanQbe.T.Examples.NumOpt.Amd64.Stage1.Stage1Avx512Img"
    "bwenStage1Avx512Img"
    "Pre-Compiled EVEX-512 x86-64 `CodeImage` for Untrusted Stage-1 Solver"
    "--dump-stage1-avx512"
    s1Img ms

private def dumpStage1F32ImgFile (outPath : String) : IO Unit := do
  let entries := ["bwen_f32_solve_bytes", "bwen_f32_polish_f64_bytes"]
  let f32Mod :=
    pruneUnreachableModMulti
      LeanQbe.T.Examples.NumOpt.Src.MixedPrecF32.bwenMixedPrecF32Mod entries
  let (f32Img, ms) ←
    compileX64ImgForTarget LeanQbe.T.Amd64.x64LegalTarget f32Mod entries
  writeCodeImageLeanFile outPath
    "LeanQbe.T.Examples.NumOpt.Amd64.Stage1.Stage1F32Img"
    "bwenStage1F32Img"
    "Pre-Compiled x86-64 `CodeImage` for Untrusted Stage-1 `f32`-Storage Solver"
    "--dump-f32"
    f32Img ms

private def runF32TwoStageOne (name : String) (bwn1 : ByteArray) (tol : Float) (maxIters : UInt64)
    (f32Code : LeanQbe.Native.Code) (solveOff polishOff : Nat)
    (dsEnts : DualShardEntries) : IO Bool := do
  let n := (Bench.NumOpt.Cases.readU64LE bwn1 16).toNat
  let p := (Bench.NumOpt.Cases.readU64LE bwn1 24).toNat
  let ng := (Bench.NumOpt.Cases.readU64LE bwn1 32).toNat
  let bwf1 ← match bwn1ToBwf1 bwn1 with
    | .ok b => pure b
    | .error e => throw (IO.userError s!"{name}: {e}")
  let memRatio := bwn1.size.toFloat / (max 1 bwf1.size).toFloat
  let sw := bwenF32SolverWorkBytes n p ng
  let auxBA := encodeBwenAuxBytes tol maxIters 0
  let s1Ent : JitEntry := ⟨f32Code, "bwen_f32_solve_bytes", solveOff,
    codeToCompiledProgram f32Code "bwen_f32_solve_bytes" solveOff 0⟩
  let polEnt : JitEntry := ⟨f32Code, "bwen_f32_polish_f64_bytes", polishOff,
    codeToCompiledProgram f32Code "bwen_f32_polish_f64_bytes" polishOff 0⟩
  let (rc1, w1BA, hdr1, ms1) ←
    LeanQbe.Native.RoBuf.withLoaded bwf1 fun bwf1Ro =>
      LeanQbe.Native.WorkBuf.withLoaded auxBA 0 fun auxW =>
        LeanQbe.Native.WorkBuf.withAlloc sw fun outW =>
          runJitWorkOnce s1Ent bwf1Ro auxW auxBA.size outW sw (64 + p * 8)
  let warmBA := encodeBwenF32WarmBuf tol maxIters (w1BA.extract 64 (64 + p * 8))
  let (rc2, w2BA, hdr2, ms2, dsRc, dsHdr, dsMs) ←
    LeanQbe.Native.RoBuf.withLoaded bwn1 fun bwn1Ro => do
      let (rc2, w2BA, hdr2, ms2) ←
        LeanQbe.Native.WorkBuf.withLoaded warmBA 0 fun warmW =>
          LeanQbe.Native.WorkBuf.withAlloc sw fun outW =>
            runJitWorkOnce polEnt bwn1Ro warmW warmBA.size outW sw (64 + (p + n) * 8)
      let btBA := w2BA.extract 64 (64 + (p + n) * 8)
      let certBA := encodeBwenDualShardCert tol false btBA
      let dsw := bwenDualShardSingleWorkBytes n p 1
      let dsEnt : JitEntry := ⟨dsEnts.code, "ds_single", dsEnts.singleOff,
        codeToCompiledProgram dsEnts.code "ds_single" dsEnts.singleOff 0⟩
      let (dsRc, _, dsHdr, dsMs) ←
        LeanQbe.Native.WorkBuf.withLoaded certBA 0 fun certW =>
          LeanQbe.Native.WorkBuf.withAlloc dsw fun outW =>
            runJitWorkOnce dsEnt bwn1Ro certW certBA.size outW dsw 64
      return (rc2, w2BA, hdr2, ms2, dsRc, dsHdr, dsMs)
  let ok := dsRc == 1 && dsHdr.status == 1 && dsHdr.gapHi <= tol
  let _ := (rc1, rc2, w2BA)
  IO.println (s!"| {name} | `{n}x{p}` | {fmtRatio2 memRatio} | {fmtMs ms1} | {fmtMs ms2} | " ++
    s!"{fmtMs dsMs} | {hdr1.itersOrErr}+{hdr2.itersOrErr} | `{fmtSci2 dsHdr.gapHi}` | " ++
    s!"{if ok then "PASS" else s!"FAIL(ds={dsRc})"} |")
  return ok

private def runF32TwoStageBench (opts : CliOpts) (paths : Array String)
    (dsEnts : DualShardEntries) : IO Unit := do
  let some solveOff := bwenStage1F32Img.entry? "bwen_f32_solve_bytes"
    | throw (IO.userError "missing 'bwen_f32_solve_bytes' in bwenStage1F32Img")
  let some polishOff := bwenStage1F32Img.entry? "bwen_f32_polish_f64_bytes"
    | throw (IO.userError "missing 'bwen_f32_polish_f64_bytes' in bwenStage1F32Img")
  let f32Code ← LeanQbe.Native.Code.load .x86_64 bwenStage1F32Img.text
  IO.println ("## Stage-1 `f32` (`vcvtps2pd`, `bwenStage1F32Img`) + " ++
    s!"Verified `f64` DualShard (`tol = {fmtSci2 opts.bwn1Tol}`)")
  IO.println ""
  IO.println ("| Case | `n x p` | Mem↓ | `f32` (ms) | Polish (ms) | Stage-2 (ms) | " ++
    "Iters | `gap_hi` | Cert |")
  IO.println "|---|---:|---:|---:|---:|---:|---:|---:|:---:|"
  let mut pass := 0
  let mut total := 0
  if paths.isEmpty then
    for c in allBenchCases do
      total := total + 1
      let probBA := encodeBwenProbBytes c.buildProb
      if ← runF32TwoStageOne c.id probBA c.tol c.maxIters f32Code solveOff polishOff dsEnts then
        pass := pass + 1
  else
    for path in paths do
      total := total + 1
      let probBA ← IO.FS.readBinFile path
      let nm := (System.FilePath.mk path).fileName.getD path
      let effTol := if opts.scaleTol then bwn1ScaleNormTol probBA opts.bwn1Tol else opts.bwn1Tol
      if ← runF32TwoStageOne nm probBA effTol opts.bwn1MaxIters
          f32Code solveOff polishOff dsEnts then
        pass := pass + 1
  IO.println s!"\nStage-1 `f32` + Verified `f64` DualShard: **{pass}/{total} PASSED**"
  unless pass == total do
    throw (IO.userError s!"f32-twostage certification failed: {pass}/{total}")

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
    let effTol := if opts.scaleTol then bwn1ScaleNormTol bwn2BA opts.bwn1Tol else opts.bwn1Tol
    let auxBA := encodeBwenAuxBytes effTol opts.bwn1MaxIters 5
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
        let expCert := encodeBwenCertExplicitFromWork effTol n p w0
        let (s2cRc, _, s2cHdr, s2cMs0) ← runJitRoOnce cscChkJit cscChkAbi bwn2Ro expCert
        let mut bestChk := s2cMs0
        for _ in [1 : reps] do
          let (_, _, _, msi) ← runJitRoOnce cscChkJit cscChkAbi bwn2Ro expCert
          if msi < bestChk then bestChk := msi
        return (rc0, w0, h0, best, s2cRc, s2cHdr, bestChk)
    let (s2Rc, s2Hdr, s2Ms, denseChkStr) ←
      if cscChkRc == 1 then
        let denseStr ← LeanQbe.Native.RoBuf.withLoaded probBA fun probRo => do
          let primalCert := encodeBwenCertPrimalOnlyFromWork effTol p cscWork
          let (dRc, _, _, dMs) ← runJitRoOnce chkJit chkAbi probRo primalCert
          return if dRc == 1 then fmtMs dMs else s!"F({dRc})"
        pure (cscChkRc, cscChkHdr, cscChkMs, denseStr)
      else
        LeanQbe.Native.RoBuf.withLoaded probBA fun probRo => do
          let warm2Aux := encodeBwenVsolvAuxFromWork effTol opts.bwn1MaxIters n p cscWork
          let (s2Rc, _, s2Hdr, s2Ms0) ← runJitRoOnce vsolvJit s2Abi probRo warm2Aux
          let primalCert := encodeBwenCertPrimalOnlyFromWork effTol p cscWork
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
  if let some outPath := opts.dumpStage1Avx512Path? then
    dumpStage1Avx512ImgFile outPath
    return 0
  if let some outPath := opts.dumpCscPath? then
    dumpStage1CscImgFile outPath
    return 0
  if let some outPath := opts.dumpF32Path? then
    dumpStage1F32ImgFile outPath
    return 0
  let (sock0Cores, sock0CpuList) ← detectSock0Topology
  let pinnedSock0 ← if opts.numaPin then pinProcessToSock0 sock0CpuList else pure false
  let cpuAvx512 ← hasCpuAvx512
  let useAvx512 := opts.forceAvx512?.getD cpuAvx512
  let (chkCode, chkEntry, chkJit) ← loadX64CodeImage bwenCheckerImg "bwen_check_bytes"
  let dsEnts ← loadDualShardEntries useAvx512
  let (vsolvCode, vsolvEntry, vsolvJit) ←
    loadX64CodeImage bwenVerifiedSolverImg "bwen_vsolv_solve_and_check_bytes"
  let s1Img :=
    if useAvx512 && !bwenStage1Avx512Img.text.isEmpty then bwenStage1Avx512Img
    else bwenStage1Img
  let (s1Code, s1Entry, s1Jit) ← loadX64CodeImage s1Img "bwen_solve_and_check_bytes"
  let chkEnt : JitEntry := ⟨chkCode, "bwen_check_bytes", chkEntry, chkJit⟩
  let vsolvEnt : JitEntry :=
    ⟨vsolvCode, "bwen_vsolv_solve_and_check_bytes", vsolvEntry, vsolvJit⟩
  let s1Ent : JitEntry := ⟨s1Code, "bwen_solve_and_check_bytes", s1Entry, s1Jit⟩
  let bwn1Paths ← collectBwn1Paths opts
  if opts.mode == "f32-twostage" then
    runF32TwoStageBench opts bwn1Paths dsEnts
    return 0
  let wantChkInterp :=
    opts.enableInterp && bwn1Paths.isEmpty &&
    (opts.mode == "all" || opts.mode == "check" || opts.mode == "dualshard")
  let chkInterp? ←
    if wantChkInterp then
      some <$> loadInterpModule LeanQbe.T.Examples.NumOpt.Src.Checker.bwenCheckerMod
    else
      pure none
  let dsInterp? ←
    if wantChkInterp then
      some <$> loadInterpModule LeanQbe.T.Examples.NumOpt.Src.DualShard.bwenDualShardMod
    else
      pure none
  let vsolvInterp? ←
    if opts.enableInterp && bwn1Paths.isEmpty && (opts.mode == "all" || opts.mode == "vsolv") then
      some <$> loadInterpModule LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver.bwenVerifiedSolverMod
    else
      pure none
  let chkIvMs := match chkInterp? with | some p => fmtMs (p.initNs.toFloat / 1e6) | none => "off"
  let dsIvMs := match dsInterp? with | some p => fmtMs (p.initNs.toFloat / 1e6) | none => "off"
  let vsIvMs := match vsolvInterp? with | some p => fmtMs (p.initNs.toFloat / 1e6) | none => "off"
  let refStr := opts.refBin?.getD "none"
  IO.println ("# LeanQbe Two-Stage Verified NumOpt Benchmark " ++
    "(`bwenDualShardImg`, `bwenCheckerImg`, `bwenVerifiedSolverImg`, & Stage-1 Celer v2 JIT)")
  IO.println ""
  let dsTag := if dsEnts.isAvx512 then "EVEX-512 `bwenDualShardAvx512Img`, 48 fns"
    else "AVX2 `bwenDualShardImg`, 44 fns"
  IO.println (s!"- Closed Verified 1-Pass + Sharded Checker ({dsTag}, cpu_avx512={cpuAvx512}): " ++
    s!"{dsEnts.imgBytes} B, load {fmtMs (dsEnts.loadNs.toFloat / 1e6)} ms")
  IO.println (s!"- Closed Verified Checker (`bwenCheckerImg`, 31 fns): " ++
    s!"{bwenCheckerImg.text.size} B, load {fmtMs (chkJit.initNs.toFloat / 1e6)} ms")
  IO.println (s!"- Closed Verified Solver (`bwenVerifiedSolverImg`, 47 fns): " ++
    s!"{bwenVerifiedSolverImg.text.size} B, load {fmtMs (vsolvJit.initNs.toFloat / 1e6)} ms")
  let s1Tag :=
    if useAvx512 && !bwenStage1Avx512Img.text.isEmpty then "EVEX-512 `bwenStage1Avx512Img`"
    else "`bwenStage1Img`"
  IO.println (s!"- Stage-1 Celer v2 JIT ({s1Tag}): " ++
    s!"{s1Img.text.size} B, load {fmtMs (s1Jit.initNs.toFloat / 1e6)} ms")
  IO.println (s!"- InterpVM reify: checker={chkIvMs} ms, " ++
    s!"dualshard={dsIvMs} ms, vsolv={vsIvMs} ms (FastInterp=UNSUPPORTED(f64))")
  IO.println s!"- Reference binary (`g++ -O3`): {refStr}"
  let pinStr := if pinnedSock0 then s!"pinned({sock0CpuList})" else "unpinned"
  IO.println s!"- C-NUMA Socket-0 WireShard policy: {sock0Cores} phys cores, {pinStr}"
  IO.println ""
  if !bwn1Paths.isEmpty then
    let loadCscPair : IO (JitEntry × JitEntry) := do
      let (cscCode, cscEntry, cscJit) ←
        loadX64CodeImage bwenStage1CscImg "bwen2_solve_and_check_bytes"
      let (cscChkCode, cscChkEntry, cscChkJit) ←
        loadX64CodeImage bwenCscCheckerImg "bwen_csc_check_bytes"
      IO.println (s!"- Stage-1 Sparse CSC JIT (`bwenStage1CscImg`): " ++
        s!"{bwenStage1CscImg.text.size} B, load {fmtMs (cscJit.initNs.toFloat / 1e6)} ms")
      IO.println (s!"- Closed Verified Sparse CSC Checker (`bwenCscCheckerImg`, 33 fns): " ++
        s!"{bwenCscCheckerImg.text.size} B, load {fmtMs (cscChkJit.initNs.toFloat / 1e6)} ms")
      IO.println ""
      return (⟨cscCode, "bwen2_solve_and_check_bytes", cscEntry, cscJit⟩,
              ⟨cscChkCode, "bwen_csc_check_bytes", cscChkEntry, cscChkJit⟩)
    if opts.mode == "csc-twostage" || opts.useCscJit then
      let (cscEnt, cscChkEnt) ← loadCscPair
      runCscTwoStageBench opts bwn1Paths cscEnt cscChkEnt vsolvEnt chkEnt
      return 0
    let cscPair? ← if opts.autoCsc then some <$> loadCscPair else pure none
    runRealBwn1Bench opts sock0Cores bwn1Paths s1Ent vsolvEnt chkEnt dsEnts cscPair?
    return 0
  let prepared ← prepareAllCases s1Jit
  if opts.mode == "all" || opts.mode == "check" || opts.mode == "dualshard" then
    runTable1Checker opts sock0Cores prepared chkEnt dsEnts chkInterp? dsInterp?
  if opts.mode == "all" || opts.mode == "twostage" || opts.mode == "solve" then
    runTable2TwoStage opts sock0Cores prepared s1Ent vsolvEnt dsEnts
  if opts.mode == "all" || opts.mode == "vsolv" then
    runTable3VerifiedSolver opts prepared vsolvEnt vsolvInterp?
  if let some smallCase := prepared[0]? then
    runAdversarialChecks opts smallCase chkJit vsolvJit dsEnts chkInterp?
  return 0
