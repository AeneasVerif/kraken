/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.InterpVM
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
public import LeanQbe.T.Examples.Sundance.Src.Driver
public import Lean.Data.Options
import Std.Sync.Mutex
public meta import Lean

/-!
# Untrusted Sundance solver invocation for `by sundance`

`SundanceTactic.solve` sends input bytes (`CPC1` `PROB` or SMT-LIB2 text) to the unified Sundance
driver `sundance_solve_smt2_bytes` of `Driver.sundanceSolverMod` and decodes its 64-byte `"SUND"`
output bundle. The solver is untrusted: an `UNSAT` answer is only a candidate `(prob, cert)` pair
that the tactic re-checks with the verified checker.

Backends (`SolveConfig.backend`, option `sundance.solver`):
- `interp`: the verified flat interpreter `interpFlatCallBA` on `FlatModule.ofModule
  sundanceSolverMod` (flattened once per process and cached).
- `native`: a persistent `sundance-solve --serve` child process (kept alive per process behind a
  `Std.Mutex` and respawned on broken pipe or EOF), built from the same module via `PrintC` + `cc`
  by `tier1/SundanceTactic/native/build.sh`.
- `auto`: `native` if the executable exists, else `interp`.
-/

set_option autoImplicit false

namespace SundanceTactic

open LeanQbe.T LeanQbe.T.Native

@[expose] public section

/-- Which execution mechanism runs the (untrusted) solver. -/
inductive SolveBackend where
  | interp
  | native
  | auto
  deriving Repr, BEq, Inhabited

/-- Parse a backend name (`interp` | `native` | `auto`). -/
def SolveBackend.ofString? : String → Option SolveBackend
  | "interp" => some .interp
  | "native" => some .native
  | "auto" => some .auto
  | _ => none

/-- Solver invocation parameters. -/
structure SolveConfig where
  backend : SolveBackend := .auto
  /-- Output buffer capacity (bytes) for the `"SUND"` bundle. -/
  outCap : Nat := 1 <<< 20
  /-- Solver workspace capacity (bytes). -/
  workCap : Nat := 1 <<< 24
  /-- Interpreter fuel (`interp` backend only). -/
  fuel : Nat := 1000000000
  /-- Path of the `sundance-solve` executable; `none` = `SUNDANCE_SOLVE_BIN` or the default. -/
  nativeBin? : Option System.FilePath := none
  deriving Inhabited

/-- Result of one solver call. `unsat prob cert`: `prob` is the `PROB` the certificate is about
(the input with driver-appended nodes/pool entries). -/
inductive SolveResult where
  | unsat (prob cert : ByteArray)
  | sat (model : ByteArray)
  | unknown (flags : Nat) (why : String)
  deriving Inhabited

/-- Short human-readable rendering (sizes only). -/
def SolveResult.summary : SolveResult → String
  | .unsat p c => s!"unsat (prob {p.size} B, cert {c.size} B)"
  | .sat m => s!"sat (model {m.size} B)"
  | .unknown fl why => s!"unknown (flags {fl}): {why}"

/-- Little-endian `u32` at byte offset `o` (`0` past the end). -/
def rdU32 (b : ByteArray) (o : Nat) : Nat :=
  b[o]!.toNat ||| (b[o+1]!.toNat <<< 8) ||| (b[o+2]!.toNat <<< 16) ||| (b[o+3]!.toNat <<< 24)

/-- Slice `[off, off + len)` of `b`, if in bounds. -/
def slice? (b : ByteArray) (off len : Nat) : Option ByteArray :=
  if off + len ≤ b.size then some (b.extract off (off + len)) else none

/-- `"SUND"` magic (`0x444E5553`). -/
def sundMagic : Nat := 0x444E5553

/-- Human-readable `"SUND"` flag bits. -/
def flagsToString (fl : Nat) : String :=
  let names := [(1, "cert-checked"), (2, "model-checked"), (4, "cert-failclose"),
    (8, "model-failclose"), (16, "unsupported")]
  let hits := names.filterMap fun (bit, n) => if fl &&& bit != 0 then some n else none
  if hits.isEmpty then "none" else ", ".intercalate hits

/-- Decode a `"SUND"` output bundle (header: verdict +8, flags +16, prob +36/+40,
cert +44/+48, model +52/+56). -/
def parseBundle (o : ByteArray) : SolveResult :=
  if o.size < 64 || rdU32 o 0 != sundMagic then
    .unknown 0 s!"malformed solver output ({o.size} B, no SUND header)"
  else
    let verdict := rdU32 o 8
    let fl := rdU32 o 16
    match verdict with
    | 20 =>
      match slice? o (rdU32 o 36) (rdU32 o 40), slice? o (rdU32 o 44) (rdU32 o 48) with
      | some p, some c => if p.size == 0 || c.size == 0 then
          .unknown fl "UNSAT bundle with empty prob/cert" else .unsat p c
      | _, _ => .unknown fl "UNSAT bundle with out-of-range prob/cert"
    | 10 =>
      match slice? o (rdU32 o 52) (rdU32 o 56) with
      | some m => .sat m
      | none => .unknown fl "SAT bundle with out-of-range model"
    | 0 => .unknown fl s!"solver returned UNKNOWN (flags: {flagsToString fl})"
    | v => .unknown fl s!"solver returned unexpected verdict {v}"

/-- Forward `Driver.lean`'s internal `sundance_check_bytes` self-check gate to the unified
384-function `CheckCoreExt` checker `cpc_check_sundance_core_bytes` (`0x0088` `subArt`). -/
def sundanceCheckForwarder : Fn :=
  let i64 := Ty.bits 64
  { name := "sundance_check_bytes"
    as := [i64, i64, i64, i64, i64, i64]
    rs := [i64]
    body := fun _ _ ⟨x0, x1, x2, x3, x4, x5, ()⟩ =>
      .call "cpc_check_sundance_core_bytes" (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
        (Arg.var x0, Arg.var x1, Arg.var x2, Arg.var x3, Arg.var x4, Arg.var x5, ())
        fun ⟨r, ()⟩ => .ret (Arg.var r, ()) }

/-- Unified untrusted solver module linking `checkCoreExtMod` (384 functions, including `0x0088`
`StepOp.subArt`) ahead of `sundanceSolverMod` (deduplicated by `Fn.name`, replacing legacy Phase-1
`sundanceCheckNewFns` with `sundanceCheckForwarder`). -/
def solverMod : Module :=
  let base := LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia.checkCoreExtMod.fns ++
    [sundanceCheckForwarder]
  let dropList := base ++ LeanQbe.T.Examples.Sundance.Check.sundanceCheckNewFns
  let dropNames : Std.HashSet String := dropList.foldl (fun s f => s.insert f.name) {}
  let extra := LeanQbe.T.Examples.Sundance.Src.Driver.sundanceSolverMod.fns.filter fun f =>
    !dropNames.contains f.name
  { fns := base ++ extra, externs := [], exits := [] }

/-- The solver module, flattened once per process (closed term: computed on first use and then
shared). -/
def solverFm : FlatModule :=
  FlatModule.ofModule solverMod

/-- 6-argument driver ABI `(in, in_len, out, out_cap, work, work_cap)`; reads back `out`. -/
def driverAbi (outCap workCap : Nat) : NativeAbi :=
  { args := #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .scratchPtr 1, .scratchLen 1]
    scratch := #[outCap, workCap]
    outs := #[(0, outCap)] }

/-- Driver entry point. -/
def driverEntry : String := "sundance_solve_smt2_bytes"

/-- `interp` backend: run the driver under the verified flat interpreter. -/
def solveInterp (input : ByteArray) (cfg : SolveConfig := {}) : SolveResult :=
  match interpFlatCallBA solverFm driverEntry (driverAbi cfg.outCap cfg.workCap) #[input]
      cfg.fuel with
  | .ok _ outs =>
    match outs[0]? with
    | some o => parseBundle o
    | none => .unknown 0 "interpreter returned no output buffer"
  | .outOfFuel => .unknown 0 s!"interpreter out of fuel ({cfg.fuel})"
  | .ub => .unknown 0 "interpreter: undefined behavior in solver"
  | .badAbi => .unknown 0 "interpreter: bad ABI / arena"

end -- @[expose] public section

/-- Absolute path of this package's `native/` directory, fixed at elaboration time. -/
syntax (name := nativeDirStx) "sundance_native_dir%" : term

open Lean Elab Term in
@[term_elab nativeDirStx] public meta def elabNativeDir : TermElab := fun _ _ => do
  let file : System.FilePath := ← getFileName
  let abs ← if file.isAbsolute then pure file else do
    pure ((← IO.currentDir) / file)
  -- `tier1/SundanceTactic/Solve.lean` ↦ `tier1/SundanceTactic/native`
  let dir := abs.parent.getD "." / "native"
  return toExpr dir.toString

@[expose] public section

/-- Default location of the native solver executable (built by `native/build.sh`). -/
def defaultNativeBin : System.FilePath :=
  (sundance_native_dir% : String) / "build" / "sundance-solve"

/-- Resolve the native executable path: `cfg.nativeBin?`, else `$SUNDANCE_SOLVE_BIN`, else
`defaultNativeBin`. -/
def resolveNativeBin (cfg : SolveConfig) : IO System.FilePath := do
  if let some p := cfg.nativeBin? then return p
  if let some p ← IO.getEnv "SUNDANCE_SOLVE_BIN" then
    if !p.isEmpty then return p
  return defaultNativeBin

end -- @[expose] public section

section Worker

private abbrev WorkerChild :=
  IO.Process.Child { stdin := .piped, stdout := .piped, stderr := .piped }

private structure SolverWorker where
  bin : System.FilePath
  outCap : Nat
  workCap : Nat
  child : WorkerChild

private initialize solverWorkerRef : Std.Mutex (Option SolverWorker) ←
  Std.Mutex.new none

private def wrU32LE (n : Nat) : ByteArray :=
  ByteArray.mk #[
    (n &&& 0xff).toUInt8,
    ((n >>> 8) &&& 0xff).toUInt8,
    ((n >>> 16) &&& 0xff).toUInt8,
    ((n >>> 24) &&& 0xff).toUInt8
  ]

private def readExact (h : IO.FS.Handle) (n : Nat) : IO (Option ByteArray) := do
  if n == 0 then return some ByteArray.empty
  let first ← h.read n.toUSize
  if first.isEmpty then return none
  if first.size == n then return some first
  let mut buf := first
  while buf.size < n do
    let chunk ← h.read (n - buf.size).toUSize
    if chunk.isEmpty then return none
    buf := buf ++ chunk
  return some buf

private def spawnWorker (bin : System.FilePath) (outCap workCap : Nat) : IO SolverWorker := do
  let child ← IO.Process.spawn {
    cmd := bin.toString
    args := #["--serve", toString outCap, toString workCap]
    stdin := .piped, stdout := .piped, stderr := .piped }
  return { bin, outCap, workCap, child }

private def stopWorker (w : SolverWorker) : IO (Option (UInt32 × String)) := do
  try
    let (_, child') ← w.child.takeStdin
    let rc ← child'.wait
    let err ← child'.stderr.readToEnd
    return some (rc, err)
  catch _ =>
    return none

private def requestWorker (w : SolverWorker) (input : ByteArray) :
    IO (Except String ByteArray) := do
  try
    w.child.stdin.write (wrU32LE input.size)
    if !input.isEmpty then
      w.child.stdin.write input
    w.child.stdin.flush
    let some hdr ← readExact w.child.stdout 4
      | return .error "EOF while reading response length"
    let outLen := rdU32 hdr 0
    let some out ← readExact w.child.stdout outLen
      | return .error "EOF while reading response payload"
    return .ok out
  catch e =>
    return .error s!"{e}"

private def formatWorkerError (diag : Option (UInt32 × String)) (errMsg : String) : String :=
  match diag with
  | some (rc, err) =>
    if rc != 0 then s!"native solver exited with {rc}: {err.trimAscii}"
    else if !err.trimAscii.isEmpty then s!"native solver worker failed: {err.trimAscii}"
    else s!"native solver worker failed: {errMsg}"
  | none => s!"native solver worker failed: {errMsg}"

end Worker

public section

/-- `native` backend: send `input` to the persistent `sundance-solve --serve` worker (respawning
once on broken pipe or EOF). -/
def solveNative (input : ByteArray) (cfg : SolveConfig := {}) : IO SolveResult := do
  let bin ← resolveNativeBin cfg
  unless ← bin.pathExists do
    return .unknown 0
      s!"native solver not found at {bin} (run tier1/SundanceTactic/native/build.sh)"
  if input.size > 0xffffffff then
    return .unknown 0 s!"native solver input too large ({input.size} B)"
  solverWorkerRef.atomically do
    let mut cached ← get
    set (none : Option SolverWorker)
    for attempt in [:2] do
      let (reused, w) ← match cached with
        | some cur =>
          cached := none
          if cur.bin == bin && cur.outCap == cfg.outCap && cur.workCap == cfg.workCap then
            pure (true, cur)
          else
            let _ ← stopWorker cur
            pure (false, ← spawnWorker bin cfg.outCap cfg.workCap)
        | none =>
          pure (false, ← spawnWorker bin cfg.outCap cfg.workCap)
      match ← requestWorker w input with
      | .ok out =>
        set (some w : Option SolverWorker)
        return parseBundle out
      | .error err =>
        let diag ← stopWorker w
        if !reused || attempt == 1 then
          return .unknown 0 (formatWorkerError diag err)
    return .unknown 0 "native solver worker failed"

/-- Whether the `native` backend is available. -/
def nativeAvailable (cfg : SolveConfig := {}) : IO Bool := do
  (← resolveNativeBin cfg).pathExists

/-- Run the untrusted Sundance solver on `input` (`CPC1` `PROB` bytes or SMT-LIB2 text). -/
def solve (input : ByteArray) (cfg : SolveConfig := {}) : IO SolveResult := do
  match cfg.backend with
  | .interp => return solveInterp input cfg
  | .native => solveNative input cfg
  | .auto => if ← nativeAvailable cfg then solveNative input cfg else return solveInterp input cfg

end -- public section

register_option sundance.solver : String := {
  defValue := "auto"
  descr := "backend for the untrusted Sundance solver used by `sundance`: interp | native | auto"
}

/-- `SolveConfig` from the options (`sundance.solver`), defaulting to `auto`. -/
public def SolveConfig.ofOptions (opts : Lean.Options) (base : SolveConfig := {}) :
    SolveConfig :=
  let b := (SolveBackend.ofString? (sundance.solver.get opts)).getD .auto
  { base with backend := b }

end SundanceTactic
