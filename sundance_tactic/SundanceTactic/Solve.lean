/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.InterpVM
public import LeanQbe.T.Examples.Sundance.Src.Driver
public import Lean.Data.Options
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
- `native`: the `sundance-solve` executable (stdin: input bytes, stdout: the `"SUND"` bundle),
  built from the same module via `PrintC` + `cc` by `sundance_tactic/native/build.sh`.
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

/-- The solver module, flattened once per process (closed term: computed on first use and then
shared). -/
def solverFm : FlatModule :=
  FlatModule.ofModule LeanQbe.T.Examples.Sundance.Src.Driver.sundanceSolverMod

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
  -- `<pkg>/SundanceTactic/Solve.lean` ↦ `<pkg>/native`
  let dir := (abs.parent.bind (·.parent)).getD "." / "native"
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

/-- `native` backend: run `sundance-solve <out_cap> <work_cap>` with the input on stdin. -/
def solveNative (input : ByteArray) (cfg : SolveConfig := {}) : IO SolveResult := do
  let bin ← resolveNativeBin cfg
  unless ← bin.pathExists do
    return .unknown 0 s!"native solver not found at {bin} (run sundance_tactic/native/build.sh)"
  let child ← IO.Process.spawn {
    cmd := bin.toString, args := #[toString cfg.outCap, toString cfg.workCap]
    stdin := .piped, stdout := .piped, stderr := .piped }
  let (stdin, child) ← child.takeStdin
  stdin.write input
  stdin.flush
  let errTask ← IO.asTask child.stderr.readToEnd
  let out ← child.stdout.readBinToEnd
  let rc ← child.wait
  let err := match errTask.get with | .ok s => s | .error _ => ""
  if rc != 0 then
    return .unknown 0 s!"native solver exited with {rc}: {err.trimAscii}"
  return parseBundle out

/-- Whether the `native` backend is available. -/
def nativeAvailable (cfg : SolveConfig := {}) : IO Bool := do
  (← resolveNativeBin cfg).pathExists

/-- Run the untrusted Sundance solver on `input` (`CPC1` `PROB` bytes or SMT-LIB2 text). -/
def solve (input : ByteArray) (cfg : SolveConfig := {}) : IO SolveResult := do
  match cfg.backend with
  | .interp => return solveInterp input cfg
  | .native => solveNative input cfg
  | .auto => if ← nativeAvailable cfg then solveNative input cfg else return solveInterp input cfg

end -- @[expose] public section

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
