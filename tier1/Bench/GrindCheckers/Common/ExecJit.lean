/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeNative
public import LeanQbe.T.Exec.Core
public import LeanQbe.T.Exec.Abi
public import LeanQbe.T.FastInterp.Realization
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Amd64.AsmV2.CodeImageBridge
public import LeanQbe.T.MainHints
public meta import LeanQbeNative
public meta import LeanQbe.T.Exec.Core
public meta import LeanQbe.T.Exec.Abi
public meta import LeanQbe.T.FastInterp.Realization
public meta import LeanQbe.T.Amd64.Isa
public meta import LeanQbe.T.Amd64.AsmV2.CodeImageBridge
public meta import LeanQbe.T.MainHints

/-!
# `Common.ExecJit`: `LeanQbe.Native.Code` → `Exec.CompiledProgram` & Lightweight x86-64 JIT

Bridges `LeanQbe.Native.Code` (`mmap` W^X JIT) into `LeanQbe.T.Exec.CompiledProgram` and provides
lightweight runtime x86-64 compilation (`Amd64.Isa` + `AsmV2.CodeImageBridge`, **zero** heavy
`Amd64.Targ` proof umbrella!) plus strict `ioBarrierEq` best-of-`R` timing.
-/

set_option autoImplicit false

namespace Common.ExecJit

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec LeanQbe.T.FastInterp
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2.NativeBridge

@[expose] public section

def toNativeCallArgs (numIns : Nat) (abi : NativeAbi) : Array LeanQbe.Native.Arg :=
  abi.args.map fun
    | .imm v => .imm v
    | .ptr i => .ptr i
    | .len i => .len i
    | .scratchPtr s => .ptr (numIns + s)
    | .scratchLen s => .len (numIns + s)

/-- Map `NativeAbi` arguments onto `LeanQbe.Native.RoArg`, binding the first `numRo` inputs to
pre-mapped zero-copy `RoBuf`s and the remaining `numMut` inputs + scratch to per-call `Buf`s. -/
def toNativeRoCallArgs (numRo numMut : Nat) (abi : NativeAbi) : Array LeanQbe.Native.RoArg :=
  abi.args.map fun
    | .imm v => .imm v
    | .ptr i => if i < numRo then .roPtr i else .ptr (i - numRo)
    | .len i => if i < numRo then .roLen i else .len (i - numRo)
    | .scratchPtr s => .ptr (numMut + s)
    | .scratchLen s => .len (numMut + s)

/-- Execute a loaded `LeanQbe.Native.Code` handle with pre-mapped `PROT_READ` buffers `roBufs`
for the leading `roBufs.size` inputs and per-call mutable `Buf`s for `mutInputs` + `abi.scratch`.
Returns `(result, execNs)`. -/
def runCodeWithRo (code : LeanQbe.Native.Code) (entryOff : Nat) (abi : NativeAbi)
    (roBufs : Array LeanQbe.Native.RoBuf) (mutInputs : Array ByteArray)
    (probes? : Option (Array (Nat × Nat × Nat)) := none) :
    IO (LeanQbe.Native.RunResult × Nat) := do
  let ⟨mutIns, _⟩ ← ioBarrierEq mutInputs
  let bufs : Array LeanQbe.Native.Buf :=
    mutIns.map (fun ba => { init := ba, zeros := 0 }) ++
    abi.scratch.map (fun z => { init := .empty, zeros := z })
  let callArgs := toNativeRoCallArgs roBufs.size mutIns.size abi
  let reads : Array (Nat × Nat × Nat) := match probes? with
    | some ps => ps.map fun (s, off, len) => (mutIns.size + s, off, len)
    | none => abi.outs.map fun (s, len) => (mutIns.size + s, 0, len)
  let t0 ← IO.monoNanosNow
  let res ← code.runWithRo entryOff roBufs bufs callArgs reads
  let t1 ← IO.monoNanosNow
  return (res, t1 - t0)

/-- Best-of-`reps` timing (in ms per call) of `runCodeWithRo` over `iters` inner calls, keeping
`roBufs` mapped `PROT_READ` across all repetitions with zero per-call copy/mmap overhead. -/
def measureCodeWithRoBestMs (code : LeanQbe.Native.Code) (fn : Sym) (entryOff : Nat)
    (abi : NativeAbi) (roBufs : Array LeanQbe.Native.RoBuf) (mutInputs : Array ByteArray)
    (reps iters : Nat) (expectedRc : UInt64 := 1) : IO Float := do
  let nReps := max 1 reps
  let nIters := max 1 iters
  let (warm, _) ← runCodeWithRo code entryOff abi roBufs mutInputs none
  unless warm.rc == expectedRc do
    throw (IO.userError s!"{fn} warmup rc={warm.rc} (expected {expectedRc})")
  let mut bestNs : Nat := 10 ^ 18
  for _ in [0 : nReps] do
    let t0 ← IO.monoNanosNow
    let mut acc : UInt64 := 0
    for _ in [0 : nIters] do
      let (out, _) ← runCodeWithRo code entryOff abi roBufs mutInputs none
      unless out.rc == expectedRc do
        throw (IO.userError s!"{fn} unexpected rc={out.rc} (expected {expectedRc})")
      acc := acc + out.rc
    let t1 ← IO.monoNanosNow
    if acc == 0 && expectedRc != 0 then
      IO.eprintln "unreachable"
    let dt := t1 - t0
    if dt < bestNs then bestNs := dt
  return (Float.ofNat bestNs / 1e6) / Float.ofNat nIters

/-- Wrap a loaded `LeanQbe.Native.Code` handle as a `LeanQbe.T.Exec.CompiledProgram`. -/
def codeToCompiledProgram (code : LeanQbe.Native.Code) (fnName : Sym) (entryOff : Nat)
    (initNs : Nat := 0) (arch : NativeArch := .x86_64) : CompiledProgram where
  engine := .jit arch
  initNs := initNs
  exports := #[fnName]
  runRaw := fun fn abi inputs probes? => do
    if fn != fnName then
      return .error (.unknownEntry fn)
    let ⟨ins, _⟩ ← ioBarrierEq inputs
    let bufs : Array LeanQbe.Native.Buf :=
      ins.map (fun ba => { init := ba, zeros := 0 }) ++
      abi.scratch.map (fun z => { init := .empty, zeros := z })
    let callArgs := toNativeCallArgs ins.size abi
    let reads : Array (Nat × Nat × Nat) := match probes? with
      | some ps => ps.map fun (s, off, len) => (ins.size + s, off, len)
      | none => abi.outs.map fun (s, len) => (ins.size + s, 0, len)
    let t0 ← IO.monoNanosNow
    let res ← code.run entryOff bufs callArgs reads
    let t1 ← IO.monoNanosNow
    return .ok {
      rc := res.rc
      outputs := res.outputs
      telemetry := { engineUsed := .jit arch, initNs, execNs := t1 - t0 }
    }

/-- Load a `CodeImage` via `LeanQbe.Native.Code.load .x86_64` and wrap it as `CompiledProgram`. -/
def loadX64CodeImage (img : CodeImage) (fn : Sym) :
    IO (LeanQbe.Native.Code × Nat × CompiledProgram) := do
  let some entryOff := img.entry? fn
    | throw (IO.userError s!"missing '{fn}' export in CodeImage")
  let t0 ← IO.monoNanosNow
  let code ← LeanQbe.Native.Code.load .x86_64 img.text
  let t1 ← IO.monoNanosNow
  return (code, entryOff, codeToCompiledProgram code fn entryOff (t1 - t0))

/-- Compile a `LeanQbe.T.Module` to an x86-64 `CodeImage` at runtime without `Amd64.Targ`. -/
def compileX64ModuleImage (mod : LeanQbe.T.Module) (exports : List Sym) :
    Except String CodeImage := do
  let hints := mod.fns.map (Fn.computeHints x64Isa x64LegalTarget)
  let (dirs, _) ← compileModule x64Isa x64LegalTarget 8 [] [] 0 mod.fns hints
  assembleX64CodeImage .allRel32 exports dirs

/-- Compile a `LeanQbe.T.Module` to x86-64 machine code and load a W^X JIT `CompiledProgram`. -/
def loadX64ModuleProgram (mod : LeanQbe.T.Module) (fn : Sym) :
    IO (CodeImage × LeanQbe.Native.Code × Nat × CompiledProgram) := do
  let t0 ← IO.monoNanosNow
  let ⟨imgRes, _⟩ ← ioBarrierEq (compileX64ModuleImage mod [fn])
  let img ← match imgRes with
    | .ok i => pure i
    | .error e => throw (IO.userError s!"compileX64ModuleImage({fn}) failed: {e}")
  let some entryOff := img.entry? fn
    | throw (IO.userError s!"missing '{fn}' export in compiled CodeImage")
  let code ← LeanQbe.Native.Code.load .x86_64 img.text
  let t1 ← IO.monoNanosNow
  return (img, code, entryOff, codeToCompiledProgram code fn entryOff (t1 - t0))

/-- Best-of-`reps` timing (in ms per call) of `CompiledProgram.runRaw` over `iters` inner calls,
enforcing `ioBarrierEq` per iteration and asserting `rc == expectedRc`. -/
def measureProgBestMs (prog : CompiledProgram) (fn : Sym) (abi : NativeAbi)
    (inputs : Array ByteArray) (reps iters : Nat) (expectedRc : UInt64 := 1) : IO Float := do
  let nReps := max 1 reps
  let nIters := max 1 iters
  match ← prog.runRaw fn abi inputs none with
  | .error e => throw (IO.userError s!"{fn} warmup failed: {reprStr e}")
  | .ok warm =>
    unless warm.rc == expectedRc do
      throw (IO.userError s!"{fn} warmup rc={warm.rc} (expected {expectedRc})")
  let mut bestNs : Nat := 10 ^ 18
  for _ in [0 : nReps] do
    let t0 ← IO.monoNanosNow
    let mut acc : UInt64 := 0
    for _ in [0 : nIters] do
      let ⟨ins, _⟩ ← ioBarrierEq inputs
      match ← prog.runRaw fn abi ins none with
      | .error e => throw (IO.userError s!"{fn} failed: {reprStr e}")
      | .ok out =>
        unless out.rc == expectedRc do
          throw (IO.userError s!"{fn} unexpected rc={out.rc} (expected {expectedRc})")
        acc := acc + out.rc
    let t1 ← IO.monoNanosNow
    if acc == 0 && expectedRc != 0 then
      IO.eprintln "unreachable"
    let dt := t1 - t0
    if dt < bestNs then bestNs := dt
  return (Float.ofNat bestNs / 1e6) / Float.ofNat nIters

/-- Build a scratch-size-polymorphic `O(k)` `FiProcGuard U` dispatching fuel-free `Pack64VM`
(`runPackedSafe`) for any `mkProc : Nat → NativeProc` whose single scratch capacity varies. -/
def polyArenaProcGuard (U : QbeUnit) (fnNm : Sym) (mkProc : Nat → NativeProc)
    (hunit : ∀ n, (mkProc n).unit = U := by intro _; rfl)
    (hfn : ∀ n, (mkProc n).fn = fnNm := by intro _; rfl)
    (hdomEq : ∀ n, (mkProc n).dom = nativeArenaDom (mkProc n).abi maxNativeArenaBytes := by
      intro _; rfl) :
    FiProcGuard U where
  fn := fnNm
  check abi inputs :=
    if hscr : abi.scratch.size = 1 then
      let n := abi.scratch[0]
      let P := mkProc n
      if habi : abi = P.abi then
        if hba : nativeArenaDomBA P.abi inputs maxNativeArenaBytes = true then
          have hdom : P.dom (baInputs inputs) = true :=
            (hdomEq n) ▸ nativeArenaDom_of_ba hba
          some ⟨habi ▸ (hfn n) ▸ QbeCallSpec.monoDom (fun _ hd => by
            have heq := of_decide_eq_true hd; subst heq; exact hdom)
            (((hunit n) ▸ P.spec).mono (fun _ _ _ _ => trivial))⟩
        else none
      else none
    else none

/-- Compile `U` once into a reusable pure-bytecode `FastInterpRealization` `CompiledProgram`
carrying a polymorphic `FiProcGuard U` so all dynamic scratch sizes run via `Pack64VM`. -/
def loadFastInterpPolyProgram (U : QbeUnit) (fnNm : Sym) (mkProc : Nat → NativeProc)
    (hext : U.mod.externs = [] := by rfl)
    (hunit : ∀ n, (mkProc n).unit = U := by intro _; rfl)
    (hfn : ∀ n, (mkProc n).fn = fnNm := by intro _; rfl)
    (hdomEq : ∀ n, (mkProc n).dom = nativeArenaDom (mkProc n).abi maxNativeArenaBytes := by
      intro _; rfl) :
    IO (Except ExecError CompiledProgram) :=
  loadFastInterpProgram U hext {} #[polyArenaProcGuard U fnNm mkProc hunit hfn hdomEq]

end

end Common.ExecJit
