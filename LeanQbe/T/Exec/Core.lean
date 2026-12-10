/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.InterpCodec
public import Std.Sync.Mutex

/-!
# Shared Arch-Free Execution Contract, Handle, & Parity/Bench Core (`LeanQbe.T.Exec.Core`)

Pure, architecture-free, `FastInterp`-free, `LeanQbeNative`-free (`<= std3`, `0` `unsafe`,
`0` `@[extern]`, `0` `Lean` meta imports) common execution layer:
1. `ExecCert U`: uniform backend-agnostic execution certificate (`<= std3`) unifying
   `Realization sem U` (`ExecCert.ofRealization`), `InterpRealization U` (`ExecCert.ofInterp`),
   and `FastInterpRealization U` (`FastInterpRealization.toExecCert` in
   `LeanQbe.T.FastInterp.Realization`),
   with `post_of_run`, `consistent`, `exists_post`, and cross-backend parity `agree_of_func`.
2. `ExecEngine`, `ExecMode`, `ExecError`, `ExecTelemetry`, `ExecOutcome`, `ExecProbeSlices`,
   `runParallelIO`, and `CompiledProgram`: reusable universe-0 runtime handles amortizing
   compilation / `Code.load` across arbitrarily many calls, entry points, and dynamic probe slices.
3. `ExecCase`, `ParityBenchRow`, `runBothAndVerify`, `benchEngines`, `renderParityBenchTable`:
   shared differential parity and warmed best-of-`reps` A/B benchmark combinators.
-/

set_option autoImplicit false

namespace LeanQbe.T.Exec

open LeanQbe.T LeanQbe.T.Native

/-! ## 1. Pure Semantic Backend Contract (`ExecCert`, `<= std3`, ZERO `IO`) -/

@[expose] public section

/-- Uniform backend-agnostic execution certificate for a verified `QbeUnit` (`<= std3`).
Downstream soundness theorems written once against `P.Returns` / `P.post` / `ExecCert U`
can be discharged identically by `FastInterp`, x86-64 JIT, AArch64 JIT, or `InterpVM`. -/
structure ExecCert (U : QbeUnit) where
  exports : List Sym
  mayReturn : Sym → NativeAbi → NativeInputs → NativeObs → Prop
  sound : ∀ {P : NativeProc}, P.unit = U → P.fn ∈ exports →
    ∀ {ins : NativeInputs} {obs : NativeObs},
      P.dom ins = true → mayReturn P.fn P.abi ins obs → P.Returns ins obs
  total : ∀ {P : NativeProc}, P.unit = U → P.fn ∈ exports →
    ∀ {ins : NativeInputs},
      P.dom ins = true → ∃ obs, mayReturn P.fn P.abi ins obs

/-- Lift ANY native JIT `Realization sem U` (x86-64 or AArch64 `byteSem`, `0` ISA imports)
directly into `ExecCert U`. -/
def ExecCert.ofRealization {sem : NativeSem} {U : QbeUnit}
    (R : Realization sem U) : ExecCert U where
  exports := R.exports
  mayReturn := fun fn abi ins obs => R.image.Returns sem fn abi ins obs
  sound := by
    intro P hU hfn ins obs hdom hret
    subst hU
    exact R.returns hfn hdom hret
  total := by
    intro P hU hfn ins hdom
    subst hU
    obtain ⟨obs, hret, _⟩ := R.exists_returns hfn hdom
    exact ⟨obs, hret⟩

end

public section

/-- Restrict a `QbeCallSpec`'s input domain to a stronger decidable predicate `dom'`. -/
theorem QbeCallSpec.monoDom {U : QbeUnit} {fn : Sym} {abi : NativeAbi}
    {dom dom' : NativeDom} {post : NativePost}
    (himp : ∀ ins, dom' ins = true → dom ins = true)
    (h : QbeCallSpec U fn abi dom post) : QbeCallSpec U fn abi dom' post := by
  obtain ⟨body, hmem, hsw, harena, hwp⟩ := h
  exact ⟨body, hmem, hsw, fun ins hd => harena ins (himp ins hd),
    fun ins hd => hwp ins (himp ins hd)⟩

private theorem flatModule_eq_of_refines {fm : FlatModule} {M : Module}
    (href : fm.Refines M) : fm = FlatModule.ofModule M := by
  have hfns : fm.fns = (FlatModule.ofModule M).fns := by
    apply Array.ext'
    exact href
  cases fm with
  | mk fns idx eq =>
    dsimp only at hfns
    subst hfns
    subst eq
    rfl

private theorem qbeCallSpec_singletonDom {U : QbeUnit} {fn : Sym} {abi : NativeAbi}
    {dom : NativeDom} {post : NativePost} {ins : NativeInputs}
    (hdom : dom ins = true) (h : QbeCallSpec U fn abi dom post) :
    QbeCallSpec U fn abi (fun ins' => decide (ins' = ins)) post :=
  QbeCallSpec.monoDom (fun _ hd => by
    have heq : _ = ins := of_decide_eq_true hd
    subst heq
    exact hdom) h

/-- Derive `P.post ins obs` from any `ExecCert U` execution witness. -/
theorem ExecCert.post_of_run {U : QbeUnit} (C : ExecCert U) {P : NativeProc}
    (hU : P.unit = U) (hfn : P.fn ∈ C.exports) {ins : NativeInputs} {obs : NativeObs}
    (hdom : P.dom ins = true) (hrun : C.mayReturn P.fn P.abi ins obs) :
    P.post ins obs :=
  NativeProc.post_of_returns (C.sound hU hfn hdom hrun)

/-- Non-vacuity / consistency for any certified backend (`C.total` + `C.sound`). -/
theorem ExecCert.consistent {U : QbeUnit} (C : ExecCert U) {P : NativeProc}
    (hU : P.unit = U) (hfn : P.fn ∈ C.exports) {ins : NativeInputs}
    (hdom : P.dom ins = true) :
    ¬ QbeCallSpec P.unit P.fn P.abi P.dom (fun _ _ => False) := by
  intro hfalse
  obtain ⟨obs, hrun⟩ := C.total hU hfn hdom
  exact (C.sound hU hfn hdom hrun).2 _ hfalse

/-- Per-input totality with postcondition witness. -/
theorem ExecCert.exists_post {U : QbeUnit} (C : ExecCert U) {P : NativeProc}
    (hU : P.unit = U) (hfn : P.fn ∈ C.exports) {ins : NativeInputs}
    (hdom : P.dom ins = true) :
    ∃ obs, C.mayReturn P.fn P.abi ins obs ∧ P.Returns ins obs ∧ P.post ins obs := by
  obtain ⟨obs, hrun⟩ := C.total hU hfn hdom
  have hret := C.sound hU hfn hdom hrun
  exact ⟨obs, hrun, hret, NativeProc.post_of_returns hret⟩

/-- Cross-backend functional parity theorem: for any functional specification (`P.post` pins
`obs = expected ins`), ANY two certified backends `C₁`, `C₂` necessarily agree bit-for-bit on
every admitted input. -/
theorem ExecCert.agree_of_func {U : QbeUnit} (C₁ C₂ : ExecCert U) {P : NativeProc}
    (hU : P.unit = U) (hfn₁ : P.fn ∈ C₁.exports) (hfn₂ : P.fn ∈ C₂.exports)
    (expected : NativeInputs → NativeObs)
    (hFunc : ∀ ins obs, P.dom ins = true → P.post ins obs → obs = expected ins)
    {ins : NativeInputs} {obs₁ obs₂ : NativeObs} (hdom : P.dom ins = true)
    (h₁ : C₁.mayReturn P.fn P.abi ins obs₁) (h₂ : C₂.mayReturn P.fn P.abi ins obs₂) :
    obs₁ = obs₂ :=
  (hFunc ins obs₁ hdom (C₁.post_of_run hU hfn₁ hdom h₁)).trans
    (hFunc ins obs₂ hdom (C₂.post_of_run hU hfn₂ hdom h₂)).symm

end

@[expose] public section

/-- Lift ANY `InterpRealization U` directly into `ExecCert U`. -/
def ExecCert.ofInterp {U : QbeUnit} [ModuleNoStackAlloc U.mod] (ir : InterpRealization U) :
    ExecCert U where
  exports := U.mod.fns.map Fn.name
  mayReturn := fun fn abi ins obs =>
    (∃ fuel, interpFlatNatResult ir.flatNat fn abi ins fuel = .ok obs) ∨
    (arenaFitsList ins abi.scratch = false ∧
      ∃ hspec : QbeCallSpec U fn abi (fun ins' => decide (ins' = ins)) (fun _ _ => True),
        NativeProc.Returns
          ⟨U, fn, abi, (fun ins' => decide (ins' = ins)), (fun _ _ => True), hspec⟩
          ins obs)
  sound := by
    intro P hU _ ins obs hdom hmay
    subst hU
    rcases hmay with ⟨_, hrun⟩ | ⟨_, hspec, hret⟩
    · exact ir.returns hdom hrun
    · exact ⟨hdom, fun post' hs' => hret.2 post' (qbeCallSpec_singletonDom hdom hs')⟩
  total := by
    intro P hU _ ins hdom
    subst hU
    cases hfit : arenaFitsList ins P.abi.scratch with
    | true =>
      obtain ⟨fm, hdec, href⟩ := ir.refines
      have hfm : fm = FlatModule.ofModule P.unit.mod := flatModule_eq_of_refines href
      obtain ⟨fuel, obs, hcall, _, _⟩ := interpFlatCallBA_exists_of_dom ir.noExterns hdom hfit
      refine ⟨obs, Or.inl ⟨fuel, ?_⟩⟩
      unfold interpFlatNatResult
      rw [hdec, hfm]
      exact hcall
    | false =>
      have hspec1 : QbeCallSpec P.unit P.fn P.abi
          (fun ins' => decide (ins' = ins)) (fun _ _ => True) :=
        qbeCallSpec_singletonDom hdom (P.spec.mono (fun _ _ _ _ => trivial))
      let P1 : NativeProc :=
        ⟨P.unit, P.fn, P.abi, (fun ins' => decide (ins' = ins)), (fun _ _ => True), hspec1⟩
      obtain ⟨obs, hret, _⟩ := interpModule_exists_returns (P := P1) (ins := ins)
        ir.noExterns (by simp [P1])
      exact ⟨obs, Or.inr ⟨rfl, hspec1, hret⟩⟩

end

public section

/-- Concrete `interpFlatNatResult` `.ok` witnesses `(ExecCert.ofInterp ir).mayReturn`. -/
theorem ExecCert.ofInterp_mayReturn_of_ok {U : QbeUnit} [ModuleNoStackAlloc U.mod]
    (ir : InterpRealization U)
    {fn : Sym} {abi : NativeAbi} {ins : NativeInputs} {fuel : Nat} {obs : NativeObs}
    (h : interpFlatNatResult ir.flatNat fn abi ins fuel = .ok obs) :
    (ExecCert.ofInterp ir).mayReturn fn abi ins obs :=
  Or.inl ⟨fuel, h⟩

/-- When the page-strided interpreter arena fits below `2^64`, `(ExecCert.ofInterp ir).mayReturn`
reduces exactly to `∃ fuel, interpFlatNatResult ir.flatNat fn abi ins fuel = .ok obs`. -/
theorem ExecCert.ofInterp_mayReturn_iff_of_fits {U : QbeUnit} [ModuleNoStackAlloc U.mod]
    (ir : InterpRealization U)
    {fn : Sym} {abi : NativeAbi} {ins : NativeInputs} {obs : NativeObs}
    (hfit : arenaFitsList ins abi.scratch = true) :
    (ExecCert.ofInterp ir).mayReturn fn abi ins obs ↔
      ∃ fuel, interpFlatNatResult ir.flatNat fn abi ins fuel = .ok obs := by
  dsimp only [ExecCert.ofInterp]
  simp [hfit]

end

/-! ## 2. Uniform Runtime Handle, Telemetry, & Parallel IO (`Type 0`) -/

@[expose] public section

/-- Concrete execution engine that serviced a call. -/
inductive ExecEngine where
  | jit (arch : NativeArch)
  | fastInterp
  | interpVM
  | kernel
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Execution backend selection policy. -/
inductive ExecMode where
  /-- Prefer verified native JIT when host ISA matches + W^X succeeds; seamlessly fall back to
  pure-bytecode `FastInterp` (`Pack64VM`), then `InterpVM` for float/SIMD modules. -/
  | auto
  /-- Require verified native JIT; fail loudly on arch mismatch, missing image, or W^X denial. -/
  | jitOnly
  /-- Require 100% pure-bytecode `FastInterp` (`Pack64VM`); zero `mmap`/JIT. -/
  | fastInterpOnly
  /-- Pure-Lean interpreter (`Pack64VM` when supported, else `InterpVM`); zero `mmap`/JIT. -/
  | interpOnly
  /-- Pure Lean kernel reduction (`<= std3`, `0` extra axioms; used in tactic attestation). -/
  | kernelOnly
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Structured diagnostic errors across all execution backends. -/
inductive ExecError where
  | unsupportedHost (detail : String)
  | archMismatch (want : NativeArch) (host? : Option NativeArch)
  | wxDenied (detail : String)
  | noRealization (unit : String)
  | invalidImage (detail : String)
  | compileFailed (detail : String)
  | unknownEntry (fn : String)
  | badAbi (detail : String)
  | domainRejected (fn : String)
  | arenaTooLarge (bytes : Nat)
  | badProbe (idx off len cap : Nat)
  | outOfFuel (fuel : Nat)
  | runtimeError (detail : String)
  deriving Repr, BEq, Inhabited

/-- Timing and engine telemetry attached to every `ExecOutcome`. -/
structure ExecTelemetry where
  engineUsed : ExecEngine
  /-- One-time handle initialization cost (`Pack64` compile+pack+check OR `Code.load`), in ns. -/
  initNs : Nat := 0
  /-- Per-call execution time (arena setup + VM/JIT invocation + output slice readback), in ns. -/
  execNs : Nat := 0
  /-- Non-empty when `.auto` fell back from JIT to a pure-Lean engine. -/
  fallbackReason? : Option String := none
  deriving Repr, BEq, Inhabited

/-- Uniform runtime call result across FastInterp, JIT, and InterpVM. -/
structure ExecOutcome where
  rc : UInt64
  outputs : Array ByteArray := #[]
  telemetry : ExecTelemetry
  deriving BEq, Inhabited

/-- Dynamic scratch read-slice descriptor `(scratchIdx, byteOffset, byteLen)` matching
`LeanQbe.T.Native.ProbeSlices`. -/
abbrev ExecProbeSlices := Array (Nat × Nat × Nat)

/-- Non-inlined `IO` strictness barrier carrying a propositional equality witness so pure
evaluations cannot float across `IO.monoNanosNow` brackets. -/
@[noinline] def ioBarrierEq {α : Type} (x : α) : IO { y : α // y = x } :=
  pure ⟨x, rfl⟩

/-- Non-inlined `IO` strictness barrier applying `f` to `x` inside `IO` so pure passes or
evaluations cannot float across `IO.monoNanosNow` timing brackets. -/
@[noinline] def ioApplyBarrierEq {α β : Type} (f : α → β) (x : α) :
    IO { y : β // y = f x } :=
  pure ⟨f x, rfl⟩

/-- Pure-runtime parallel `IO.asTask` worker pool (non-meta counterpart of `ExecConfigElab`). -/
def runParallelIO {α : Type} (maxJobs : Nat) (jobs : Array (IO α)) : IO (Array α) := do
  if jobs.size ≤ 1 || maxJobs ≤ 1 then
    return ← jobs.mapM id
  let nWorkers := min jobs.size maxJobs
  let nextIdx ← Std.Mutex.new (0 : Nat)
  let outRef ← Std.Mutex.new (Array.replicate jobs.size (none : Option α))
  let errRef ← Std.Mutex.new (none : Option IO.Error)
  let tasks ← (Array.range nWorkers).mapM fun _ =>
    IO.asTask (prio := .dedicated) do
      repeat do
        if (← errRef.atomically get).isSome then break
        let idx ← nextIdx.atomically do
          let i ← get
          if i < jobs.size then
            set (i + 1)
            pure (some i)
          else
            pure none
        let some i := idx | break
        try
          let v ← jobs[i]!
          outRef.atomically (modify (·.set! i (some v)))
        catch e =>
          errRef.atomically do
            if (← get).isNone then set (some e)
          break
  let mut waitErr : Option IO.Error := none
  for t in tasks do
    match ← IO.wait t with
    | .ok () => pure ()
    | .error e => if waitErr.isNone then waitErr := some e
  if let some e := ← errRef.atomically get then throw e
  if let some e := waitErr then throw e
  let out ← outRef.atomically get
  out.mapM fun
    | some v => pure v
    | none => throw (IO.userError "runParallelIO: missing worker result")

/-- Reusable, already-loaded, universe-0 execution handle for ONE `QbeUnit`.
Amortizes one-time initialization across arbitrarily many `run`/`probe`/`runBatch`
invocations, entry symbols, and dynamic scratch sizes. -/
structure CompiledProgram : Type where
  engine : ExecEngine
  initNs : Nat
  fallbackReason? : Option String := none
  exports : Array String
  /-- Low-level execution against explicit `(fn, abi, inputs, probes?)`. -/
  runRaw : (fn : String) → (abi : NativeAbi) → (inputs : Array ByteArray) →
    (probes? : Option ExecProbeSlices := none) → IO (Except ExecError ExecOutcome)
  /-- Optional parallel batch execution across dedicated tasks. -/
  runBatchRaw : (fn : String) → (abi : NativeAbi) → (batch : Array (Array ByteArray)) →
    (probes? : Option ExecProbeSlices := none) → (maxJobs : Nat := 16) →
    IO (Except ExecError (Array ExecOutcome)) := fun fn abi batch probes? maxJobs => do
      let res ← runParallelIO maxJobs (batch.map fun ins => runRaw fn abi ins probes?)
      return res.mapM id

/-- Execute a verified `NativeProc` on `inputs`. -/
def CompiledProgram.run (prog : CompiledProgram) (proc : NativeProc)
    (inputs : Array ByteArray) : IO (Except ExecError ExecOutcome) :=
  prog.runRaw proc.fn proc.abi inputs none

/-- Zero-axiom dynamic scratch probe on `proc` reading `reads : ExecProbeSlices`. -/
def CompiledProgram.probe (prog : CompiledProgram) (proc : NativeProc)
    (inputs : Array ByteArray) (reads : ExecProbeSlices) : IO (Except ExecError ExecOutcome) :=
  prog.runRaw proc.fn proc.abi inputs (some reads)

/-- Execute a batch of inputs concurrently across up to `maxJobs` dedicated tasks. -/
def CompiledProgram.runBatch (prog : CompiledProgram) (proc : NativeProc)
    (batch : Array (Array ByteArray)) (maxJobs : Nat := 16) :
    IO (Except ExecError (Array ExecOutcome)) :=
  prog.runBatchRaw proc.fn proc.abi batch none maxJobs

/-! ## 3. Shared Differential Parity & Benchmark Combinators -/

/-- Labeled workload case for differential parity and A/B benchmarking. -/
structure ExecCase where
  label : String
  fn : String
  abi : NativeAbi
  inputs : Array ByteArray
  expectedRc? : Option UInt64 := none
  expectedOutputs? : Option (Array ByteArray) := none
  deriving Inhabited

/-- Parity & timing comparison row produced by `runBothAndVerify` / `benchEngines`. -/
structure ParityBenchRow where
  label : String
  engineA : ExecEngine
  engineB : ExecEngine
  rcA : UInt64
  rcB : UInt64
  outputsEqual : Bool
  bestNsA : Nat
  bestNsB : Nat
  initNsA : Nat
  initNsB : Nat
  deriving Repr, Inhabited

end

public section

/-- Verify parity and optional expectations for one `ExecCase` across two outcomes. -/
private def checkCaseOutcomes (c : ExecCase) (engA engB : ExecEngine)
    (outA outB : ExecOutcome) : Except String Unit := do
  if outA.rc != outB.rc then
    throw s!"{c.label}: rc mismatch {reprStr engA}={outA.rc} vs {reprStr engB}={outB.rc}"
  if outA.outputs != outB.outputs then
    throw s!"{c.label}: output mismatch between {reprStr engA} and {reprStr engB}"
  if let some expRc := c.expectedRc? then
    if outA.rc != expRc then
      throw s!"{c.label}: expected rc={expRc}, got {outA.rc}"
  if let some expOuts := c.expectedOutputs? then
    if outA.outputs != expOuts then
      throw s!"{c.label}: outputs did not match expectedOutputs?"

private def runCheckedOne (prog : CompiledProgram) (c : ExecCase) :
    IO (Except String ExecOutcome) := do
  let ⟨inputsB, _⟩ ← ioBarrierEq c.inputs
  match ← prog.runRaw c.fn c.abi inputsB none with
  | .ok out => return .ok out
  | .error e => return .error s!"{c.label} ({reprStr prog.engine}): {reprStr e}"

private def measureBestNs (prog : CompiledProgram) (c : ExecCase)
    (reps iters : Nat) : IO (Except String Nat) := do
  let effReps := max 1 reps
  let effIters := max 1 iters
  let mut bestNs : Option Nat := none
  for _ in [:effReps] do
    let t0 ← IO.monoNanosNow
    let mut lastRc : UInt64 := 0
    for _ in [:effIters] do
      let ⟨inputsB, _⟩ ← ioBarrierEq c.inputs
      let ⟨res, _⟩ ← ioBarrierEq (← prog.runRaw c.fn c.abi inputsB none)
      match res with
      | .error e => return .error s!"{c.label} ({reprStr prog.engine}): {reprStr e}"
      | .ok out =>
        let ⟨rcB, _⟩ ← ioBarrierEq out.rc
        lastRc := rcB
    let ⟨_, _⟩ ← ioBarrierEq lastRc
    let t1 ← IO.monoNanosNow
    let perCall := (t1 - t0) / effIters
    bestNs := some (match bestNs with | none => perCall | some prev => min prev perCall)
  return .ok (bestNs.getD 0)

/-- Run `cases` through BOTH `progA` and `progB`, asserting exact `(rc, outputs)` parity (and
optional expected values) on every case; returns `ParityBenchRow` array or first mismatch error. -/
def runBothAndVerify (progA progB : CompiledProgram) (cases : Array ExecCase) :
    IO (Except String (Array ParityBenchRow)) := do
  let mut rows : Array ParityBenchRow := Array.emptyWithCapacity cases.size
  for c in cases do
    let outA ← match ← runCheckedOne progA c with
      | .ok o => pure o
      | .error msg => return .error msg
    let outB ← match ← runCheckedOne progB c with
      | .ok o => pure o
      | .error msg => return .error msg
    match checkCaseOutcomes c progA.engine progB.engine outA outB with
    | .error msg => return .error msg
    | .ok () => pure ()
    rows := rows.push {
      label := c.label
      engineA := progA.engine
      engineB := progB.engine
      rcA := outA.rc
      rcB := outB.rc
      outputsEqual := true
      bestNsA := outA.telemetry.execNs
      bestNsB := outB.telemetry.execNs
      initNsA := progA.initNs
      initNsB := progB.initNs
    }
  return .ok rows

/-- Warmed best-of-`reps` × `iters` A/B benchmark + parity verifier across two `CompiledProgram`s
(using `ioBarrierEq` so pure `FastInterp` calls cannot float across `IO.monoNanosNow` brackets). -/
def benchEngines (progA progB : CompiledProgram) (cases : Array ExecCase)
    (reps : Nat := 5) (itersA : Nat := 20) (itersB : Nat := 100) :
    IO (Except String (Array ParityBenchRow)) := do
  let mut rows : Array ParityBenchRow := Array.emptyWithCapacity cases.size
  for c in cases do
    let outA ← match ← runCheckedOne progA c with
      | .ok o => pure o
      | .error msg => return .error msg
    let outB ← match ← runCheckedOne progB c with
      | .ok o => pure o
      | .error msg => return .error msg
    match checkCaseOutcomes c progA.engine progB.engine outA outB with
    | .error msg => return .error msg
    | .ok () => pure ()
    let bestA ← match ← measureBestNs progA c reps itersA with
      | .ok ns => pure ns
      | .error msg => return .error msg
    let bestB ← match ← measureBestNs progB c reps itersB with
      | .ok ns => pure ns
      | .error msg => return .error msg
    rows := rows.push {
      label := c.label
      engineA := progA.engine
      engineB := progB.engine
      rcA := outA.rc
      rcB := outB.rc
      outputsEqual := true
      bestNsA := bestA
      bestNsB := bestB
      initNsA := progA.initNs
      initNsB := progB.initNs
    }
  return .ok rows

private def execEngineLabel : ExecEngine → String
  | .jit .x86_64 => "jit(x86_64)"
  | .jit .aarch64 => "jit(aarch64)"
  | .fastInterp => "fastInterp"
  | .interpVM => "interpVM"
  | .kernel => "kernel"

/-- Format nanoseconds as fixed-3-decimal milliseconds (e.g. `12.345`). -/
def fmtNsAsMs (ns : Nat) : String :=
  let whole := ns / 1000000
  let frac := (ns % 1000000) / 1000
  let fracStr :=
    if frac < 10 then s!"00{frac}"
    else if frac < 100 then s!"0{frac}"
    else s!"{frac}"
  s!"{whole}.{fracStr}"

private def fmtRatio2 (r : Float) : String :=
  let scaled := (r * 100.0 + 0.5).toUInt64.toNat
  let whole := scaled / 100
  let frac := scaled % 100
  let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
  s!"{whole}.{fracStr}x"

private def fmtSpeedup (nsA nsB : Nat) : String :=
  if nsB == 0 then
    if nsA == 0 then "1.00x" else "inf"
  else
    fmtRatio2 (nsA.toFloat / nsB.toFloat)

/-- Render a clean Markdown parity + speedup table (`A / B`, geomean, one-time init ms). -/
def renderParityBenchTable (title : String) (rows : Array ParityBenchRow) : String := Id.run do
  let (engA, engB) := match rows[0]? with
    | some r => (execEngineLabel r.engineA, execEngineLabel r.engineB)
    | none => ("Engine A", "Engine B")
  let mut lines : Array String := #[
    s!"### {title}",
    "",
    s!"| Case | {engA} (ms) | {engB} (ms) | Ratio (A/B) | Parity | Init A/B (ms) |",
    "| :--- | ---: | ---: | ---: | :---: | ---: |"
  ]
  let mut logSum : Float := 0.0
  let mut ratioCount : Nat := 0
  for r in rows do
    let parityStr := if r.rcA == r.rcB && r.outputsEqual then "OK" else "FAIL"
    let ratioStr := fmtSpeedup r.bestNsA r.bestNsB
    let initStr := s!"{fmtNsAsMs r.initNsA} / {fmtNsAsMs r.initNsB}"
    lines := lines.push <|
      s!"| {r.label} | {fmtNsAsMs r.bestNsA} | {fmtNsAsMs r.bestNsB} " ++
        s!"| {ratioStr} | {parityStr} | {initStr} |"
    if r.bestNsA > 0 && r.bestNsB > 0 then
      logSum := logSum + Float.log (r.bestNsA.toFloat / r.bestNsB.toFloat)
      ratioCount := ratioCount + 1
  if ratioCount > 0 then
    let geo := Float.exp (logSum / ratioCount.toFloat)
    lines := lines.push s!"| **Geomean** | | | **{fmtRatio2 geo}** | | |"
  return String.intercalate "\n" lines.toList

end

end LeanQbe.T.Exec
