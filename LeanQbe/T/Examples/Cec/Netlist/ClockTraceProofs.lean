/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import Std.Data.HashSet
public import LeanQbe.T.Examples.Cec.Netlist.Syntax
public import LeanQbe.T.Examples.Cec.Netlist.Cells
public import LeanQbe.T.Examples.Cec.Netlist.ClockTrace
public import LeanQbe.T.Examples.Cec.Netlist.AigLower

/-!
# Formal Correctness Proofs for Gate-Level Clock & Reset Tracing (`Cec.Netlist.ClockTraceProofs`)

Defines the direct un-folded gate-level clock-network & ICG activation semantics on a
structural netlist's driver graph (tracing directly through `assign` aliases, `BUF`/`INV`/
`CLKBUF`/`CLKINV`, and `ICG_POS`/`ICG_NEG` cells without folding into `(rootClock, pol,
effEnables)`), and proves formal soundness (`<= std3`, `0` sorry):
- `ClockNetActive` (inductive big-step un-folded gate-level clock activation),
  `evalClockNetDirect` (executable un-folded fuel-bounded clock-network evaluator), and
  `ClockNetActive.eq_evalClockEdge` (two-frame physical waveform soundness across `BUF`, `INV`,
  AND-type `ICG_POS`, and OR-type `ICG_NEG` cells parameterized by `IcgCellSpec.edgePol`).
- `ResetNetActive` (inductive un-folded buffer/inverter reset, preset, and scan-enable activation).
- `traceClockSignal_sound`, `traceClockSignalFast_sound`, `traceClockCached_sound`:
  for any traced clock signal, the folded predicate
  `rootClkActive orig.rootClock orig.polarity && evalEffEnables env orig.enables`
  equals the exact un-folded gate-level clock-edge + ICG enable semantics!
- `traceResetSignal_sound`, `traceResetSignalFast_sound`, `traceResetCached_sound`:
  folding buffers/inverters on reset/preset/scan-enable paths preserves exact active polarity.
- `clockTrace_sound`: for every `tf ∈ report.flops` produced by
  `ClockTrace.traceModuleClocks m lib = .ok report`, there exists a matching DFF instance and
  lane in `m` whose un-folded gate-level clock-edge + ICG + lane-enable activation equals
  `rootClkActive tf.rootClock tf.polarity && evalEffEnables env tf.effEnables`, and whose
  `resetNet`, `presetNet`, and `scanNet` satisfy `ResetNetActive` soundness.
- `elabEnable_eval_eq_enableCond`: bridges `ClockTrace.EnableCond` to `AigLower.ElabEnable`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Netlist

public section

/-! ## 1. Signal Valuation, Enable Evaluation & Direct Un-Folded Clock/Reset Semantics -/

/-- Evaluate a `ClockTrace.Signal` under a bit-level net valuation `env : NetBit → Bool`. -/
@[expose] def evalSignal (env : NetBit → Bool) : Signal → Bool
  | .const b => b
  | .net nb => env nb

/-- Evaluate a single `EnableCond` (`(enSig active under enPol) || teSig?`) under `env`. -/
def evalEnableCond (env : NetBit → Bool) (c : EnableCond) : Bool :=
  let mainEn := c.enPol.isActive (evalSignal env c.enSig)
  let testEn := match c.teSig? with
    | none => false
    | some ts => evalSignal env ts
  mainEn || testEn

/-- Conjunction of all folded enable conditions along an ICG chain / flop enable pin. -/
def evalEffEnables (env : NetBit → Bool) (es : List EnableCond) : Bool :=
  es.all (evalEnableCond env)

/-- Evaluate an ICG cell's local gating predicate `(en active under enPol) || te?`. -/
def evalIcgGate (env : NetBit → Bool) (enSrc : Signal) (enPol : ActivePol)
    (teSrc? : Option Signal) : Bool :=
  enPol.isActive (evalSignal env enSrc) ||
    match teSrc? with
    | none => false
    | some ts => evalSignal env ts

/-- Physical gate-level output equation of an integrated clock-gating (`ICG`) cell parameterized
by `IcgCellSpec.edgePol`:
- `.posedge` (`ICG_POS`, AND-type clock gate with low-resting disabled output): `clkVal && gate`
- `.negedge` (`ICG_NEG`, OR-type clock gate with high-resting disabled output): `clkVal || !gate` -/
def evalIcgOutput (edgePol : ClockPolarity) (clkVal gate : Bool) : Bool :=
  match edgePol with
  | .posedge => clkVal && gate
  | .negedge => clkVal || !gate

/-- Two-frame edge detector for a `ClockPolarity` across `(prevVal, currVal)`:
- `.posedge`: `!prevVal && currVal` (`0 → 1` rising transition)
- `.negedge`: `prevVal && !currVal` (`1 → 0` falling transition) -/
def evalClockEdge (pol : ClockPolarity) (prevVal currVal : Bool) : Bool :=
  match pol with
  | .posedge => !prevVal && currVal
  | .negedge => prevVal && !currVal

/-- Compose two `ClockPolarity` transformations (`.posedge` is identity, `.negedge` flips). -/
def ClockPolarity.compose (p q : ClockPolarity) : ClockPolarity :=
  match p with
  | .posedge => q
  | .negedge => q.flip

/-- Compose two `ActivePol` transformations (`.high` is identity, `.low` flips). -/
def ActivePol.compose (p q : ActivePol) : ActivePol :=
  match p with
  | .high => q
  | .low => q.flip

/-- Direct un-folded gate-level clock-network & ICG activation semantics on `drvMap`:
`ClockNetActive drvMap rootClkActive env sig pol active` holds when a `pol`-edge on signal
`sig` evaluates to `active` by propagating root clock edge events (`rootClkActive`) forward
through `assign`/buffer/inverter chains (flipping edge polarity across inverters) and gating
through each `ICG` cell's local `(EN, TE)` enable predicate — with zero folding. -/
inductive ClockNetActive (drvMap : Std.HashMap NetBit TraceDriver)
    (rootClkActive : Signal → ClockPolarity → Bool) (env : NetBit → Bool) :
    Signal → ClockPolarity → Bool → Prop where
  | const (b : Bool) (pol : ClockPolarity) :
      ClockNetActive drvMap rootClkActive env (.const b) pol (rootClkActive (.const b) pol)
  | root (nb : NetBit) (pol : ClockPolarity) (hNone : drvMap.get? nb = none) :
      ClockNetActive drvMap rootClkActive env (.net nb) pol (rootClkActive (.net nb) pol)
  | buf (nb : NetBit) (src : Signal) (inv : Bool) (pol : ClockPolarity) (act : Bool)
      (hDrv : drvMap.get? nb = some (.buf src inv))
      (hSrc : ClockNetActive drvMap rootClkActive env src (if inv then pol.flip else pol) act) :
      ClockNetActive drvMap rootClkActive env (.net nb) pol act
  | icg (nb : NetBit) (instName : String) (clkSrc enSrc : Signal) (enPol : ActivePol)
      (teSrc? : Option Signal) (edgePol pol : ClockPolarity) (clkAct : Bool)
      (hDrv : drvMap.get? nb = some (.icg instName clkSrc enSrc enPol teSrc? edgePol))
      (hClk : ClockNetActive drvMap rootClkActive env clkSrc pol clkAct) :
      ClockNetActive drvMap rootClkActive env (.net nb) pol
        (clkAct && evalIcgGate env enSrc enPol teSrc?)

/-- Executable fuel-bounded un-folded clock-network evaluator (direct gate-by-gate propagation
without constructing `ClockOrigin` or folding `effEnables`). -/
def evalClockNetDirect (drvMap : Std.HashMap NetBit TraceDriver) (fuel : Nat)
    (rootClkActive : Signal → ClockPolarity → Bool) (env : NetBit → Bool)
    (sig : Signal) (pol : ClockPolarity) : Option Bool :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match sig with
    | .const b => some (rootClkActive (.const b) pol)
    | .net nb =>
      match drvMap.get? nb with
      | none => some (rootClkActive (.net nb) pol)
      | some (.buf src inv) =>
        evalClockNetDirect drvMap fuel rootClkActive env src (if inv then pol.flip else pol)
      | some (.icg _ clkSrc enSrc enPol teSrc? _) =>
        match evalClockNetDirect drvMap fuel rootClkActive env clkSrc pol with
        | none => none
        | some clkAct => some (clkAct && evalIcgGate env enSrc enPol teSrc?)
      | some (.flopQ _) => none
      | some (.nonClockGate _ _) => none

/-- Direct un-folded gate-level reset/preset/scan-enable activation semantics through
`assign`/buffer/inverter chains. -/
inductive ResetNetActive (drvMap : Std.HashMap NetBit TraceDriver) (env : NetBit → Bool) :
    Signal → ActivePol → Bool → Prop where
  | const (b : Bool) (pol : ActivePol) :
      ResetNetActive drvMap env (.const b) pol (pol.isActive b)
  | root (nb : NetBit) (pol : ActivePol) (hNone : drvMap.get? nb = none) :
      ResetNetActive drvMap env (.net nb) pol (pol.isActive (env nb))
  | buf (nb : NetBit) (src : Signal) (inv : Bool) (pol : ActivePol) (act : Bool)
      (hDrv : drvMap.get? nb = some (.buf src inv))
      (hSrc : ResetNetActive drvMap env src (if inv then pol.flip else pol) act) :
      ResetNetActive drvMap env (.net nb) pol act
  | stop (nb : NetBit) (pol : ActivePol) (drv : TraceDriver)
      (hDrv : drvMap.get? nb = some drv)
      (hNotBuf : ∀ src inv, drv ≠ .buf src inv) :
      ResetNetActive drvMap env (.net nb) pol (pol.isActive (env nb))

/-- Folded clock activation predicate produced by `ClockTrace` for a `ClockOrigin`. -/
def evalClockOrigin (rootClkActive : Signal → ClockPolarity → Bool) (env : NetBit → Bool)
    (orig : ClockOrigin) : Bool :=
  rootClkActive orig.rootClock orig.polarity && evalEffEnables env orig.enables

/-- Folded effective clock activation predicate for a `TracedFlop`. -/
def evalTracedFlopClkActive (rootClkActive : Signal → ClockPolarity → Bool) (env : NetBit → Bool)
    (tf : TracedFlop) : Bool :=
  rootClkActive tf.rootClock tf.polarity && evalEffEnables env tf.effEnables

/-- Consistency predicate: `env` satisfies every buffer/inverter equation in `drvMap`. -/
def EnvRespectsBufs (drvMap : Std.HashMap NetBit TraceDriver) (env : NetBit → Bool) : Prop :=
  ∀ nb src inv, drvMap.get? nb = some (.buf src inv) →
    env nb = if inv then !(evalSignal env src) else evalSignal env src

/-- Two-frame gate-level clock-network consistency predicate on `(envPrev, envCurr)`:
every buffer/inverter in `drvMap` satisfies its combinational equation in both frames, and
every `ICG` cell (`ICG_POS` / `ICG_NEG`) drives its gated clock output according to
`evalIcgOutput edgePol` (`CLK && gate` for `.posedge`, `CLK || !gate` for `.negedge`) with
latched enable `gate = evalIcgGate envCurr enSrc enPol teSrc?` held stable across the edge. -/
def EnvRespectsClockTree (drvMap : Std.HashMap NetBit TraceDriver)
    (envPrev envCurr : NetBit → Bool) : Prop :=
  EnvRespectsBufs drvMap envPrev ∧
  EnvRespectsBufs drvMap envCurr ∧
  ∀ nb instName clkSrc enSrc enPol teSrc? edgePol,
    drvMap.get? nb = some (.icg instName clkSrc enSrc enPol teSrc? edgePol) →
    let gate := evalIcgGate envCurr enSrc enPol teSrc?
    envPrev nb = evalIcgOutput edgePol (evalSignal envPrev clkSrc) gate ∧
      envCurr nb = evalIcgOutput edgePol (evalSignal envCurr clkSrc) gate

/-- Gate-level soundness of a traced reset or preset tuple `net?` against `rspec : DffResetSpec`:
absent iff `rspec.kind = .none`, and when active traces `rPin` through `BUF`/`INV` chains via
`ResetNetActive` while preserving `rspec.resetVal`. -/
def TracedResetSpecSound (decls : NetDeclTable)
    (drvMap : Std.HashMap NetBit TraceDriver) (inst : CellInst)
    (rspec : DffResetSpec) (net? : Option (Signal × ActivePol × Bool)) : Prop :=
  ∀ (env : NetBit → Bool),
    match rspec.kind, rspec.pin, net? with
    | .none, _, none => True
    | _, some rPin, some (rRoot, rPol, rVal) =>
      rVal = rspec.resetVal ∧
      ∃ rSig, requirePortSignal decls inst.instName inst.conns rPin = .ok rSig ∧
        ResetNetActive drvMap env rSig rspec.pol (rPol.isActive (evalSignal env rRoot))
    | _, _, _ => False

/-- Gate-level soundness of a traced DFT scan-mux tuple `scanNet?` against `lane.scan`:
absent iff `lane.scan = none`, and when present traces `sc.sePin` through `BUF`/`INV` chains
via `ResetNetActive` and resolves `siSig` either from a prior multi-bit lane `Q` (`siPrevLane`)
or from `sc.siPin[sc.siBit]`. -/
def TracedScanSpecSound (decls : NetDeclTable)
    (drvMap : Std.HashMap NetBit TraceDriver) (inst : CellInst) (spec : DffCellSpec)
    (scan? : Option DffScanSpec) (scanNet? : Option (Signal × ActivePol × Signal)) : Prop :=
  ∀ (env : NetBit → Bool),
    match scan?, scanNet? with
    | none, none => True
    | some sc, some (seRoot, sePol, siSig) =>
      (if sc.siPrevLane then ∃ pq, siSig = .net pq
       else requirePortSignal decls inst.instName inst.conns sc.siPin sc.siBit
         (spec.pinWidth sc.siPin) = .ok siSig) ∧
      ∃ seSig, requirePortSignal decls inst.instName inst.conns sc.sePin = .ok seSig ∧
        ResetNetActive drvMap env seSig sc.sePol (sePol.isActive (evalSignal env seRoot))
    | _, _ => False

/-- Direct gate-level semantics witness for a single `TracedFlop` inside `m`: there exists a
DFF cell instance `inst ∈ m.insts` and lane `lane ∈ spec.lanes` whose un-folded clock pin
activation `clkPinAct` (propagated directly from primary clock roots through `BUF`/`INV`/`ICG`)
conjoined with the lane's own enable pin equals `evalTracedFlopClkActive`, and whose `resetNet`,
`presetNet`, and `scanNet` origins satisfy `ResetNetActive` soundness. -/
def TracedFlopSound (m : NetlistModule) (lib : CellLib)
    (drvMap : Std.HashMap NetBit TraceDriver) (tf : TracedFlop) : Prop :=
  let decls := buildDeclTable m
  ∃ (inst : CellInst) (spec : DffCellSpec) (lane : DffLaneSpec) (clkSig : Signal),
    inst ∈ m.insts ∧
    lib.lookup inst.cellType = some (.dff spec) ∧
    inst.instName = tf.instName ∧
    inst.cellType = tf.cellType ∧
    lane ∈ spec.lanes ∧
    tf.resetKind = lane.rst.kind ∧
    tf.presetKind = lane.preset.kind ∧
    requirePortSignal decls inst.instName inst.conns spec.clkPin = .ok clkSig ∧
    (∀ (rootClkActive : Signal → ClockPolarity → Bool) (env : NetBit → Bool),
      ∃ (clkPinAct ownEnAct : Bool),
        ClockNetActive drvMap rootClkActive env clkSig spec.clkPol clkPinAct ∧
        (match lane.en with
         | none => ownEnAct = true
         | some es =>
           ∃ eSig, requirePortSignal decls inst.instName inst.conns es.pin = .ok eSig ∧
             ownEnAct = es.pol.isActive (evalSignal env eSig)) ∧
        evalTracedFlopClkActive rootClkActive env tf = (clkPinAct && ownEnAct)) ∧
    TracedResetSpecSound decls drvMap inst lane.rst tf.resetNet ∧
    TracedResetSpecSound decls drvMap inst lane.preset tf.presetNet ∧
    TracedScanSpecSound decls drvMap inst spec lane.scan tf.scanNet

end

public section

/-! ## 2. Basic Algebra & Determinism Lemmas -/

theorem ClockPolarity.flip_flip (p : ClockPolarity) : p.flip.flip = p := by
  cases p <;> rfl

theorem ClockPolarity.compose_flip_right (p q : ClockPolarity) :
    p.compose q.flip = (p.compose q).flip := by
  cases p <;> cases q <;> rfl

theorem ActivePol.flip_flip (p : ActivePol) : p.flip.flip = p := by
  cases p <;> rfl

theorem ActivePol.compose_flip_right (p q : ActivePol) :
    p.compose q.flip = (p.compose q).flip := by
  cases p <;> cases q <;> rfl

theorem ActivePol.isActive_flip (p : ActivePol) (b : Bool) :
    p.flip.isActive b = p.isActive (!b) := by
  cases p <;> cases b <;> rfl

theorem ActivePol.isActive_eq_beq (p : ActivePol) (b : Bool) :
    p.isActive b = (b == p.activeBool) := by
  cases p <;> cases b <;> rfl

theorem evalEffEnables_nil (env : NetBit → Bool) :
    evalEffEnables env [] = true := by rfl

theorem evalEffEnables_cons (env : NetBit → Bool) (c : EnableCond) (cs : List EnableCond) :
    evalEffEnables env (c :: cs) = (evalEnableCond env c && evalEffEnables env cs) := by rfl

theorem evalEffEnables_append (env : NetBit → Bool) (es₁ es₂ : List EnableCond) :
    evalEffEnables env (es₁ ++ es₂) = (evalEffEnables env es₁ && evalEffEnables env es₂) := by
  simp [evalEffEnables]

/-- `ClockNetActive` is deterministic: each `(sig, pol)` has at most one gate-level value. -/
theorem ClockNetActive.unique {drvMap : Std.HashMap NetBit TraceDriver}
    {rootClkActive : Signal → ClockPolarity → Bool} {env : NetBit → Bool}
    {sig : Signal} {pol : ClockPolarity} {a₁ a₂ : Bool}
    (h₁ : ClockNetActive drvMap rootClkActive env sig pol a₁)
    (h₂ : ClockNetActive drvMap rootClkActive env sig pol a₂) :
    a₁ = a₂ := by
  induction h₁ generalizing a₂ with
  | const b pol => cases h₂; rfl
  | root nb pol hNone =>
    cases h₂ with
    | root _ _ _ => rfl
    | buf _ _ _ _ _ hDrv _ => rw [hNone] at hDrv; cases hDrv
    | icg _ _ _ _ _ _ _ _ _ hDrv _ => rw [hNone] at hDrv; cases hDrv
  | buf nb src inv pol act hDrv _ ih =>
    cases h₂ with
    | root _ _ hNone => rw [hNone] at hDrv; cases hDrv
    | buf _ src₂ inv₂ _ act₂ hDrv₂ hSrc₂ =>
      rw [hDrv] at hDrv₂; cases hDrv₂; exact ih hSrc₂
    | icg _ _ _ _ _ _ _ _ _ hDrv₂ _ => rw [hDrv] at hDrv₂; cases hDrv₂
  | icg nb instName clkSrc enSrc enPol teSrc? edgePol pol clkAct hDrv _ ih =>
    cases h₂ with
    | root _ _ hNone => rw [hNone] at hDrv; cases hDrv
    | buf _ _ _ _ _ hDrv₂ _ => rw [hDrv] at hDrv₂; cases hDrv₂
    | icg _ _ clkSrc₂ enSrc₂ enPol₂ teSrc?₂ edgePol₂ _ clkAct₂ hDrv₂ hClk₂ =>
      rw [hDrv] at hDrv₂; cases hDrv₂; rw [ih hClk₂]

/-- `ResetNetActive` is deterministic. -/
theorem ResetNetActive.unique {drvMap : Std.HashMap NetBit TraceDriver}
    {env : NetBit → Bool} {sig : Signal} {pol : ActivePol} {a₁ a₂ : Bool}
    (h₁ : ResetNetActive drvMap env sig pol a₁)
    (h₂ : ResetNetActive drvMap env sig pol a₂) :
    a₁ = a₂ := by
  induction h₁ generalizing a₂ with
  | const b pol => cases h₂; rfl
  | root nb pol hNone =>
    cases h₂ with
    | root _ _ _ => rfl
    | buf _ _ _ _ _ hDrv _ => rw [hNone] at hDrv; cases hDrv
    | stop _ _ _ _ _ => rfl
  | buf nb src inv pol act hDrv _ ih =>
    cases h₂ with
    | root _ _ hNone => rw [hNone] at hDrv; cases hDrv
    | buf _ src₂ inv₂ _ act₂ hDrv₂ hSrc₂ =>
      rw [hDrv] at hDrv₂; cases hDrv₂; exact ih hSrc₂
    | stop _ _ _ hDrv₂ hNotBuf =>
      rw [hDrv] at hDrv₂
      have : TraceDriver.buf src inv = _ := Option.some.inj hDrv₂
      exact False.elim (hNotBuf src inv this.symm)
  | stop nb pol drv hDrv hNotBuf =>
    cases h₂ with
    | root _ _ _ => rfl
    | buf _ src inv _ _ hDrv₂ _ =>
      rw [hDrv] at hDrv₂
      exact False.elim (hNotBuf src inv (Option.some.inj hDrv₂))
    | stop _ _ _ _ _ => rfl

/-- When `env` respects every buffer/inverter driver in `drvMap`, `ResetNetActive` evaluates
identically to `pol.isActive (evalSignal env sig)`. -/
theorem ResetNetActive.eq_evalSignal {drvMap : Std.HashMap NetBit TraceDriver}
    {env : NetBit → Bool} (hBuf : EnvRespectsBufs drvMap env)
    {sig : Signal} {pol : ActivePol} {act : Bool}
    (h : ResetNetActive drvMap env sig pol act) :
    act = pol.isActive (evalSignal env sig) := by
  induction h with
  | const _ _ => rfl
  | root _ _ _ => rfl
  | stop _ _ _ _ _ => rfl
  | buf nb src inv pol act hDrv _ ih =>
    rw [ih]
    have hEq := hBuf nb src inv hDrv
    simp only [evalSignal, hEq]
    cases inv <;> simp [ActivePol.isActive_flip]

/-- Executable un-folded evaluator `evalClockNetDirect` is sound wrt `ClockNetActive`. -/
theorem evalClockNetDirect_sound {drvMap : Std.HashMap NetBit TraceDriver} {fuel : Nat}
    {rootClkActive : Signal → ClockPolarity → Bool} {env : NetBit → Bool}
    {sig : Signal} {pol : ClockPolarity} {act : Bool}
    (h : evalClockNetDirect drvMap fuel rootClkActive env sig pol = some act) :
    ClockNetActive drvMap rootClkActive env sig pol act := by
  induction fuel generalizing sig pol act with
  | zero => cases h
  | succ fuel ih =>
    unfold evalClockNetDirect at h
    cases sig with
    | const b =>
      simp only [Option.some.injEq] at h; subst h; exact ClockNetActive.const b pol
    | net nb =>
      cases hDrv : drvMap.get? nb with
      | none =>
        simp only [hDrv, Option.some.injEq] at h; subst h; exact ClockNetActive.root nb pol hDrv
      | some drv =>
        simp only [hDrv] at h
        cases drv with
        | buf src inv => exact ClockNetActive.buf nb src inv pol act hDrv (ih h)
        | icg instName clkSrc enSrc enPol teSrc? edgePol =>
          cases hSub : evalClockNetDirect drvMap fuel rootClkActive env clkSrc pol with
          | none => simp [hSub] at h
          | some clkAct =>
            simp only [hSub, Option.some.injEq] at h; subst h
            exact ClockNetActive.icg nb instName clkSrc enSrc enPol teSrc? edgePol pol clkAct
              hDrv (ih hSub)
        | flopQ _ => simp at h
        | nonClockGate _ _ => simp at h

/-- Inverting a two-frame signal waveform flips the active edge polarity (`posedge ↔ negedge`). -/
theorem evalClockEdge_not (pol : ClockPolarity) (prevVal currVal : Bool) :
    evalClockEdge pol (!prevVal) (!currVal) = evalClockEdge pol.flip prevVal currVal := by
  cases pol <;> cases prevVal <;> cases currVal <;> rfl

/-- Exact two-frame waveform gating identity for BOTH `ICG_POS` (`edgePol = .posedge`, AND-type
low-resting `clk && gate`) and `ICG_NEG` (`edgePol = .negedge`, OR-type high-resting
`clk || !gate`): when latched `gate` is stable across `(prevClk, currClk)`, a `pol`-edge occurs
on `GCLK` iff a `pol`-edge occurs on `CLK` and `gate = true`. -/
theorem evalClockEdge_icgOutput (edgePol pol : ClockPolarity) (prevClk currClk gate : Bool) :
    evalClockEdge pol (evalIcgOutput edgePol prevClk gate) (evalIcgOutput edgePol currClk gate) =
      (evalClockEdge pol prevClk currClk && gate) := by
  cases edgePol <;> cases pol <;> cases prevClk <;> cases currClk <;> cases gate <;> rfl

theorem evalIcgGate_eq (env : NetBit → Bool) (enSrc : Signal) (enPol : ActivePol)
    (teSrc? : Option Signal) :
    evalIcgGate env enSrc enPol teSrc? =
      (enPol.isActive (evalSignal env enSrc) ||
        match teSrc? with | none => false | some ts => evalSignal env ts) := by
  rfl

theorem evalClockEdge_posedge (prevVal currVal : Bool) :
    evalClockEdge .posedge prevVal currVal = (!prevVal && currVal) := by
  rfl

/-- Two-frame physical waveform soundness of `ClockNetActive`: whenever `(envPrev, envCurr)`
satisfies `EnvRespectsClockTree drvMap envPrev envCurr` (honoring `BUF`, `INV`, and both
`ICG_POS` AND-latch and `ICG_NEG` OR-latch `evalIcgOutput edgePol` equations), `ClockNetActive`
with root edge detector `fun s p => evalClockEdge p (evalSignal envPrev s) (evalSignal envCurr s)`
evaluates to the exact two-frame `pol`-edge transition `evalClockEdge pol` on `sig`. -/
theorem ClockNetActive.eq_evalClockEdge {drvMap : Std.HashMap NetBit TraceDriver}
    {envPrev envCurr : NetBit → Bool}
    (hTree : EnvRespectsClockTree drvMap envPrev envCurr)
    {sig : Signal} {pol : ClockPolarity} {act : Bool}
    (hAct : ClockNetActive drvMap
      (fun s p => evalClockEdge p (evalSignal envPrev s) (evalSignal envCurr s))
      envCurr sig pol act) :
    act = evalClockEdge pol (evalSignal envPrev sig) (evalSignal envCurr sig) := by
  induction hAct with
  | const _ _ => rfl
  | root _ _ _ => rfl
  | buf nb src inv pol act hDrv _ ih =>
    rw [ih]
    have hPrev := hTree.1 nb src inv hDrv
    have hCurr := hTree.2.1 nb src inv hDrv
    simp only [evalSignal, hPrev, hCurr]
    cases inv <;> simp [evalClockEdge_not]
  | icg nb instName clkSrc enSrc enPol teSrc? edgePol pol clkAct hDrv _ ih =>
    rw [ih]
    obtain ⟨hPrev, hCurr⟩ := hTree.2.2 nb instName clkSrc enSrc enPol teSrc? edgePol hDrv
    simp only [evalSignal] at hPrev hCurr ⊢
    rw [hPrev, hCurr, evalClockEdge_icgOutput]

/-! ## 3. Core Soundness of `traceClockSignal`, `traceClockSignalFast` & `traceClockCached` -/

/-- Polarity equivariance of `traceClockSignal`: flipping the starting polarity flips only the
traced `rootClock` polarity and preserves `rootClock` and `enables`. -/
theorem traceClockSignal_compose {drvMap : Std.HashMap NetBit TraceDriver} {fuel : Nat}
    {visited : List NetBit} {sig : Signal} {p pol : ClockPolarity}
    {enables : List EnableCond} {orig : ClockOrigin}
    (h : traceClockSignal drvMap fuel visited sig pol enables = .ok orig) :
    traceClockSignal drvMap fuel visited sig (p.compose pol) enables =
      .ok { orig with polarity := p.compose orig.polarity } := by
  induction fuel generalizing visited sig pol enables orig with
  | zero => cases h
  | succ fuel ih =>
    unfold traceClockSignal at h ⊢
    cases sig with
    | const b =>
      simp only [Except.ok.injEq] at h; subst h; rfl
    | net nb =>
      dsimp only at h ⊢
      cases hVis : visited.contains nb with
      | true => rw [hVis] at h; simp at h
      | false =>
        rw [hVis] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hDrv : drvMap.get? nb with
        | none =>
          simp only [hDrv, Except.ok.injEq] at h; subst h; rfl
        | some drv =>
          simp only [hDrv] at h ⊢
          cases drv with
          | buf src inv =>
            dsimp only at h ⊢
            have hFlip : (if inv then (p.compose pol).flip else p.compose pol) =
                p.compose (if inv then pol.flip else pol) := by
              cases inv <;> simp [ClockPolarity.compose_flip_right]
            rw [hFlip]
            exact ih h
          | icg instName clkSrc enSrc enPol teSrc? edgePol =>
            dsimp only at h ⊢
            exact ih h
          | flopQ _ => simp at h
          | nonClockGate _ _ => simp at h

/-- Polarity equivariance of `traceClockSignalFast`. -/
theorem traceClockSignalFast_compose {drvMap : Std.HashMap NetBit TraceDriver} {fuel : Nat}
    {visited : Std.HashSet NetBit} {sig : Signal} {p pol : ClockPolarity}
    {enables : List EnableCond} {orig : ClockOrigin}
    (h : traceClockSignalFast drvMap fuel visited sig pol enables = .ok orig) :
    traceClockSignalFast drvMap fuel visited sig (p.compose pol) enables =
      .ok { orig with polarity := p.compose orig.polarity } := by
  induction fuel generalizing visited sig pol enables orig with
  | zero => cases h
  | succ fuel ih =>
    unfold traceClockSignalFast at h ⊢
    cases sig with
    | const b =>
      simp only [Except.ok.injEq] at h; subst h; rfl
    | net nb =>
      dsimp only at h ⊢
      cases hVis : visited.contains nb with
      | true => rw [hVis] at h; simp at h
      | false =>
        rw [hVis] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hDrv : drvMap.get? nb with
        | none =>
          simp only [hDrv, Except.ok.injEq] at h; subst h; rfl
        | some drv =>
          simp only [hDrv] at h ⊢
          cases drv with
          | buf src inv =>
            dsimp only at h ⊢
            have hFlip : (if inv then (p.compose pol).flip else p.compose pol) =
                p.compose (if inv then pol.flip else pol) := by
              cases inv <;> simp [ClockPolarity.compose_flip_right]
            rw [hFlip]
            exact ih h
          | icg instName clkSrc enSrc enPol teSrc? edgePol =>
            dsimp only at h ⊢
            exact ih h
          | flopQ _ => simp at h
          | nonClockGate _ _ => simp at h

/-- Generalized soundness of `traceClockSignal` with arbitrary accumulated enable list `enables`:
there exists a direct gate-level clock activation `act` of `(sig, pol)` such that folding the
remaining `enables` onto `act` equals `evalClockOrigin rootClkActive env orig`, and the
un-folded direct evaluator returns `some act`. -/
theorem traceClockSignal_sound_aux {drvMap : Std.HashMap NetBit TraceDriver} {fuel : Nat}
    {visited : List NetBit} {sig : Signal} {pol : ClockPolarity}
    {enables : List EnableCond} {orig : ClockOrigin}
    (h : traceClockSignal drvMap fuel visited sig pol enables = .ok orig)
    (rootClkActive : Signal → ClockPolarity → Bool) (env : NetBit → Bool) :
    ∃ act : Bool,
      ClockNetActive drvMap rootClkActive env sig pol act ∧
      evalClockNetDirect drvMap fuel rootClkActive env sig pol = some act ∧
      evalClockOrigin rootClkActive env orig = (act && evalEffEnables env enables) := by
  induction fuel generalizing visited sig pol enables orig with
  | zero => cases h
  | succ fuel ih =>
    unfold traceClockSignal at h
    cases sig with
    | const b =>
      simp only [Except.ok.injEq] at h; subst h
      exact ⟨rootClkActive (.const b) pol, ClockNetActive.const b pol, rfl, rfl⟩
    | net nb =>
      dsimp only at h
      cases hVis : visited.contains nb with
      | true => rw [hVis] at h; simp at h
      | false =>
        rw [hVis] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hDrv : drvMap.get? nb with
        | none =>
          simp only [hDrv, Except.ok.injEq] at h; subst h
          refine ⟨rootClkActive (.net nb) pol, ClockNetActive.root nb pol hDrv, ?_, rfl⟩
          unfold evalClockNetDirect; dsimp only; rw [hDrv]
        | some drv =>
          simp only [hDrv] at h
          cases drv with
          | buf src inv =>
            dsimp only at h
            obtain ⟨act, hAct, hDir, hEq⟩ := ih h
            refine ⟨act, ClockNetActive.buf nb src inv pol act hDrv hAct, ?_, hEq⟩
            unfold evalClockNetDirect; dsimp only; rw [hDrv]; exact hDir
          | icg instName clkSrc enSrc enPol teSrc? edgePol =>
            dsimp only at h
            obtain ⟨clkAct, hClk, hDir, hEq⟩ := ih h
            refine ⟨clkAct && evalIcgGate env enSrc enPol teSrc?,
              ClockNetActive.icg nb instName clkSrc enSrc enPol teSrc? edgePol pol clkAct
                hDrv hClk, ?_, ?_⟩
            · unfold evalClockNetDirect; dsimp only; rw [hDrv]; simp only [hDir]
            · rw [hEq, evalEffEnables_cons]
              have hCond : evalEnableCond env
                  { enSig := enSrc, enPol := enPol, teSig? := teSrc?, icgInst := some instName } =
                  evalIcgGate env enSrc enPol teSrc? := rfl
              rw [hCond, Bool.and_assoc]
          | flopQ _ => simp at h
          | nonClockGate _ _ => simp at h

/-- Soundness of `traceClockSignal` (from empty accumulated enables): the folded clock origin
equals the exact un-folded gate-level clock-edge + ICG activation semantics. -/
theorem traceClockSignal_sound {drvMap : Std.HashMap NetBit TraceDriver} {fuel : Nat}
    {visited : List NetBit} {sig : Signal} {pol : ClockPolarity} {orig : ClockOrigin}
    (h : traceClockSignal drvMap fuel visited sig pol [] = .ok orig)
    (rootClkActive : Signal → ClockPolarity → Bool) (env : NetBit → Bool) :
    ClockNetActive drvMap rootClkActive env sig pol (evalClockOrigin rootClkActive env orig) ∧
      evalClockNetDirect drvMap fuel rootClkActive env sig pol =
        some (evalClockOrigin rootClkActive env orig) := by
  obtain ⟨act, hAct, hDir, hEq⟩ := traceClockSignal_sound_aux h rootClkActive env
  have hActEq : evalClockOrigin rootClkActive env orig = act := by
    simpa [evalEffEnables_nil] using hEq
  rw [hActEq]
  exact ⟨hAct, hDir⟩

/-- Generalized soundness of `traceClockSignalFast` (used in `traceModuleClocks`). -/
theorem traceClockSignalFast_sound_aux {drvMap : Std.HashMap NetBit TraceDriver} {fuel : Nat}
    {visited : Std.HashSet NetBit} {sig : Signal} {pol : ClockPolarity}
    {enables : List EnableCond} {orig : ClockOrigin}
    (h : traceClockSignalFast drvMap fuel visited sig pol enables = .ok orig)
    (rootClkActive : Signal → ClockPolarity → Bool) (env : NetBit → Bool) :
    ∃ act : Bool,
      ClockNetActive drvMap rootClkActive env sig pol act ∧
      evalClockNetDirect drvMap fuel rootClkActive env sig pol = some act ∧
      evalClockOrigin rootClkActive env orig = (act && evalEffEnables env enables) := by
  induction fuel generalizing visited sig pol enables orig with
  | zero => cases h
  | succ fuel ih =>
    unfold traceClockSignalFast at h
    cases sig with
    | const b =>
      simp only [Except.ok.injEq] at h; subst h
      exact ⟨rootClkActive (.const b) pol, ClockNetActive.const b pol, rfl, rfl⟩
    | net nb =>
      dsimp only at h
      cases hVis : visited.contains nb with
      | true => rw [hVis] at h; simp at h
      | false =>
        rw [hVis] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hDrv : drvMap.get? nb with
        | none =>
          simp only [hDrv, Except.ok.injEq] at h; subst h
          refine ⟨rootClkActive (.net nb) pol, ClockNetActive.root nb pol hDrv, ?_, rfl⟩
          unfold evalClockNetDirect; dsimp only; rw [hDrv]
        | some drv =>
          simp only [hDrv] at h
          cases drv with
          | buf src inv =>
            dsimp only at h
            obtain ⟨act, hAct, hDir, hEq⟩ := ih h
            refine ⟨act, ClockNetActive.buf nb src inv pol act hDrv hAct, ?_, hEq⟩
            unfold evalClockNetDirect; dsimp only; rw [hDrv]; exact hDir
          | icg instName clkSrc enSrc enPol teSrc? edgePol =>
            dsimp only at h
            obtain ⟨clkAct, hClk, hDir, hEq⟩ := ih h
            refine ⟨clkAct && evalIcgGate env enSrc enPol teSrc?,
              ClockNetActive.icg nb instName clkSrc enSrc enPol teSrc? edgePol pol clkAct
                hDrv hClk, ?_, ?_⟩
            · unfold evalClockNetDirect; dsimp only; rw [hDrv]; simp only [hDir]
            · rw [hEq, evalEffEnables_cons]
              have hCond : evalEnableCond env
                  { enSig := enSrc, enPol := enPol, teSig? := teSrc?, icgInst := some instName } =
                  evalIcgGate env enSrc enPol teSrc? := rfl
              rw [hCond, Bool.and_assoc]
          | flopQ _ => simp at h
          | nonClockGate _ _ => simp at h

/-- Soundness of `traceClockSignalFast`: the folded `ClockOrigin` activation equals the exact
un-folded gate-level clock-network & ICG activation semantics. -/
theorem traceClockSignalFast_sound {drvMap : Std.HashMap NetBit TraceDriver} {fuel : Nat}
    {visited : Std.HashSet NetBit} {sig : Signal} {pol : ClockPolarity} {orig : ClockOrigin}
    (h : traceClockSignalFast drvMap fuel visited sig pol [] = .ok orig)
    (rootClkActive : Signal → ClockPolarity → Bool) (env : NetBit → Bool) :
    ClockNetActive drvMap rootClkActive env sig pol (evalClockOrigin rootClkActive env orig) ∧
      evalClockNetDirect drvMap fuel rootClkActive env sig pol =
        some (evalClockOrigin rootClkActive env orig) := by
  obtain ⟨act, hAct, hDir, hEq⟩ := traceClockSignalFast_sound_aux h rootClkActive env
  have hActEq : evalClockOrigin rootClkActive env orig = act := by
    simpa [evalEffEnables_nil] using hEq
  rw [hActEq]
  exact ⟨hAct, hDir⟩

/-- Cache soundness invariant for `traceClockCached`: every cached `(nb ↦ orig)` holds for BOTH
`.posedge` and `.negedge` via `ClockPolarity.compose`. -/
def ClockCacheSound (drvMap : Std.HashMap NetBit TraceDriver)
    (cache : Std.HashMap NetBit ClockOrigin) : Prop :=
  ∀ nb orig, cache.get? nb = some orig →
    ∀ (pol : ClockPolarity) (rootClkActive : Signal → ClockPolarity → Bool) (env : NetBit → Bool),
      ClockNetActive drvMap rootClkActive env (.net nb) pol
        (evalClockOrigin rootClkActive env { orig with polarity := pol.compose orig.polarity })

theorem clockCacheSound_empty (drvMap : Std.HashMap NetBit TraceDriver) :
    ClockCacheSound drvMap {} := by
  intro nb orig h; simp at h

/-- Soundness of `traceClockCached`: preserves `ClockCacheSound` and produces a `ClockOrigin`
whose folded activation equals `ClockNetActive` on `(sig, pol)`. -/
theorem traceClockCached_sound {drvMap : Std.HashMap NetBit TraceDriver} {fuel : Nat}
    {cache cache' : Std.HashMap NetBit ClockOrigin} {sig : Signal} {pol : ClockPolarity}
    {orig : ClockOrigin}
    (hCache : ClockCacheSound drvMap cache)
    (h : traceClockCached drvMap fuel cache sig pol = .ok (orig, cache')) :
    ClockCacheSound drvMap cache' ∧
      ∀ (rootClkActive : Signal → ClockPolarity → Bool) (env : NetBit → Bool),
        ClockNetActive drvMap rootClkActive env sig pol
          (evalClockOrigin rootClkActive env orig) := by
  unfold traceClockCached at h
  cases sig with
  | const b =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨hCache, fun rootClkActive env => ?_⟩
    simpa [evalClockOrigin, evalEffEnables_nil] using ClockNetActive.const b pol
  | net nb =>
    cases hGet : cache.get? nb with
    | some cOrig =>
      simp only [hGet, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨hCache, fun rootClkActive env => ?_⟩
      have hC := hCache nb cOrig hGet pol rootClkActive env
      cases pol <;> simpa [ClockPolarity.compose] using hC
    | none =>
      simp only [hGet, bind, Except.bind] at h
      cases hTr : traceClockSignalFast drvMap fuel {} (.net nb) .posedge [] with
      | error e => simp [hTr] at h
      | ok baseOrig =>
        simp only [hTr, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hBase : ∀ (p : ClockPolarity) (rootClkActive : Signal → ClockPolarity → Bool)
            (env : NetBit → Bool),
            ClockNetActive drvMap rootClkActive env (.net nb) p
              (evalClockOrigin rootClkActive env
                { baseOrig with polarity := p.compose baseOrig.polarity }) := by
          intro p rootClkActive env
          have hComp := traceClockSignalFast_compose (p := p) hTr
          have hSnd := (traceClockSignalFast_sound hComp rootClkActive env).1
          cases p <;> simpa [ClockPolarity.compose, ClockPolarity.flip] using hSnd
        refine ⟨?_, fun rootClkActive env => ?_⟩
        · intro nb' orig' hIns p rootClkActive env
          rw [Std.HashMap.get?_insert] at hIns
          by_cases hEq : (nb == nb') = true
          · simp only [hEq, ↓reduceIte, Option.some.injEq] at hIns
            have hNb : nb = nb' := beq_iff_eq.mp hEq
            subst hNb hIns
            exact hBase p rootClkActive env
          · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hIns
            exact hCache nb' orig' hIns p rootClkActive env
        · have hP := hBase pol rootClkActive env
          cases pol <;> simpa [ClockPolarity.compose] using hP

/-! ## 4. Soundness of `traceResetSignal`, `traceResetSignalFast` & `traceResetCached` -/

/-- Polarity equivariance of `traceResetSignalFast`. -/
theorem traceResetSignalFast_compose {drvMap : Std.HashMap NetBit TraceDriver} {fuel : Nat}
    {visited : Std.HashSet NetBit} {sig : Signal} {p pol : ActivePol} {orig : ResetOrigin}
    (h : traceResetSignalFast drvMap fuel visited sig pol = .ok orig) :
    traceResetSignalFast drvMap fuel visited sig (p.compose pol) =
      .ok { orig with pol := p.compose orig.pol } := by
  induction fuel generalizing visited sig pol orig with
  | zero => cases h
  | succ fuel ih =>
    unfold traceResetSignalFast at h ⊢
    cases sig with
    | const b => simp only [Except.ok.injEq] at h; subst h; rfl
    | net nb =>
      dsimp only at h ⊢
      cases hVis : visited.contains nb with
      | true => rw [hVis] at h; simp at h
      | false =>
        rw [hVis] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hDrv : drvMap.get? nb with
        | none => simp only [hDrv, Except.ok.injEq] at h; subst h; rfl
        | some drv =>
          simp only [hDrv] at h ⊢
          cases drv with
          | buf src inv =>
            dsimp only at h ⊢
            have hFlip : (if inv then (p.compose pol).flip else p.compose pol) =
                p.compose (if inv then pol.flip else pol) := by
              cases inv <;> simp [ActivePol.compose_flip_right]
            rw [hFlip]
            exact ih h
          | icg _ _ _ _ _ _ => simp only [Except.ok.injEq] at h; subst h; rfl
          | flopQ _ => simp only [Except.ok.injEq] at h; subst h; rfl
          | nonClockGate _ _ => simp only [Except.ok.injEq] at h; subst h; rfl

/-- Soundness of `traceResetSignal`. -/
theorem traceResetSignal_sound {drvMap : Std.HashMap NetBit TraceDriver} {fuel : Nat}
    {visited : List NetBit} {sig : Signal} {pol : ActivePol} {orig : ResetOrigin}
    (h : traceResetSignal drvMap fuel visited sig pol = .ok orig) (env : NetBit → Bool) :
    ResetNetActive drvMap env sig pol (orig.pol.isActive (evalSignal env orig.rootReset)) := by
  induction fuel generalizing visited sig pol orig with
  | zero => cases h
  | succ fuel ih =>
    unfold traceResetSignal at h
    cases sig with
    | const b =>
      simp only [Except.ok.injEq] at h; subst h; exact ResetNetActive.const b pol
    | net nb =>
      dsimp only at h
      cases hVis : visited.contains nb with
      | true => rw [hVis] at h; simp at h
      | false =>
        rw [hVis] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hDrv : drvMap.get? nb with
        | none =>
          simp only [hDrv, Except.ok.injEq] at h; subst h; exact ResetNetActive.root nb pol hDrv
        | some drv =>
          simp only [hDrv] at h
          cases drv with
          | buf src inv => exact ResetNetActive.buf nb src inv pol _ hDrv (ih h)
          | icg _ _ _ _ _ _ =>
            simp only [Except.ok.injEq] at h; subst h
            exact ResetNetActive.stop nb pol _ hDrv (fun _ _ hc => by cases hc)
          | flopQ _ =>
            simp only [Except.ok.injEq] at h; subst h
            exact ResetNetActive.stop nb pol _ hDrv (fun _ _ hc => by cases hc)
          | nonClockGate _ _ =>
            simp only [Except.ok.injEq] at h; subst h
            exact ResetNetActive.stop nb pol _ hDrv (fun _ _ hc => by cases hc)

/-- Soundness of `traceResetSignalFast`. -/
theorem traceResetSignalFast_sound {drvMap : Std.HashMap NetBit TraceDriver} {fuel : Nat}
    {visited : Std.HashSet NetBit} {sig : Signal} {pol : ActivePol} {orig : ResetOrigin}
    (h : traceResetSignalFast drvMap fuel visited sig pol = .ok orig) (env : NetBit → Bool) :
    ResetNetActive drvMap env sig pol (orig.pol.isActive (evalSignal env orig.rootReset)) := by
  induction fuel generalizing visited sig pol orig with
  | zero => cases h
  | succ fuel ih =>
    unfold traceResetSignalFast at h
    cases sig with
    | const b =>
      simp only [Except.ok.injEq] at h; subst h; exact ResetNetActive.const b pol
    | net nb =>
      dsimp only at h
      cases hVis : visited.contains nb with
      | true => rw [hVis] at h; simp at h
      | false =>
        rw [hVis] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hDrv : drvMap.get? nb with
        | none =>
          simp only [hDrv, Except.ok.injEq] at h; subst h; exact ResetNetActive.root nb pol hDrv
        | some drv =>
          simp only [hDrv] at h
          cases drv with
          | buf src inv => exact ResetNetActive.buf nb src inv pol _ hDrv (ih h)
          | icg _ _ _ _ _ _ =>
            simp only [Except.ok.injEq] at h; subst h
            exact ResetNetActive.stop nb pol _ hDrv (fun _ _ hc => by cases hc)
          | flopQ _ =>
            simp only [Except.ok.injEq] at h; subst h
            exact ResetNetActive.stop nb pol _ hDrv (fun _ _ hc => by cases hc)
          | nonClockGate _ _ =>
            simp only [Except.ok.injEq] at h; subst h
            exact ResetNetActive.stop nb pol _ hDrv (fun _ _ hc => by cases hc)

/-- Cache soundness invariant for `traceResetCached`. -/
def ResetCacheSound (drvMap : Std.HashMap NetBit TraceDriver)
    (cache : Std.HashMap NetBit ResetOrigin) : Prop :=
  ∀ nb orig, cache.get? nb = some orig →
    ∀ (pol : ActivePol) (env : NetBit → Bool),
      ResetNetActive drvMap env (.net nb) pol
        ((pol.compose orig.pol).isActive (evalSignal env orig.rootReset))

theorem resetCacheSound_empty (drvMap : Std.HashMap NetBit TraceDriver) :
    ResetCacheSound drvMap {} := by
  intro nb orig h; simp at h

/-- Soundness of `traceResetCached`. -/
theorem traceResetCached_sound {drvMap : Std.HashMap NetBit TraceDriver} {fuel : Nat}
    {cache cache' : Std.HashMap NetBit ResetOrigin} {sig : Signal} {pol : ActivePol}
    {orig : ResetOrigin}
    (hCache : ResetCacheSound drvMap cache)
    (h : traceResetCached drvMap fuel cache sig pol = .ok (orig, cache')) :
    ResetCacheSound drvMap cache' ∧
      ∀ env : NetBit → Bool,
        ResetNetActive drvMap env sig pol (orig.pol.isActive (evalSignal env orig.rootReset)) := by
  unfold traceResetCached at h
  cases sig with
  | const b =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hCache, fun _ => ResetNetActive.const b pol⟩
  | net nb =>
    cases hGet : cache.get? nb with
    | some rOrig =>
      simp only [hGet, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨hCache, fun env => ?_⟩
      have hR := hCache nb rOrig hGet pol env
      cases pol <;> simpa [ActivePol.compose] using hR
    | none =>
      simp only [hGet, bind, Except.bind] at h
      cases hTr : traceResetSignalFast drvMap fuel {} (.net nb) .high with
      | error e => simp [hTr] at h
      | ok baseOrig =>
        simp only [hTr, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hBase : ∀ (p : ActivePol) (env : NetBit → Bool),
            ResetNetActive drvMap env (.net nb) p
              ((p.compose baseOrig.pol).isActive (evalSignal env baseOrig.rootReset)) := by
          intro p env
          have hComp := traceResetSignalFast_compose (p := p) hTr
          have hSnd := traceResetSignalFast_sound hComp env
          cases p <;> simpa [ActivePol.compose, ActivePol.flip] using hSnd
        refine ⟨?_, fun env => ?_⟩
        · intro nb' orig' hIns p env
          rw [Std.HashMap.get?_insert] at hIns
          by_cases hEq : (nb == nb') = true
          · simp only [hEq, ↓reduceIte, Option.some.injEq] at hIns
            have hNb : nb = nb' := beq_iff_eq.mp hEq
            subst hNb hIns
            exact hBase p env
          · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hIns
            exact hCache nb' orig' hIns p env
        · have hP := hBase pol env
          cases pol <;> simpa [ActivePol.compose] using hP

/-! ## 5. Module-Level Soundness of `ClockTrace.traceModuleClocks` (`clockTrace_sound`) -/

private theorem except_bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

private def forInStepInv {β : Type} (P : β → Prop) : ForInStep β → Prop
  | .yield s' => P s'
  | .done s' => P s'

private theorem forIn'_loop_except_inv {α β ε : Type} (xs : List α) (P : β → Prop)
    (f : (a : α) → a ∈ xs → β → Except ε (ForInStep β))
    (ys : List α) (hSub : ∃ bs, bs ++ ys = xs) (init : β)
    (hInit : P init)
    (hStep : ∀ (x : α) (hx : x ∈ xs) (s : β), P s → ∀ st, f x hx s = .ok st → forInStepInv P st)
    {res : β} (hRun : List.forIn'.loop xs f ys init hSub = .ok res) : P res := by
  induction ys generalizing init with
  | nil =>
    unfold List.forIn'.loop at hRun
    change Except.ok init = Except.ok res at hRun
    cases hRun
    exact hInit
  | cons y ys ih =>
    unfold List.forIn'.loop at hRun
    obtain ⟨step, hy, hCont⟩ := except_bind_eq_ok hRun
    have hYMem : y ∈ xs := by
      rcases hSub with ⟨bs, rfl⟩
      simp
    have hP := hStep y hYMem init hInit step hy
    cases step with
    | done s' =>
      change Except.ok s' = Except.ok res at hCont
      cases hCont
      exact hP
    | yield s' =>
      have hSub' : ∃ bs, bs ++ ys = xs := by
        rcases hSub with ⟨bs, rfl⟩
        exact ⟨bs ++ [y], by simp⟩
      exact ih hSub' s' hP hCont

private theorem forIn_list_except_inv {α β ε : Type} (xs : List α) (init : β) (P : β → Prop)
    (f : α → β → Except ε (ForInStep β))
    (hInit : P init)
    (hStep : ∀ x ∈ xs, ∀ s, P s → ∀ st, f x s = .ok st → forInStepInv P st)
    {res : β} (hRun : forIn xs init f = .ok res) : P res :=
  forIn'_loop_except_inv xs P (fun a _ b => f a b) xs ⟨[], rfl⟩ init hInit
    (fun x hx s hs st hst => hStep x hx s hs st hst) hRun

private theorem match_pair_rst_ok {α : Type} {kind : ResetKind} {pin : Option String}
    {e1 e2 : Except String α} {e3 : String → Except String α} {r : α}
    (h : (match kind, pin with
      | .none, _ => e1
      | _, none => e2
      | _, some p => e3 p) = .ok r) :
    (kind = .none ∧ e1 = .ok r) ∨
    (kind ≠ .none ∧ pin = none ∧ e2 = .ok r) ∨
    (∃ p, kind ≠ .none ∧ pin = some p ∧ e3 p = .ok r) := by
  cases kind <;> cases pin <;> simp at h ⊢ <;> exact h

private theorem match_rstKind_ok {α : Type} {kind : ResetKind}
    {e1 e2 e3 : Except String α} {r : α}
    (h : (match kind with | .async => e1 | .sync => e2 | .none => e3) = .ok r) :
    e1 = .ok r ∨ e2 = .ok r ∨ e3 = .ok r := by
  cases kind with
  | async => exact Or.inl h
  | sync => exact Or.inr (Or.inl h)
  | none => exact Or.inr (Or.inr h)

private theorem step_qnPin {R : Type} {decls : NetDeclTable} {inst : CellInst}
    {lane : DffLaneSpec} {w : String → Nat} {k : Option NetBit → Except String R} {r : R}
    (h : (have __do_jp := k;
      match lane.qnPin with
      | none => (Except.ok none : Except String (Option NetBit)) >>= __do_jp
      | some qnP => findPortSignal? decls inst.conns qnP lane.qnBit (w qnP) >>= fun
        | none => (Except.ok none : Except String (Option NetBit)) >>= __do_jp
        | some (.net nb) => (Except.ok (some nb) : Except String (Option NetBit)) >>= __do_jp
        | some (.const _) =>
          (Except.error s!"flop `{inst.instName}` `.{qnP}` cannot be constant" :
            Except String (Option NetBit)) >>= __do_jp) = .ok r) :
    ∃ qnBit, k qnBit = .ok r := by
  cases hQn : lane.qnPin with
  | none =>
    simp only [hQn] at h
    obtain ⟨v, hv, hk⟩ := except_bind_eq_ok h
    cases hv; exact ⟨none, hk⟩
  | some qnP =>
    simp only [hQn] at h
    obtain ⟨qnOpt, _, h⟩ := except_bind_eq_ok h
    cases qnOpt with
    | none =>
      obtain ⟨v, hv, hk⟩ := except_bind_eq_ok h
      cases hv; exact ⟨none, hk⟩
    | some sig =>
      cases sig with
      | const _ => obtain ⟨_, hv, _⟩ := except_bind_eq_ok h; cases hv
      | net nb =>
        obtain ⟨v, hv, hk⟩ := except_bind_eq_ok h
        cases hv; exact ⟨some nb, hk⟩

private theorem step_qBit {R : Type} {inst : CellInst} {lane : DffLaneSpec} {laneIdx : Nat}
    {qOpt : Option Signal} {k : NetBit → Except String R} {r : R}
    (h : (have __do_jp := k;
      match qOpt with
      | some (.net nb) => (Except.ok nb : Except String NetBit) >>= __do_jp
      | some (.const _) =>
        (Except.error s!"flop `{inst.instName}` `.{lane.qPin}` cannot be constant" :
          Except String NetBit) >>= __do_jp
      | none =>
        (Except.ok { name := s!"__flop_q_{inst.instName}_{laneIdx}", bit := 0 } :
          Except String NetBit) >>= __do_jp) = .ok r) :
    ∃ qBit, k qBit = .ok r := by
  cases qOpt with
  | none =>
    obtain ⟨v, hv, hk⟩ := except_bind_eq_ok h
    cases hv; exact ⟨_, hk⟩
  | some sig =>
    cases sig with
    | const _ => obtain ⟨_, hv, _⟩ := except_bind_eq_ok h; cases hv
    | net nb =>
      obtain ⟨v, hv, hk⟩ := except_bind_eq_ok h
      cases hv; exact ⟨nb, hk⟩

private theorem step_ownEn {R : Type} {decls : NetDeclTable} {inst : CellInst}
    {lane : DffLaneSpec} {k : List EnableCond → Except String R} {r : R}
    (h : (have __do_jp := k;
      match lane.en with
      | none => (Except.ok [] : Except String (List EnableCond)) >>= __do_jp
      | some es =>
        requirePortSignal decls inst.instName inst.conns es.pin >>= fun eSig =>
          (Except.ok [{ enSig := eSig, enPol := es.pol, teSig? := none, icgInst := none }] :
            Except String (List EnableCond)) >>= __do_jp) = .ok r) :
    ∃ ownEn,
      (match lane.en with
       | none => (Except.ok [] : Except String (List EnableCond))
       | some es => do
         let eSig ← requirePortSignal decls inst.instName inst.conns es.pin
         Except.ok [{ enSig := eSig, enPol := es.pol, teSig? := none, icgInst := none }]) =
        .ok ownEn ∧
      k ownEn = .ok r := by
  cases hEn : lane.en with
  | none =>
    simp only [hEn] at h ⊢
    obtain ⟨v, hv, hk⟩ := except_bind_eq_ok h
    cases hv; exact ⟨[], rfl, hk⟩
  | some es =>
    simp only [hEn] at h ⊢
    obtain ⟨eSig, hReq, h⟩ := except_bind_eq_ok h
    obtain ⟨v, hv, hk⟩ := except_bind_eq_ok h
    cases hv
    simp only [hReq, bind, Except.bind]
    exact ⟨_, rfl, hk⟩

private theorem traceClockChain_lane_sound {m : NetlistModule} {lib : CellLib}
    {drvMap : Std.HashMap NetBit TraceDriver}
    {inst : CellInst} {spec : DffCellSpec} {lane : DffLaneSpec}
    {clkSig : Signal} {clkOrig : ClockOrigin}
    (hInst : inst ∈ m.insts)
    (hLib : lib.lookup inst.cellType = some (.dff spec))
    (hLane : lane ∈ spec.lanes)
    (hClkReq : requirePortSignal (buildDeclTable m) inst.instName inst.conns spec.clkPin =
      .ok clkSig)
    (hClkSnd : ∀ (rootClkActive : Signal → ClockPolarity → Bool) (env : NetBit → Bool),
      ClockNetActive drvMap rootClkActive env clkSig spec.clkPol
        (evalClockOrigin rootClkActive env clkOrig))
    {ownEn : List EnableCond}
    (hOwnEn : (match lane.en with
      | none => (Except.ok [] : Except String (List EnableCond))
      | some es => do
        let eSig ← requirePortSignal (buildDeclTable m) inst.instName inst.conns es.pin
        Except.ok ([{ enSig := eSig, enPol := es.pol, teSig? := none, icgInst := none }] :
          List EnableCond)) = .ok ownEn)
    {resetNet? presetNet? : Option (Signal × ActivePol × Bool)}
    {scanNet? : Option (Signal × ActivePol × Signal)}
    (hRst : TracedResetSpecSound (buildDeclTable m) drvMap inst lane.rst resetNet?)
    (hPreset : TracedResetSpecSound (buildDeclTable m) drvMap inst lane.preset presetNet?)
    (hScan : TracedScanSpecSound (buildDeclTable m) drvMap inst spec lane.scan scanNet?)
    (laneIdx : Nat) (dSig : Signal) (qBit : NetBit) (qnBit : Option NetBit) :
    TracedFlopSound m lib drvMap
      { instName := inst.instName
      , cellType := inst.cellType
      , laneIdx := laneIdx
      , rootClock := clkOrig.rootClock
      , polarity := clkOrig.polarity
      , effEnables := clkOrig.enables ++ ownEn
      , resetKind := lane.rst.kind
      , resetNet := resetNet?
      , dSig := dSig
      , qBit := qBit
      , qnBit := qnBit
      , presetKind := lane.preset.kind
      , presetNet := presetNet?
      , scanNet := scanNet? } := by
  refine ⟨inst, spec, lane, clkSig, hInst, hLib, rfl, rfl, hLane, rfl, rfl, hClkReq, ?_,
    hRst, hPreset, hScan⟩
  intro rootClkActive env
  cases hEn : lane.en with
  | none =>
    simp only [hEn, Except.ok.injEq] at hOwnEn
    subst hOwnEn
    refine ⟨evalClockOrigin rootClkActive env clkOrig, true, hClkSnd rootClkActive env, rfl, ?_⟩
    simp [evalTracedFlopClkActive, evalClockOrigin]
  | some es =>
    simp only [hEn, bind, Except.bind] at hOwnEn
    cases hReq : requirePortSignal (buildDeclTable m) inst.instName inst.conns es.pin with
    | error e => simp [hReq] at hOwnEn
    | ok eSig =>
      simp only [hReq, Except.ok.injEq] at hOwnEn
      subst hOwnEn
      refine ⟨evalClockOrigin rootClkActive env clkOrig, es.pol.isActive (evalSignal env eSig),
        hClkSnd rootClkActive env, ⟨eSig, hReq, rfl⟩, ?_⟩
      simp [evalTracedFlopClkActive, evalClockOrigin, evalEffEnables_append, evalEffEnables_cons,
        evalEffEnables_nil, evalEnableCond, Bool.and_assoc]

/-- **Formal Correctness of `ClockTrace.traceModuleClocks` (`<= std3`):**
whenever `traceModuleClocks m lib = .ok report`, there exists `drvMap` built by
`buildTraceDriverMap m lib = .ok drvMap` such that **every** traced flop `tf ∈ report.flops`
satisfies `TracedFlopSound m lib drvMap tf` — i.e., its folded `(rootClock, polarity, effEnables)`
activation predicate equals the exact un-folded gate-level clock-edge + ICG + lane-enable
activation semantics of the original structural netlist `m`, and its folded `resetNet`,
`presetNet`, and `scanNet` origins match the un-folded buffer/inverter semantics! -/
theorem clockTrace_sound (m : NetlistModule) (lib : CellLib) (report : ClockTraceReport)
    (h : traceModuleClocks m lib = .ok report) :
    ∃ drvMap : Std.HashMap NetBit TraceDriver,
      buildTraceDriverMap m lib = .ok drvMap ∧
      ∀ tf ∈ report.flops, TracedFlopSound m lib drvMap tf := by
  unfold traceModuleClocks at h
  obtain ⟨drvMap, hMap, hRest⟩ := except_bind_eq_ok h
  refine ⟨drvMap, hMap, ?_⟩
  obtain ⟨sFinal, hLoop, hRet⟩ := except_bind_eq_ok hRest
  simp only [Except.ok.injEq] at hRet
  subst hRet
  let Inv := fun (s : Std.HashMap NetBit ClockOrigin × Std.HashMap NetBit ResetOrigin ×
      Array TracedFlop × Nat × Nat × Nat) =>
    ClockCacheSound drvMap s.1 ∧ ResetCacheSound drvMap s.2.1 ∧
      ∀ tf ∈ s.2.2.1.toList, TracedFlopSound m lib drvMap tf
  have hInv : Inv sFinal := by
    refine forIn_list_except_inv m.insts _ Inv _
      ⟨clockCacheSound_empty drvMap, resetCacheSound_empty drvMap, fun _ ht => by cases ht⟩
      ?_ hLoop
    intro inst hInst s hS step hStep
    rcases hS with ⟨hClkC, hRstC, hFlops⟩
    cases hLk : lib.lookup inst.cellType with
    | none =>
      simp only [hLk, bind, Except.bind] at hStep
      cases hStep
    | some kind =>
      cases kind with
      | comb _ | icg _ | latch _ | blackbox _ =>
        simp only [hLk, pure, Except.pure, Except.ok.injEq] at hStep
        subst hStep
        exact ⟨hClkC, hRstC, hFlops⟩
      | dff spec =>
        simp only [hLk] at hStep
        obtain ⟨clkSig, hClkReq, hStep⟩ := except_bind_eq_ok hStep
        obtain ⟨⟨clkOrig, clkCache'⟩, hClkTr, hStep⟩ := except_bind_eq_ok hStep
        obtain ⟨hClkC', hClkSnd⟩ := traceClockCached_sound hClkC hClkTr
        obtain ⟨lFinal, hLaneLoop, hDone⟩ := except_bind_eq_ok hStep
        simp only [pure, Except.pure, Except.ok.injEq] at hDone
        subst hDone
        let LInv := fun (ls : Std.HashMap NetBit ResetOrigin × Array TracedFlop ×
            Nat × Nat × Nat × Nat × Option NetBit) =>
          ResetCacheSound drvMap ls.1 ∧
            ∀ tf ∈ ls.2.1.toList, TracedFlopSound m lib drvMap tf
        have hLInv : LInv lFinal := by
          refine forIn_list_except_inv spec.lanes _ LInv _ ⟨hRstC, hFlops⟩ ?_ hLaneLoop
          intro lane hLane ls hLs lStep hLStep
          rcases hLs with ⟨hRC, hFl⟩
          obtain ⟨dSig, _, hLStep⟩ := except_bind_eq_ok hLStep
          obtain ⟨qnBit, hLStep⟩ := step_qnPin hLStep
          obtain ⟨qOpt, _, hLStep⟩ := except_bind_eq_ok hLStep
          obtain ⟨qBit, hLStep⟩ := step_qBit hLStep
          obtain ⟨ownEn, hOwnEn, hLStep⟩ := step_ownEn hLStep
          let mkYield (rc : Std.HashMap NetBit ResetOrigin)
              (rN pN : Option (Signal × ActivePol × Bool))
              (sN : Option (Signal × ActivePol × Signal)) (nA nS nN : Nat) : Except String _ :=
            pure (ForInStep.yield (rc, ls.2.1.push
              { instName := inst.instName, cellType := inst.cellType
              , laneIdx := ls.2.2.2.2.2.1, rootClock := clkOrig.rootClock
              , polarity := clkOrig.polarity, effEnables := clkOrig.enables ++ ownEn
              , resetKind := lane.rst.kind, resetNet := rN, dSig := dSig
              , qBit := qBit, qnBit := qnBit, presetKind := lane.preset.kind
              , presetNet := pN, scanNet := sN },
              nA, nS, nN, ls.2.2.2.2.2.1 + 1, some qBit))
          let finishKind (rc : Std.HashMap NetBit ResetOrigin)
              (rN pN : Option (Signal × ActivePol × Bool))
              (sN : Option (Signal × ActivePol × Signal)) : Except String _ :=
            match lane.rst.kind with
            | .async => mkYield rc rN pN sN (ls.2.2.1 + 1) ls.2.2.2.1 ls.2.2.2.2.1
            | .sync => mkYield rc rN pN sN ls.2.2.1 (ls.2.2.2.1 + 1) ls.2.2.2.2.1
            | .none => mkYield rc rN pN sN ls.2.2.1 ls.2.2.2.1 (ls.2.2.2.2.1 + 1)
          have hYield : ∀ (resetNet? presetNet? : Option (Signal × ActivePol × Bool))
              (scanNet? : Option (Signal × ActivePol × Signal))
              (rc3 : Std.HashMap NetBit ResetOrigin) (nA nS nN : Nat),
              ResetCacheSound drvMap rc3 →
              TracedResetSpecSound (buildDeclTable m) drvMap inst lane.rst resetNet? →
              TracedResetSpecSound (buildDeclTable m) drvMap inst lane.preset presetNet? →
              TracedScanSpecSound (buildDeclTable m) drvMap inst spec lane.scan scanNet? →
              mkYield rc3 resetNet? presetNet? scanNet? nA nS nN = Except.ok lStep →
              forInStepInv LInv lStep := by
            intro resetNet? presetNet? scanNet? rc3 nA nS nN hRC3 hRstS hPreS hScS hEq
            simp only [mkYield, pure, Except.pure, Except.ok.injEq] at hEq
            subst hEq
            refine ⟨hRC3, fun tf htf => ?_⟩
            rw [Array.toList_push, List.mem_append] at htf
            rcases htf with hOld | hNew
            · exact hFl tf hOld
            · simp only [List.mem_singleton] at hNew
              subst hNew
              exact traceClockChain_lane_sound hInst hLk hLane hClkReq hClkSnd hOwnEn
                hRstS hPreS hScS _ _ _ _
          have hAfterPreset : ∀ (resetNet? presetNet? : Option (Signal × ActivePol × Bool))
              (rc2 : Std.HashMap NetBit ResetOrigin),
              ResetCacheSound drvMap rc2 →
              TracedResetSpecSound (buildDeclTable m) drvMap inst lane.rst resetNet? →
              TracedResetSpecSound (buildDeclTable m) drvMap inst lane.preset presetNet? →
              (match lane.scan with
               | none =>
                 (Except.ok none : Except String (Option (Signal × ActivePol × Signal))) >>=
                   fun scanNet? => finishKind rc2 resetNet? presetNet? scanNet?
               | some sc =>
                 requirePortSignal (buildDeclTable m) inst.instName inst.conns sc.sePin >>=
                   fun seSig =>
                     traceResetCached drvMap (drvMap.size + 2) rc2 seSig sc.sePol >>= fun __x =>
                       if sc.siPrevLane = true then
                         match ls.2.2.2.2.2.2 with
                         | some pq =>
                           (Except.ok (.net pq) : Except String Signal) >>= fun siSig =>
                             (Except.ok (some (__x.1.rootReset, __x.1.pol, siSig)) :
                               Except String (Option (Signal × ActivePol × Signal))) >>=
                               fun scanNet? => finishKind __x.2 resetNet? presetNet? scanNet?
                         | none =>
                           (Except.error
                             s!"flop `{inst.instName}` lane {ls.2.2.2.2.2.1}: \
siPrevLane has no prior lane" :
                             Except String Signal) >>= fun siSig =>
                             (Except.ok (some (__x.1.rootReset, __x.1.pol, siSig)) :
                               Except String (Option (Signal × ActivePol × Signal))) >>=
                               fun scanNet? => finishKind __x.2 resetNet? presetNet? scanNet?
                       else
                         requirePortSignal (buildDeclTable m) inst.instName inst.conns
                           sc.siPin sc.siBit (spec.pinWidth sc.siPin) >>= fun siSig =>
                           (Except.ok (some (__x.1.rootReset, __x.1.pol, siSig)) :
                             Except String (Option (Signal × ActivePol × Signal))) >>=
                             fun scanNet? => finishKind __x.2 resetNet? presetNet? scanNet?) =
                Except.ok lStep →
              forInStepInv LInv lStep := by
            intro resetNet? presetNet? rc2 hRC2 hRstS hPreS hScRun
            cases hScM : lane.scan with
            | none =>
              simp only [hScM] at hScRun
              obtain ⟨scanNet?, hSN, hKind⟩ := except_bind_eq_ok hScRun; cases hSN
              have hScS : TracedScanSpecSound (buildDeclTable m) drvMap inst spec lane.scan none :=
                fun _ => by simp [hScM]
              rcases match_rstKind_ok hKind with h1 | h2 | h3 <;>
                exact hYield _ _ _ _ _ _ _ hRC2 hRstS hPreS hScS ‹_›
            | some sc =>
              simp only [hScM] at hScRun
              obtain ⟨seSig, hSeReq, hScRun⟩ := except_bind_eq_ok hScRun
              obtain ⟨⟨seOrig, rc3⟩, hSeTr, hScRun⟩ := except_bind_eq_ok hScRun
              obtain ⟨hRC3, hSeSnd⟩ := traceResetCached_sound hRC2 hSeTr
              by_cases hPrev : sc.siPrevLane = true
              · simp only [hPrev, ↓reduceIte] at hScRun
                cases hPq : ls.2.2.2.2.2.2 with
                | none =>
                  simp only [hPq] at hScRun
                  obtain ⟨_, hErr, _⟩ := except_bind_eq_ok hScRun; cases hErr
                | some pq =>
                  simp only [hPq] at hScRun
                  obtain ⟨siSig, hSi, hScRun⟩ := except_bind_eq_ok hScRun; cases hSi
                  obtain ⟨scanNet?, hSN, hKind⟩ := except_bind_eq_ok hScRun; cases hSN
                  have hScS : TracedScanSpecSound (buildDeclTable m) drvMap inst spec lane.scan
                      (some (seOrig.rootReset, seOrig.pol, .net pq)) := by
                    intro env; simp only [hScM, hPrev, ↓reduceIte]
                    exact ⟨⟨pq, rfl⟩, seSig, hSeReq, hSeSnd env⟩
                  rcases match_rstKind_ok hKind with h1 | h2 | h3 <;>
                    exact hYield _ _ _ _ _ _ _ hRC3 hRstS hPreS hScS ‹_›
              · simp only [hPrev] at hScRun
                obtain ⟨siSig, hSiReq, hScRun⟩ := except_bind_eq_ok hScRun
                obtain ⟨scanNet?, hSN, hKind⟩ := except_bind_eq_ok hScRun; cases hSN
                have hScS : TracedScanSpecSound (buildDeclTable m) drvMap inst spec lane.scan
                    (some (seOrig.rootReset, seOrig.pol, siSig)) := by
                  intro env; simp only [hScM, hPrev]
                  exact ⟨hSiReq, seSig, hSeReq, hSeSnd env⟩
                rcases match_rstKind_ok hKind with h1 | h2 | h3 <;>
                  exact hYield _ _ _ _ _ _ _ hRC3 hRstS hPreS hScS ‹_›
          rcases match_pair_rst_ok hLStep with
            ⟨hRK, hLStep⟩ | ⟨_, _, hLStep⟩ | ⟨rPin, hRK, hRP, hLStep⟩
          · obtain ⟨resetNet?, hRN, hLStep⟩ := except_bind_eq_ok hLStep; cases hRN
            have hRstSnd : TracedResetSpecSound (buildDeclTable m) drvMap inst lane.rst none :=
              fun _ => by simp [hRK]
            rcases match_pair_rst_ok hLStep with
              ⟨hPK, hLStep⟩ | ⟨_, _, hLStep⟩ | ⟨pPin, hPK, hPP, hLStep⟩
            · obtain ⟨presetNet?, hPN, hLStep⟩ := except_bind_eq_ok hLStep; cases hPN
              exact hAfterPreset none none ls.1 hRC hRstSnd
                (fun _ => by simp [hPK]) hLStep
            · obtain ⟨_, hErr, _⟩ := except_bind_eq_ok hLStep; cases hErr
            · obtain ⟨pSig, hPReq, hLStep⟩ := except_bind_eq_ok hLStep
              obtain ⟨⟨pOrig, rc2⟩, hPTr, hLStep⟩ := except_bind_eq_ok hLStep
              obtain ⟨hRC2, hPSnd⟩ := traceResetCached_sound hRC hPTr
              obtain ⟨presetNet?, hPN, hLStep⟩ := except_bind_eq_ok hLStep; cases hPN
              refine hAfterPreset none (some (pOrig.rootReset, pOrig.pol, lane.preset.resetVal))
                rc2 hRC2 hRstSnd (fun env => ?_) hLStep
              cases hK : lane.preset.kind
              · exact absurd hK hPK
              · simp only [hPP]; exact ⟨trivial, pSig, hPReq, hPSnd env⟩
              · simp only [hPP]; exact ⟨trivial, pSig, hPReq, hPSnd env⟩
          · obtain ⟨_, hErr, _⟩ := except_bind_eq_ok hLStep; cases hErr
          · obtain ⟨rSig, hRReq, hLStep⟩ := except_bind_eq_ok hLStep
            obtain ⟨⟨rOrig, rc1⟩, hRTr, hLStep⟩ := except_bind_eq_ok hLStep
            obtain ⟨hRC1, hRSnd⟩ := traceResetCached_sound hRC hRTr
            obtain ⟨resetNet?, hRN, hLStep⟩ := except_bind_eq_ok hLStep; cases hRN
            have hRstSnd : TracedResetSpecSound (buildDeclTable m) drvMap inst lane.rst
                (some (rOrig.rootReset, rOrig.pol, lane.rst.resetVal)) := by
              intro env
              cases hK : lane.rst.kind
              · exact absurd hK hRK
              · simp only [hRP]; exact ⟨trivial, rSig, hRReq, hRSnd env⟩
              · simp only [hRP]; exact ⟨trivial, rSig, hRReq, hRSnd env⟩
            rcases match_pair_rst_ok hLStep with
              ⟨hPK, hLStep⟩ | ⟨_, _, hLStep⟩ | ⟨pPin, hPK, hPP, hLStep⟩
            · obtain ⟨presetNet?, hPN, hLStep⟩ := except_bind_eq_ok hLStep; cases hPN
              exact hAfterPreset _ none rc1 hRC1 hRstSnd
                (fun _ => by simp [hPK]) hLStep
            · obtain ⟨_, hErr, _⟩ := except_bind_eq_ok hLStep; cases hErr
            · obtain ⟨pSig, hPReq, hLStep⟩ := except_bind_eq_ok hLStep
              obtain ⟨⟨pOrig, rc2⟩, hPTr, hLStep⟩ := except_bind_eq_ok hLStep
              obtain ⟨hRC2, hPSnd⟩ := traceResetCached_sound hRC1 hPTr
              obtain ⟨presetNet?, hPN, hLStep⟩ := except_bind_eq_ok hLStep; cases hPN
              refine hAfterPreset _ (some (pOrig.rootReset, pOrig.pol, lane.preset.resetVal))
                rc2 hRC2 hRstSnd (fun env => ?_) hLStep
              cases hK : lane.preset.kind
              · exact absurd hK hPK
              · simp only [hPP]; exact ⟨trivial, pSig, hPReq, hPSnd env⟩
              · simp only [hPP]; exact ⟨trivial, pSig, hPReq, hPSnd env⟩
        exact ⟨hClkC', hLInv.1, hLInv.2⟩
  exact hInv.2.2

/-! ## 6. Bridge Between `ClockTrace.EnableCond` and `AigLower.ElabEnable` -/

/-- Whenever `envId : NetId → Bool` and `envBit : NetBit → Bool` agree on the nets referenced
by `ec : EnableCond`, `ElabEnable.eval` agrees identically with `evalEnableCond`. -/
theorem elabEnable_eval_eq_enableCond (envId : NetId → Bool) (envBit : NetBit → Bool)
    (ec : EnableCond) (eSig : NetSig) (teSig? : Option NetSig)
    (hEn : eSig.eval envId = evalSignal envBit ec.enSig)
    (hTe : match ec.teSig?, teSig? with
      | none, none => True
      | some tsB, some tsI => tsI.eval envId = evalSignal envBit tsB
      | _, _ => False) :
    ElabEnable.eval envId
      { enSig := eSig, enActive := ec.enPol.activeBool, teSig? := teSig? } =
      evalEnableCond envBit ec := by
  unfold ElabEnable.eval evalEnableCond
  rw [hEn, ActivePol.isActive_eq_beq]
  cases h1 : ec.teSig? <;> cases h2 : teSig? <;> simp [h1, h2] at hTe ⊢
  rw [hTe]

end

end LeanQbe.T.Examples.Cec.Netlist
