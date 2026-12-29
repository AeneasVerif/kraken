/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap.Basic
public import Std.Data.HashSet.Basic
public import LeanQbe.T.Examples.Cec.Netlist.Syntax
public import LeanQbe.T.Examples.Cec.Netlist.Cells
public import LeanQbe.T.Examples.Cec.Netlist.ClockTrace
public import LeanQbe.T.Examples.Cec.Netlist.ClockTraceProofs
public import LeanQbe.T.Examples.Cec.Netlist.ReactiveSemantics
public import LeanQbe.T.Examples.Cec.Seq.RModule
public import LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Verified Two-Phase Pulsed-ICG Latch-to-Virtual-DFF Reduction
(`LeanQbe.T.Examples.Cec.Netlist.LatchPhaseReduction`)

Pure Tier-0, `<= std3` (`0` `sorry`, `0` warnings, `0` custom axioms) formal modeling and
verification infrastructure for zero-bypass pulsed-ICG latch register files (e.g., `480`
`sg13cmos5l_dlhrq_1` latches fed by `32` `sg13cmos5l_dfrbpq_1` staging flops `wdata_q` and `15`
existing 1-level `sg13cmos5l_lgcp_1` ICGs):

1. **Primitive Two-Phase Foundry Equivalence (`dlhrq_staged_eq_virtual_dff`,
   `dlhrq_two_phase_cycle_eq_virtual_dff`):**
   Proved directly from ONLY the foundry `.lib` primitive specs `LatchCellSpec.evalPhase`,
   `IcgCellSpec.evalPhase`, and `rawDffLaneNext` (no macro-level axioms): across one full clock
   cycle (`Φ₀` low phase → `Φ₁` high phase), a posedge staging DFF `F` feeding a `dlhrq_1` latch
   `L` through a pure buffer/inverter chain (`pol`) gated by a 1-level `lgcp_1` ICG computes the
   exact same next state as a virtual posedge `dfrbpq_1` flop whenever `latchEn → stageEn`.
2. **Raw Gate-Level Two-Phase Reactive-Module Semantics (`RawTwoPhaseReactiveRound`):**
   Extends `RawNetlistReactiveRound` directly on raw `NetlistModule + CellLib` with two-phase
   state-holding `.latch` update rules, plus `rawTwoPhase_latch_eq_virtual_dff`.
3. **Compositional `RModule` Trace Refinement & `QSeqSiliconStepEquiv` Transfer
   (`twoPhaseRModule_refines_virtualDffRModule`, `virtualDffRModule_refines_twoPhaseRModule`,
   `qSeqSiliconStepEquiv_of_twoPhaseLatch`):**
   Proves full bidirectional `RModule.Refines` equivalence forgetting the dead staging-DFF state
   and transfers `QSeqSiliconStepEquiv` (and hence all top-level trace/SRAM/safety theorems)
   unchanged from the virtual-DFF model to the two-phase latch silicon model.
4. **Fail-Closed Post-PnR Latch-RF Structural Auditor & Virtual-DFF Netlist Rewriter
   (`auditAndRewriteLatchRf`):**
   Checks loop-freedom (`L.D` traces strictly to a posedge staging DFF), staging-DFF fanout
   isolation, 1-level `lgcp_1` clocking, and active-low `RESET_B`, then emits a pure-DFF virtual
   netlist with explicit 1-bit `¬latchIcgGate ∨ stageIcgGate` proof-obligation POs ready for
   existing `Lower.lean` + `ZeroGapCert` + x86-64 JIT CEC.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Netlist.LatchPhaseReduction

open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv

@[expose] public section

/-! ## 1. Primitive Foundry Cell Specifications & Algebraic Equivalence (`<= std3`) -/

/-- Canonical active-low async-clear `dfrbpq` lane specification (`sg13*_dfrbpq_*`). -/
def dfrbpqLaneSpec : DffLaneSpec :=
  { dPin := "D", qPin := "Q"
  , rst := { kind := .async, pin := some "RESET_B", pol := .low, resetVal := false } }

/-- Canonical active-high, active-low async-clear `dlhrq` latch specification (`sg13*_dlhrq_1`). -/
def dlhrqLatchSpec : LatchCellSpec :=
  { dPin := "D", enPin := "GATE", enPol := .high, qPin := "Q", qnPin := none
  , transparent := false
  , rst := { kind := .async, pin := some "RESET_B", pol := .low, resetVal := false }
  , stateHolding := true }

/-- **Primitive Staged-DFF + Pulsed-ICG + `dlhrq_1` Equivalence (`<= std3`):**
For every polarity `pol` (even/odd inverter count between staging DFF `Q` and latch `D`) and
every Boolean combination of `(rstAct, clkAct, stageEn, latchEn, dVal, stageQ, latchQ)`, when
`latchEn = true → stageEn = true`, updating staging flop `F` on `posedge clk` and immediately
passing its new output into `dlhrq_1` during `clk = 1` produces the exact same next state as a
single virtual posedge `dfrbpq_1` flop clocked by `latchEn` on `pol(dVal)`. -/
theorem dlhrq_staged_eq_virtual_dff
    (rstAct clkAct stageEn latchEn dVal stageQ latchQ pol : Bool)
    (hImp : latchEn = true → stageEn = true) :
    let stageNext :=
      rawDffLaneNext clkAct stageEn false rstAct false dVal false stageQ dfrbpqLaneSpec
    let latchD := if pol then !stageNext else stageNext
    let latchNext :=
      dlhrqLatchSpec.evalPhase rstAct (clkAct && latchEn) latchD latchQ
    let virtD := if pol then !dVal else dVal
    let virtNext :=
      rawDffLaneNext clkAct latchEn false rstAct false virtD false latchQ dfrbpqLaneSpec
    latchNext = virtNext := by
  cases rstAct <;> cases clkAct <;> cases stageEn <;> cases latchEn <;>
    cases dVal <;> cases stageQ <;> cases latchQ <;> cases pol
  all_goals first | rfl | exact False.elim (by cases hImp rfl)

/-- **Explicit Two-Phase (`Φ₀` → `Φ₁`) Cycle Equivalence (`<= std3`):**
Explicitly steps `IcgCellSpec.evalPhase` through `Φ₀` (`clkHigh = false`, sampling `latchEn`
into `intGate`) and `Φ₁` (`clkHigh = true`, outputting `gclk = intGate` when `clkAct = true`),
then steps `wdata_q` (`dfrbpq`) and `dlhrq_1` (`LatchCellSpec.evalPhase`), proving exact bit-for-bit
agreement with a single virtual posedge `dfrbpq_1` flop! -/
theorem dlhrq_two_phase_cycle_eq_virtual_dff
    (rstAct clkAct stageEn latchEn dVal stageQ latchQ intGatePrev pol : Bool)
    (hImp : latchEn = true → stageEn = true) :
    let (intGate0, gclk0) := IcgCellSpec.evalPhase false latchEn intGatePrev
    let (intGate1, gclk1) := IcgCellSpec.evalPhase true latchEn intGate0
    let latchPhi0 := dlhrqLatchSpec.evalPhase rstAct gclk0 stageQ latchQ
    let stagePhi1 :=
      rawDffLaneNext clkAct stageEn false rstAct false dVal false stageQ dfrbpqLaneSpec
    let latchD := if pol then !stagePhi1 else stagePhi1
    let latchPhi1 := dlhrqLatchSpec.evalPhase rstAct (clkAct && gclk1) latchD latchPhi0
    let virtD := if pol then !dVal else dVal
    let virtNext :=
      rawDffLaneNext clkAct latchEn false rstAct false virtD false latchQ dfrbpqLaneSpec
    gclk0 = false ∧ intGate1 = latchEn ∧ latchPhi1 = virtNext := by
  refine ⟨rfl, rfl, ?_⟩
  cases rstAct <;> cases clkAct <;> cases stageEn <;> cases latchEn <;>
    cases dVal <;> cases stageQ <;> cases latchQ <;> cases intGatePrev <;> cases pol
  all_goals first | rfl | exact False.elim (by cases hImp rfl)

/-! ## 2. Raw Gate-Level Two-Phase Reactive-Module Semantics (`RawTwoPhaseReactiveRound`) -/

/-- Mapping witnessing that a state-holding latch instance's `D` pin traces through pure
buffers/inverters (`pol = true` iff odd inversions) directly to a posedge staging DFF's `Q` bit
`stageQNb`, with staging DFF data input `stageDSig`, clock signal `stageClkSig`, and async reset
signal `stageRstSig`. -/
structure LatchStageBinding where
  stageQNb    : NetBit
  stageDSig   : Signal
  stageClkSig : Signal
  stageRstSig : Signal
  pol         : Bool

/-- **Raw Gate-Level Two-Phase Reactive-Module Round (`RawTwoPhaseReactiveRound`):**
Direct, order-independent relational semantics over a raw structural Verilog `NetlistModule` +
`CellLib` + `drvMap` containing combinational gates, posedge DFFs, 1-level `lgcp_1` ICGs, and
state-holding async-clear `dlhrq_1` latches:
- `base`: `RawNetlistReactiveRound` (`assign_eq`, `comb_eq`, `dff_eq` from `ReactiveSemantics`).
- `latch_phase_eq`: every state-holding `.latch` cell (`spec.stateHolding = true`) obeys
  `LatchCellSpec.evalPhase` during `Φ₁` using the **updated** staging DFF value `nextQ stageQNb`
  (flipped if `pol = true`), its 1-level ICG's `ClockNetActive`, and its `ResetNetActive`. -/
structure RawTwoPhaseReactiveRound (m : NetlistModule) (lib : CellLib)
    (drvMap : Std.HashMap NetBit TraceDriver)
    (rootClkActive : Signal → ClockPolarity → Bool)
    (latchStage : String → Option LatchStageBinding)
    (env nextQ : NetBit → Bool) : Prop where
  base : RawNetlistReactiveRound m lib drvMap rootClkActive env nextQ
  latch_phase_eq : ∀ ci ∈ m.insts, ∀ spec,
    lib.lookup ci.cellType = some (.latch spec) →
    spec.stateHolding = true →
    let dt := buildDeclTable m
    ∀ enSig qNb,
      connBitSignal? dt ci spec.enPin 0 = some enSig →
      connBitSignal? dt ci spec.qPin 0 = some (.net qNb) →
      ∃ b : LatchStageBinding,
        latchStage ci.instName = some b ∧
        ∃ latchClkAct rstAct : Bool,
          ClockNetActive drvMap rootClkActive env enSig .posedge latchClkAct ∧
          (match spec.rst.pin with
           | none => rstAct = false
           | some rp => ∃ rSig, connBitSignal? dt ci rp 0 = some rSig ∧
               ResetNetActive drvMap env rSig spec.rst.pol rstAct) ∧
          let stageNext := nextQ b.stageQNb
          let latchD := if b.pol then !stageNext else stageNext
          nextQ qNb = spec.evalPhase rstAct latchClkAct latchD (env qNb)

/-- **Raw Two-Phase Latch Reduction Soundness (`<= std3`):**
For any state-holding `dlhrq_1` latch in a `RawTwoPhaseReactiveRound` whose staging DFF `F`
satisfies `nextQ b.stageQNb = rawDffLaneNext clkAct stageEn false rstAct false dVal false
(env b.stageQNb) dfrbpqLaneSpec` and `latchEn = true → stageEn = true`, the latch's two-phase
next state `nextQ qNb` equals the single-edge virtual `dfrbpq_1` next state on `pol(dVal)`! -/
theorem rawTwoPhase_latch_eq_virtual_dff
    {m : NetlistModule} {lib : CellLib} {drvMap : Std.HashMap NetBit TraceDriver}
    {rootClkActive : Signal → ClockPolarity → Bool}
    {latchStage : String → Option LatchStageBinding}
    {env nextQ : NetBit → Bool}
    (hRound : RawTwoPhaseReactiveRound m lib drvMap rootClkActive latchStage env nextQ)
    {ci : CellInst} (hci : ci ∈ m.insts)
    (hSpec : lib.lookup ci.cellType = some (.latch dlhrqLatchSpec))
    {enSig : Signal} {qNb : NetBit}
    (hEn : connBitSignal? (buildDeclTable m) ci dlhrqLatchSpec.enPin 0 = some enSig)
    (hQ : connBitSignal? (buildDeclTable m) ci dlhrqLatchSpec.qPin 0 = some (.net qNb))
    {b : LatchStageBinding} (hBind : latchStage ci.instName = some b)
    {clkAct stageEn latchEn rstAct dVal : Bool}
    (hClk : ClockNetActive drvMap rootClkActive env enSig .posedge (clkAct && latchEn))
    (hRst : ∃ rSig, connBitSignal? (buildDeclTable m) ci "RESET_B" 0 = some rSig ∧
      ResetNetActive drvMap env rSig .low rstAct)
    (hStageNext :
      nextQ b.stageQNb =
        rawDffLaneNext clkAct stageEn false rstAct false dVal false (env b.stageQNb) dfrbpqLaneSpec)
    (hImp : latchEn = true → stageEn = true) :
    nextQ qNb =
      rawDffLaneNext clkAct latchEn false rstAct false
        (if b.pol then !dVal else dVal) false (env qNb) dfrbpqLaneSpec := by
  obtain ⟨b', hBind', cAct', rAct', hClk', hRst', hNext⟩ :=
    hRound.latch_phase_eq ci hci dlhrqLatchSpec hSpec rfl enSig qNb hEn hQ
  rw [hBind, Option.some.injEq] at hBind'
  subst hBind'
  have hCeq : cAct' = (clkAct && latchEn) := ClockNetActive.unique hClk' hClk
  obtain ⟨rSig1, hrSig1, hrAct1⟩ := hRst'
  obtain ⟨rSig2, hrSig2, hrAct2⟩ := hRst
  rw [hrSig1, Option.some.injEq] at hrSig2
  subst hrSig2
  have hReq : rAct' = rstAct := ResetNetActive.unique hrAct1 hrAct2
  rw [hNext, hCeq, hReq, hStageNext]
  exact dlhrq_staged_eq_virtual_dff rstAct clkAct stageEn latchEn dVal (env b.stageQNb)
    (env qNb) b.pol hImp

/-! ## 3. Compositional `RModule` Trace Refinement & `QSeqSiliconStepEquiv` Transfer -/

/-- Parameterized two-phase latch-bank synchronous machine (`nOther` regular DFFs + `nLatch`
`dlhrq_1` latches + `nStage` staging `dfrbpq_1` DFFs), proving exact `RModule.Refines`
bidirectional equivalence against the virtual-DFF model with `nStage` eliminated. -/
structure TwoPhaseLatchBankSpec where
  nIn : Nat
  nOut : Nat
  nOther : Nat
  nLatch : Nat
  nStage : Nat
  inLayout : PortLayout nIn := RModule.defaultLayout nIn
  outLayout : PortLayout nOut := RModule.defaultLayout nOut
  /-- Architectural initial state predicate on `(otherQ, latchQ)`. -/
  initArch : Bits nOther → Bits nLatch → Prop
  /-- Initial state predicate on dead staging flops (e.g. reset to 0). -/
  initStage : Bits nStage → Prop
  initStage_nonempty : ∃ s0 : Bits nStage, initStage s0
  /-- Clock & async reset activation as functions of external inputs. -/
  clkAct : Bits nIn → Bool
  rstAct : Bits nIn → Bool
  /-- Output function (reads ONLY `(inp, otherQ, latchQ)` — staging-DFF isolation!). -/
  outFn : Bits nIn → Bits nOther → Bits nLatch → Bits nOut
  /-- Non-latch DFF next state (reads ONLY `(inp, otherQ, latchQ)`). -/
  otherNext : Bits nIn → Bits nOther → Bits nLatch → Bits nOther
  /-- Staging DFF data input `D_F` and enable `stageEn_F` (read ONLY `(inp, otherQ, latchQ)`). -/
  stageD : Bits nIn → Bits nOther → Bits nLatch → Fin nStage → Bool
  stageEn : Bits nIn → Bits nOther → Bits nLatch → Fin nStage → Bool
  /-- Per-latch ICG enable, staging flop binding, and data-path polarity. -/
  latchEn : Bits nIn → Bits nOther → Bits nLatch → Fin nLatch → Bool
  stageOfLatch : Fin nLatch → Fin nStage
  polOfLatch : Fin nLatch → Bool
  /-- Discharged implication obligation: every latch write enables its staging flop. -/
  hImp : ∀ inp o l i,
    latchEn inp o l i = true → stageEn inp o l (stageOfLatch i) = true

namespace TwoPhaseLatchBankSpec

/-- One two-phase cycle of `S`: staging flops capture `stageD` on `posedge clk`, then every
`dlhrq_1` latch updates via `dlhrqLatchSpec.evalPhase` on the updated `stageNext`! -/
def stepTwoPhase (S : TwoPhaseLatchBankSpec) (inp : Bits S.nIn)
    (st : Bits S.nOther × Bits S.nLatch × Bits S.nStage) :
    (Bits S.nOther × Bits S.nLatch × Bits S.nStage) × Bits S.nOut :=
  let (o, l, s) := st
  let c := S.clkAct inp
  let r := S.rstAct inp
  let o' := S.otherNext inp o l
  let s' : Bits S.nStage := fun k =>
    rawDffLaneNext c (S.stageEn inp o l k) false r false (S.stageD inp o l k) false (s k)
      dfrbpqLaneSpec
  let l' : Bits S.nLatch := fun i =>
    let k := S.stageOfLatch i
    let dLat := if S.polOfLatch i then !(s' k) else s' k
    dlhrqLatchSpec.evalPhase r (c && S.latchEn inp o l i) dLat (l i)
  ((o', l', s'), S.outFn inp o l)

/-- Virtual single-edge DFF step with `nStage` completely eliminated (`nOther + nLatch` bits). -/
def stepVirtualDff (S : TwoPhaseLatchBankSpec) (inp : Bits S.nIn)
    (st : Bits S.nOther × Bits S.nLatch) :
    (Bits S.nOther × Bits S.nLatch) × Bits S.nOut :=
  let (o, l) := st
  let c := S.clkAct inp
  let r := S.rstAct inp
  let o' := S.otherNext inp o l
  let l' : Bits S.nLatch := fun i =>
    let k := S.stageOfLatch i
    let dVirt := if S.polOfLatch i then !(S.stageD inp o l k) else S.stageD inp o l k
    rawDffLaneNext c (S.latchEn inp o l i) false r false dVirt false (l i) dfrbpqLaneSpec
  ((o', l'), S.outFn inp o l)

/-- Exact single-step agreement between `stepTwoPhase` and `stepVirtualDff` for ANY dead staging
state `s` (`<= std3`). -/
theorem stepTwoPhase_agrees_with_virtual (S : TwoPhaseLatchBankSpec)
    (inp : Bits S.nIn) (o : Bits S.nOther) (l : Bits S.nLatch) (s : Bits S.nStage) :
    let ((o1, l1, _), out1) := S.stepTwoPhase inp (o, l, s)
    let ((o2, l2), out2) := S.stepVirtualDff inp (o, l)
    o1 = o2 ∧ l1 = l2 ∧ out1 = out2 := by
  refine ⟨rfl, ?_, rfl⟩
  funext i
  exact dlhrq_staged_eq_virtual_dff (S.rstAct inp) (S.clkAct inp)
    (S.stageEn inp o l (S.stageOfLatch i)) (S.latchEn inp o l i)
    (S.stageD inp o l (S.stageOfLatch i)) (s (S.stageOfLatch i)) (l i)
    (S.polOfLatch i) (S.hImp inp o l i)

/-- Lift the two-phase latch bank into `Cec.Seq.RModule`. -/
def twoPhaseRModule (S : TwoPhaseLatchBankSpec) : RModule where
  nIn := S.nIn
  nOut := S.nOut
  inLayout := S.inLayout
  outLayout := S.outLayout
  State := Bits S.nOther × Bits S.nLatch × Bits S.nStage
  awaitDep := fun _ _ => true
  initOk := fun (o, l, s) => S.initArch o l ∧ S.initStage s
  assume := fun _ _ => True
  guarantee := fun _ _ _ => True
  stepRel := fun inp st st' out =>
    let (stNext, outVal) := S.stepTwoPhase inp st
    st' = stNext ∧ out = outVal
  causalExtend := fun sel inp₁ inp₂ st _ out₁ hStep hAgree => by
    rcases hStep with ⟨_, rfl⟩
    refine ⟨(S.stepTwoPhase inp₂ st).1, (S.stepTwoPhase inp₂ st).2, ⟨rfl, rfl⟩, fun g hSg => ?_⟩
    have hIn : inp₁ = inp₂ := by
      funext i
      exact hAgree g hSg (ownerField S.inLayout i) rfl i (ownerField_contains S.inLayout i)
    rw [hIn]
    intro _ _
    rfl
  receptive := fun inp st => ⟨(S.stepTwoPhase inp st).1, (S.stepTwoPhase inp st).2, rfl, rfl⟩

/-- Lift the virtual-DFF model (with `nStage` eliminated) into `Cec.Seq.RModule`. -/
def virtualDffRModule (S : TwoPhaseLatchBankSpec) : RModule where
  nIn := S.nIn
  nOut := S.nOut
  inLayout := S.inLayout
  outLayout := S.outLayout
  State := Bits S.nOther × Bits S.nLatch
  awaitDep := fun _ _ => true
  initOk := fun (o, l) => S.initArch o l
  assume := fun _ _ => True
  guarantee := fun _ _ _ => True
  stepRel := fun inp st st' out =>
    let (stNext, outVal) := S.stepVirtualDff inp st
    st' = stNext ∧ out = outVal
  causalExtend := fun sel inp₁ inp₂ st _ out₁ hStep hAgree => by
    rcases hStep with ⟨_, rfl⟩
    refine ⟨(S.stepVirtualDff inp₂ st).1, (S.stepVirtualDff inp₂ st).2, ⟨rfl, rfl⟩,
      fun g hSg => ?_⟩
    have hIn : inp₁ = inp₂ := by
      funext i
      exact hAgree g hSg (ownerField S.inLayout i) rfl i (ownerField_contains S.inLayout i)
    rw [hIn]
    intro _ _
    rfl
  receptive := fun inp st => ⟨(S.stepVirtualDff inp st).1, (S.stepVirtualDff inp st).2, rfl, rfl⟩

/-- **Forward `RModule.Refines` (`twoPhaseRModule ⊑ virtualDffRModule`, `<= std3`):**
Every infinite observable trace of the two-phase `dlhrq_1` latch silicon machine is a trace of the
virtual-DFF machine (forgetting the dead staging DFFs `nStage`). -/
theorem twoPhaseRModule_refines_virtualDffRModule (S : TwoPhaseLatchBankSpec) :
    S.twoPhaseRModule.Refines S.virtualDffRModule rfl rfl := by
  intro trIn trOut ⟨trSt, hInit, hSteps⟩
  refine ⟨fun t => ((trSt t).1, (trSt t).2.1), hInit.1, fun t => ?_⟩
  have hSt := hSteps t
  rcases hSt with ⟨hNext, hOut⟩
  have hAg := S.stepTwoPhase_agrees_with_virtual (trIn t) (trSt t).1 (trSt t).2.1 (trSt t).2.2
  rcases hAg with ⟨hO, hL, hY⟩
  have hNext1 : (trSt (t + 1)).1 = (S.stepTwoPhase (trIn t) (trSt t)).1.1 :=
    congrArg Prod.fst hNext
  have hNext2 : (trSt (t + 1)).2.1 = (S.stepTwoPhase (trIn t) (trSt t)).1.2.1 :=
    congrArg (fun p => p.2.1) hNext
  constructor
  · exact Prod.ext (hNext1.trans hO) (hNext2.trans hL)
  · exact hOut.trans hY

/-- **Reverse `RModule.Refines` (`virtualDffRModule ⊑ twoPhaseRModule`, `<= std3`):**
Every infinite observable trace of the virtual-DFF machine is realized by the two-phase `dlhrq_1`
latch silicon machine (completing full bidirectional trace equivalence!). -/
theorem virtualDffRModule_refines_twoPhaseRModule (S : TwoPhaseLatchBankSpec) :
    S.virtualDffRModule.Refines S.twoPhaseRModule rfl rfl := by
  intro trIn trOut ⟨trStV, hInitV, hStepsV⟩
  obtain ⟨s0, hs0⟩ := S.initStage_nonempty
  let trSt2 : Nat → Bits S.nOther × Bits S.nLatch × Bits S.nStage :=
    Nat.rec ((trStV 0).1, (trStV 0).2, s0) fun t prev =>
      (S.stepTwoPhase (trIn t) prev).1
  have hProj : ∀ t, (trSt2 t).1 = (trStV t).1 ∧ (trSt2 t).2.1 = (trStV t).2 := by
    intro t
    induction t with
    | zero => exact ⟨rfl, rfl⟩
    | succ t ih =>
      rcases ih with ⟨hO, hL⟩
      have hAg := S.stepTwoPhase_agrees_with_virtual (trIn t) (trSt2 t).1 (trSt2 t).2.1
        (trSt2 t).2.2
      have hV := (hStepsV t).1
      have hV1 : (trStV (t + 1)).1 = (S.stepVirtualDff (trIn t) (trStV t)).1.1 :=
        congrArg Prod.fst hV
      have hV2 : (trStV (t + 1)).2 = (S.stepVirtualDff (trIn t) (trStV t)).1.2 :=
        congrArg Prod.snd hV
      have hEqSt : ((trSt2 t).1, (trSt2 t).2.1) = trStV t := Prod.ext hO hL
      rw [hEqSt] at hAg
      constructor
      · exact hAg.1.trans hV1.symm
      · exact hAg.2.1.trans hV2.symm
  refine ⟨trSt2, ⟨hInitV, hs0⟩, fun t => ?_⟩
  constructor
  · rfl
  · have hEqSt : ((trSt2 t).1, (trSt2 t).2.1) = trStV t := Prod.ext (hProj t).1 (hProj t).2
    have hAg := S.stepTwoPhase_agrees_with_virtual (trIn t) (trSt2 t).1 (trSt2 t).2.1
      (trSt2 t).2.2
    have hOutV := (hStepsV t).2
    exact hOutV.trans (by rw [← hEqSt]; exact hAg.2.2.symm)

end TwoPhaseLatchBankSpec

/-- **Top-Level `QSeqSiliconStepEquiv` Transfer (`<= std3`):**
If a virtual-DFF step function `virtualStep` satisfies `QSeqSiliconStepEquiv` against Quartz spec
`m`, and a two-phase latch silicon step function `twoPhaseStep` (carrying `nStage` auxiliary
staging flops) agrees with `virtualStep` on `(archState', out)` for every dead staging state `s`,
then the quotiented architectural projection of `twoPhaseStep` satisfies the **exact same**
`QSeqSiliconStepEquiv` (and hence EVERY top-level theorem in `Tv0BioHarvardCmos5lCert`:
`trace_equiv`, `sram_coupled_equiv`, `T2a`, `T2b`, `sram_pins_ok`, `T4`)! -/
theorem qSeqSiliconStepEquiv_of_twoPhaseLatch
    {In State Out : QType} {nConnPo nStage : Nat}
    {m : QSeqModule In State Out}
    {pinPred : In.interp → Prop}
    {projOut : Out.interp → BitVec nConnPo}
    {virtualStep : BitVec State.size → In.interp → BitVec State.size × BitVec nConnPo}
    {twoPhaseStep :
      BitVec State.size × BitVec nStage → In.interp →
        (BitVec State.size × BitVec nStage) × BitVec nConnPo}
    {rmap : Fin State.size → Fin State.size}
    {invBit : Fin State.size → Bool}
    (hVirt : QSeqSiliconStepEquiv m pinPred projOut virtualStep rmap invBit)
    (hAgree : ∀ a s inp,
      let ((a1, _), out1) := twoPhaseStep (a, s) inp
      let (a2, out2) := virtualStep a inp
      a1 = a2 ∧ out1 = out2)
    (s0 : BitVec nStage) :
    QSeqSiliconStepEquiv m pinPred projOut
      (fun a inp =>
        let ((a', _), out) := twoPhaseStep (a, s0) inp
        (a', out))
      rmap invBit := by
  intro q a inp hPin hRel
  have hV := hVirt q a inp hPin hRel
  have hA := hAgree a s0 inp
  simpa [hA.1, hA.2] using hV

/-! ## 4. Fail-Closed Post-PnR Latch-RF Structural Auditor & Verified Virtual-DFF Rewriter -/

/-- Configuration for fail-closed post-P&R latch-RF auditing and virtual-DFF rewriting. -/
structure LatchRfAuditCfg where
  /-- Top-level root clock input port name. -/
  clkPort : String := "clk"
  /-- Top-level active-low async reset input port name. -/
  rstPort : String := "rst_n"
  /-- Required async reset polarity on staging DFFs and state-holding latches. -/
  rstPol : ActivePol := .low
  /-- Replacement virtual posedge async-clear DFF cell name in `CellLib`. -/
  virtualDffCell : String := "sg13cmos5l_dfrbpq_1"
  /-- Replacement inverter cell name for odd-polarity staging chains and `¬latchEn ∨ stageEn`. -/
  virtualInvCell : String := "sg13cmos5l_inv_1"
  /-- Replacement 2-input OR cell name for emitting `¬latchEn ∨ stageEn` obligation POs. -/
  virtualOrCell : String := "sg13cmos5l_or2_1"
  /-- Optional exact expected count of audited state-holding latches (e.g. `some 480`). -/
  expectedLatchCount? : Option Nat := none
  /-- Reject any transparent lockup latch (`transparent = true`, e.g. `dlhq_1`). -/
  forbidTransparentLockup : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- Summary counts emitted by `auditAndRewriteLatchRf`. -/
structure LatchRfAuditReport where
  latchCount             : Nat
  stagingDffCount        : Nat
  latchIcgCount          : Nat
  enImpObligationCount   : Nat
  invertedDataLatchCount : Nat
  latchResetOkCount      : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Completeness predicate on a `LatchRfAuditReport` (e.g. `expectedLatches = 480`,
`expectedStageFfs = 32` for `TV0Bio-Harvard` `x1..x15` latch GPRs). -/
def LatchRfAuditReportOk (expectedLatches expectedStageFfs : Nat)
    (rpt : LatchRfAuditReport) : Prop :=
  rpt.latchCount = expectedLatches ∧
  rpt.latchResetOkCount = expectedLatches ∧
  rpt.stagingDffCount = expectedStageFfs ∧
  rpt.latchIcgCount ≥ 1

/-- Output of `auditAndRewriteLatchRf`: the pure-DFF rewritten `NetlistModule` plus audit report
and emitted 1-bit `constBit true` proof-obligation port names (`__latch_en_imp_<k>`). -/
structure LatchRfRewriteResult where
  rewrittenMod     : NetlistModule
  report           : LatchRfAuditReport
  enImpPorts       : List String
  removedStageDffs : List String
  rewrittenLatches : List String

/-- Internal driver classification for pure-Lean latch-RF structural tracing. -/
inductive LrDriver where
  | wireAlias (src : Signal)
  | bufInv (instName : String) (src : Signal) (inv : Bool)
  | constOut (val : Bool)
  | combOther (instName : String)
  | icgOut (instName : String) (clkSig : Signal) (enSig : Signal) (teSig? : Option Signal)
      (enPol : ActivePol) (edgePol : ClockPolarity)
  | dffOut (instName : String) (isQn : Bool) (spec : DffCellSpec) (lane : DffLaneSpec)
      (dSig : Signal) (clkSig : Signal) (rstSig? : Option Signal)
  | latchOut (instName : String)
  | bbOut (instName : String)

/-- Result of tracing a latch `D` pin backward strictly through pure buffers/inverters. -/
inductive StageTraceResult where
  | stageDff (instName : String) (pol : Bool) (dSig : Signal) (clkSig : Signal)
      (rstSig? : Option Signal) (spec : DffCellSpec) (lane : DffLaneSpec)
      (bufInsts : List String)
  | bad (reason : String)

/-- Result of tracing a clock/enable pin backward through buffers/inverters & at most 1 ICG. -/
inductive LrClkTrace where
  | directPort (portName : String) (bit : Nat) (inv : Bool)
  | oneLevelIcg (icgInst : String) (enSig : Signal) (teSig? : Option Signal)
      (enPol : ActivePol) (rootPort : String) (rootBit : Nat) (inv : Bool)
  | bad (reason : String)

def lrInsertDriver (mp : Std.HashMap NetBit LrDriver) (nb : NetBit) (d : LrDriver) :
    Except String (Std.HashMap NetBit LrDriver) :=
  if mp.contains nb then
    .error s!"latchAudit: multiple drivers on net `{nb.name}[{nb.bit}]`"
  else
    .ok (mp.insert nb d)

def lrCollectInputBits (m : NetlistModule) : Std.HashSet NetBit :=
  m.decls.foldl (fun acc d =>
    match d.dir with
    | some .input => d.indices.foldl (fun s b => s.insert { name := d.name, bit := b }) acc
    | _ => acc) ({} : Std.HashSet NetBit)

def lrCollectOutputBits (m : NetlistModule) : Std.HashSet NetBit :=
  m.decls.foldl (fun acc d =>
    match d.dir with
    | some .output => d.indices.foldl (fun s b => s.insert { name := d.name, bit := b }) acc
    | _ => acc) ({} : Std.HashSet NetBit)

def lrSignalToExprWithDecl (decls : NetDeclTable) : Signal → Expr
  | .const b => .const [b]
  | .net nb =>
    match decls.get? nb.name with
    | some { range := none, .. } => .ident nb.name
    | _ => .bitSelect nb.name nb.bit

def lrTracePurePort (inPorts : Std.HashSet NetBit)
    (drvMap : Std.HashMap NetBit LrDriver) :
    Nat → List NetBit → Signal → Bool → Except String (Sum Bool (String × Nat × Bool))
  | 0, _, _, _ => .error "fuel exhausted (combinational cycle)"
  | _, _, .const v, inv => .ok (.inl (xor v inv))
  | fuel + 1, visited, .net nb, inv =>
    if visited.contains nb then .error s!"combinational loop on `{nb.name}[{nb.bit}]`"
    else if inPorts.contains nb then .ok (.inr (nb.name, nb.bit, inv))
    else
      match drvMap.get? nb with
      | some (.wireAlias src) => lrTracePurePort inPorts drvMap fuel (nb :: visited) src inv
      | some (.bufInv _ src bInv) =>
        lrTracePurePort inPorts drvMap fuel (nb :: visited) src (xor inv bInv)
      | some (.constOut v) => .ok (.inl (xor v inv))
      | some (.combOther nm) => .error s!"combinational gate `{nm}` on pure signal"
      | some (.icgOut nm ..) => .error s!"ICG `{nm}` on pure signal"
      | some (.dffOut nm ..) => .error s!"DFF `{nm}` on pure signal"
      | some (.latchOut nm) => .error s!"latch `{nm}` on pure signal"
      | some (.bbOut nm) => .error s!"blackbox `{nm}` on pure signal"
      | none => .error s!"undriven net `{nb.name}[{nb.bit}]`"

def lrTraceClock (inPorts : Std.HashSet NetBit)
    (drvMap : Std.HashMap NetBit LrDriver) :
    Nat → List NetBit → Signal → Bool → LrClkTrace
  | 0, _, _, _ => .bad "clock trace fuel exhausted (cycle)"
  | _, _, .const v, _ => .bad s!"constant clock `{v}`"
  | fuel + 1, visited, .net nb, inv =>
    if visited.contains nb then .bad s!"clock loop on `{nb.name}[{nb.bit}]`"
    else if inPorts.contains nb then .directPort nb.name nb.bit inv
    else
      match drvMap.get? nb with
      | some (.wireAlias src) => lrTraceClock inPorts drvMap fuel (nb :: visited) src inv
      | some (.bufInv _ src bInv) =>
        lrTraceClock inPorts drvMap fuel (nb :: visited) src (xor inv bInv)
      | some (.icgOut nm clkSig enSig teSig? enPol edgePol) =>
        if edgePol != .posedge then .bad s!"non-posedge ICG `{nm}`"
        else if inv then .bad s!"inverted path after ICG `{nm}`"
        else
          match lrTracePurePort inPorts drvMap fuel (nb :: visited) clkSig false with
          | .ok (.inr (rp, rb, rInv)) =>
            if rInv then .bad s!"inverted root clock into ICG `{nm}`"
            else .oneLevelIcg nm enSig teSig? enPol rp rb false
          | .ok (.inl _) => .bad s!"constant clock into ICG `{nm}`"
          | .error e => .bad s!"ICG `{nm}` clock not 1-level root ({e})"
      | some (.combOther nm) => .bad s!"combinational gate `{nm}` on clock"
      | some (.dffOut nm ..) => .bad s!"DFF `{nm}` on clock"
      | some (.latchOut nm) => .bad s!"latch `{nm}` on clock"
      | some (.bbOut nm) => .bad s!"blackbox `{nm}` on clock"
      | some (.constOut v) => .bad s!"tie constant `{v}` on clock"
      | none => .bad s!"undriven clock net `{nb.name}[{nb.bit}]`"

def lrTraceLatchDToStageDff (drvMap : Std.HashMap NetBit LrDriver) :
    Nat → List NetBit → Signal → Bool → List String → StageTraceResult
  | 0, _, _, _, _ => .bad "latch.D trace fuel exhausted (combinational loop!)"
  | _, _, .const _, _, _ => .bad "latch.D driven by constant instead of staging DFF"
  | fuel + 1, visited, .net nb, pol, bufs =>
    if visited.contains nb then .bad s!"combinational loop into latch.D at `{nb.name}[{nb.bit}]`"
    else
      match drvMap.get? nb with
      | some (.wireAlias src) =>
        lrTraceLatchDToStageDff drvMap fuel (nb :: visited) src pol bufs
      | some (.bufInv nm src bInv) =>
        lrTraceLatchDToStageDff drvMap fuel (nb :: visited) src (xor pol bInv) (nm :: bufs)
      | some (.dffOut nm isQn spec lane dSig clkSig rstSig?) =>
        .stageDff nm (xor pol isQn) dSig clkSig rstSig? spec lane bufs
      | some (.latchOut nm) =>
        .bad s!"transparent latch-to-latch loop via `{nm}`"
      | some (.combOther nm) =>
        .bad s!"combinational gate `{nm}` between staging DFF and latch.D (loop risk!)"
      | some (.icgOut nm ..) => .bad s!"ICG `{nm}` driving latch.D"
      | some (.bbOut nm) => .bad s!"blackbox `{nm}` driving latch.D"
      | some (.constOut _) => .bad "tie cell driving latch.D"
      | none => .bad s!"undriven or primary-input net `{nb.name}[{nb.bit}]` on latch.D"

def lrBuildDriverMap (m : NetlistModule) (lib : CellLib) :
    Except String (NetDeclTable × Std.HashSet NetBit × Std.HashMap NetBit LrDriver) := do
  for d in m.decls do
    if d.dir == some .inout then
      .error s!"latchAudit: inout port `{d.name}` unsupported"
  let decls ← validateModuleDecls m
  validateUniqueInstNames m
  let inPorts := lrCollectInputBits m
  let mut drvMap : Std.HashMap NetBit LrDriver := {}
  for a in m.assigns do
    let lhsSigs ← flattenExpr decls a.lhs
    let rhsSigs ← flattenExpr decls a.rhs
    if lhsSigs.length != rhsSigs.length then
      .error s!"latchAudit: assign width mismatch {lhsSigs.length} vs {rhsSigs.length}"
    for (l, r) in lhsSigs.zip rhsSigs do
      match l with
      | .const _ => .error "latchAudit: cannot assign to constant"
      | .net nb => drvMap ← lrInsertDriver drvMap nb (.wireAlias r)
  for inst in m.insts do
    let some kind := lib.lookup inst.cellType
      | .error s!"latchAudit: unknown cell `{inst.cellType}` on `{inst.instName}`"
    validateCellInstConns decls inst kind
    match kind with
    | .comb spec =>
      for (outP, expr) in spec.outputs do
        if let some (.net nb) ← findPortSignal? decls inst.conns outP 0 1 then
          match expr with
          | .const v => drvMap ← lrInsertDriver drvMap nb (.constOut v)
          | _ =>
            match expr.asBuffer? with
            | some (inP, inv) =>
              let src ← requirePortSignal decls inst.instName inst.conns inP 0 1
              drvMap ← lrInsertDriver drvMap nb (.bufInv inst.instName src inv)
            | none =>
              drvMap ← lrInsertDriver drvMap nb (.combOther inst.instName)
    | .icg spec =>
      let clkSig ← requirePortSignal decls inst.instName inst.conns spec.clkPin 0 1
      let enSig ← requirePortSignal decls inst.instName inst.conns spec.enPin 0 1
      let teSig? ← match spec.tePin with
        | some tp => findPortSignal? decls inst.conns tp 0 1
        | none => .ok none
      if let some (.net nb) ← findPortSignal? decls inst.conns spec.gclkPin 0 1 then
        drvMap ← lrInsertDriver drvMap nb
          (.icgOut inst.instName clkSig enSig teSig? spec.enPol spec.edgePol)
    | .dff spec =>
      let clkSig ← requirePortSignal decls inst.instName inst.conns spec.clkPin 0 1
      for lane in spec.lanes do
        let dW := spec.pinWidth lane.dPin
        let qW := spec.pinWidth lane.qPin
        let dSig ← requirePortSignal decls inst.instName inst.conns lane.dPin lane.dBit dW
        let rstSig? ← match lane.rst.pin with
          | some rp => findPortSignal? decls inst.conns rp 0 1
          | none => .ok none
        if let some (.net qNb) ← findPortSignal? decls inst.conns lane.qPin lane.qBit qW then
          drvMap ← lrInsertDriver drvMap qNb
            (.dffOut inst.instName false spec lane dSig clkSig rstSig?)
        if let some qnP := lane.qnPin then
          let qnW := spec.pinWidth qnP
          if let some (.net qnNb) ← findPortSignal? decls inst.conns qnP lane.qnBit qnW then
            drvMap ← lrInsertDriver drvMap qnNb
              (.dffOut inst.instName true spec lane dSig clkSig rstSig?)
    | .latch spec =>
      if let some (.net qNb) ← findPortSignal? decls inst.conns spec.qPin 0 1 then
        drvMap ← lrInsertDriver drvMap qNb (.latchOut inst.instName)
      if let some qnP := spec.qnPin then
        if let some (.net qnNb) ← findPortSignal? decls inst.conns qnP 0 1 then
          drvMap ← lrInsertDriver drvMap qnNb (.latchOut inst.instName)
    | .blackbox spec =>
      for p in spec.ports do
        if p.dir == .output then
          for b in [0:p.width] do
            if let some (.net nb) ← findPortSignal? decls inst.conns p.name b p.width then
              drvMap ← lrInsertDriver drvMap nb (.bbOut inst.instName)
  .ok (decls, inPorts, drvMap)

/-- Verified per-latch rewrite record produced during auditing. -/
structure AuditedLatchRec where
  instName     : String
  qExpr        : Expr
  enExpr       : Expr
  rstExpr      : Expr
  stageDffName : String
  stageDSig    : Signal
  pol          : Bool
  latchIcgName : String
  latchIcgEn   : Signal
  stageIcg?    : Option (String × Signal)
  bufInsts     : List String

/-- **Fail-Closed Post-PnR Latch-RF Structural Auditor & Virtual-DFF Netlist Rewriter:**
Audits every state-holding `.latch` cell in `m`, checks loop-freedom (`L.D` traces purely to a
posedge staging DFF), staging-DFF fanout isolation (no non-latch consumer reads any staging DFF),
1-level `lgcp_1` clocking, and active-low `RESET_B`, then outputs `rewrittenMod` where:
- every audited `dlhrq_1` is replaced by `cfg.virtualDffCell` (`sg13cmos5l_dfrbpq_1`),
- all staging DFFs and their private buffer/inverter trees are removed, and
- one 1-bit `output` port `__latch_en_imp_<k>` (`¬latchIcgGate ∨ stageIcgGate`) is emitted per
  distinct `(latchIcg, stageIcg)` pair so downstream `ZeroGapCert` / SAT-CEC discharges every
  `latchEn → stageEn` obligation fail-closed as `constBit true`! -/
def auditAndRewriteLatchRf (m : NetlistModule) (lib : CellLib)
    (cfg : LatchRfAuditCfg := {}) : Except String LatchRfRewriteResult := do
  -- Verify replacement virtual cells exist in `lib`
  let some (.dff virtDffSpec) := lib.lookup cfg.virtualDffCell
    | .error s!"latchAudit: virtualDffCell `{cfg.virtualDffCell}` not a DFF in CellLib"
  let [virtLane] := virtDffSpec.lanes
    | .error s!"latchAudit: virtualDffCell `{cfg.virtualDffCell}` must be single-lane"
  let some virtRstPin := virtLane.rst.pin
    | .error s!"latchAudit: virtualDffCell `{cfg.virtualDffCell}` missing async reset pin"
  let some (.comb invSpec) := lib.lookup cfg.virtualInvCell
    | .error s!"latchAudit: virtualInvCell `{cfg.virtualInvCell}` not a comb cell in CellLib"
  let [invInP] := invSpec.inputs
    | .error s!"latchAudit: virtualInvCell `{cfg.virtualInvCell}` must have 1 input"
  let [(invOutP, _)] := invSpec.outputs
    | .error s!"latchAudit: virtualInvCell `{cfg.virtualInvCell}` must have 1 output"
  let some (.comb orSpec) := lib.lookup cfg.virtualOrCell
    | .error s!"latchAudit: virtualOrCell `{cfg.virtualOrCell}` not a comb cell in CellLib"
  let [orInA, orInB] := orSpec.inputs
    | .error s!"latchAudit: virtualOrCell `{cfg.virtualOrCell}` must have 2 inputs"
  let [(orOutP, _)] := orSpec.outputs
    | .error s!"latchAudit: virtualOrCell `{cfg.virtualOrCell}` must have 1 output"
  let (decls, inPorts, drvMap) ← lrBuildDriverMap m lib
  let fuel := drvMap.size + m.insts.length + 16
  let mut auditedLatches : List AuditedLatchRec := []
  let mut latchInstSet : Std.HashSet String := {}
  let mut stageDffSet : Std.HashSet String := {}
  let mut stageDffQBits : Std.HashSet NetBit := {}
  let mut latchIcgSet : Std.HashSet String := {}
  let mut invCount : Nat := 0
  let mut enImpPairs : List (String × Signal × String × Signal) := []
  let mut seenEnImpKeys : Std.HashSet (String × String) := {}
  for inst in m.insts do
    match lib.lookup inst.cellType with
    | some (.latch spec) =>
      if spec.transparent then
        if cfg.forbidTransparentLockup then
          .error (s!"latchAudit: transparent lockup latch `{inst.cellType}` " ++
            s!"(`{inst.instName}`) forbidden")
        else pure ()
      else if !spec.stateHolding then
        .error s!"latchAudit: non-state-holding opaque latch `{inst.cellType}` (`{inst.instName}`)"
      else
        if spec.enPol != .high || spec.rst.kind != .async || spec.rst.pol != cfg.rstPol ||
            spec.rst.resetVal != false || spec.qnPin.isSome then
          .error (s!"latchAudit: unsupported latch polarity/reset on `{inst.cellType}` " ++
            s!"(`{inst.instName}`)")
        let some rstPin := spec.rst.pin
          | .error s!"latchAudit: latch `{inst.instName}` missing reset pin in spec"
        let dSig ← requirePortSignal decls inst.instName inst.conns spec.dPin 0 1
        let enSig ← requirePortSignal decls inst.instName inst.conns spec.enPin 0 1
        let rstSig ← requirePortSignal decls inst.instName inst.conns rstPin 0 1
        let qSig ← requirePortSignal decls inst.instName inst.conns spec.qPin 0 1
        let .net _ := qSig
          | .error s!"latchAudit: latch `{inst.instName}` `.{spec.qPin}` must drive a net"
        -- 1. Check RESET_B traces purely (non-inverted) to cfg.rstPort[0]
        match lrTracePurePort inPorts drvMap fuel [] rstSig false with
        | .ok (.inr (rp, rb, inv)) =>
          if rp != cfg.rstPort || rb != 0 || inv then
            .error (s!"latchAudit: latch `{inst.instName}`.{rstPin} " ++
              s!"bad reset ({rp}[{rb}], inv={inv})")
        | .ok (.inl v) =>
          .error s!"latchAudit: latch `{inst.instName}`.{rstPin} tied to constant {v}"
        | .error err =>
          .error s!"latchAudit: latch `{inst.instName}`.{rstPin} bad reset: {err}"
        -- 2. Check GATE traces strictly to 1-level posedge ICG from cfg.clkPort[0]
        let (latchIcgNm, latchIcgEn) ←
          match lrTraceClock inPorts drvMap fuel [] enSig false with
          | .oneLevelIcg icgNm icgEn teSig? enPol rp rb false =>
            if rp != cfg.clkPort || rb != 0 || enPol != .high then
              .error s!"latchAudit: latch `{inst.instName}` ICG `{icgNm}` wrong clk/enPol"
            if let some ts := teSig? then
              match lrTracePurePort inPorts drvMap fuel [] ts false with
              | .ok (.inl false) => pure ()
              | _ => .error s!"latchAudit: latch `{inst.instName}` ICG `{icgNm}` SCE not tied 0"
            -- Reject constant ICG GATE
            match lrTracePurePort inPorts drvMap fuel [] icgEn false with
            | .ok (.inl v) =>
              .error s!"latchAudit: latch `{inst.instName}` ICG `{icgNm}` GATE constant {v}"
            | _ => .ok (icgNm, icgEn)
          | .directPort .. =>
            .error (s!"latchAudit: latch `{inst.instName}`.{spec.enPin} " ++
              "driven directly by clk (must be 1-level ICG)")
          | .oneLevelIcg icgNm _ _ _ _ _ true =>
            .error s!"latchAudit: latch `{inst.instName}` ICG `{icgNm}` inverted"
          | .bad msg =>
            .error s!"latchAudit: latch `{inst.instName}`.{spec.enPin} bad clock: {msg}"
        -- 3. Check L.D traces purely through buf/inv to a posedge async-clear staging DFF
        match lrTraceLatchDToStageDff drvMap fuel [] dSig false [] with
        | .bad msg =>
          .error s!"latchAudit: latch `{inst.instName}`.{spec.dPin} failed staging check: {msg}"
        | .stageDff stgNm pol stgDSig stgClkSig stgRstSig? stgSpec stgLane bufs =>
          if stgSpec.clkPol != .posedge || stgSpec.lanes.length != 1 then
            .error s!"latchAudit: staging DFF `{stgNm}` must be single-lane posedge"
          if stgLane.rst.kind != .async || stgLane.rst.pol != cfg.rstPol ||
              stgLane.rst.resetVal != false then
            .error s!"latchAudit: staging DFF `{stgNm}` reset spec mismatches latch"
          if stgLane.preset.kind != .none then
            .error s!"latchAudit: staging DFF `{stgNm}` async/sync preset forbidden"
          if stgLane.scan.isSome || stgLane.en.isSome then
            .error s!"latchAudit: staging DFF `{stgNm}` scan/enable pins unsupported"
          let some stgRstSig := stgRstSig?
            | .error s!"latchAudit: staging DFF `{stgNm}` missing reset connection"
          match lrTracePurePort inPorts drvMap fuel [] stgRstSig false with
          | .ok (.inr (rp, rb, inv)) =>
            if rp != cfg.rstPort || rb != 0 || inv then
              .error s!"latchAudit: staging DFF `{stgNm}` bad reset ({rp}[{rb}], inv={inv})"
          | _ =>
            .error s!"latchAudit: staging DFF `{stgNm}` reset does not trace to `{cfg.rstPort}`"
          -- Check staging DFF clock (root clk or 1-level posedge ICG)
          let stageIcg? ←
            match lrTraceClock inPorts drvMap fuel [] stgClkSig false with
            | .directPort rp rb false =>
              if rp != cfg.clkPort || rb != 0 then
                .error s!"latchAudit: staging DFF `{stgNm}` wrong clk port `{rp}[{rb}]`"
              .ok none
            | .oneLevelIcg sIcgNm sIcgEn sTe? sPol rp rb false =>
              if rp != cfg.clkPort || rb != 0 || sPol != .high then
                .error s!"latchAudit: staging DFF `{stgNm}` ICG `{sIcgNm}` wrong clk/pol"
              if let some ts := sTe? then
                match lrTracePurePort inPorts drvMap fuel [] ts false with
                | .ok (.inl false) => pure ()
                | _ => .error s!"latchAudit: staging DFF `{stgNm}` ICG `{sIcgNm}` SCE not tied 0"
              .ok (some (sIcgNm, sIcgEn))
            | .directPort _ _ true | .oneLevelIcg _ _ _ _ _ _ true =>
              .error s!"latchAudit: staging DFF `{stgNm}` inverted clock"
            | .bad msg =>
              .error s!"latchAudit: staging DFF `{stgNm}` bad clock: {msg}"
          if let some (sIcgNm, sIcgEn) := stageIcg? then
            if sIcgNm != latchIcgNm && !seenEnImpKeys.contains (latchIcgNm, sIcgNm) then
              seenEnImpKeys := seenEnImpKeys.insert (latchIcgNm, sIcgNm)
              enImpPairs := enImpPairs ++ [(latchIcgNm, latchIcgEn, sIcgNm, sIcgEn)]
          latchInstSet := latchInstSet.insert inst.instName
          stageDffSet := stageDffSet.insert stgNm
          latchIcgSet := latchIcgSet.insert latchIcgNm
          if pol then invCount := invCount + 1
          auditedLatches := auditedLatches ++
            [{ instName := inst.instName
             , qExpr := lrSignalToExprWithDecl decls qSig
             , enExpr := lrSignalToExprWithDecl decls enSig
             , rstExpr := lrSignalToExprWithDecl decls rstSig
             , stageDffName := stgNm
             , stageDSig := stgDSig
             , pol := pol
             , latchIcgName := latchIcgNm
             , latchIcgEn := latchIcgEn
             , stageIcg? := stageIcg?
             , bufInsts := bufs }]
    | _ => pure ()
  if let some expN := cfg.expectedLatchCount? then
    if auditedLatches.length != expN then
      .error s!"latchAudit: expected {expN} state-holding latches, got {auditedLatches.length}"
  -- Collect all output Q/QN NetBits of every staging DFF
  for inst in m.insts do
    if stageDffSet.contains inst.instName then
      if let some (.dff spec) := lib.lookup inst.cellType then
        for lane in spec.lanes do
          if let some (.net qNb) ← findPortSignal? decls inst.conns lane.qPin lane.qBit
              (spec.pinWidth lane.qPin) then
            stageDffQBits := stageDffQBits.insert qNb
          if let some qnP := lane.qnPin then
            if let some (.net qnNb) ← findPortSignal? decls inst.conns qnP lane.qnBit
                (spec.pinWidth qnP) then
              stageDffQBits := stageDffQBits.insert qnNb
  -- 4. Forward-propagate staging-DFF cone across pure wireAlias/bufInv edges and verify
  --    STRICT STAGING-DFF ISOLATION (ZERO non-latch consumers!).
  let mut stageConeNets : Std.HashSet NetBit := stageDffQBits
  let mut stageConeBufInsts : Std.HashSet String := {}
  let mut changed := true
  let mut iter := 0
  while changed && iter < fuel do
    changed := false
    iter := iter + 1
    for (nb, drv) in drvMap.toList do
      if !stageConeNets.contains nb then
        match drv with
        | .wireAlias (.net src) =>
          if stageConeNets.contains src then
            stageConeNets := stageConeNets.insert nb
            changed := true
        | .bufInv bNm (.net src) _ =>
          if stageConeNets.contains src then
            stageConeNets := stageConeNets.insert nb
            stageConeBufInsts := stageConeBufInsts.insert bNm
            changed := true
        | _ => pure ()
  -- Check module output ports do not expose any net in `stageConeNets`
  let outPorts := lrCollectOutputBits m
  for nb in stageConeNets.toList do
    if outPorts.contains nb then
      .error s!"latchAudit: staging DFF net `{nb.name}[{nb.bit}]` leaks to module output port!"
  -- Check every non-latch, non-stageConeBuf instance does not read any net in `stageConeNets`
  for inst in m.insts do
    if latchInstSet.contains inst.instName || stageConeBufInsts.contains inst.instName ||
        stageDffSet.contains inst.instName then
      pure ()
    else
      let some kind := lib.lookup inst.cellType
        | .error s!"latchAudit: unknown cell `{inst.cellType}`"
      for c in inst.conns do
        let isInputPort : Bool :=
          match kind with
          | .comb spec => spec.inputs.contains c.port
          | .icg spec => c.port == spec.clkPin || c.port == spec.enPin || spec.tePin == some c.port
          | .dff spec =>
            c.port == spec.clkPin ||
            spec.lanes.any (fun l =>
              c.port == l.dPin || l.rst.pin == some c.port || l.preset.pin == some c.port ||
              (match l.en with | some e => e.pin == c.port | none => false) ||
              (match l.scan with
               | some s => s.sePin == c.port || s.siPin == c.port
               | none => false))
          | .latch spec =>
            c.port == spec.dPin || c.port == spec.enPin || spec.rst.pin == some c.port
          | .blackbox spec =>
            spec.ports.any (fun p => p.name == c.port && p.dir == .input)
        if isInputPort then
          if let some e := c.expr then
            let sigs ← flattenExpr decls e
            for s in sigs do
              if let .net nb := s then
                if stageConeNets.contains nb then
                  .error (s!"latchAudit: staging DFF net `{nb.name}[{nb.bit}]` illegally " ++
                    s!"consumed by `{inst.instName}`.{c.port} (non-latch consumer!)")
  -- Also ensure staging DFFs do not feed themselves through their own D/CLK/RST inputs
  for inst in m.insts do
    if stageDffSet.contains inst.instName then
      if let some (.dff spec) := lib.lookup inst.cellType then
        for lane in spec.lanes do
          let dSig ← requirePortSignal decls inst.instName inst.conns lane.dPin lane.dBit
            (spec.pinWidth lane.dPin)
          if let .net nb := dSig then
            if stageConeNets.contains nb then
              .error (s!"latchAudit: staging DFF `{inst.instName}`.D reads another " ++
                s!"staging DFF `{nb.name}[{nb.bit}]`!")
  -- 5. Rewrite `m` into pure-DFF `rewrittenMod`:
  --    - Drop staging DFFs, private stage-cone buffers, and stage-cone `assign`s
  --    - Replace each audited latch with `cfg.virtualDffCell` (+ optional `virtualInvCell`)
  --    - Emit 1-bit `output` ports `__latch_en_imp_<k>` = `!latchIcgEn || stageIcgEn`
  let mut latchRecMap : Std.HashMap String AuditedLatchRec := {}
  for rec in auditedLatches do
    latchRecMap := latchRecMap.insert rec.instName rec
  let mut newDecls : List NetDecl := m.decls
  let mut newPorts : List String := m.ports
  let mut newInsts : List CellInst := []
  let mut invIdx : Nat := 0
  for inst in m.insts do
    if stageDffSet.contains inst.instName || stageConeBufInsts.contains inst.instName then
      pure ()
    else if let some rec := latchRecMap.get? inst.instName then
      let dVirtExpr ←
        if !rec.pol then
          .ok (lrSignalToExprWithDecl decls rec.stageDSig)
        else
          let invWire := s!"__latch_vpol_inv_{invIdx}"
          let invInst := s!"__u_latch_vpol_inv_{invIdx}"
          invIdx := invIdx + 1
          newDecls := newDecls ++ [{ dir := none, range := none, name := invWire }]
          newInsts := newInsts ++
            [{ cellType := cfg.virtualInvCell
             , instName := invInst
             , conns :=
                 [ { port := invInP, expr := some (lrSignalToExprWithDecl decls rec.stageDSig) }
                 , { port := invOutP, expr := some (.ident invWire) } ] }]
          .ok (.ident invWire)
      newInsts := newInsts ++
        [{ cellType := cfg.virtualDffCell
         , instName := rec.instName
         , conns :=
             [ { port := virtDffSpec.clkPin, expr := some rec.enExpr }
             , { port := virtLane.dPin, expr := some dVirtExpr }
             , { port := virtRstPin, expr := some rec.rstExpr }
             , { port := virtLane.qPin, expr := some rec.qExpr } ] }]
    else
      newInsts := newInsts ++ [inst]
  -- Drop `assign`s whose LHS lies strictly in `stageConeNets` (now dead)
  let mut newAssigns : List AssignStmt := []
  for a in m.assigns do
    let lhsSigs ← flattenExpr decls a.lhs
    let allInStageCone := lhsSigs.all fun s =>
      match s with
      | .net nb => stageConeNets.contains nb
      | .const _ => false
    if !allInStageCone then
      newAssigns := newAssigns ++ [a]
  -- Emit 1-bit `constBit true` proof-obligation POs `__latch_en_imp_<k>` (`!lEn || sEn`)
  let mut enImpPorts : List String := []
  let mut impIdx : Nat := 0
  for (_, lEnSig, _, sEnSig) in enImpPairs do
    let portNm := s!"__latch_en_imp_{impIdx}"
    let notWire := s!"__latch_en_not_{impIdx}"
    let invInst := s!"__u_latch_en_inv_{impIdx}"
    let orInst := s!"__u_latch_en_or_{impIdx}"
    impIdx := impIdx + 1
    newPorts := newPorts ++ [portNm]
    newDecls := newDecls ++
      [ { dir := some .output, range := none, name := portNm }
      , { dir := none, range := none, name := notWire } ]
    newInsts := newInsts ++
      [ { cellType := cfg.virtualInvCell
        , instName := invInst
        , conns :=
            [ { port := invInP, expr := some (lrSignalToExprWithDecl decls lEnSig) }
            , { port := invOutP, expr := some (.ident notWire) } ] }
      , { cellType := cfg.virtualOrCell
        , instName := orInst
        , conns :=
            [ { port := orInA, expr := some (.ident notWire) }
            , { port := orInB, expr := some (lrSignalToExprWithDecl decls sEnSig) }
            , { port := orOutP, expr := some (.ident portNm) } ] } ]
    enImpPorts := enImpPorts ++ [portNm]
  let rewrittenMod : NetlistModule :=
    { m with ports := newPorts, decls := newDecls, assigns := newAssigns, insts := newInsts }
  let report : LatchRfAuditReport :=
    { latchCount := auditedLatches.length
    , stagingDffCount := stageDffSet.size
    , latchIcgCount := latchIcgSet.size
    , enImpObligationCount := enImpPorts.length
    , invertedDataLatchCount := invCount
    , latchResetOkCount := auditedLatches.length }
  .ok
    { rewrittenMod := rewrittenMod
    , report := report
    , enImpPorts := enImpPorts
    , removedStageDffs := stageDffSet.toList
    , rewrittenLatches := auditedLatches.map (·.instName) }

/-! ## 5. Strict Tier-0 Axiom Hygiene Gate (`<= std3`) -/

#assert_std3 dlhrq_staged_eq_virtual_dff
#assert_std3 dlhrq_two_phase_cycle_eq_virtual_dff
#assert_std3 rawTwoPhase_latch_eq_virtual_dff
#assert_std3 TwoPhaseLatchBankSpec.stepTwoPhase_agrees_with_virtual
#assert_std3 TwoPhaseLatchBankSpec.twoPhaseRModule_refines_virtualDffRModule
#assert_std3 TwoPhaseLatchBankSpec.virtualDffRModule_refines_twoPhaseRModule
#assert_std3 qSeqSiliconStepEquiv_of_twoPhaseLatch

end

end LeanQbe.T.Examples.Cec.Netlist.LatchPhaseReduction
