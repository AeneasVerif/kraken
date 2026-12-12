/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiFabric
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CramAxiSoc
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.AxiFabricSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xAudit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xRefinesRv32
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xChipRams18
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Baochip1xCorrectnessSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.BusModel
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

public section

/-!
# Baochip-1x Whole-Chip M2 Fabric Base (Closed-Loop, Silicon Lift & Crossbar Helpers)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.FabricM2Base`)

100% Kraken-free (`0` `Kraken.*` imports, `<= std3`, `0` `sorry`, `0` warnings):
1. **Closed-loop Chip + 18-SRAM + Two-Port Bus Automaton Execution** (`QuartzChipClosedRun`,
   `SiliconChipClosedRun`, `.exists_run`).
2. **Input-Dependent Silicon-to-Quartz Trace Equivalence Lift** (`siliconChipClosedRun_iff_quartz`,
   `siliconChip_transfer_closedRun_inputDep`, `siliconChip_transfer_closedRun`,
   `siliconChip_transfer_of_cert`) needing ONLY `(hBij, hStep)`.
3. **Whole-Chip Core & M2 Fabric Step Extraction** (`baochip1x_step_core_and_m2`,
   `baochip1x_m2_{r,b}Resp_forward`) & **Exact `AxiFabric` Pipeline Latency Theorems**:
   - Port E1 (IBus): `0`-cycle fabric latency (`vexIn.ibusRsp = env.ibusRsp`, `out.ibusCmd = vex`).
   - Port E2 (DBus → M2 `[0x6000_0000, 0x8000_0000)`): exact `6`-cycle single-beat read
     (`qAxiCrossbar_m2_read_single_roundtrip`) and `7`-cycle single-beat write
     (`qAxiCrossbar_m2_write_single_roundtrip`) restoring `CrossbarM2IdleInv`.
4. **Axiom Hygiene (`#guard_msgs in #print axioms`):** `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

open LeanQbe.T.Examples.Quartz LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiFabric
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CramAxiSoc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DbusAxi
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.AxiFabricSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xAudit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xRefinesRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xChipRams18
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.CorrectnessSpec

/-! ## 1. Closed-Loop Chip + 18-SRAM + Two-Port Bus Automaton Execution -/

/-- Closed-loop `k`-cycle execution of `(qBaochip1xSiliconWrap ⊗ ChipRams18 ⊗ Bao1xBusEnvState)`. -/
@[expose] def QuartzChipClosedRun (q0 : Baochip1xState.interp)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState) (k : Nat) : Prop :=
  let effIn := fun t => feedChipRams18 (ramTrace t) (feedChipBusEnv (envTrace t) (inputs t))
  ∀ t < k,
    let out2319 := projSiliconOut (qBaochip1xSiliconWrap.outAt q0 effIn t)
    ChipRams18Step (projChipRams18Cmds out2319) (ramTrace t) (ramTrace (t + 1)) ∧
    Bao1xBusEnvStep (busCmdOfSiliconOut out2319) (envTrace t) (envTrace (t + 1))

/-- Closed-loop `k`-cycle execution of `(siliconStep ⊗ ChipRams18 ⊗ Bao1xBusEnvState)`. -/
@[expose] def SiliconChipClosedRun
    (siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319)
    (a0 : BitVec Baochip1xState.size) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState) (k : Nat) : Prop :=
  let effIn := fun t => feedChipRams18 (ramTrace t) (feedChipBusEnv (envTrace t) (inputs t))
  ∀ t < k,
    let out2319 := siliconOutAt siliconStep a0 effIn t
    ChipRams18Step (projChipRams18Cmds out2319) (ramTrace t) (ramTrace (t + 1)) ∧
    Bao1xBusEnvStep (busCmdOfSiliconOut out2319) (envTrace t) (envTrace (t + 1))

/-- `QuartzChipClosedRun` expressed on unprojected `Baochip1xOut` commands. -/
theorem quartzChipClosedRun_iff_chipOut (q0 : Baochip1xState.interp)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState) (k : Nat) :
    QuartzChipClosedRun q0 inputs ramTrace envTrace k ↔
      ∀ t < k,
        let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
        let out := qBaochip1xSiliconWrap.outAt q0 effIn t
        ChipRams18Step (projChipRams18Cmd out) (ramTrace t) (ramTrace (t + 1)) ∧
        Bao1xBusEnvStep (busCmdOfChipOut out) (envTrace t) (envTrace (t + 1)) := by
  dsimp only [QuartzChipClosedRun]; constructor <;> intro h t ht <;>
    (have hs := h t ht;
     try rw [projChipRams18Cmd_of_projSiliconOut, busCmdOfSiliconOut_projSiliconOut] at hs;
     try rw [projChipRams18Cmd_of_projSiliconOut, busCmdOfSiliconOut_projSiliconOut];
     exact hs)

theorem QuartzChipClosedRun.mono {q0 : Baochip1xState.interp}
    {inputs : Nat → Baochip1xSiliconWrapIn.interp} {ramTrace : Nat → ChipRams18}
    {envTrace : Nat → Bao1xBusEnvState} {k' k : Nat}
    (hRun : QuartzChipClosedRun q0 inputs ramTrace envTrace k) (hle : k' ≤ k) :
    QuartzChipClosedRun q0 inputs ramTrace envTrace k' :=
  fun t ht => hRun t (Nat.lt_of_lt_of_le ht hle)

theorem SiliconChipClosedRun.mono
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {a0 : BitVec Baochip1xState.size} {inputs : Nat → Baochip1xSiliconWrapIn.interp}
    {ramTrace : Nat → ChipRams18} {envTrace : Nat → Bao1xBusEnvState} {k' k : Nat}
    (hRun : SiliconChipClosedRun siliconStep a0 inputs ramTrace envTrace k) (hle : k' ≤ k) :
    SiliconChipClosedRun siliconStep a0 inputs ramTrace envTrace k' :=
  fun t ht => hRun t (Nat.lt_of_lt_of_le ht hle)

private theorem QuartzChipClosedRun.to_rams18Run {q0 : Baochip1xState.interp}
    {inputs : Nat → Baochip1xSiliconWrapIn.interp} {ramTrace : Nat → ChipRams18}
    {envTrace : Nat → Bao1xBusEnvState} {k : Nat}
    (hRun : QuartzChipClosedRun q0 inputs ramTrace envTrace k) :
    QuartzWithRams18Run q0 (fun t => feedChipBusEnv (envTrace t) (inputs t)) ramTrace k :=
  fun t ht => (hRun t ht).1

private theorem SiliconChipClosedRun.to_rams18Run
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {a0 : BitVec Baochip1xState.size} {inputs : Nat → Baochip1xSiliconWrapIn.interp}
    {ramTrace : Nat → ChipRams18} {envTrace : Nat → Bao1xBusEnvState} {k : Nat}
    (hRun : SiliconChipClosedRun siliconStep a0 inputs ramTrace envTrace k) :
    SiliconWithRams18Run siliconStep a0 (fun t => feedChipBusEnv (envTrace t) (inputs t))
      ramTrace k :=
  fun t ht => (hRun t ht).1

private theorem exists_closed_traces {S : Type}
    (step : S → Baochip1xSiliconWrapIn.interp → S × BitVec 2319)
    (stateAt : S → (Nat → Baochip1xSiliconWrapIn.interp) → Nat → S)
    (outAt : S → (Nat → Baochip1xSiliconWrapIn.interp) → Nat → BitVec 2319)
    (hZero : ∀ s f, stateAt s f 0 = s)
    (hSucc : ∀ s f n, stateAt s f (n + 1) = (step (stateAt s f n) (f n)).1)
    (hOut : ∀ s f n, outAt s f n = (step (stateAt s f n) (f n)).2)
    (s0 : S) (rams0 : ChipRams18) (env0 : Bao1xBusEnvState)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp) :
    ∃ (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState),
      ramTrace 0 = rams0 ∧ envTrace 0 = env0 ∧
      ∀ k t, t < k →
        let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
        let out2319 := outAt s0 effIn t
        ChipRams18Step (projChipRams18Cmds out2319) (ramTrace t) (ramTrace (t + 1)) ∧
        Bao1xBusEnvStep (busCmdOfSiliconOut out2319) (envTrace t) (envTrace (t + 1)) := by
  classical
  let build : Nat → S × ChipRams18 × Bao1xBusEnvState :=
    Nat.rec (s0, rams0, env0) fun t prev =>
      let res := step prev.1 (feedChipRams18 prev.2.1 (feedChipBusEnv prev.2.2 (inputs t)))
      (res.1, (ChipRams18Step.exists_next (projChipRams18Cmds res.2) prev.2.1).choose,
        (Bao1xBusEnvStep.exists_next (busCmdOfSiliconOut res.2) prev.2.2).choose)
  let ramTrace := fun t => (build t).2.1
  let envTrace := fun t => (build t).2.2
  let effIn := fun t => feedChipRams18 (ramTrace t) (feedChipBusEnv (envTrace t) (inputs t))
  have hSt : ∀ t, (build t).1 = stateAt s0 effIn t := by
    intro t; induction t with
    | zero => exact (hZero s0 effIn).symm
    | succ n ih =>
      change (step (build n).1 (effIn n)).1 = _
      rw [ih, hSucc]
  refine ⟨ramTrace, envTrace, rfl, rfl, fun _ t _ => ?_⟩
  have hO : outAt s0 effIn t = (step (build t).1 (effIn t)).2 := by rw [hOut, hSt t]
  dsimp only; rw [hO]
  exact ⟨(ChipRams18Step.exists_next _ (build t).2.1).choose_spec,
         (Bao1xBusEnvStep.exists_next _ (build t).2.2).choose_spec⟩

/-- Totality / non-vacuity of `QuartzChipClosedRun` for arbitrary `(q0, rams0, env0, inputs)`. -/
theorem QuartzChipClosedRun.exists_run
    (q0 : Baochip1xState.interp) (rams0 : ChipRams18) (env0 : Bao1xBusEnvState)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp) :
    ∃ (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState),
      ramTrace 0 = rams0 ∧ envTrace 0 = env0 ∧
      ∀ k : Nat, QuartzChipClosedRun q0 inputs ramTrace envTrace k :=
  exists_closed_traces
    (fun s i => let r := qBaochip1xSiliconWrap.stepFn s i; (r.1, projSiliconOut r.2))
    qBaochip1xSiliconWrap.stateAt
    (fun s f t => projSiliconOut (qBaochip1xSiliconWrap.outAt s f t))
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) q0 rams0 env0 inputs

/-- Totality / non-vacuity of `SiliconChipClosedRun` for arbitrary `(a0, rams0, env0, inputs)`. -/
theorem SiliconChipClosedRun.exists_run
    (siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319)
    (a0 : BitVec Baochip1xState.size) (rams0 : ChipRams18) (env0 : Bao1xBusEnvState)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp) :
    ∃ (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState),
      ramTrace 0 = rams0 ∧ envTrace 0 = env0 ∧
      ∀ k : Nat, SiliconChipClosedRun siliconStep a0 inputs ramTrace envTrace k :=
  exists_closed_traces siliconStep (siliconStateAt siliconStep) (siliconOutAt siliconStep)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) a0 rams0 env0 inputs

/-! ## 2. Input-Dependent Silicon-to-Quartz Trace Equivalence Lift -/

/-- Every power-on bitvector `a` is `StatesRelated` to `unpackSiliconState hBij invBit a`. -/
theorem statesRelated_unpackSiliconState
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool := fun _ => false)
    (a : BitVec Baochip1xState.size) :
    StatesRelated rmap invBit (unpackSiliconState hBij invBit a) a := by
  obtain ⟨q0, hRel⟩ := qBaochip1x_exists_related_quartzInit hBij invBit a
  rwa [unpackSiliconState_of_statesRelated hBij invBit hRel]

/-- **Closed-Loop Silicon ↔ Quartz Bisimulation (`siliconChipClosedRun_iff_quartz`):**
Under `SiliconStepEquiv` alone (zero artifact hashes needed), `SiliconChipClosedRun` and
`QuartzChipClosedRun` are equivalent with cycle-for-cycle related `11,548`-FF states, identical
`2,319`-bit outputs, and identical extracted `Bao1xBusCmd` bundles. -/
theorem siliconChipClosedRun_iff_quartz
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hStep : SiliconStepEquiv siliconStep rmap invBit)
    {q0 : Baochip1xState.interp} {a0 : BitVec Baochip1xState.size}
    (hInit : StatesRelated rmap invBit q0 a0) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState) (k : Nat)
    (hPins : ∀ t < k, SiliconFunctionalPins (inputs t)) :
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    (SiliconChipClosedRun siliconStep a0 inputs ramTrace envTrace k ↔
      QuartzChipClosedRun q0 inputs ramTrace envTrace k) ∧
    (∀ t ≤ k, StatesRelated rmap invBit
      (qBaochip1xSiliconWrap.stateAt q0 effIn t) (siliconStateAt siliconStep a0 effIn t)) ∧
    (∀ t < k, projSiliconOut (qBaochip1xSiliconWrap.outAt q0 effIn t) =
      siliconOutAt siliconStep a0 effIn t) ∧
    (∀ t < k, busCmdOfChipOut (qBaochip1xSiliconWrap.outAt q0 effIn t) =
      busCmdOfSiliconOut (siliconOutAt siliconStep a0 effIn t)) := by
  let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
  have hEffPins : ∀ t < k, SiliconFunctionalPins (effIn t) := fun t ht =>
    (siliconFunctionalPins_feedChipRams18 _ _).mpr
      (siliconFunctionalPins_feedChipBusEnv (envTrace t) (inputs t) (hPins t ht))
  obtain ⟨hSt, hOut⟩ := siliconStepEquiv_trace hStep hInit effIn k hEffPins
  refine ⟨⟨fun hSi t ht => ?_, fun hQ t ht => ?_⟩, hSt, hOut,
    fun t ht => by rw [← busCmdOfSiliconOut_projSiliconOut, hOut t ht]⟩
  · have hs := hSi t ht; dsimp only at hs ⊢; rwa [← hOut t ht] at hs
  · have hq := hQ t ht; dsimp only at hq ⊢; rwa [← hOut t ht]

/-- **Input-Dependent Silicon-to-Quartz Closed-Run Transfer** needing ONLY `(hBij, hStep)`. -/
theorem siliconChip_transfer_closedRun_inputDep
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool := fun _ => false)
    (hStep : SiliconStepEquiv siliconStep rmap invBit) {k : Nat}
    (P : (Nat → Baochip1xSiliconWrapIn.interp) →
         (Fin k → Baochip1xState.interp × ChipRams18 × Bao1xBusEnvState × BitVec 2319) →
         (Baochip1xState.interp × ChipRams18 × Bao1xBusEnvState) → Prop)
    (hQuartz :
      ∀ (q0 : Baochip1xState.interp) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
        (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState),
        Bao1xCleanPinSchedule inputs k → QuartzChipClosedRun q0 inputs ramTrace envTrace k →
        let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
        P inputs (fun t => (qBaochip1xSiliconWrap.stateAt q0 effIn t.val, ramTrace t.val,
            envTrace t.val, projSiliconOut (qBaochip1xSiliconWrap.outAt q0 effIn t.val)))
          (qBaochip1xSiliconWrap.stateAt q0 effIn k, ramTrace k, envTrace k)) :
    ∀ (a0 : BitVec Baochip1xState.size) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
      (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState),
      Bao1xCleanPinSchedule inputs k →
      SiliconChipClosedRun siliconStep a0 inputs ramTrace envTrace k →
      let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      P inputs (fun t => (unpackSiliconState hBij invBit
        (siliconStateAt siliconStep a0 effIn t.val),
          ramTrace t.val, envTrace t.val, siliconOutAt siliconStep a0 effIn t.val))
        (unpackSiliconState hBij invBit (siliconStateAt siliconStep a0 effIn k),
         ramTrace k, envTrace k) := by
  intro a0 inputs ramTrace envTrace hSched hSiRun
  let q0 := unpackSiliconState hBij invBit a0
  obtain ⟨hIff, hSt, hOut, _⟩ := siliconChipClosedRun_iff_quartz hStep
    (statesRelated_unpackSiliconState hBij invBit a0) inputs ramTrace envTrace k
    (fun t ht => (hSched t ht).1)
  have hP := hQuartz q0 inputs ramTrace envTrace hSched (hIff.mp hSiRun)
  let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
  have hStepEq :
      (fun t : Fin k => (qBaochip1xSiliconWrap.stateAt q0 effIn t.val, ramTrace t.val,
        envTrace t.val, projSiliconOut (qBaochip1xSiliconWrap.outAt q0 effIn t.val))) =
      (fun t : Fin k => (unpackSiliconState hBij invBit (siliconStateAt siliconStep a0 effIn t.val),
        ramTrace t.val, envTrace t.val, siliconOutAt siliconStep a0 effIn t.val)) := by
    funext t
    exact Prod.ext (unpack_unapplyRMap_of_statesRelated hBij invBit
      (hSt t.val (Nat.le_of_lt t.isLt))).symm (Prod.ext rfl (Prod.ext rfl (hOut t.val t.isLt)))
  have hFinalEq :
      (qBaochip1xSiliconWrap.stateAt q0 effIn k, ramTrace k, envTrace k) =
      (unpackSiliconState hBij invBit (siliconStateAt siliconStep a0 effIn k),
       ramTrace k, envTrace k) :=
    Prod.ext (unpack_unapplyRMap_of_statesRelated hBij invBit (hSt k (Nat.le_refl k))).symm rfl
  dsimp only at hP ⊢; rw [hStepEq, hFinalEq] at hP; exact hP

/-- **Universal Silicon-to-Quartz Closed-Run Transfer** needing ONLY `(hBij, hStep)`. -/
theorem siliconChip_transfer_closedRun
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool := fun _ => false)
    (hStep : SiliconStepEquiv siliconStep rmap invBit) {k : Nat}
    (P : (Fin k → Baochip1xState.interp × ChipRams18 × Bao1xBusEnvState × BitVec 2319) →
         (Baochip1xState.interp × ChipRams18 × Bao1xBusEnvState) → Prop)
    (hQuartz :
      ∀ (q0 : Baochip1xState.interp) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
        (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState),
        Bao1xCleanPinSchedule inputs k → QuartzChipClosedRun q0 inputs ramTrace envTrace k →
        let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
        P (fun t => (qBaochip1xSiliconWrap.stateAt q0 effIn t.val, ramTrace t.val,
            envTrace t.val, projSiliconOut (qBaochip1xSiliconWrap.outAt q0 effIn t.val)))
          (qBaochip1xSiliconWrap.stateAt q0 effIn k, ramTrace k, envTrace k)) :
    ∀ (a0 : BitVec Baochip1xState.size) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
      (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState),
      Bao1xCleanPinSchedule inputs k →
      SiliconChipClosedRun siliconStep a0 inputs ramTrace envTrace k →
      let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      P (fun t => (unpackSiliconState hBij invBit (siliconStateAt siliconStep a0 effIn t.val),
          ramTrace t.val, envTrace t.val, siliconOutAt siliconStep a0 effIn t.val))
        (unpackSiliconState hBij invBit (siliconStateAt siliconStep a0 effIn k),
         ramTrace k, envTrace k) :=
  siliconChip_transfer_closedRun_inputDep hBij invBit hStep (fun _ => P) hQuartz

/-- Construct a `ChipRams18` whose `18` `rdReg` values match the cut-SRAM `qa` pins of `wInp`. -/
private def rams18OfWrapIn (wInp : Baochip1xSiliconWrapIn.interp) : ChipRams18 :=
  { cache :=
    { icacheBanks := fun w =>
        { mem := fun _ => 0#64, rdReg := qvec4Get qget(wInp.func.cacheSramExt.icBankQa) w }
    , icacheTags  := fun w =>
        { mem := fun _ => 0#22, rdReg := qvec4Get qget(wInp.func.cacheSramExt.icTagQa) w }
    , dcacheTags  := fun w =>
        { mem := fun _ => 0#22, rdReg := qvec4Get qget(wInp.func.cacheSramExt.dcTagQa) w }
    , dcacheData  := fun w =>
        { mem := fun _ => 0#32, rdReg := qvec4Get qget(wInp.func.cacheSramExt.dcDataQa) w } }
  , mbox := fun c => match c with
      | ⟨0, _⟩ => { mem := fun _ => 0#32, rdReg := qget(wInp.func.mboxSramExt.bbOutQa0) }
      | ⟨1, _⟩ => { mem := fun _ => 0#32, rdReg := qget(wInp.func.mboxSramExt.bbOutQa1) } }

private theorem feedChipRams18_rams18OfWrapIn (wInp : Baochip1xSiliconWrapIn.interp) :
    feedChipRams18 (rams18OfWrapIn wInp) wInp = wInp := by
  rcases wInp with ⟨ticks, testSe, ⟨rst, jtagTrstN, jtag, ibusRsp, ibusMon, pAxiRsp,
    m2WrIn, m2RdIn, irqBanks, extMbox, defaultUser, defaultMm, trimmingReset,
    ⟨aclk, trm, cBist, cAtpg, rB, rIT, rDT, rDD, qB, qIT, qDT, qDD, ⟨⟩⟩,
    ⟨mAclk, mTrm, mBist, mAtpg, rc, rcb, rb0, rb1, qa0, qa1, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩⟩
  match qB, qIT, qDT, qDD with
  | .cons _ (.cons _ (.cons _ (.cons _ .nil))), .cons _ (.cons _ (.cons _ (.cons _ .nil))),
    .cons _ (.cons _ (.cons _ (.cons _ .nil))), .cons _ (.cons _ (.cons _ (.cons _ .nil))) => rfl

/-- Recover `SiliconStepEquiv` from `Baochip1xSiliconCorrectness.multiClockChip18Equiv`. -/
theorem siliconStepEquiv_of_cert {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit) :
    SiliconStepEquiv siliconStep rmap invBit := by
  intro q a wInp hPins hRel
  let hBij := Classical.choice hCert.bijection.2.2
  let rams0 := rams18OfWrapIn wInp
  obtain ⟨q0, hRel0, hEq⟩ := hCert.multiClockChip18Equiv a rams0
  have hqEq : q0 = q :=
    (unpackSiliconState_of_statesRelated hBij invBit hRel0).symm.trans
      (unpackSiliconState_of_statesRelated hBij invBit hRel)
  subst hqEq
  obtain ⟨_, hSt, hOut⟩ := hEq (fun _ => wInp) (fun _ => rams0) 1 rfl (fun _ _ => hPins)
  have h1 := hSt 1 (Nat.le_refl 1); have h0 := hOut 0 (Nat.zero_lt_one)
  dsimp only [QSeqModule.stateAt, QSeqModule.outAt, siliconStateAt, siliconOutAt] at h1 h0
  rw [feedChipRams18_rams18OfWrapIn wInp] at h1 h0; exact ⟨h1, h0⟩

/-- 1-line certificate corollary instantiating `siliconChip_transfer_closedRun` from `hCert`. -/
theorem siliconChip_transfer_of_cert {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit) {k : Nat}
    (P : (Fin k → Baochip1xState.interp × ChipRams18 × Bao1xBusEnvState × BitVec 2319) →
         (Baochip1xState.interp × ChipRams18 × Bao1xBusEnvState) → Prop)
    (hQuartz :
      ∀ (q0 : Baochip1xState.interp) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
        (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState),
        Bao1xCleanPinSchedule inputs k → QuartzChipClosedRun q0 inputs ramTrace envTrace k →
        let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
        P (fun t => (qBaochip1xSiliconWrap.stateAt q0 effIn t.val, ramTrace t.val,
            envTrace t.val, projSiliconOut (qBaochip1xSiliconWrap.outAt q0 effIn t.val)))
          (qBaochip1xSiliconWrap.stateAt q0 effIn k, ramTrace k, envTrace k)) :
    ∀ (a0 : BitVec Baochip1xState.size) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
      (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState),
      Bao1xCleanPinSchedule inputs k →
      SiliconChipClosedRun siliconStep a0 inputs ramTrace envTrace k →
      let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      let hBij := Classical.choice hCert.bijection.2.2
      P (fun t => (unpackSiliconState hBij invBit (siliconStateAt siliconStep a0 effIn t.val),
          ramTrace t.val, envTrace t.val, siliconOutAt siliconStep a0 effIn t.val))
        (unpackSiliconState hBij invBit (siliconStateAt siliconStep a0 effIn k),
         ramTrace k, envTrace k) :=
  siliconChip_transfer_closedRun (Classical.choice hCert.bijection.2.2) invBit
    (siliconStepEquiv_of_cert hCert) P hQuartz

/-! ## 3. Exact `AxiFabric` & `CramAxiSoc` M2 Invariants and Pipeline Latency Proofs -/

@[expose] def qvecHead {α : Type} {n : Nat} : QVec α (n + 1) → α | .cons a _ => a
@[expose] def qvecTail {α : Type} {n : Nat} : QVec α (n + 1) → QVec α n | .cons _ tl => tl
@[simp] private theorem qvecHead_cons {α : Type} {n : Nat} (a : α) (tl : QVec α n) :
    qvecHead (QVec.cons a tl) = a := rfl
@[simp] private theorem qvecTail_cons {α : Type} {n : Nat} (a : α) (tl : QVec α n) :
    qvecTail (QVec.cons a tl) = tl := rfl

/-- Exact indexing into a length-2 `QVec` (`AxiThreadTrack2.threads`). -/
@[expose] def qvec2Get {α : Type} (v : QVec α 2) (i : Fin 2) : α :=
  match i.val with | 0 => qvecHead v | _ => qvecHead (qvecTail v)

/-- Exact indexing into a length-3 `QVec` (`3` crossbar master ports `m0, m1, m2`). -/
@[expose] def qvec3Get {α : Type} (v : QVec α 3) (i : Fin 3) : α :=
  match i.val with
  | 0 => qvecHead v
  | 1 => qvecHead (qvecTail v)
  | _ => qvecHead (qvecTail (qvecTail v))

/-- Quiescent idle invariant for an `AxiAxilAdapter` (`adapter0` M0 or `adapter1` M1). -/
@[expose] def AdapterIdleInv (ad : AxiAxilAdapterState.qtype.interp) : Prop :=
  qget(ad.rd.state) = 0#1 ∧ qget(ad.rd.sR.rvalid) = 0#1 ∧ qget(ad.rd.mAr.valid) = 0#1 ∧
  qget(ad.wr.state) = AdapterWrFsm.idle.toQ ∧ qget(ad.wr.sOut.bvalid) = 0#1 ∧
  qget(ad.wr.mAw.valid) = 0#1 ∧ qget(ad.wr.mW.valid) = 0#1

/-- Exact idle invariant for the `259`-FF Read crossbar (`CrossbarRdState`). -/
@[expose] def CrossbarRdM2IdleInv (rd : CrossbarRdState.qtype.interp) : Prop :=
  qget(rd.addr.ctrl.state) = 0#1 ∧ qget(rd.addr.ctrl.sAready) = 0#1 ∧
  qget(rd.addr.ctrl.mAvalid) = 0#1 ∧ qget(rd.addr.ctrl.mDecerr) = 0#1 ∧
  qget(rd.addr.ctrl.mRcValid) = 0#1 ∧ qget(rd.addr.track.transCount) = 0#5 ∧
  qget((qvec2Get qget(rd.addr.track.threads) ⟨0, by decide⟩) .count) = 0#5 ∧
  qget((qvec2Get qget(rd.addr.track.threads) ⟨1, by decide⟩) .count) = 0#5 ∧
  qget(rd.rArb.grant) = 0#4 ∧ qget(rd.rArb.grantValid) = 0#1 ∧ qget(rd.decerr.rvalid) = 0#1 ∧
  ∀ k : Fin 3, let m := qvec3Get qget(rd.masters) k
    qget(m.tc) = 0#3 ∧ qget(m.arb.grant) = 0#1 ∧ qget(m.arb.grantValid) = 0#1 ∧
    qget(m.ar.mValid) = 0#1

/-- Exact idle invariant for the `495`-FF Write crossbar (`CrossbarWrState`). -/
@[expose] def CrossbarWrM2IdleInv (wr : CrossbarWrState.qtype.interp) : Prop :=
  qget(wr.addr.ctrl.state) = 0#1 ∧ qget(wr.addr.ctrl.sAready) = 0#1 ∧
  qget(wr.addr.ctrl.mAvalid) = 0#1 ∧ qget(wr.addr.ctrl.mDecerr) = 0#1 ∧
  qget(wr.addr.ctrl.mRcValid) = 0#1 ∧ qget(wr.addr.track.transCount) = 0#5 ∧
  qget((qvec2Get qget(wr.addr.track.threads) ⟨0, by decide⟩) .count) = 0#5 ∧
  qget((qvec2Get qget(wr.addr.track.threads) ⟨1, by decide⟩) .count) = 0#5 ∧
  qget(wr.mWcValid) = 0#1 ∧ qget(wr.bArb.grant) = 0#4 ∧ qget(wr.bArb.grantValid) = 0#1 ∧
  qget(wr.s0.wDrop) = 0#1 ∧ qget(wr.s0.wSelectValid) = 0#1 ∧ qget(wr.s0.decerrBvalid) = 0#1 ∧
  ∀ k : Fin 3, let m := qvec3Get qget(wr.masters) k
    qget(m.own.transCount) = 0#3 ∧ qget(m.own.wSelectNew) = 1#1 ∧
    qget(m.own.wSelectValid) = 0#1 ∧ qget(m.arb.grant) = 0#1 ∧ qget(m.arb.grantValid) = 0#1 ∧
    qget(m.aw.mValid) = 0#1 ∧ qget(m.w.main.valid) = 0#1 ∧ qget(m.w.temp.valid) = 0#1

/-- Combined idle invariant across all `754` FFs of `qAxiCrossbar`. -/
@[expose] def CrossbarM2IdleInv (cb : CrossbarState.qtype.interp) : Prop :=
  CrossbarRdM2IdleInv qget(cb.rd) ∧ CrossbarWrM2IdleInv qget(cb.wr)

/-- Whole-SoC fabric idle invariant (`1,250` FFs = `754` crossbar + `2 × 248` M0/M1 adapters). -/
@[expose] def CramAxiSocM2IdleInv (soc : CramAxiSocState.interp) : Prop :=
  CrossbarM2IdleInv qget(soc.crossbar) ∧
  AdapterIdleInv qget(soc.adapter0) ∧ AdapterIdleInv qget(soc.adapter1)

/-! ### 3A. Reset Establishment & Adapter Quiescence -/

private theorem adapterIdleInv_of_syncReset (st : AxiAxilAdapterState.qtype.interp)
    (inp : AxiAxilAdapterIn.qtype.interp) (hRst : qget(inp.rst) = 1#1) :
    AdapterIdleInv (qAxiAxilAdapter.stepFn st inp).1 := by
  have h := adapter_reset_establishes st inp hRst
  exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1,
    by rw [h.1]; rfl, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩

/-- `qAxiAxilAdapter.stepFn` preserves `AdapterIdleInv` whenever slave request valids are `0`. -/
theorem adapterIdleInv_preserved (ad : AxiAxilAdapterState.qtype.interp)
    (inp : AxiAxilAdapterIn.qtype.interp) (hIdle : AdapterIdleInv ad)
    (hNoAr : qget(inp.sAr.valid) = 0#1) (hNoAw : qget(inp.sAw.valid) = 0#1)
    (hNoW : qget(inp.sW.valid) = 0#1) :
    AdapterIdleInv (qAxiAxilAdapter.stepFn ad inp).1 := by
  rcases ad with ⟨⟨rSt, rId, rAddr, rB, rSz, rArr, ⟨rRid, rData, rResp, rLast, rVal, ⟨⟩⟩,
                   ⟨rMAddr, rMProt, rMVal, ⟨⟩⟩, rMRr, ⟨⟩⟩,
                  ⟨wSt, wId, wAddr, wB, wSz, wAct, wFirst, ⟨wAwr, wWr, wBid, wBresp, wBval, ⟨⟩⟩,
                   ⟨wMAwAddr, wMAwProt, wMAwVal, ⟨⟩⟩, ⟨wMWData, wMWStrb, wMWVal, ⟨⟩⟩, wMBr, ⟨⟩⟩, ⟨⟩⟩
  rcases inp with ⟨rst, ⟨awId, awAddr, awLen, awSz, awB, awL, awC, awP, awVal, ⟨⟩⟩,
                   ⟨wData, wStrb, wLast, wVal, ⟨⟩⟩, sBr,
                   ⟨arId, arAddr, arLen, arSz, arB, arL, arC, arP, arVal, ⟨⟩⟩, sRr,
                   mAwr, mWr, ⟨mbR, mbV, ⟨⟩⟩, mArr, ⟨mrD, mrR, mrV, ⟨⟩⟩, ⟨⟩⟩
  rcases hIdle with ⟨hrSt, hrVal, hrMVal, hwSt, hwBval, hwMAwVal, hwMWVal⟩
  dsimp only [QPath.get, QType.structGetAt] at hrSt hrVal hrMVal hwSt hwBval hwMAwVal hwMWVal
  dsimp only [QPath.get, QType.structGetAt] at hNoAr hNoAw hNoW
  subst hrSt; subst hrVal; subst hrMVal; subst hwSt; subst hwBval; subst hwMAwVal; subst hwMWVal
  subst hNoAr; subst hNoAw; subst hNoW
  rcases bv1_cases rst with rfl | rfl
  · dsimp only [AdapterIdleInv, QSeqModule.stepFn, qAxiAxilAdapter, mkSeq, stepAdapterRd,
      stepAdapterWr, qResetIf, AdapterRdState.qtype, AdapterWrState.qtype,
      AxiAxilAdapterState.qtype, AxiAxilAdapterIn.qtype, AxiWrSlaveOut.qtype,
      AxiRNoUserChan.qtype, AxiLiteAddr.qtype, AxiLiteW.qtype, AxiAdapterAddrChan.qtype,
      AxiAdapterWChan.qtype, AxiLiteB.qtype, AxiLiteR.qtype, AdapterRdFsm.idle,
      AdapterRdFsm.burst, AdapterRdFsm.toQ, AdapterWrFsm.idle,
      AdapterWrFsm.data, AdapterWrFsm.resp, AdapterWrFsm.reserved2, AdapterWrFsm.toQ,
      QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
      QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct]
    have h01b : ((0#1 : BitVec 1) == 1#1) = false := by decide
    have hIR : ((0#2 : BitVec 2) == 3#2) = false := by decide
    simp only [quartz_simp, h01b, hIR, beq_self_eq_true, ↓reduceIte]; trivial
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Synchronous reset (`rst = 1#1`) establishes `CrossbarM2IdleInv` from ANY `754`-FF state. -/
theorem crossbarM2IdleInv_of_syncReset (st : CrossbarState.qtype.interp)
    (inp : CrossbarIn.qtype.interp) (hRst : qget(inp.rst) = 1#1) :
    CrossbarM2IdleInv (qAxiCrossbar.stepFn st inp).1 := by
  have h := crossbar_sync_reset_establishes st inp hRst
  rcases hEq : (qAxiCrossbar.stepFn st inp).1 with ⟨rd', ⟨wa', mwc', barb', s0', wms', ⟨⟩⟩, ⟨⟩⟩
  simp only [hEq] at h
  obtain ⟨hRd, hWAddr, hWMwc, hWBarb, hWS0, hWMs⟩ := h
  subst hRd; subst hWAddr; subst hWMwc; subst hWBarb; subst hWS0
  match wms' with
  | .cons _ (.cons _ (.cons _ .nil)) =>
    rcases hWMs with ⟨h0, h1, h2⟩
    subst h0; subst h1; subst h2
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun ⟨i, hi⟩ => ?_⟩,
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              fun ⟨i, hi⟩ => ?_⟩⟩
    · match i, hi with | 0, _ | 1, _ | 2, _ => exact ⟨rfl, rfl, rfl, rfl⟩
    · match i, hi with | 0, _ | 1, _ | 2, _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 3B. Direct `qAxiCrossbar` Channel Splitting & Exact Arbiter/Slice Lemmas -/

@[expose]
def priEnc4Eval (x : BitVec 4) : PriEnc4Res.interp :=
  (priEnc4Body (var := QType.interp) (fn := QType.interpFn) (.var x)).interp

@[expose]
def arb4Eval (arg : Arbiter4State.qtype.interp × Arbiter4StepIn.qtype.interp) :
    Arbiter4State.qtype.interp :=
  (stepArbiter4 (var := QType.interp) (fn := QType.interpFn) priEnc4Eval (.var arg)).interp

@[expose]
def rdMasterEval (arg : CrossbarRdMasterState.qtype.interp × RdMasterStepIn.qtype.interp) :
    CrossbarRdMasterState.qtype.interp × RdMasterStepOut.qtype.interp :=
  (stepCrossbarRdMaster (var := QType.interp) (fn := QType.interpFn) (.var arg)).interp

@[expose]
def wrMasterEval (arg : CrossbarWrMasterState.qtype.interp × WrMasterStepIn.qtype.interp) :
    CrossbarWrMasterState.qtype.interp × WrMasterStepOut.qtype.interp :=
  (stepCrossbarWrMaster (var := QType.interp) (fn := QType.interpFn) (.var arg)).interp

/-- Denotational step of the Read channel inside `qAxiCrossbar`. -/
@[expose] def stepCrossbarRdFn (rd : CrossbarRdState.qtype.interp) (rst : BitVec 1)
    (sAr : AxiSlaveAddrChan.qtype.interp) (sRready : BitVec 1)
    (mRd : AxiMasterRdInArray3.qtype.interp) :
    CrossbarRdState.qtype.interp × CrossbarRdOut.qtype.interp :=
  (stepCrossbarRd (var := QType.interp) (fn := QType.interpFn)
    arb4Eval rdMasterEval (.var rst) (.var sAr) (.var sRready) (.var mRd) (.var rd)).interp

/-- Denotational step of the Write channel inside `qAxiCrossbar`. -/
@[expose] def stepCrossbarWrFn (wr : CrossbarWrState.qtype.interp) (rst : BitVec 1)
    (sAw : AxiSlaveAddrChan.qtype.interp) (sW : AxiWChan.qtype.interp) (sBready : BitVec 1)
    (mWr : AxiMasterWrInArray3.qtype.interp) :
    CrossbarWrState.qtype.interp × CrossbarWrOut.qtype.interp :=
  (stepCrossbarWr (var := QType.interp) (fn := QType.interpFn) arb4Eval wrMasterEval
    (.var rst) (.var sAw) (.var sW) (.var sBready) (.var mWr) (.var wr)).interp

/-- Denotational step of the shared 2-thread crossbar address router. -/
@[expose] def addrRouterEval (rst sAid : BitVec 1) (top4 : BitVec 4)
    (sAvalid mAready extraHold mRcReady sCplId sCplValid : BitVec 1)
    (st : CrossbarAddrRouterState.qtype.interp) :
    CrossbarAddrRouterState.qtype.interp × BitVec 1 :=
  (stepCrossbarAddrRouter (var := QType.interp) (fn := QType.interpFn)
    (.var rst) (.var sAid) (.var top4) (.var sAvalid) (.var mAready)
    (.var extraHold) (.var mRcReady) (.var sCplId) (.var sCplValid) (.var st)).interp

private theorem stepCrossbarAddrRouter_interp
    (eRst eAid : QExpr QType.interp QType.interpFn .bool)
    (eTop4 : QExpr QType.interp QType.interpFn (.bits 4))
    (eAval eMrdy eHold eRcRdy eCplId eCplV : QExpr QType.interp QType.interpFn .bool)
    (eSt : QExpr QType.interp QType.interpFn CrossbarAddrRouterState.qtype) :
    (stepCrossbarAddrRouter (var := QType.interp) (fn := QType.interpFn)
      eRst eAid eTop4 eAval eMrdy eHold eRcRdy eCplId eCplV eSt).interp =
      addrRouterEval eRst.interp eAid.interp eTop4.interp eAval.interp eMrdy.interp
        eHold.interp eRcRdy.interp eCplId.interp eCplV.interp eSt.interp := by
  dsimp only [addrRouterEval, stepCrossbarAddrRouter, qResetIf, qStepUpDown,
    decodeCrossbarAperture, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp]; rfl

private theorem stepCrossbarRd_interp (eRst : QExpr QType.interp QType.interpFn .bool)
    (eSAr : QExpr QType.interp QType.interpFn AxiSlaveAddrChan.qtype)
    (eSRr : QExpr QType.interp QType.interpFn .bool)
    (eMRd : QExpr QType.interp QType.interpFn AxiMasterRdInArray3.qtype)
    (eRd : QExpr QType.interp QType.interpFn CrossbarRdState.qtype) :
    (stepCrossbarRd (var := QType.interp) (fn := QType.interpFn)
      arb4Eval rdMasterEval eRst eSAr eSRr eMRd eRd).interp =
      stepCrossbarRdFn eRd.interp eRst.interp eSAr.interp eSRr.interp eMRd.interp := by
  dsimp only [stepCrossbarRdFn]; generalize arb4Eval = fA; generalize rdMasterEval = fM
  dsimp only [stepCrossbarRd, stepCrossbarRespArb4, stepMasterFanout3,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp]
  rw [stepCrossbarAddrRouter_interp, stepCrossbarAddrRouter_interp]; rfl

private theorem stepCrossbarWr_interp (eRst : QExpr QType.interp QType.interpFn .bool)
    (eSAw : QExpr QType.interp QType.interpFn AxiSlaveAddrChan.qtype)
    (eSW : QExpr QType.interp QType.interpFn AxiWChan.qtype)
    (eSBr : QExpr QType.interp QType.interpFn .bool)
    (eMWr : QExpr QType.interp QType.interpFn AxiMasterWrInArray3.qtype)
    (eWr : QExpr QType.interp QType.interpFn CrossbarWrState.qtype) :
    (stepCrossbarWr (var := QType.interp) (fn := QType.interpFn)
      arb4Eval wrMasterEval eRst eSAw eSW eSBr eMWr eWr).interp =
      stepCrossbarWrFn eWr.interp eRst.interp eSAw.interp eSW.interp eSBr.interp eMWr.interp := by
  dsimp only [stepCrossbarWrFn]; generalize arb4Eval = fA; generalize wrMasterEval = fM
  dsimp only [stepCrossbarWr, stepCrossbarRespArb4, stepMasterFanout3,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp]
  rw [stepCrossbarAddrRouter_interp, stepCrossbarAddrRouter_interp]; rfl

/-- `qAxiCrossbar.stepFn` splits orthogonally into `stepCrossbarRdFn` and `stepCrossbarWrFn`. -/
theorem qAxiCrossbar_stepFn_split (cb : CrossbarState.qtype.interp)
    (inp : CrossbarIn.qtype.interp) :
    let res := qAxiCrossbar.stepFn cb inp
    let rdRes := stepCrossbarRdFn qget(cb.rd) qget(inp.rst) qget(inp.sAr) qget(inp.sRready)
      qget(inp.mRd)
    let wrRes := stepCrossbarWrFn qget(cb.wr) qget(inp.rst) qget(inp.sAw) qget(inp.sW)
      qget(inp.sBready) qget(inp.mWr)
    qget(res.1 .rd) = rdRes.1 ∧ qget(res.1 .wr) = wrRes.1 ∧
    qget(res.2 .sArready) = qget(rdRes.2 .sArready) ∧ qget(res.2 .sR) = qget(rdRes.2 .sR) ∧
    qget(res.2 .mAr) = qget(rdRes.2 .mAr) ∧ qget(res.2 .mRready) = qget(rdRes.2 .mRready) ∧
    qget(res.2 .sAwready) = qget(wrRes.2 .sAwready) ∧
    qget(res.2 .sWready) = qget(wrRes.2 .sWready) ∧ qget(res.2 .sB) = qget(wrRes.2 .sB) ∧
    qget(res.2 .mAw) = qget(wrRes.2 .mAw) ∧ qget(res.2 .mWb) = qget(wrRes.2 .mWb) := by
  rcases cb with ⟨rd, wr, ⟨⟩⟩
  rcases inp with ⟨rst, sAw, sW, sBr, sAr, sRr, mWr, mRd, ⟨⟩⟩
  have hPair :
      qAxiCrossbar.stepFn (rd, wr, ()) (rst, sAw, sW, sBr, sAr, sRr, mWr, mRd, ()) =
        (let rdRes := stepCrossbarRdFn rd rst sAr sRr mRd
         let wrRes := stepCrossbarWrFn wr rst sAw sW sBr mWr
         ((rdRes.1, wrRes.1, ()),
          (qget(wrRes.2 .sAwready), qget(wrRes.2 .sWready), qget(wrRes.2 .sB),
           qget(rdRes.2 .sArready), qget(rdRes.2 .sR), qget(wrRes.2 .mAw), qget(wrRes.2 .mWb),
           qget(rdRes.2 .mAr), qget(rdRes.2 .mRready), ()))) := by
    dsimp only [QSeqModule.stepFn, qAxiCrossbar, mkSeq, QFns.interp, QEExpr.interp, QExpr.interp]
    have hArb : (fun a => (stepArbiter4 (var := QType.interp) (fn := QType.interpFn)
        (fun x => (priEnc4Body (.var x)).interp) (.var a)).interp) = arb4Eval := rfl
    have hRdM : (fun m => (stepCrossbarRdMaster (var := QType.interp) (fn := QType.interpFn)
        (.var m)).interp) = rdMasterEval := rfl
    have hWrM : (fun m => (stepCrossbarWrMaster (var := QType.interp) (fn := QType.interpFn)
        (.var m)).interp) = wrMasterEval := rfl
    rw [hArb, hRdM, hWrM, stepCrossbarRd_interp, stepCrossbarWr_interp]
    dsimp only [QExpr.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct, CrossbarState.qtype, CrossbarOut.qtype,
      CrossbarIn.qtype, CrossbarRdOut.qtype, CrossbarWrOut.qtype]; rfl
  dsimp only [QPath.get, QType.structGetAt]; rw [hPair]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

@[expose]
def qv3 {α : Type} (a b c : α) : QVec α 3 := QVec.cons a (QVec.cons b (QVec.cons c QVec.nil))
@[expose] def mkArb4 (gr : BitVec 4) (gv : BitVec 1) (ge : BitVec 2) (mk : BitVec 3) :
    Arbiter4State.qtype.interp := (gr, gv, ge, mk, ())
@[expose] def mkArb4In (rst : BitVec 1) (req ack : BitVec 4) : Arbiter4StepIn.qtype.interp :=
  (rst, req, ack, ())
@[expose] def mkRdM (tc : BitVec 3) (g gv ge : BitVec 1) (pay : AxiAddrPayload.qtype.interp)
    (mv sr : BitVec 1) : CrossbarRdMasterState.qtype.interp :=
  (tc, (g, gv, ge, ()), (pay, mv, sr, ()), ())
@[expose] def mkRdIn (rst : BitVec 1) (sAr : AxiSlaveAddrChan.qtype.interp)
    (iAv iRr mArr mRl mRv : BitVec 1) : RdMasterStepIn.qtype.interp :=
  (rst, sAr, iAv, iRr, mArr, mRl, mRv, ())
@[expose] def mkWrM (tc : BitVec 3) (wsn ws wsv g gv ge : BitVec 1)
    (awPay : AxiAddrPayload.qtype.interp) (awMv awSr : BitVec 1)
    (wMp : AxiWPayload.qtype.interp) (wMv wSr : BitVec 1) (wTp : AxiWPayload.qtype.interp)
    (wTv : BitVec 1) : CrossbarWrMasterState.qtype.interp :=
  ((tc, wsn, ws, wsv, ()), (g, gv, ge, ()), (awPay, awMv, awSr, ()),
   ((wMp, wMv, ()), wSr, (wTp, wTv, ()), ()), ())
@[expose] def mkWrIn (rst : BitVec 1) (sAw : AxiSlaveAddrChan.qtype.interp)
    (sWpay : AxiWPayload.qtype.interp) (iAwv iWv iBr mAwr mWr mBv : BitVec 1) :
    WrMasterStepIn.qtype.interp := (rst, sAw, sWpay, iAwv, iWv, iBr, mAwr, mWr, mBv, ())
@[expose] def mkAddrSt (st sa ma : BitVec 1) (ms : AxiAperture.qtype.interp) (dec rc : BitVec 1)
    (tc : BitVec 5) (t0id : BitVec 1) (t0m : AxiAperture.qtype.interp) (t0c : BitVec 5)
    (t1id : BitVec 1) (t1m : AxiAperture.qtype.interp) (t1c : BitVec 5) :
    CrossbarAddrRouterState.qtype.interp :=
  ((st, sa, ma, ms, dec, rc, ()),
   (tc, QVec.cons (t0id, t0m, t0c, ()) (QVec.cons (t1id, t1m, t1c, ()) QVec.nil), ()), ())
@[expose] def mkRdDec (rid rlast rvalid : BitVec 1) (len : BitVec 8) :
    CrossbarRdDecerrState.qtype.interp := (rid, rlast, rvalid, len, ())
@[expose] def mkWrS0 (ws : AxiAperture.qtype.interp) (wd wv bid bv : BitVec 1) :
    CrossbarWrSlaveState.qtype.interp := (ws, wd, wv, bid, bv, ())
@[expose] def mkAddrPay (sAddr : AxiSlaveAddrChan.qtype.interp) (idMux : BitVec 1) :
    AxiAddrPayload.qtype.interp :=
  (idMux, qget(sAddr.addr), qget(sAddr.len), qget(sAddr.size), qget(sAddr.burst),
   qget(sAddr.lock), qget(sAddr.cache), qget(sAddr.prot), qget(sAddr.qos), 0#4, ())
@[expose] def mkRdSt (a : CrossbarAddrRouterState.qtype.interp) (arb : Arbiter4State.qtype.interp)
    (dec : CrossbarRdDecerrState.qtype.interp) (m0 m1 m2 : CrossbarRdMasterState.qtype.interp) :
    CrossbarRdState.qtype.interp := (a, arb, dec, qv3 m0 m1 m2, ())
@[expose] def mkWrSt (a : CrossbarAddrRouterState.qtype.interp) (mwc : BitVec 1)
    (arb : Arbiter4State.qtype.interp) (s0 : CrossbarWrSlaveState.qtype.interp)
    (m0 m1 m2 : CrossbarWrMasterState.qtype.interp) : CrossbarWrState.qtype.interp :=
  (a, mwc, arb, s0, qv3 m0 m1 m2, ())
abbrev pack4Bits (b3 b2 b1 b0 : BitVec 1) : BitVec 4 :=
  BitVec.cast (show 1 + 3 = 4 by decide)
    (b3 ++ BitVec.cast (show 1 + 2 = 3 by decide)
      (b2 ++ BitVec.cast (show 1 + 1 = 2 by decide) (b1 ++ b0)))

private theorem priEnc4Eval_0 : priEnc4Eval 0#4 = (0#1, 0#2, 0#4) := by decide
private theorem priEnc4Eval_4 : priEnc4Eval 4#4 = (1#1, 2#2, 4#4) := by decide

theorem arb4Eval_cases :
    (∀ genc mask ack,
      arb4Eval (mkArb4 0#4 0#1 genc mask, mkArb4In 0#1 0#4 ack) = mkArb4 0#4 0#1 0#2 mask) ∧
    (∀ genc mask ack,
      arb4Eval (mkArb4 0#4 0#1 genc mask, mkArb4In 0#1 0b0100#4 ack) =
        mkArb4 0b0100#4 1#1 AxiAperture.m2.toQ 0b100#3) ∧
    (∀ mask,
      arb4Eval (mkArb4 0b0100#4 1#1 2#2 mask, mkArb4In 0#1 0#4 0b0100#4) =
        mkArb4 0#4 0#1 0#2 mask) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro _ <;> (try intro _ _) <;>
    dsimp only [arb4Eval, mkArb4, mkArb4In, stepArbiter4, qResetIf, qMux4, AxiAperture.m2,
      Arbiter4State.qtype, Arbiter4StepIn.qtype, QExpr.btrue, QExpr.bfalse, QFns.interp,
      QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
  · simp only [BitVec.zero_and, priEnc4Eval_0, quartz_simp, beq_self_eq_true, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte]; rfl
  · rename_i mask _
    rcases bv3_cases mask with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [BitVec.zero_and, priEnc4Eval_4, quartz_simp] <;>
      (try rw [show (4#4 &&& BitVec.cast _ (0#3 ++ 0#1)) = 0#4 by decide, priEnc4Eval_0]) <;>
      (try rw [show (4#4 &&& BitVec.cast _ (1#3 ++ 0#1)) = 0#4 by decide, priEnc4Eval_0]) <;>
      (try rw [show (4#4 &&& BitVec.cast _ (2#3 ++ 0#1)) = 4#4 by decide, priEnc4Eval_4]) <;>
      (try rw [show (4#4 &&& BitVec.cast _ (3#3 ++ 0#1)) = 4#4 by decide, priEnc4Eval_4]) <;>
      (try rw [show (4#4 &&& BitVec.cast _ (4#3 ++ 0#1)) = 0#4 by decide, priEnc4Eval_0]) <;>
      (try rw [show (4#4 &&& BitVec.cast _ (5#3 ++ 0#1)) = 0#4 by decide, priEnc4Eval_0]) <;>
      (try rw [show (4#4 &&& BitVec.cast _ (6#3 ++ 0#1)) = 4#4 by decide, priEnc4Eval_4]) <;>
      (try rw [show (4#4 &&& BitVec.cast _ (7#3 ++ 0#1)) = 4#4 by decide, priEnc4Eval_4]) <;>
      simp only [quartz_simp] <;> rfl
  · rw [show (4#4 &&& 4#4) = 4#4 by decide]
    simp only [priEnc4Eval_0, quartz_simp, bne_self_eq_false, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte]; rfl

/-! ### 3C. Direct M2 Response Forwarding on Live `qAxiCrossbar` -/

/-- Direct M2 read-response forwarding when `rd.rArb` has granted M2. -/
theorem qAxiCrossbar_rd_m2_rResp_forward (rd : CrossbarRdState.qtype.interp) (rst : BitVec 1)
    (sAr : AxiSlaveAddrChan.qtype.interp) (sRready : BitVec 1)
    (mRd : AxiMasterRdInArray3.qtype.interp) (hGv : qget(rd.rArb.grantValid) = 1#1)
    (hGe : qget(rd.rArb.grantEncoded) = AxiAperture.m2.toQ) :
    let _out := (stepCrossbarRdFn rd rst sAr sRready mRd).2
    let _p2 := qvec3Get qget(mRd.ports) ⟨2, by decide⟩
    qget(_out.sR.valid) = qget(_p2.rvalid) ∧ qget(_out.sR.data) = qget(_p2.rdata) ∧
    qget(_out.sR.resp) = qget(_p2.rresp) ∧ qget(_out.sR.last) = qget(_p2.rlast) ∧
    qget(_out.sR.id) = qget(_p2.rid) ∧ qvec3Get qget(_out.mRready) ⟨0, by decide⟩ = 0#1 ∧
    qvec3Get qget(_out.mRready) ⟨1, by decide⟩ = 0#1 ∧
    qvec3Get qget(_out.mRready) ⟨2, by decide⟩ = sRready := by
  rcases rd with ⟨addr, ⟨rGr, rGv, rGe, rMk, ⟨⟩⟩, dec, ms, ⟨⟩⟩; rcases mRd with ⟨mp, ⟨⟩⟩
  match mp with
  | .cons p0 (.cons p1 (.cons ⟨ar2, rid2, rd2, rr2, rl2, ru2, rv2, ⟨⟩⟩ .nil)) =>
  dsimp only [QPath.get, QType.structGetAt] at hGv hGe; subst hGv; subst hGe
  dsimp only [stepCrossbarRdFn]; generalize arb4Eval = fArb; generalize rdMasterEval = fRdM
  dsimp only [stepCrossbarRd, stepCrossbarRespArb4, stepMasterFanout3, qMux4, qMux3,
    AxiAperture.m0, AxiAperture.m1, AxiAperture.m2, AxiAperture.decerr, RespArb4Out.qtype,
    CrossbarRdOut.qtype, AxiRChan.qtype, AxiMasterRdInArray3.qtype, AxiMasterRdIn.qtype,
    CrossbarRdState.qtype, Arbiter4State.qtype, CrossbarRdDecerrState.qtype, qvec3Get, qvecHead,
    qvecTail, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get,
    QPath.upd, QType.structGetAt, QType.structUpdAt, QVec.getD, QVec.modify,
    QType.default, QType.defaultStruct]
  rcases bv1_cases rv2 with rfl | rfl <;> rcases bv1_cases sRready with rfl | rfl <;>
    simp only [quartz_simp] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Direct M2 write-response forwarding when `wr.bArb` has granted M2. -/
theorem qAxiCrossbar_wr_m2_bResp_forward (wr : CrossbarWrState.qtype.interp) (rst : BitVec 1)
    (sAw : AxiSlaveAddrChan.qtype.interp) (sW : AxiWChan.qtype.interp) (sBready : BitVec 1)
    (mWr : AxiMasterWrInArray3.qtype.interp) (hGv : qget(wr.bArb.grantValid) = 1#1)
    (hGe : qget(wr.bArb.grantEncoded) = AxiAperture.m2.toQ) :
    let _out := (stepCrossbarWrFn wr rst sAw sW sBready mWr).2
    let _p2 := qvec3Get qget(mWr.ports) ⟨2, by decide⟩
    qget(_out.sB.valid) = qget(_p2.bvalid) ∧ qget(_out.sB.id) = qget(_p2.bid) ∧
    qget(_out.sB.resp) = AxiResp.okay.toQ ∧ qvec3Get qget(_out.mWb.bready) ⟨0, by decide⟩ = 0#1 ∧
    qvec3Get qget(_out.mWb.bready) ⟨1, by decide⟩ = 0#1 ∧
    qvec3Get qget(_out.mWb.bready) ⟨2, by decide⟩ = sBready := by
  rcases wr with ⟨addr, mWc, ⟨bGr, bGv, bGe, bMk, ⟨⟩⟩, s0, ms, ⟨⟩⟩; rcases mWr with ⟨mp, ⟨⟩⟩
  match mp with
  | .cons p0 (.cons p1 (.cons ⟨aw2, wr2, bid2, br2, bu2, bv2, ⟨⟩⟩ .nil)) =>
  dsimp only [QPath.get, QType.structGetAt] at hGv hGe; subst hGv; subst hGe
  dsimp only [stepCrossbarWrFn]; generalize arb4Eval = fArb; generalize wrMasterEval = fWrM
  dsimp only [stepCrossbarWr, stepCrossbarRespArb4, stepMasterFanout3, qMux4, qMux3,
    AxiAperture.m0, AxiAperture.m1, AxiAperture.m2, AxiAperture.decerr, RespArb4Out.qtype,
    CrossbarWrOut.qtype, AxiBChan.qtype, AxiMasterWArray3.qtype, AxiMasterWrInArray3.qtype,
    AxiMasterWrIn.qtype, CrossbarWrState.qtype, Arbiter4State.qtype, CrossbarWrSlaveState.qtype,
    qvec3Get, qvecHead, qvecTail, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
    QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QVec.getD,
    QVec.modify, QType.default, QType.defaultStruct]
  rcases bv1_cases bv2 with rfl | rfl <;> rcases bv1_cases sBready with rfl | rfl <;>
    simp only [quartz_simp] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 3D. Per-Master & Router Step Helpers, Idle Preservation & Exact 6/7-Cycle M2 Round-Trips -/

theorem rdMasterEval_cases :
    (∀ ge sr mArr mRl mRv pay sAr,
      rdMasterEval (mkRdM 0#3 0#1 0#1 ge pay 0#1 sr, mkRdIn 0#1 sAr 0#1 0#1 mArr mRl mRv) =
        (mkRdM 0#3 0#1 0#1 0#1
          (if (sr != 0#1) = true then mkAddrPay sAr (BitVec.ofBool (ge == 0#1) &&& qget(sAr.id))
           else pay) 0#1 1#1, (0#1, (pay, 0#1, 0#1, ()), ()))) ∧
    (∀ mArr mRl mRv pay sAr,
      rdMasterEval (mkRdM 0#3 0#1 0#1 0#1 pay 0#1 1#1, mkRdIn 0#1 sAr 1#1 0#1 mArr mRl mRv) =
        (mkRdM 0#3 1#1 1#1 0#1 (mkAddrPay sAr qget(sAr.id)) 0#1 1#1,
         (0#1, (pay, 0#1, 0#1, ()), ()))) ∧
    (∀ mArr mRl mRv pay sAr,
      rdMasterEval (mkRdM 0#3 1#1 1#1 0#1 pay 0#1 1#1, mkRdIn 0#1 sAr 1#1 0#1 mArr mRl mRv) =
        (mkRdM 1#3 0#1 0#1 0#1 (mkAddrPay sAr qget(sAr.id)) 1#1 0#1,
         (1#1, (pay, 0#1, 0#1, ()), ()))) ∧
    (∀ mRl mRv pay sAr,
      rdMasterEval (mkRdM 1#3 0#1 0#1 0#1 pay 1#1 0#1, mkRdIn 0#1 sAr 0#1 0#1 1#1 mRl mRv) =
        (mkRdM 1#3 0#1 0#1 0#1 pay 0#1 1#1, (0#1, (pay, 0#1, 1#1, ()), ()))) ∧
    (∀ mArr mRl mRv pay sAr,
      rdMasterEval (mkRdM 1#3 0#1 0#1 0#1 pay 0#1 1#1, mkRdIn 0#1 sAr 0#1 0#1 mArr mRl mRv) =
        (mkRdM 1#3 0#1 0#1 0#1 (mkAddrPay sAr qget(sAr.id)) 0#1 1#1,
         (0#1, (pay, 0#1, 0#1, ()), ()))) ∧
    (∀ mArr pay sAr,
      rdMasterEval (mkRdM 1#3 0#1 0#1 0#1 pay 0#1 1#1, mkRdIn 0#1 sAr 0#1 1#1 mArr 1#1 1#1) =
        (mkRdM 0#3 0#1 0#1 0#1 (mkAddrPay sAr qget(sAr.id)) 0#1 1#1,
         (0#1, (pay, 0#1, 0#1, ()), ()))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ge sr mArr mRl mRv pay ⟨aId, aAddr, aLen, aSz, aB, aL, aC, aP, aQ, aU, aVal, ⟨⟩⟩
    rcases bv1_cases sr with rfl | rfl <;> rcases bv1_cases mArr with rfl | rfl <;>
      rcases bv1_cases ge with rfl | rfl <;>
      (dsimp only [rdMasterEval, mkRdM, mkRdIn, stepCrossbarRdMaster, stepArbiter1,
        stepAddrSimpleSlice, mkCrossbarAddrPayload, mkAddrPay, qResetIf, qStepUpDown,
        CrossbarRdMasterState.qtype, RdMasterStepIn.qtype, RdMasterStepOut.qtype,
        Arbiter1State.qtype, AxiAddrSliceState.qtype, AxiAddrPayload.qtype, AxiAddrChan.qtype,
        AxiSlaveAddrChan.qtype, QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp,
        QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt,
        QType.structUpdAt, QType.default, QType.defaultStruct]; simp only [quartz_simp]; rfl)
  all_goals
    (repeat intro _); rename_i sAr
    rcases sAr with ⟨aId, aAddr, aLen, aSz, aB, aL, aC, aP, aQ, aU, aVal, ⟨⟩⟩
    dsimp only [rdMasterEval, mkRdM, mkRdIn, stepCrossbarRdMaster, stepArbiter1,
      stepAddrSimpleSlice, mkCrossbarAddrPayload, mkAddrPay, qResetIf, qStepUpDown,
      CrossbarRdMasterState.qtype, RdMasterStepIn.qtype, RdMasterStepOut.qtype,
      Arbiter1State.qtype, AxiAddrSliceState.qtype, AxiAddrPayload.qtype, AxiAddrChan.qtype,
      AxiSlaveAddrChan.qtype, QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp,
      QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct]; simp only [quartz_simp]; rfl

theorem wrMasterEval_cases :
    (∀ ws ge sr wsr mAwr mWr mBv pay mp tp sAw sWpay,
      wrMasterEval (mkWrM 0#3 1#1 ws 0#1 0#1 0#1 ge pay 0#1 sr mp 0#1 wsr tp 0#1,
                    mkWrIn 0#1 sAw sWpay 0#1 0#1 0#1 mAwr mWr mBv) =
        (mkWrM 0#3 1#1 ws 0#1 0#1 0#1 0#1
          (if (sr != 0#1) = true then mkAddrPay sAw (BitVec.ofBool (ge == 0#1) &&& qget(sAw.id))
           else pay) 0#1 1#1
          (if (wsr != 0#1) = true then sWpay else if (mWr != 0#1) = true then tp else mp)
          0#1 1#1 tp 0#1, (0#1, 0#1, (pay, 0#1, 0#1, ()), (mp, 0#1, 0#1, ()), ()))) ∧
    (∀ ws mAwr mWr mBv pay mp tp sAw sWpay,
      wrMasterEval (mkWrM 0#3 1#1 ws 0#1 0#1 0#1 0#1 pay 0#1 1#1 mp 0#1 1#1 tp 0#1,
                    mkWrIn 0#1 sAw sWpay 1#1 0#1 0#1 mAwr mWr mBv) =
        (mkWrM 0#3 1#1 ws 0#1 1#1 1#1 0#1 (mkAddrPay sAw qget(sAw.id)) 0#1 1#1
          sWpay 0#1 1#1 tp 0#1, (0#1, 0#1, (pay, 0#1, 0#1, ()), (mp, 0#1, 0#1, ()), ()))) ∧
    (∀ ws intW mAwr mWr mBv pay mp tp sAw sWpay,
      wrMasterEval (mkWrM 0#3 1#1 ws 0#1 1#1 1#1 0#1 pay 0#1 1#1 mp 0#1 1#1 tp 0#1,
                    mkWrIn 0#1 sAw sWpay 1#1 intW 0#1 mAwr mWr mBv) =
        (mkWrM 1#3 0#1 0#1 1#1 0#1 0#1 0#1 (mkAddrPay sAw qget(sAw.id)) 1#1 0#1
          sWpay 0#1 1#1 tp 0#1, (1#1, 0#1, (pay, 0#1, 0#1, ()), (mp, 0#1, 0#1, ()), ()))) ∧
    (∀ mBv awPay mp tp sAw wData wStrb,
      let wPay : AxiWPayload.qtype.interp := (wData, wStrb, 1#1, ())
      wrMasterEval (mkWrM 1#3 0#1 0#1 1#1 0#1 0#1 0#1 awPay 1#1 0#1 mp 0#1 1#1 tp 0#1,
                    mkWrIn 0#1 sAw wPay 0#1 1#1 0#1 1#1 1#1 mBv) =
        (mkWrM 1#3 1#1 0#1 0#1 0#1 0#1 0#1 awPay 0#1 1#1 wPay 1#1 1#1 tp 0#1,
         (0#1, 1#1, (awPay, 0#1, 1#1, ()), (mp, 0#1, 0#1, ()), ()))) ∧
    (∀ mAwr mBv awPay wPay tp sAw sWpay,
      wrMasterEval (mkWrM 1#3 1#1 0#1 0#1 0#1 0#1 0#1 awPay 0#1 1#1 wPay 1#1 1#1 tp 0#1,
                    mkWrIn 0#1 sAw sWpay 0#1 0#1 0#1 mAwr 1#1 mBv) =
        (mkWrM 1#3 1#1 0#1 0#1 0#1 0#1 0#1 (mkAddrPay sAw qget(sAw.id)) 0#1 1#1
          sWpay 0#1 1#1 tp 0#1, (0#1, 0#1, (awPay, 0#1, 0#1, ()), (wPay, 0#1, 1#1, ()), ()))) ∧
    (∀ mAwr mWr mBv awPay mp tp sAw sWpay,
      wrMasterEval (mkWrM 1#3 1#1 0#1 0#1 0#1 0#1 0#1 awPay 0#1 1#1 mp 0#1 1#1 tp 0#1,
                    mkWrIn 0#1 sAw sWpay 0#1 0#1 0#1 mAwr mWr mBv) =
        (mkWrM 1#3 1#1 0#1 0#1 0#1 0#1 0#1 (mkAddrPay sAw qget(sAw.id)) 0#1 1#1
          sWpay 0#1 1#1 tp 0#1, (0#1, 0#1, (awPay, 0#1, 0#1, ()), (mp, 0#1, 0#1, ()), ()))) ∧
    (∀ mAwr mWr awPay mp tp sAw sWpay,
      wrMasterEval (mkWrM 1#3 1#1 0#1 0#1 0#1 0#1 0#1 awPay 0#1 1#1 mp 0#1 1#1 tp 0#1,
                    mkWrIn 0#1 sAw sWpay 0#1 0#1 1#1 mAwr mWr 1#1) =
        (mkWrM 0#3 1#1 0#1 0#1 0#1 0#1 0#1 (mkAddrPay sAw qget(sAw.id)) 0#1 1#1
          sWpay 0#1 1#1 tp 0#1, (0#1, 0#1, (awPay, 0#1, 0#1, ()), (mp, 0#1, 0#1, ()), ()))) := by
  have h01 : ((0#1 : BitVec 1) = 1#1) ↔ False := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ws ge sr wsr mAwr mWr mBv pay mp tp ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩ _
    rcases bv1_cases sr with h1 | h1 <;> rcases bv1_cases wsr with h2 | h2 <;>
      rcases bv1_cases mWr with h3 | h3 <;> rw [h1, h2, h3] <;>
    (dsimp only [wrMasterEval, mkWrM, mkWrIn, stepCrossbarWrMaster, stepArbiter1,
      stepAddrSimpleSlice, stepWSkidSlice, mkCrossbarAddrPayload, mkAddrPay, qResetIf, qStepUpDown,
      CrossbarWrMasterState.qtype, CrossbarWrMasterOwnState.qtype, WrMasterStepIn.qtype,
      WrMasterStepOut.qtype, Arbiter1State.qtype, AxiAddrSliceState.qtype,
      AxiWSkidSliceState.qtype, AxiWSliceStage.qtype, AxiAddrPayload.qtype, AxiAddrChan.qtype,
      AxiWChan.qtype, AxiSlaveAddrChan.qtype, AxiWPayload.qtype, QExpr.btrue, QExpr.bfalse,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct];
     simp only [quartz_simp, h01, ite_self, ↓reduceIte]; rfl)
  · intro _ _ mWr _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩ _
    rcases bv1_cases mWr with h | h <;> rw [h] <;>
    (dsimp only [wrMasterEval, mkWrM, mkWrIn, stepCrossbarWrMaster, stepArbiter1,
      stepAddrSimpleSlice, stepWSkidSlice, mkCrossbarAddrPayload, mkAddrPay, qResetIf, qStepUpDown,
      CrossbarWrMasterState.qtype, CrossbarWrMasterOwnState.qtype, WrMasterStepIn.qtype,
      WrMasterStepOut.qtype, Arbiter1State.qtype, AxiAddrSliceState.qtype,
      AxiWSkidSliceState.qtype, AxiWSliceStage.qtype, AxiAddrPayload.qtype, AxiAddrChan.qtype,
      AxiWChan.qtype, AxiSlaveAddrChan.qtype, AxiWPayload.qtype, QExpr.btrue, QExpr.bfalse,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct];
     simp only [quartz_simp, h01, ↓reduceIte]; rfl)
  · intro _ _ _ mWr _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩ _
    rcases bv1_cases mWr with h | h <;> rw [h] <;>
    (dsimp only [wrMasterEval, mkWrM, mkWrIn, stepCrossbarWrMaster, stepArbiter1,
      stepAddrSimpleSlice, stepWSkidSlice, mkCrossbarAddrPayload, mkAddrPay, qResetIf, qStepUpDown,
      CrossbarWrMasterState.qtype, CrossbarWrMasterOwnState.qtype, WrMasterStepIn.qtype,
      WrMasterStepOut.qtype, Arbiter1State.qtype, AxiAddrSliceState.qtype,
      AxiWSkidSliceState.qtype, AxiWSliceStage.qtype, AxiAddrPayload.qtype, AxiAddrChan.qtype,
      AxiWChan.qtype, AxiSlaveAddrChan.qtype, AxiWPayload.qtype, QExpr.btrue, QExpr.bfalse,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct];
     simp only [quartz_simp, h01, ↓reduceIte]; rfl)
  · intro _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩ _ _
    dsimp only [wrMasterEval, mkWrM, mkWrIn, stepCrossbarWrMaster, stepArbiter1,
      stepAddrSimpleSlice, stepWSkidSlice, mkCrossbarAddrPayload, mkAddrPay, qResetIf, qStepUpDown,
      CrossbarWrMasterState.qtype, CrossbarWrMasterOwnState.qtype, WrMasterStepIn.qtype,
      WrMasterStepOut.qtype, Arbiter1State.qtype, AxiAddrSliceState.qtype,
      AxiWSkidSliceState.qtype, AxiWSliceStage.qtype, AxiAddrPayload.qtype, AxiAddrChan.qtype,
      AxiWChan.qtype, AxiSlaveAddrChan.qtype, AxiWPayload.qtype, QExpr.btrue, QExpr.bfalse,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
    simp only [quartz_simp, h01, ↓reduceIte]; rfl
  · intro _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩ _
    dsimp only [wrMasterEval, mkWrM, mkWrIn, stepCrossbarWrMaster, stepArbiter1,
      stepAddrSimpleSlice, stepWSkidSlice, mkCrossbarAddrPayload, mkAddrPay, qResetIf, qStepUpDown,
      CrossbarWrMasterState.qtype, CrossbarWrMasterOwnState.qtype, WrMasterStepIn.qtype,
      WrMasterStepOut.qtype, Arbiter1State.qtype, AxiAddrSliceState.qtype,
      AxiWSkidSliceState.qtype, AxiWSliceStage.qtype, AxiAddrPayload.qtype, AxiAddrChan.qtype,
      AxiWChan.qtype, AxiSlaveAddrChan.qtype, AxiWPayload.qtype, QExpr.btrue, QExpr.bfalse,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
    simp only [quartz_simp, h01, ↓reduceIte]; rfl
  · intro _ mWr _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩ _
    rcases bv1_cases mWr with h | h <;> rw [h] <;>
    (dsimp only [wrMasterEval, mkWrM, mkWrIn, stepCrossbarWrMaster, stepArbiter1,
      stepAddrSimpleSlice, stepWSkidSlice, mkCrossbarAddrPayload, mkAddrPay, qResetIf, qStepUpDown,
      CrossbarWrMasterState.qtype, CrossbarWrMasterOwnState.qtype, WrMasterStepIn.qtype,
      WrMasterStepOut.qtype, Arbiter1State.qtype, AxiAddrSliceState.qtype,
      AxiWSkidSliceState.qtype, AxiWSliceStage.qtype, AxiAddrPayload.qtype, AxiAddrChan.qtype,
      AxiWChan.qtype, AxiSlaveAddrChan.qtype, AxiWPayload.qtype, QExpr.btrue, QExpr.bfalse,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct];
     simp only [quartz_simp, h01, ↓reduceIte]; rfl)
  · intro _ mWr _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩ _
    rcases bv1_cases mWr with h | h <;> rw [h] <;>
    (dsimp only [wrMasterEval, mkWrM, mkWrIn, stepCrossbarWrMaster, stepArbiter1,
      stepAddrSimpleSlice, stepWSkidSlice, mkCrossbarAddrPayload, mkAddrPay, qResetIf, qStepUpDown,
      CrossbarWrMasterState.qtype, CrossbarWrMasterOwnState.qtype, WrMasterStepIn.qtype,
      WrMasterStepOut.qtype, Arbiter1State.qtype, AxiAddrSliceState.qtype,
      AxiWSkidSliceState.qtype, AxiWSliceStage.qtype, AxiAddrPayload.qtype, AxiAddrChan.qtype,
      AxiWChan.qtype, AxiSlaveAddrChan.qtype, AxiWPayload.qtype, QExpr.btrue, QExpr.bfalse,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct];
     simp only [quartz_simp, h01, ↓reduceIte]; rfl)

theorem addrRouterEval_cases :
    (∀ sAid mAready extraHold mRcReady sCplId top4 mSel t0id t1id t0m t1m,
      addrRouterEval 0#1 sAid top4 0#1 mAready extraHold mRcReady sCplId 0#1
        (mkAddrSt 0#1 0#1 0#1 mSel 0#1 0#1 0#5 t0id t0m 0#5 t1id t1m 0#5) =
        (mkAddrSt 0#1 0#1 0#1 mSel 0#1 0#1 0#5 t0id t0m 0#5 t1id t1m 0#5, 0#1)) ∧
    (∀ sAid mAready extraHold mRcReady sCplId top4 (_ : top4 = 6#4 ∨ top4 = 7#4)
        mSel t0id t1id t0m t1m,
      addrRouterEval 0#1 sAid top4 1#1 mAready extraHold mRcReady sCplId 0#1
        (mkAddrSt 0#1 0#1 0#1 mSel 0#1 0#1 0#5 t0id t0m 0#5 t1id t1m 0#5) =
        (mkAddrSt 1#1 0#1 1#1 AxiAperture.m2.toQ 0#1 0#1 1#5 sAid AxiAperture.m2.toQ
          1#5 t1id t1m 0#5, 1#1)) ∧
    (∀ sAid top4 sAvalid extraHold mRcReady sCplId t1id t1m,
      addrRouterEval 0#1 sAid top4 sAvalid 0#1 extraHold mRcReady sCplId 0#1
        (mkAddrSt 1#1 0#1 1#1 AxiAperture.m2.toQ 0#1 0#1 1#5 sAid AxiAperture.m2.toQ
          1#5 t1id t1m 0#5) =
        (mkAddrSt 1#1 0#1 1#1 AxiAperture.m2.toQ 0#1 0#1 1#5 sAid AxiAperture.m2.toQ
          1#5 t1id t1m 0#5, 0#1)) ∧
    (∀ sAid top4 sAvalid mRcReady sCplId t1id t1m,
      addrRouterEval 0#1 sAid top4 sAvalid 1#1 0#1 mRcReady sCplId 0#1
        (mkAddrSt 1#1 0#1 1#1 AxiAperture.m2.toQ 0#1 0#1 1#5 sAid AxiAperture.m2.toQ
          1#5 t1id t1m 0#5) =
        (mkAddrSt 0#1 1#1 0#1 AxiAperture.m2.toQ 0#1 0#1 1#5 sAid AxiAperture.m2.toQ
          1#5 t1id t1m 0#5, 0#1)) ∧
    (∀ sAid top4 sAvalid mAready extraHold mRcReady sCplId t1id t1m,
      addrRouterEval 0#1 sAid top4 sAvalid mAready extraHold mRcReady sCplId 0#1
        (mkAddrSt 0#1 1#1 0#1 AxiAperture.m2.toQ 0#1 0#1 1#5 sAid AxiAperture.m2.toQ
          1#5 t1id t1m 0#5) =
        (mkAddrSt 0#1 0#1 0#1 AxiAperture.m2.toQ 0#1 0#1 1#5 sAid AxiAperture.m2.toQ
          1#5 t1id t1m 0#5, 0#1)) ∧
    (∀ sAid top4 mAready extraHold mRcReady sCplId t1id t1m,
      addrRouterEval 0#1 sAid top4 0#1 mAready extraHold mRcReady sCplId 0#1
        (mkAddrSt 0#1 0#1 0#1 AxiAperture.m2.toQ 0#1 0#1 1#5 sAid AxiAperture.m2.toQ
          1#5 t1id t1m 0#5) =
        (mkAddrSt 0#1 0#1 0#1 AxiAperture.m2.toQ 0#1 0#1 1#5 sAid AxiAperture.m2.toQ
          1#5 t1id t1m 0#5, 0#1)) ∧
    (∀ sAid top4 mAready extraHold mRcReady t1id t1m,
      addrRouterEval 0#1 sAid top4 0#1 mAready extraHold mRcReady sAid 1#1
        (mkAddrSt 0#1 0#1 0#1 AxiAperture.m2.toQ 0#1 0#1 1#5 sAid AxiAperture.m2.toQ
          1#5 t1id t1m 0#5) =
        (mkAddrSt 0#1 0#1 0#1 AxiAperture.m2.toQ 0#1 0#1 0#5 sAid AxiAperture.m2.toQ
          0#5 t1id t1m 0#5, 0#1)) := by
  have hDec6 : (AddrMap.decodeCrossbarAperture (var := QType.interp) (fn := QType.interpFn)
      (.var 6#4)).interp = (1#1, AxiAperture.m2.toQ) := rfl
  have hDec7 : (AddrMap.decodeCrossbarAperture (var := QType.interp) (fn := QType.interpFn)
      (.var 7#4)).interp = (1#1, AxiAperture.m2.toQ) := rfl
  have hN0 : (0#1 : BitVec 1).toNat = 0 := rfl
  have hN1 : (1#1 : BitVec 1).toNat = 1 := rfl
  have hB4 : (0#5 : BitVec 5).extractLsb' 4 1 = 0#1 := by decide
  have hP1 : (0#5 : BitVec 5) + 1#5 = 1#5 := by decide
  have hM1 : (1#5 : BitVec 5) - 1#5 = 0#5 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ _
    dsimp only [addrRouterEval, mkAddrSt, stepCrossbarAddrRouter, qResetIf, qStepUpDown,
      AxiAperture.m2, CrossbarAddrRouterState.qtype, CrossbarAddrCtrl.qtype, AxiThreadTrack2.qtype,
      AxiThreadSlot.qtype, QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp,
      QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct]
    simp only [hN0, hN1, hB4, QVec.getD, QVec.modify, QVec.replicate,
      QType.structGetAt, quartz_simp, beq_self_eq_true, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte]; rfl
  · intro _ _ _ _ _ _ hTop _ _ _ _ _
    rcases hTop with h | h <;> rw [h]
    all_goals
      dsimp only [addrRouterEval, mkAddrSt, stepCrossbarAddrRouter, qResetIf, qStepUpDown,
        AxiAperture.m2, CrossbarAddrRouterState.qtype, CrossbarAddrCtrl.qtype,
        AxiThreadTrack2.qtype, AxiThreadSlot.qtype, QExpr.btrue, QExpr.bfalse, QFns.interp,
        QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
        QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
      try simp only [hDec6]
      try simp only [hDec7]
      simp only [hN0, hN1, hB4, hP1, QVec.getD, QVec.modify, QVec.replicate,
        QType.structGetAt, quartz_simp, beq_self_eq_true, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte]; rfl
  · intro _ _ _ _ _ _ _ _
    dsimp only [addrRouterEval, mkAddrSt, stepCrossbarAddrRouter, qResetIf, qStepUpDown,
      AxiAperture.m2, CrossbarAddrRouterState.qtype, CrossbarAddrCtrl.qtype, AxiThreadTrack2.qtype,
      AxiThreadSlot.qtype, QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp,
      QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct]
    simp only [hN0, hN1, QVec.getD, QVec.modify, QVec.replicate,
      QType.structGetAt, quartz_simp, beq_self_eq_true, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte]; rfl
  · intro _ _ _ _ _ _ _
    dsimp only [addrRouterEval, mkAddrSt, stepCrossbarAddrRouter, qResetIf, qStepUpDown,
      AxiAperture.m2, CrossbarAddrRouterState.qtype, CrossbarAddrCtrl.qtype, AxiThreadTrack2.qtype,
      AxiThreadSlot.qtype, QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp,
      QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct]
    simp only [hN0, hN1, QVec.getD, QVec.modify, QVec.replicate,
      QType.structGetAt, quartz_simp, beq_self_eq_true, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte]; rfl
  · intro _ _ _ _ _ _ _ _ _
    dsimp only [addrRouterEval, mkAddrSt, stepCrossbarAddrRouter, qResetIf, qStepUpDown,
      AxiAperture.m2, CrossbarAddrRouterState.qtype, CrossbarAddrCtrl.qtype, AxiThreadTrack2.qtype,
      AxiThreadSlot.qtype, QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp,
      QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct]
    simp only [hN0, hN1, QVec.getD, QVec.modify, QVec.replicate,
      QType.structGetAt, quartz_simp, beq_self_eq_true, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte]; rfl
  · intro _ _ _ _ _ _ _ _
    dsimp only [addrRouterEval, mkAddrSt, stepCrossbarAddrRouter, qResetIf, qStepUpDown,
      AxiAperture.m2, CrossbarAddrRouterState.qtype, CrossbarAddrCtrl.qtype, AxiThreadTrack2.qtype,
      AxiThreadSlot.qtype, QExpr.btrue, QExpr.bfalse, QFns.interp, QEExpr.interp, QExpr.interp,
      QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct]
    simp only [hN0, hN1, QVec.getD, QVec.modify, QVec.replicate,
      QType.structGetAt, quartz_simp, beq_self_eq_true, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte]; rfl
  · intro sAid _ _ _ _ _ _
    rcases bv1_cases sAid with h | h <;> rw [h]
    all_goals
      dsimp only [addrRouterEval, mkAddrSt, stepCrossbarAddrRouter, qResetIf, qStepUpDown,
        AxiAperture.m2, CrossbarAddrRouterState.qtype, CrossbarAddrCtrl.qtype,
        AxiThreadTrack2.qtype, AxiThreadSlot.qtype, QExpr.btrue, QExpr.bfalse, QFns.interp,
        QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
        QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
      simp only [hN0, hN1, hM1, QVec.getD, QVec.modify, QVec.replicate,
        QType.structGetAt, quartz_simp, beq_self_eq_true, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte]; rfl

theorem stepCrossbarRdFn_decompose
    (addr : CrossbarAddrRouterState.qtype.interp) (rGr : BitVec 4) (rGv : BitVec 1)
    (rGe : BitVec 2) (rMk : BitVec 3) (dRid dRlast dRval : BitVec 1) (dLen : BitVec 8)
    (m0 m1 m2 : CrossbarRdMasterState.qtype.interp) (rst : BitVec 1)
    (sAr : AxiSlaveAddrChan.qtype.interp) (sRready : BitVec 1)
    (p0 p1 p2 : AxiMasterRdIn.qtype.interp) :
    let rd := mkRdSt addr (mkArb4 rGr rGv rGe rMk) (mkRdDec dRid dRlast dRval dLen) m0 m1 m2
    let mRd : AxiMasterRdInArray3.qtype.interp := (qv3 p0 p1 p2, ())
    let qm4 := fun (a0 a1 a2 a3 : BitVec 1) =>
      (qMux4 (var := QType.interp) (fn := QType.interpFn) (t := .bool)
        (.var rGe) (.var a0) (.var a1) (.var a2) (.var a3)).interp
    let rlstMux := qm4 qget(p0.rlast) qget(p1.rlast) qget(p2.rlast) dRlast
    let rAckCommon := sRready &&& rlstMux; let fire := rGv &&& sRready
    let mRdy0 := fire &&& BitVec.ofBool (rGe == 0#2)
    let mRdy1 := fire &&& BitVec.ofBool (rGe == 1#2)
    let mRdy2 := fire &&& BitVec.ofBool (rGe == 2#2)
    let decRdy := fire &&& BitVec.ofBool (rGe == 3#2)
    let selId := qm4 qget(p0.rid) qget(p1.rid) qget(p2.rid) dRid
    let selVal := rGv &&& qm4 qget(p0.rvalid) qget(p1.rvalid) qget(p2.rvalid) dRval
    let reqBits := pack4Bits
      (dRval &&& BitVec.ofBool (rGr.extractLsb' 3 1 == 0#1))
      (qget(p2.rvalid) &&& BitVec.ofBool (rGr.extractLsb' 2 1 == 0#1))
      (qget(p1.rvalid) &&& BitVec.ofBool (rGr.extractLsb' 1 1 == 0#1))
      (qget(p0.rvalid) &&& BitVec.ofBool (rGr.extractLsb' 0 1 == 0#1))
    let ackBits := pack4Bits
      (rGr.extractLsb' 3 1 &&& (dRval &&& (sRready &&& dRlast)))
      (rGr.extractLsb' 2 1 &&& (qget(p2.rvalid) &&& rAckCommon))
      (rGr.extractLsb' 1 1 &&& (qget(p1.rvalid) &&& rAckCommon))
      (rGr.extractLsb' 0 1 &&& (qget(p0.rvalid) &&& rAckCommon))
    let arbNext := arb4Eval (mkArb4 rGr rGv rGe rMk, mkArb4In rst reqBits ackBits)
    let mSel : BitVec 2 := qget(addr.ctrl.mSelect)
    let r0 := rdMasterEval (m0, mkRdIn rst sAr
      (qget(addr.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 0#2))
      mRdy0 qget(p0.arready) qget(p0.rlast) qget(p0.rvalid))
    let r1 := rdMasterEval (m1, mkRdIn rst sAr
      (qget(addr.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 1#2))
      mRdy1 qget(p1.arready) qget(p1.rlast) qget(p1.rvalid))
    let r2 := rdMasterEval (m2, mkRdIn rst sAr
      (qget(addr.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 2#2))
      mRdy2 qget(p2.arready) qget(p2.rlast) qget(p2.rvalid))
    let decLenZero := BitVec.ofBool (dLen == 0#8); let decLenDec := dLen - 1#8
    let decStep := decRdy &&& BitVec.ofBool (decLenZero == 0#1)
    let decNext : CrossbarRdDecerrState.qtype.interp :=
      if (rst != 0#1) = true then CrossbarRdDecerrState.qtype.default
      else
        (if ((BitVec.ofBool (dRval == 0#1) &&& qget(addr.ctrl.mRcValid)) != 0#1) = true
           then qget(sAr.id) else dRid,
         if (dRval != 0#1) = true then
           (if (decStep != 0#1) = true then BitVec.ofBool (decLenDec == 0#8) else dRlast)
         else if (qget(addr.ctrl.mRcValid) != 0#1) = true then BitVec.ofBool (qget(sAr.len) == 0#8)
         else dRlast,
         if (dRval != 0#1) = true then
           (if ((decRdy &&& decLenZero) != 0#1) = true then 0#1 else 1#1)
         else qget(addr.ctrl.mRcValid),
         if (dRval != 0#1) = true then (if (decStep != 0#1) = true then decLenDec else dLen)
         else if (qget(addr.ctrl.mRcValid) != 0#1) = true then qget(sAr.len) else dLen, ())
    let addrMReady := (qMux3 (var := QType.interp) (fn := QType.interpFn) (t := .bool)
      (.var mSel) (.var r0.2.1) (.var r1.2.1) (.var r2.2.1)).interp
    let addrNext := (addrRouterEval rst qget(sAr.id) (qget(sAr.addr).extractLsb' 28 4)
      qget(sAr.valid) addrMReady 0#1 (BitVec.ofBool (dRval == 0#1))
      selId (selVal &&& (sRready &&& rlstMux)) addr).1
    let rDataMux := (qMux4 (var := QType.interp) (fn := QType.interpFn) (t := .bits 32)
      (.var rGe) (.var qget(p0.rdata)) (.var qget(p1.rdata))
      (.var qget(p2.rdata)) (.var 0#32)).interp
    let rRespMux := (qMux4 (var := QType.interp) (fn := QType.interpFn) (t := AxiResp.qtype)
      (.var rGe) (.var qget(p0.rresp)) (.var qget(p1.rresp)) (.var qget(p2.rresp))
      (.var AxiResp.decerr.toQ)).interp
    stepCrossbarRdFn rd rst sAr sRready mRd =
      (mkRdSt addrNext arbNext decNext r0.1 r1.1 r2.1,
       (qget(addr.ctrl.sAready), (selId, rDataMux, rRespMux, rlstMux, 0#1, selVal, ()),
        (qv3 r0.2.2.1 r1.2.2.1 r2.2.2.1, ()), qv3 mRdy0 mRdy1 mRdy2, ())) := by
  dsimp only [stepCrossbarRdFn, mkRdSt, qv3, mkArb4, mkArb4In, mkRdIn, mkRdDec, pack4Bits]
  generalize arb4Eval = fArb; generalize rdMasterEval = fRdM
  dsimp only [stepCrossbarRd, stepCrossbarRespArb4, stepMasterFanout3,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp]
  rw [stepCrossbarAddrRouter_interp]; generalize addrRouterEval = fAddr
  have h02 : (0#2 : BitVec 2).toNat = 0 := rfl; have h12 : (1#2 : BitVec 2).toNat = 1 := rfl
  have h22 : (2#2 : BitVec 2).toNat = 2 := rfl
  dsimp only [qResetIf, qMux3, qMux4, CrossbarRdState.qtype, CrossbarRdOut.qtype,
    CrossbarAddrRouterState.qtype, CrossbarAddrCtrl.qtype, Arbiter4State.qtype,
    Arbiter4StepIn.qtype, CrossbarRdDecerrState.qtype, RespArb4Out.qtype, RdMasterStepIn.qtype,
    RdMasterStepOut.qtype, AxiMasterRdInArray3.qtype, AxiMasterRdIn.qtype, AxiSlaveAddrChan.qtype,
    AxiMasterAddrArray3.qtype, AxiRChan.qtype, AxiAperture.toQ, AxiAperture.m0, AxiAperture.m1,
    AxiAperture.m2, AxiAperture.decerr, AxiResp.decerr, QExpr.btrue, QExpr.bfalse, QFns.interp,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
  simp only [h02, h12, h22, QVec.getD, QVec.modify, QVec.replicate]; rfl

theorem stepCrossbarWrFn_decompose
    (addr : CrossbarAddrRouterState.qtype.interp) (mWc : BitVec 1) (bGr : BitVec 4)
    (bGv : BitVec 1) (bGe : BitVec 2) (bMk : BitVec 3) (s0Ws : AxiAperture.qtype.interp)
    (s0Wd s0Wv s0Bid s0Bv : BitVec 1) (m0 m1 m2 : CrossbarWrMasterState.qtype.interp)
    (rst : BitVec 1) (sAw : AxiSlaveAddrChan.qtype.interp) (sW : AxiWChan.qtype.interp)
    (sBready : BitVec 1) (p0 p1 p2 : AxiMasterWrIn.qtype.interp) :
    let wr := mkWrSt addr mWc (mkArb4 bGr bGv bGe bMk) (mkWrS0 s0Ws s0Wd s0Wv s0Bid s0Bv) m0 m1 m2
    let mWr : AxiMasterWrInArray3.qtype.interp := (qv3 p0 p1 p2, ())
    let qm4 := fun (a0 a1 a2 a3 : BitVec 1) =>
      (qMux4 (var := QType.interp) (fn := QType.interpFn) (t := .bool)
        (.var bGe) (.var a0) (.var a1) (.var a2) (.var a3)).interp
    let wFwd := qget(sW.valid) &&& (s0Wv &&& BitVec.ofBool (s0Wd == 0#1))
    let fire := bGv &&& sBready
    let mRdy0 := fire &&& BitVec.ofBool (bGe == 0#2)
    let mRdy1 := fire &&& BitVec.ofBool (bGe == 1#2)
    let mRdy2 := fire &&& BitVec.ofBool (bGe == 2#2)
    let decRdy := fire &&& BitVec.ofBool (bGe == 3#2)
    let selId := qm4 qget(p0.bid) qget(p1.bid) qget(p2.bid) s0Bid
    let selVal := bGv &&& qm4 qget(p0.bvalid) qget(p1.bvalid) qget(p2.bvalid) s0Bv
    let reqBits := pack4Bits
      (s0Bv &&& BitVec.ofBool (bGr.extractLsb' 3 1 == 0#1))
      (qget(p2.bvalid) &&& BitVec.ofBool (bGr.extractLsb' 2 1 == 0#1))
      (qget(p1.bvalid) &&& BitVec.ofBool (bGr.extractLsb' 1 1 == 0#1))
      (qget(p0.bvalid) &&& BitVec.ofBool (bGr.extractLsb' 0 1 == 0#1))
    let ackBits := pack4Bits
      (bGr.extractLsb' 3 1 &&& (s0Bv &&& sBready))
      (bGr.extractLsb' 2 1 &&& (qget(p2.bvalid) &&& sBready))
      (bGr.extractLsb' 1 1 &&& (qget(p1.bvalid) &&& sBready))
      (bGr.extractLsb' 0 1 &&& (qget(p0.bvalid) &&& sBready))
    let arbNext := arb4Eval (mkArb4 bGr bGv bGe bMk, mkArb4In rst reqBits ackBits)
    let mSel : BitVec 2 := qget(addr.ctrl.mSelect); let ws2 : BitVec 2 := s0Ws
    let r0 := wrMasterEval (m0, mkWrIn rst sAw qget(sW.payload)
      (qget(addr.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 0#2))
      (wFwd &&& BitVec.ofBool (ws2 == 0#2)) mRdy0 qget(p0.awready) qget(p0.wready) qget(p0.bvalid))
    let r1 := wrMasterEval (m1, mkWrIn rst sAw qget(sW.payload)
      (qget(addr.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 1#2))
      (wFwd &&& BitVec.ofBool (ws2 == 1#2)) mRdy1 qget(p1.awready) qget(p1.wready) qget(p1.bvalid))
    let r2 := wrMasterEval (m2, mkWrIn rst sAw qget(sW.payload)
      (qget(addr.ctrl.mAvalid) &&& BitVec.ofBool (mSel == 2#2))
      (wFwd &&& BitVec.ofBool (ws2 == 2#2)) mRdy2 qget(p2.awready) qget(p2.wready) qget(p2.bvalid))
    let sWreadyOut := s0Wd ||| (qMux3 (var := QType.interp) (fn := QType.interpFn) (t := .bool)
      (.var ws2) (.var r0.2.2.1) (.var r1.2.2.1) (.var r2.2.2.1)).interp
    let wBeatLast := qget(sW.valid) &&& (sWreadyOut &&& qget(sW.payload.last))
    let wcLoad := mWc &&& BitVec.ofBool (s0Wv == 0#1)
    let s0Next : CrossbarWrSlaveState.qtype.interp :=
      if (rst != 0#1) = true then CrossbarWrSlaveState.qtype.default
      else (if (wcLoad != 0#1) = true then mSel else s0Ws,
            if (wcLoad != 0#1) = true then qget(addr.ctrl.mDecerr)
              else s0Wd &&& BitVec.ofBool (wBeatLast == 0#1),
            if (wcLoad != 0#1) = true then 1#1 else s0Wv &&& BitVec.ofBool (wBeatLast == 0#1),
            if ((BitVec.ofBool (s0Bv == 0#1) &&& qget(addr.ctrl.mRcValid)) != 0#1) = true
              then qget(sAw.id) else s0Bid,
            if (s0Bv != 0#1) = true then BitVec.ofBool (decRdy == 0#1)
              else qget(addr.ctrl.mRcValid), ())
    let addrMReady := (qMux3 (var := QType.interp) (fn := QType.interpFn) (t := .bool)
      (.var mSel) (.var r0.2.1) (.var r1.2.1) (.var r2.2.1)).interp
    let wcHold := mWc &&& s0Wv
    let addrRes := addrRouterEval rst qget(sAw.id) (qget(sAw.addr).extractLsb' 28 4)
      qget(sAw.valid) addrMReady wcHold (BitVec.ofBool (s0Bv == 0#1))
      selId (selVal &&& sBready) addr
    let mWcNext :=
      if (rst != 0#1) = true then 0#1
      else if (addrRes.2 != 0#1) = true then 1#1 else wcHold
    let bRespOut :=
      if (BitVec.ofBool (bGe == 3#2) != 0#1) = true then
        AxiResp.decerr.toQ else AxiResp.okay.toQ
    stepCrossbarWrFn wr rst sAw sW sBready mWr =
      (mkWrSt addrRes.1 mWcNext arbNext s0Next r0.1 r1.1 r2.1,
       (qget(addr.ctrl.sAready), sWreadyOut, (selId, bRespOut, 0#1, selVal, ()),
        (qv3 r0.2.2.2.1 r1.2.2.2.1 r2.2.2.2.1, ()),
        (qv3 r0.2.2.2.2.1 r1.2.2.2.2.1 r2.2.2.2.2.1, qv3 mRdy0 mRdy1 mRdy2, ()), ())) := by
  dsimp only [stepCrossbarWrFn, mkWrSt, qv3, mkArb4, mkArb4In, mkWrIn, mkWrS0, pack4Bits]
  generalize arb4Eval = fArb; generalize wrMasterEval = fWrM
  dsimp only [stepCrossbarWr, stepCrossbarRespArb4, stepMasterFanout3,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp]
  rw [stepCrossbarAddrRouter_interp]; generalize addrRouterEval = fAddr
  have h02 : (0#2 : BitVec 2).toNat = 0 := rfl; have h12 : (1#2 : BitVec 2).toNat = 1 := rfl
  have h22 : (2#2 : BitVec 2).toNat = 2 := rfl
  dsimp only [qResetIf, qMux3, qMux4, CrossbarWrState.qtype, CrossbarWrOut.qtype,
    CrossbarAddrRouterState.qtype, CrossbarAddrCtrl.qtype, Arbiter4State.qtype,
    Arbiter4StepIn.qtype, CrossbarWrSlaveState.qtype, RespArb4Out.qtype, WrMasterStepIn.qtype,
    WrMasterStepOut.qtype, AxiMasterWrInArray3.qtype, AxiMasterWrIn.qtype, AxiSlaveAddrChan.qtype,
    AxiWChan.qtype, AxiWPayload.qtype, AxiMasterAddrArray3.qtype, AxiMasterWArray3.qtype,
    AxiBChan.qtype, AxiAperture.toQ, AxiAperture.m0, AxiAperture.m1, AxiAperture.m2,
    AxiAperture.decerr, AxiResp.okay, AxiResp.decerr, QExpr.btrue, QExpr.bfalse, QFns.interp,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
  simp only [h02, h12, h22, QVec.getD, QVec.modify, QVec.replicate]; rfl

private theorem rd_from_idle_both
    (rd : CrossbarRdState.qtype.interp) (sAr : AxiSlaveAddrChan.qtype.interp) (sRready : BitVec 1)
    (mRd : AxiMasterRdInArray3.qtype.interp) (hIdle : CrossbarRdM2IdleInv rd)
    (hR0 : qget((qvec3Get qget(mRd.ports) ⟨0, by decide⟩) .rvalid) = 0#1)
    (hR1 : qget((qvec3Get qget(mRd.ports) ⟨1, by decide⟩) .rvalid) = 0#1)
    (hR2 : qget((qvec3Get qget(mRd.ports) ⟨2, by decide⟩) .rvalid) = 0#1) :
    let res := stepCrossbarRdFn rd 0#1 sAr sRready mRd
    (qget(sAr.valid) = 0#1 →
      CrossbarRdM2IdleInv res.1 ∧ qget(res.2 .sArready) = 0#1 ∧ qget(res.2 .sR.valid) = 0#1 ∧
      ∀ k : Fin 3, qget((qvec3Get qget(res.2 .mAr.ports) k) .valid) = 0#1 ∧
                   qvec3Get qget(res.2 .mRready) k = 0#1) ∧
    (qget(sAr.valid) = 1#1 → InM2Addr qget(sAr.addr) →
      qget(res.1 .addr.ctrl.state) = 1#1 ∧ qget(res.1 .addr.ctrl.sAready) = 0#1 ∧
      qget(res.1 .addr.ctrl.mAvalid) = 1#1 ∧
      qget(res.1 .addr.ctrl.mSelect) = AxiAperture.m2.toQ ∧
      qget(res.1 .addr.ctrl.mDecerr) = 0#1 ∧ qget(res.1 .addr.ctrl.mRcValid) = 0#1 ∧
      qget(res.1 .addr.track.transCount) = 1#5 ∧ qget(res.1 .rArb.grant) = 0#4 ∧
      qget(res.1 .rArb.grantValid) = 0#1 ∧ qget(res.1 .decerr.rvalid) = 0#1 ∧
      qget(res.2 .sArready) = 0#1 ∧ qget(res.2 .sR.valid) = 0#1 ∧
      ∀ k : Fin 3, qget((qvec3Get qget(res.2 .mAr.ports) k) .valid) = 0#1) := by
  rcases rd with ⟨⟨⟨cSt, cSAr, cMAv, cMSel, cDec, cRc, ⟨⟩⟩, ⟨tCnt, thrs, ⟨⟩⟩, ⟨⟩⟩,
                  ⟨rGr, rGv, rGe, rMk, ⟨⟩⟩, ⟨dRid, dRlast, dRval, dLen, ⟨⟩⟩, ms, ⟨⟩⟩
  match thrs, ms with
  | .cons ⟨t0id, t0m, t0c, ⟨⟩⟩ (.cons ⟨t1id, t1m, t1c, ⟨⟩⟩ .nil),
    .cons ⟨tc0, ⟨g0, gv0, ge0, ⟨⟩⟩, ⟨p0a, mv0, sr0, ⟨⟩⟩, ⟨⟩⟩
      (.cons ⟨tc1, ⟨g1, gv1, ge1, ⟨⟩⟩, ⟨p1a, mv1, sr1, ⟨⟩⟩, ⟨⟩⟩
        (.cons ⟨tc2, ⟨g2, gv2, ge2, ⟨⟩⟩, ⟨p2a, mv2, sr2, ⟨⟩⟩, ⟨⟩⟩ .nil)) =>
  rcases mRd with ⟨mp, ⟨⟩⟩
  match mp with
  | .cons ⟨ar0, rid0, rd0d, rr0, rl0, ru0, rv0, ⟨⟩⟩
      (.cons ⟨ar1, rid1, rd1d, rr1, rl1, ru1, rv1, ⟨⟩⟩
        (.cons ⟨ar2, rid2, rd2d, rr2, rl2, ru2, rv2, ⟨⟩⟩ .nil)) =>
  rcases sAr with ⟨aId, aAddr, aLen, aSz, aB, aL, aC, aP, aQ, aU, aVal, ⟨⟩⟩
  rcases hIdle with ⟨hcSt, hcSAr, hcMAv, hcDec, hcRc, htCnt, ht0c, ht1c, hrGr, hrGv, hdRv, hMs⟩
  have hm0 := hMs ⟨0, by decide⟩; have hm1 := hMs ⟨1, by decide⟩; have hm2 := hMs ⟨2, by decide⟩
  dsimp only [qvec2Get, qvec3Get, qvecHead, qvecTail, QPath.get, QType.structGetAt]
    at hcSt hcSAr hcMAv hcDec hcRc htCnt ht0c ht1c hrGr hrGv hdRv hm0 hm1 hm2 hR0 hR1 hR2
  subst hcSt; subst hcSAr; subst hcMAv; subst hcDec; subst hcRc
  subst htCnt; subst ht0c; subst ht1c; subst hrGr; subst hrGv; subst hdRv
  subst hR0; subst hR1; subst hR2
  rcases hm0 with ⟨htc0, hg0, hgv0, hmv0⟩; subst htc0; subst hg0; subst hgv0; subst hmv0
  rcases hm1 with ⟨htc1, hg1, hgv1, hmv1⟩; subst htc1; subst hg1; subst hgv1; subst hmv1
  rcases hm2 with ⟨htc2, hg2, hgv2, hmv2⟩; subst htc2; subst hg2; subst hgv2; subst hmv2
  let a0 := mkAddrSt 0#1 0#1 0#1 cMSel 0#1 0#1 0#5 t0id t0m 0#5 t1id t1m 0#5
  let p0' : AxiMasterRdIn.qtype.interp := (ar0, rid0, rd0d, rr0, rl0, ru0, 0#1, ())
  let p1' : AxiMasterRdIn.qtype.interp := (ar1, rid1, rd1d, rr1, rl1, ru1, 0#1, ())
  let p2' : AxiMasterRdIn.qtype.interp := (ar2, rid2, rd2d, rr2, rl2, ru2, 0#1, ())
  let sA : AxiSlaveAddrChan.qtype.interp :=
    (aId, aAddr, aLen, aSz, aB, aL, aC, aP, aQ, aU, aVal, ())
  have hBase : ∀ (aNext : CrossbarAddrRouterState.qtype.interp),
      (addrRouterEval 0#1 aId (aAddr.extractLsb' 28 4) aVal 0#1 0#1 1#1
        (if (QUnop.slice 1 1).interp rGe = 1#1 then
           if (QUnop.slice 0 1).interp rGe = 1#1 then dRid else rid2
         else if (QUnop.slice 0 1).interp rGe = 1#1 then rid1 else rid0) 0#1 a0).1 = aNext →
      ∃ (m0' m1' m2' : CrossbarRdMasterState.qtype.interp) (sR' : AxiRChan.qtype.interp),
        stepCrossbarRdFn (mkRdSt a0 (mkArb4 0#4 0#1 rGe rMk) (mkRdDec dRid dRlast 0#1 dLen)
            (mkRdM 0#3 0#1 0#1 ge0 p0a 0#1 sr0) (mkRdM 0#3 0#1 0#1 ge1 p1a 0#1 sr1)
            (mkRdM 0#3 0#1 0#1 ge2 p2a 0#1 sr2))
          0#1 sA sRready (qv3 p0' p1' p2', ()) =
        (mkRdSt aNext (mkArb4 0#4 0#1 0#2 rMk) (mkRdDec dRid dRlast 0#1 dLen) m0' m1' m2',
         (0#1, sR', (qv3 (p0a, 0#1, 0#1, ()) (p1a, 0#1, 0#1, ()) (p2a, 0#1, 0#1, ()), ()),
          qv3 0#1 0#1 0#1, ())) ∧
        qget(sR'.valid) = 0#1 ∧
        (∀ k : Fin 3, let m := qvec3Get (qv3 m0' m1' m2') k;
          qget(m.tc) = 0#3 ∧ qget(m.arb.grant) = 0#1 ∧
          qget(m.arb.grantValid) = 0#1 ∧ qget(m.ar.mValid) = 0#1) := by
    intro aNext hAddr
    have hEq := stepCrossbarRdFn_decompose a0 0#4 0#1 rGe rMk dRid dRlast 0#1 dLen
      (mkRdM 0#3 0#1 0#1 ge0 p0a 0#1 sr0) (mkRdM 0#3 0#1 0#1 ge1 p1a 0#1 sr1)
      (mkRdM 0#3 0#1 0#1 ge2 p2a 0#1 sr2) 0#1 sA sRready p0' p1' p2'
    have hCtrl : qget(a0.ctrl.mAvalid) = 0#1 ∧ qget(a0.ctrl.sAready) = 0#1 ∧
        qget(a0.ctrl.mRcValid) = 0#1 := ⟨rfl, rfl, rfl⟩
    have hSa : qget(sA.valid) = aVal ∧ qget(sA.addr) = aAddr ∧ qget(sA.id) = aId :=
      ⟨rfl, rfl, rfl⟩
    have h01 : ((0#1 : BitVec 1) = 1#1) ↔ False := by decide
    simp only [hCtrl, hSa] at hEq
    dsimp only [p0', p1', p2', QPath.get, QType.structGetAt] at hEq
    simp only [quartz_simp] at hEq
    rw [rdMasterEval_cases.1, rdMasterEval_cases.1, rdMasterEval_cases.1] at hEq
    simp only [ite_self] at hEq
    rw [hAddr, show pack4Bits 0#1 0#1 0#1 0#1 = 0#4 by decide, arb4Eval_cases.1] at hEq
    simp only [hSa, h01, quartz_simp, ↓reduceIte] at hEq
    refine ⟨_, _, _, _, hEq, rfl, fun ⟨i, hi⟩ => ?_⟩
    match i, hi with
    | 0, _ => exact ⟨rfl, rfl, rfl, rfl⟩
    | 1, _ => exact ⟨rfl, rfl, rfl, rfl⟩
    | 2, _ => exact ⟨rfl, rfl, rfl, rfl⟩
  have hAr0 : ∀ (m0' m1' m2' : CrossbarRdMasterState.qtype.interp) (sR' : AxiRChan.qtype.interp),
      ∀ k : Fin 3,
        let out : CrossbarRdOut.qtype.interp :=
          (0#1, sR', (qv3 (p0a, 0#1, 0#1, ()) (p1a, 0#1, 0#1, ())
            (p2a, 0#1, 0#1, ()), ()), qv3 0#1 0#1 0#1, ())
        qget((qvec3Get qget(out.mAr.ports) k) .valid) = 0#1 ∧
        qvec3Get qget(out.mRready) k = 0#1 := by
    intro _ _ _ _ ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ | 2, _ => exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · intro hZ; dsimp only [QPath.get, QType.structGetAt] at hZ; subst hZ
    obtain ⟨m0', m1', m2', sR', hEq, hSr, hM⟩ :=
      hBase a0 (congrArg Prod.fst (addrRouterEval_cases.1 _ _ _ _ _ _ _ _ _ _ _))
    erw [hEq]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM⟩,
      rfl, hSr, hAr0 m0' m1' m2' sR'⟩
  · intro hO hM2; dsimp only [QPath.get, QType.structGetAt] at hO hM2; subst hO
    have hTop := m2Aperture_extract_top4 aAddr hM2.1 hM2.2
    obtain ⟨m0', m1', m2', sR', hEq, hSr, _⟩ :=
      hBase (mkAddrSt 1#1 0#1 1#1 AxiAperture.m2.toQ 0#1 0#1 1#5 aId AxiAperture.m2.toQ
        1#5 t1id t1m 0#5)
        (congrArg Prod.fst (addrRouterEval_cases.2.1 _ _ _ _ _ _ hTop _ _ _ _ _))
    erw [hEq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hSr,
      fun k => (hAr0 m0' m1' m2' sR' k).1⟩

/-- **Read Crossbar Idle Preservation (`qAxiCrossbar_rd_m2Idle_preserved`):**
From `CrossbarRdM2IdleInv rd`, `rst = 0#1`, `sAr.valid = 0#1`, and all three master `rvalid = 0#1`,
`stepCrossbarRdFn` preserves `CrossbarRdM2IdleInv` and keeps all Read outputs quiescent. -/
theorem qAxiCrossbar_rd_m2Idle_preserved
    (rd : CrossbarRdState.qtype.interp) (sAr : AxiSlaveAddrChan.qtype.interp) (sRready : BitVec 1)
    (mRd : AxiMasterRdInArray3.qtype.interp) (hIdle : CrossbarRdM2IdleInv rd)
    (hNoAr : qget(sAr.valid) = 0#1)
    (hR0 : qget((qvec3Get qget(mRd.ports) ⟨0, by decide⟩) .rvalid) = 0#1)
    (hR1 : qget((qvec3Get qget(mRd.ports) ⟨1, by decide⟩) .rvalid) = 0#1)
    (hR2 : qget((qvec3Get qget(mRd.ports) ⟨2, by decide⟩) .rvalid) = 0#1) :
    let res := stepCrossbarRdFn rd 0#1 sAr sRready mRd
    CrossbarRdM2IdleInv res.1 ∧ qget(res.2 .sArready) = 0#1 ∧ qget(res.2 .sR.valid) = 0#1 ∧
    (∀ k : Fin 3, qget((qvec3Get qget(res.2 .mAr.ports) k) .valid) = 0#1 ∧
                  qvec3Get qget(res.2 .mRready) k = 0#1) :=
  (rd_from_idle_both rd sAr sRready mRd hIdle hR0 hR1 hR2).1 hNoAr

/-- Single-cycle M2 read accept (`Cycle 0`): from `CrossbarRdM2IdleInv`, an M2-range `sAr`
request (`InM2Addr sAr.addr`, `sAr.valid = 1#1`) immediately routes to `AxiAperture.m2` with
`mDecerr = 0#1`, `mAvalid = 1#1`, `transCount = 1#5`, and keeps M0/M1 quiescent. -/
theorem qAxiCrossbar_rd_m2_accept
    (rd : CrossbarRdState.qtype.interp) (sAr : AxiSlaveAddrChan.qtype.interp) (sRready : BitVec 1)
    (mRd : AxiMasterRdInArray3.qtype.interp) (hIdle : CrossbarRdM2IdleInv rd)
    (hVal : qget(sAr.valid) = 1#1) (hM2 : InM2Addr qget(sAr.addr))
    (hR0 : qget((qvec3Get qget(mRd.ports) ⟨0, by decide⟩) .rvalid) = 0#1)
    (hR1 : qget((qvec3Get qget(mRd.ports) ⟨1, by decide⟩) .rvalid) = 0#1)
    (hR2 : qget((qvec3Get qget(mRd.ports) ⟨2, by decide⟩) .rvalid) = 0#1) :
    let res := stepCrossbarRdFn rd 0#1 sAr sRready mRd
    qget(res.1 .addr.ctrl.state) = 1#1 ∧ qget(res.1 .addr.ctrl.sAready) = 0#1 ∧
    qget(res.1 .addr.ctrl.mAvalid) = 1#1 ∧
    qget(res.1 .addr.ctrl.mSelect) = AxiAperture.m2.toQ ∧
    qget(res.1 .addr.ctrl.mDecerr) = 0#1 ∧ qget(res.1 .addr.ctrl.mRcValid) = 0#1 ∧
    qget(res.1 .addr.track.transCount) = 1#5 ∧ qget(res.1 .rArb.grant) = 0#4 ∧
    qget(res.1 .rArb.grantValid) = 0#1 ∧ qget(res.1 .decerr.rvalid) = 0#1 ∧
    qget(res.2 .sArready) = 0#1 ∧ qget(res.2 .sR.valid) = 0#1 ∧
    (∀ k : Fin 3, qget((qvec3Get qget(res.2 .mAr.ports) k) .valid) = 0#1) :=
  (rd_from_idle_both rd sAr sRready mRd hIdle hR0 hR1 hR2).2 hVal hM2

private theorem wr_from_idle_both
    (wr : CrossbarWrState.qtype.interp) (sAw : AxiSlaveAddrChan.qtype.interp)
    (sW : AxiWChan.qtype.interp) (sBready : BitVec 1) (mWr : AxiMasterWrInArray3.qtype.interp)
    (hIdle : CrossbarWrM2IdleInv wr)
    (hB0 : qget((qvec3Get qget(mWr.ports) ⟨0, by decide⟩) .bvalid) = 0#1)
    (hB1 : qget((qvec3Get qget(mWr.ports) ⟨1, by decide⟩) .bvalid) = 0#1)
    (hB2 : qget((qvec3Get qget(mWr.ports) ⟨2, by decide⟩) .bvalid) = 0#1) :
    let res := stepCrossbarWrFn wr 0#1 sAw sW sBready mWr
    (qget(sAw.valid) = 0#1 →
      CrossbarWrM2IdleInv res.1 ∧ qget(res.2 .sAwready) = 0#1 ∧ qget(res.2 .sWready) = 0#1 ∧
      qget(res.2 .sB.valid) = 0#1 ∧
      ∀ k : Fin 3, qget((qvec3Get qget(res.2 .mAw.ports) k) .valid) = 0#1 ∧
                   qget((qvec3Get qget(res.2 .mWb.w) k) .valid) = 0#1 ∧
                   qvec3Get qget(res.2 .mWb.bready) k = 0#1) ∧
    (qget(sAw.valid) = 1#1 → InM2Addr qget(sAw.addr) →
      qget(res.1 .addr.ctrl.state) = 1#1 ∧ qget(res.1 .addr.ctrl.sAready) = 0#1 ∧
      qget(res.1 .addr.ctrl.mAvalid) = 1#1 ∧
      qget(res.1 .addr.ctrl.mSelect) = AxiAperture.m2.toQ ∧
      qget(res.1 .addr.ctrl.mDecerr) = 0#1 ∧ qget(res.1 .addr.ctrl.mRcValid) = 0#1 ∧
      qget(res.1 .addr.track.transCount) = 1#5 ∧ qget(res.1 .mWcValid) = 1#1 ∧
      qget(res.1 .bArb.grant) = 0#4 ∧ qget(res.1 .bArb.grantValid) = 0#1 ∧
      qget(res.2 .sAwready) = 0#1 ∧ qget(res.2 .sWready) = 0#1 ∧ qget(res.2 .sB.valid) = 0#1 ∧
      ∀ k : Fin 3, qget((qvec3Get qget(res.2 .mAw.ports) k) .valid) = 0#1 ∧
                   qget((qvec3Get qget(res.2 .mWb.w) k) .valid) = 0#1) := by
  rcases wr with ⟨⟨⟨cSt, cSAr, cMAv, cMSel, cDec, cRc, ⟨⟩⟩, ⟨tCnt, thrs, ⟨⟩⟩, ⟨⟩⟩, mWc,
                  ⟨bGr, bGv, bGe, bMk, ⟨⟩⟩, ⟨s0Ws, s0Wd, s0Wv, s0Bid, s0Bv, ⟨⟩⟩, ms, ⟨⟩⟩
  match thrs, ms with
  | .cons ⟨t0id, t0m, t0c, ⟨⟩⟩ (.cons ⟨t1id, t1m, t1c, ⟨⟩⟩ .nil),
    .cons ⟨⟨tc0, wn0, ws0, wv0, ⟨⟩⟩, ⟨g0, gv0, ge0, ⟨⟩⟩, ⟨p0a, mv0, sr0, ⟨⟩⟩,
           ⟨⟨mp0, mvv0, ⟨⟩⟩, wsr0, ⟨tp0, tvv0, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩⟩
      (.cons ⟨⟨tc1, wn1, ws1, wv1, ⟨⟩⟩, ⟨g1, gv1, ge1, ⟨⟩⟩, ⟨p1a, mv1, sr1, ⟨⟩⟩,
              ⟨⟨mp1, mvv1, ⟨⟩⟩, wsr1, ⟨tp1, tvv1, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩⟩
        (.cons ⟨⟨tc2, wn2, ws2, wv2, ⟨⟩⟩, ⟨g2, gv2, ge2, ⟨⟩⟩, ⟨p2a, mv2, sr2, ⟨⟩⟩,
                ⟨⟨mp2, mvv2, ⟨⟩⟩, wsr2, ⟨tp2, tvv2, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩⟩ .nil)) =>
  rcases mWr with ⟨mp, ⟨⟩⟩
  match mp with
  | .cons ⟨aw0, wr0, bid0, br0, bu0, bv0, ⟨⟩⟩
      (.cons ⟨aw1, wr1, bid1, br1, bu1, bv1, ⟨⟩⟩
        (.cons ⟨aw2, wr2, bid2, br2, bu2, bv2, ⟨⟩⟩ .nil)) =>
  rcases sAw with ⟨aId, aAddr, aLen, aSz, aB, aL, aC, aP, aQ, aU, aVal, ⟨⟩⟩
  rcases sW with ⟨wPay, wU, wVal, ⟨⟩⟩
  rcases hIdle with ⟨hcSt, hcSAr, hcMAv, hcDec, hcRc, htCnt, ht0c, ht1c, hmWc,
    hbGr, hbGv, hs0Wd, hs0Wv, hs0Bv, hMs⟩
  have hm0 := hMs ⟨0, by decide⟩; have hm1 := hMs ⟨1, by decide⟩; have hm2 := hMs ⟨2, by decide⟩
  dsimp only [qvec2Get, qvec3Get, qvecHead, qvecTail, QPath.get, QType.structGetAt]
    at hcSt hcSAr hcMAv hcDec hcRc htCnt ht0c ht1c hmWc hbGr hbGv hs0Wd hs0Wv hs0Bv hm0 hm1 hm2
      hB0 hB1 hB2
  subst hcSt; subst hcSAr; subst hcMAv; subst hcDec; subst hcRc
  subst htCnt; subst ht0c; subst ht1c; subst hmWc; subst hbGr; subst hbGv
  subst hs0Wd; subst hs0Wv; subst hs0Bv; subst hB0; subst hB1; subst hB2
  rcases hm0 with ⟨htc0, hwn0, hwv0, hg0, hgv0, hmv0, hmvv0, htvv0⟩
  subst htc0; subst hwn0; subst hwv0; subst hg0; subst hgv0; subst hmv0; subst hmvv0; subst htvv0
  rcases hm1 with ⟨htc1, hwn1, hwv1, hg1, hgv1, hmv1, hmvv1, htvv1⟩
  subst htc1; subst hwn1; subst hwv1; subst hg1; subst hgv1; subst hmv1; subst hmvv1; subst htvv1
  rcases hm2 with ⟨htc2, hwn2, hwv2, hg2, hgv2, hmv2, hmvv2, htvv2⟩
  subst htc2; subst hwn2; subst hwv2; subst hg2; subst hgv2; subst hmv2; subst hmvv2; subst htvv2
  let a0 := mkAddrSt 0#1 0#1 0#1 cMSel 0#1 0#1 0#5 t0id t0m 0#5 t1id t1m 0#5
  let p0' : AxiMasterWrIn.qtype.interp := (aw0, wr0, bid0, br0, bu0, 0#1, ())
  let p1' : AxiMasterWrIn.qtype.interp := (aw1, wr1, bid1, br1, bu1, 0#1, ())
  let p2' : AxiMasterWrIn.qtype.interp := (aw2, wr2, bid2, br2, bu2, 0#1, ())
  let sA : AxiSlaveAddrChan.qtype.interp :=
    (aId, aAddr, aLen, aSz, aB, aL, aC, aP, aQ, aU, aVal, ())
  let wC : AxiWChan.qtype.interp := (wPay, wU, wVal, ())
  have hBase : ∀ (aNext : CrossbarAddrRouterState.qtype.interp) (mwc' : BitVec 1),
      addrRouterEval 0#1 aId (aAddr.extractLsb' 28 4) aVal 0#1 0#1 1#1
        (if (QUnop.slice 1 1).interp bGe = 1#1 then
           if (QUnop.slice 0 1).interp bGe = 1#1 then s0Bid else bid2
         else if (QUnop.slice 0 1).interp bGe = 1#1 then bid1 else bid0) 0#1 a0 =
        (aNext, mwc') →
      ∃ (m0' m1' m2' : CrossbarWrMasterState.qtype.interp) (sB' : AxiBChan.qtype.interp),
        stepCrossbarWrFn
          (mkWrSt a0 0#1 (mkArb4 0#4 0#1 bGe bMk) (mkWrS0 s0Ws 0#1 0#1 s0Bid 0#1)
            (mkWrM 0#3 1#1 ws0 0#1 0#1 0#1 ge0 p0a 0#1 sr0 mp0 0#1 wsr0 tp0 0#1)
            (mkWrM 0#3 1#1 ws1 0#1 0#1 0#1 ge1 p1a 0#1 sr1 mp1 0#1 wsr1 tp1 0#1)
            (mkWrM 0#3 1#1 ws2 0#1 0#1 0#1 ge2 p2a 0#1 sr2 mp2 0#1 wsr2 tp2 0#1))
          0#1 sA wC sBready (qv3 p0' p1' p2', ()) =
        (mkWrSt aNext (if mwc' = 1#1 then 1#1 else 0#1) (mkArb4 0#4 0#1 0#2 bMk)
            (mkWrS0 s0Ws 0#1 0#1 s0Bid 0#1) m0' m1' m2',
         (0#1, 0#1, sB',
          (qv3 (p0a, 0#1, 0#1, ()) (p1a, 0#1, 0#1, ()) (p2a, 0#1, 0#1, ()), ()),
          (qv3 (mp0, 0#1, 0#1, ()) (mp1, 0#1, 0#1, ()) (mp2, 0#1, 0#1, ()),
           qv3 0#1 0#1 0#1, ()), ())) ∧
        qget(sB'.valid) = 0#1 ∧
        (∀ k : Fin 3, let m := qvec3Get (qv3 m0' m1' m2') k;
          qget(m.own.transCount) = 0#3 ∧ qget(m.own.wSelectNew) = 1#1 ∧
          qget(m.own.wSelectValid) = 0#1 ∧ qget(m.arb.grant) = 0#1 ∧
          qget(m.arb.grantValid) = 0#1 ∧ qget(m.aw.mValid) = 0#1 ∧
          qget(m.w.main.valid) = 0#1 ∧ qget(m.w.temp.valid) = 0#1) := by
    intro aNext mwc' hAddr
    have hEq := stepCrossbarWrFn_decompose a0 0#1 0#4 0#1 bGe bMk s0Ws 0#1 0#1 s0Bid 0#1
      (mkWrM 0#3 1#1 ws0 0#1 0#1 0#1 ge0 p0a 0#1 sr0 mp0 0#1 wsr0 tp0 0#1)
      (mkWrM 0#3 1#1 ws1 0#1 0#1 0#1 ge1 p1a 0#1 sr1 mp1 0#1 wsr1 tp1 0#1)
      (mkWrM 0#3 1#1 ws2 0#1 0#1 0#1 ge2 p2a 0#1 sr2 mp2 0#1 wsr2 tp2 0#1)
      0#1 sA wC sBready p0' p1' p2'
    have hCtrl : qget(a0.ctrl.mAvalid) = 0#1 ∧ qget(a0.ctrl.sAready) = 0#1 ∧
        qget(a0.ctrl.mRcValid) = 0#1 := ⟨rfl, rfl, rfl⟩
    have hSa : qget(sA.valid) = aVal ∧ qget(sA.addr) = aAddr ∧ qget(sA.id) = aId :=
      ⟨rfl, rfl, rfl⟩
    have h01 : ((0#1 : BitVec 1) = 1#1) ↔ False := by decide
    simp only [hCtrl, hSa] at hEq
    dsimp only [p0', p1', p2', wC, QPath.get, QType.structGetAt] at hEq
    simp only [quartz_simp] at hEq
    rw [wrMasterEval_cases.1, wrMasterEval_cases.1, wrMasterEval_cases.1] at hEq
    simp only [ite_self] at hEq
    rw [hAddr, show pack4Bits 0#1 0#1 0#1 0#1 = 0#4 by decide, arb4Eval_cases.1] at hEq
    simp only [hSa, h01, quartz_simp, ↓reduceIte] at hEq
    refine ⟨_, _, _, _, hEq, rfl, fun ⟨i, hi⟩ => ?_⟩
    match i, hi with
    | 0, _ | 1, _ | 2, _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hWr0 : ∀ (sB' : AxiBChan.qtype.interp) (k : Fin 3),
      let out : CrossbarWrOut.qtype.interp :=
        (0#1, 0#1, sB', (qv3 (p0a, 0#1, 0#1, ()) (p1a, 0#1, 0#1, ()) (p2a, 0#1, 0#1, ()), ()),
         (qv3 (mp0, 0#1, 0#1, ()) (mp1, 0#1, 0#1, ()) (mp2, 0#1, 0#1, ()),
          qv3 0#1 0#1 0#1, ()), ())
      qget((qvec3Get qget(out.mAw.ports) k) .valid) = 0#1 ∧
      qget((qvec3Get qget(out.mWb.w) k) .valid) = 0#1 ∧
      qvec3Get qget(out.mWb.bready) k = 0#1 := by
    intro _ ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ | 2, _ => exact ⟨rfl, rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · intro hZ; dsimp only [QPath.get, QType.structGetAt] at hZ; subst hZ
    obtain ⟨m0', m1', m2', sB', hEq, hSb, hM⟩ :=
      hBase a0 0#1 (addrRouterEval_cases.1 _ _ _ _ _ _ _ _ _ _ _)
    erw [hEq]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        by show (if (0#1 : BitVec 1) = 1#1 then 1#1 else 0#1) = 0#1; decide,
        rfl, rfl, rfl, rfl, rfl, hM⟩,
      rfl, rfl, hSb, hWr0 sB'⟩
  · intro hO hM2; dsimp only [QPath.get, QType.structGetAt] at hO hM2; subst hO
    have hTop := m2Aperture_extract_top4 aAddr hM2.1 hM2.2
    obtain ⟨m0', m1', m2', sB', hEq, hSb, _⟩ :=
      hBase (mkAddrSt 1#1 0#1 1#1 AxiAperture.m2.toQ 0#1 0#1 1#5 aId AxiAperture.m2.toQ
        1#5 t1id t1m 0#5) 1#1 (addrRouterEval_cases.2.1 _ _ _ _ _ _ hTop _ _ _ _ _)
    erw [hEq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by show (if (1#1 : BitVec 1) = 1#1 then 1#1 else 0#1) = 1#1; decide,
      rfl, rfl, rfl, rfl, hSb,
      fun k => ⟨(hWr0 sB' k).1, (hWr0 sB' k).2.1⟩⟩

/-- **Write Crossbar Idle Preservation (`qAxiCrossbar_wr_m2Idle_preserved`):**
From `CrossbarWrM2IdleInv wr`, `rst = 0#1`, `sAw.valid = 0#1`, and all three master `bvalid = 0#1`,
`stepCrossbarWrFn` preserves `CrossbarWrM2IdleInv` and keeps all Write outputs quiescent. -/
theorem qAxiCrossbar_wr_m2Idle_preserved
    (wr : CrossbarWrState.qtype.interp) (sAw : AxiSlaveAddrChan.qtype.interp)
    (sW : AxiWChan.qtype.interp) (sBready : BitVec 1) (mWr : AxiMasterWrInArray3.qtype.interp)
    (hIdle : CrossbarWrM2IdleInv wr) (hNoAw : qget(sAw.valid) = 0#1)
    (hB0 : qget((qvec3Get qget(mWr.ports) ⟨0, by decide⟩) .bvalid) = 0#1)
    (hB1 : qget((qvec3Get qget(mWr.ports) ⟨1, by decide⟩) .bvalid) = 0#1)
    (hB2 : qget((qvec3Get qget(mWr.ports) ⟨2, by decide⟩) .bvalid) = 0#1) :
    let res := stepCrossbarWrFn wr 0#1 sAw sW sBready mWr
    CrossbarWrM2IdleInv res.1 ∧ qget(res.2 .sAwready) = 0#1 ∧ qget(res.2 .sWready) = 0#1 ∧
    qget(res.2 .sB.valid) = 0#1 ∧
    (∀ k : Fin 3, qget((qvec3Get qget(res.2 .mAw.ports) k) .valid) = 0#1 ∧
                  qget((qvec3Get qget(res.2 .mWb.w) k) .valid) = 0#1 ∧
                  qvec3Get qget(res.2 .mWb.bready) k = 0#1) :=
  (wr_from_idle_both wr sAw sW sBready mWr hIdle hB0 hB1 hB2).1 hNoAw

/-- Single-cycle M2 write accept (`Cycle 0`): from `CrossbarWrM2IdleInv`, an M2-range `sAw`
request (`InM2Addr sAw.addr`, `sAw.valid = 1#1`) immediately routes to `AxiAperture.m2` with
`mDecerr = 0#1`, `mAvalid = 1#1`, `mWcValid = 1#1`, `transCount = 1#5`,
and keeps M0/M1 quiescent. -/
theorem qAxiCrossbar_wr_m2_accept
    (wr : CrossbarWrState.qtype.interp) (sAw : AxiSlaveAddrChan.qtype.interp)
    (sW : AxiWChan.qtype.interp) (sBready : BitVec 1) (mWr : AxiMasterWrInArray3.qtype.interp)
    (hIdle : CrossbarWrM2IdleInv wr) (hVal : qget(sAw.valid) = 1#1)
    (hM2 : InM2Addr qget(sAw.addr))
    (hB0 : qget((qvec3Get qget(mWr.ports) ⟨0, by decide⟩) .bvalid) = 0#1)
    (hB1 : qget((qvec3Get qget(mWr.ports) ⟨1, by decide⟩) .bvalid) = 0#1)
    (hB2 : qget((qvec3Get qget(mWr.ports) ⟨2, by decide⟩) .bvalid) = 0#1) :
    let res := stepCrossbarWrFn wr 0#1 sAw sW sBready mWr
    qget(res.1 .addr.ctrl.state) = 1#1 ∧ qget(res.1 .addr.ctrl.sAready) = 0#1 ∧
    qget(res.1 .addr.ctrl.mAvalid) = 1#1 ∧
    qget(res.1 .addr.ctrl.mSelect) = AxiAperture.m2.toQ ∧
    qget(res.1 .addr.ctrl.mDecerr) = 0#1 ∧ qget(res.1 .addr.ctrl.mRcValid) = 0#1 ∧
    qget(res.1 .addr.track.transCount) = 1#5 ∧ qget(res.1 .mWcValid) = 1#1 ∧
    qget(res.1 .bArb.grant) = 0#4 ∧ qget(res.1 .bArb.grantValid) = 0#1 ∧
    qget(res.2 .sAwready) = 0#1 ∧ qget(res.2 .sWready) = 0#1 ∧ qget(res.2 .sB.valid) = 0#1 ∧
    (∀ k : Fin 3, qget((qvec3Get qget(res.2 .mAw.ports) k) .valid) = 0#1 ∧
                  qget((qvec3Get qget(res.2 .mWb.w) k) .valid) = 0#1) :=
  (wr_from_idle_both wr sAw sW sBready mWr hIdle hB0 hB1 hB2).2 hVal hM2

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

end
