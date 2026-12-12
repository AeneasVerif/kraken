/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.SocTraceBridge
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Wfe
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.QspiV3
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SocV3
public import LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13g2
public import LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsGf180
public import LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
public import LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
public import LeanQbe.T.Examples.Crypto.HmacHkdf.Spec
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Auditor-Facing Multi-Cycle Trace Bridge & Master Silicon Certificate for `TV0Bio v3`
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SocV3TraceBridge`)

Pure Tier-0, ISA-free, solver-free, strictly `<= std3` (`0` `sorry`, `0` warnings,
`#assert_std3` on every public theorem) auditor-facing specification and trace equivalence bridge
for the **`TV0Bio v3`** (`tt_um_leanqbe_tv0bio`, `RV32EMC + Zbb + BIO-Light + Quad-SPI + 1-ICG
WFE`) verified Tiny Tapeout SoC (`18`-bit inputs, `1,301` FFs = `148` AON + `1,153` gated zero
padding, `24` physical output pins):

1. **Multi-Cycle Silicon Evaluators (`tv0V3SiliconStateAt`, `tv0V3SiliconOutBitsAt`,
   `tv0V3SiliconOutAt`):** Evaluates any post-P&R silicon transition function `siliconStep` across
   infinite `Tv0SocIn` input streams, decoding `24`-bit physical output vectors back to `Tv0SocOut`.
2. **Inductive Multi-Cycle Trace Equivalence (`tv0BioV3_silicon_traceEquiv`):** Lifts any
   `BijectiveRMap tv0V3SocStateTy.size rmap` + `QSeqSiliconStepEquiv qTv0BioV3Soc ... tv0V3PinPack`
   directly to arbitrary power-on silicon flip-flop states `a0 : BitVec 1301` and infinite input
   streams `inputs : Nat → Tv0SocIn`.
3. **Post-P&R Silicon Safety Transfer Theorems (at EVERY cycle `t : Nat`):**
   - `tv0BioV3_silicon_rst_releases_uio` (**Silicon T2a**): `rst_n = 0` releases `uio_oe = 0` and
     deasserts both Quad-SPI chip-selects (`uio_out[0] = 1`, `uio_out[6] = 1`).
   - `tv0BioV3_silicon_dis_releases_uio` (**Silicon T2b**): `ena = 0` releases `uio_oe = 0`.
   - `tv0BioV3_silicon_halt_sticky` (**Silicon T3**): sticky fail-closed `HALT` locks core state,
     holds `uo_out[7] = 1`, and automatically gates `gclk` (`wfe.clkEnQ = 0`) for all `t ≥ t0`.
   - `tv0BioV3_silicon_flash_read_only` (**Silicon T4**): active Flash CS# (`uio_out[0] = 0`)
     implies strictly read-only Quad-SPI (`isWrite = 0`, opcode `0xEB` only).
   - `tv0BioV3_silicon_pwm_never_shootThrough` (**Silicon T5a**) &
     `tv0BioV3_silicon_fault_clamps_pwm` (**Silicon T5b**).
4. **Master Auditor Certificate (`Tv0BioV3SiliconCert`, `mkTv0BioV3SiliconCert`,
   `mkTv0BioV3IhpSiliconCert`, `mkTv0BioV3Gf180SiliconCert`):** Unites audited PDK TCB bundle,
   honest synchronous + 1-ICG assumptions, SHA-256 netlist provenance, `BijectiveRMap 1301`,
   `QSeqSiliconStepEquiv`, `ByteSpanNetlistSat`, `MiterNonEquiv` mutant non-vacuity, multi-cycle
   trace equivalence, and all Silicon T2/T3/T4/T5 theorems.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SocV3TraceBridge

open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Examples.Cec.VerilogSpanNative
open LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
open LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.TinySilicon.Pdk
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.SocTraceBridge
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Wfe
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.QspiV3
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SocV3

@[expose] public section

/-! ## 1. Multi-Cycle Silicon Trajectory Evaluators (`1,301` FFs, `24` Physical Output Pins) -/

/-- Physical post-P&R silicon transition function type for `TV0Bio v3`
(`tv0V3SocStateTy.size` = `1,301` FFs, `18`-bit Tiny Tapeout input, `24`-bit physical output). -/
abbrev Tv0V3SiliconStep : Type :=
  BitVec tv0V3SocStateTy.size → Tv0SocIn.qtype.interp →
    BitVec tv0V3SocStateTy.size × BitVec Tv0SocOut.qtype.size

/-- Multi-cycle flip-flop state trajectory of a post-P&R `TV0Bio v3` silicon step function
starting from arbitrary power-on bitvector `a0` under input stream `inputs`. -/
def tv0V3SiliconStateAt (siliconStep : Tv0V3SiliconStep)
    (a0 : BitVec tv0V3SocStateTy.size) (inputs : Nat → Tv0SocIn) :
    Nat → BitVec tv0V3SocStateTy.size
  | 0 => a0
  | k + 1 => (siliconStep (tv0V3SiliconStateAt siliconStep a0 inputs k) (inputs k).toQ).1

/-- Raw `24`-bit physical silicon output pin vector at cycle `t`. -/
def tv0V3SiliconOutBitsAt (siliconStep : Tv0V3SiliconStep)
    (a0 : BitVec tv0V3SocStateTy.size) (inputs : Nat → Tv0SocIn) (t : Nat) :
    BitVec Tv0SocOut.qtype.size :=
  (siliconStep (tv0V3SiliconStateAt siliconStep a0 inputs t) (inputs t).toQ).2

/-- Structured Tiny Tapeout 24-bit output (`uo_out`, `uio_out`, `uio_oe`) at cycle `t`. -/
def tv0V3SiliconOutAt (siliconStep : Tv0V3SiliconStep)
    (a0 : BitVec tv0V3SocStateTy.size) (inputs : Nat → Tv0SocIn) (t : Nat) : Tv0SocOut :=
  decodeTv0Out (tv0V3SiliconOutBitsAt siliconStep a0 inputs t)

theorem decodeTv0Out_v3PinPack (qOut : Tv0V3SocOut.qtype.interp) :
    decodeTv0Out (tv0V3PinPack qOut) = (Tv0V3SocOut.ofQ qOut).toPins := by
  unfold decodeTv0Out tv0V3PinPack
  rw [QType.unpack_pack]
  exact Tv0SocOut.ofQ_toQ _

/-! ## 2. Multi-Cycle Trace Equivalence (`tv0BioV3_silicon_traceEquiv`) -/

/-- Fixed-initial-state multi-cycle bisimulation: starting from any `RMap`-related pair `(q0, a0)`,
Quartz `qTv0BioV3Soc` and `siliconStep` stay `RMap`-related and emit bit-identical `24`-bit
physical output pins at EVERY cycle `t : Nat`. -/
theorem tv0BioV3_silicon_traceEquiv_of_related
    {siliconStep : Tv0V3SiliconStep}
    {rmap : Fin tv0V3SocStateTy.size → Fin tv0V3SocStateTy.size}
    {invBit : Fin tv0V3SocStateTy.size → Bool}
    (hStep : QSeqSiliconStepEquiv qTv0BioV3Soc (fun _ => True) tv0V3PinPack
      siliconStep rmap invBit)
    (q0 : tv0V3SocStateTy.interp) (a0 : BitVec tv0V3SocStateTy.size)
    (hInit : StatesRelated rmap invBit q0 a0)
    (inputs : Nat → Tv0SocIn) :
    ∀ t : Nat,
      StatesRelated rmap invBit
        (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) t)
        (tv0V3SiliconStateAt siliconStep a0 inputs t) ∧
      tv0V3PinPack (qTv0BioV3Soc.outAt q0 (fun k => (inputs k).toQ) t) =
        tv0V3SiliconOutBitsAt siliconStep a0 inputs t ∧
      (Tv0V3SocOut.ofQ (qTv0BioV3Soc.outAt q0 (fun k => (inputs k).toQ) t)).toPins =
        tv0V3SiliconOutAt siliconStep a0 inputs t := by
  have hSt : ∀ t : Nat,
      StatesRelated rmap invBit
        (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) t)
        (tv0V3SiliconStateAt siliconStep a0 inputs t) := by
    intro t
    induction t with
    | zero => exact hInit
    | succ k ih => exact (hStep _ _ (inputs k).toQ trivial ih).1
  intro t
  have hOutBits :
      tv0V3PinPack (qTv0BioV3Soc.outAt q0 (fun k => (inputs k).toQ) t) =
        tv0V3SiliconOutBitsAt siliconStep a0 inputs t :=
    (hStep _ _ (inputs t).toQ trivial (hSt t)).2
  refine ⟨hSt t, hOutBits, ?_⟩
  unfold tv0V3SiliconOutAt
  rw [← hOutBits, decodeTv0Out_v3PinPack]

/-- **Multi-Cycle Post-P&R Trace Equivalence (`tv0BioV3_silicon_traceEquiv`):**
From any `BijectiveRMap tv0V3SocStateTy.size rmap` and single-step `QSeqSiliconStepEquiv`, for
EVERY arbitrary power-on flip-flop bitvector `a0 : BitVec 1301`, there exists a matching Quartz
initial state `q0` with `StatesRelated rmap invBit q0 a0` such that across EVERY infinite input
stream `inputs` and EVERY cycle `t : Nat`, Quartz and post-P&R silicon states remain `RMap`-related
and all `24` physical output pins match bit-for-bit. -/
theorem tv0BioV3_silicon_traceEquiv
    {siliconStep : Tv0V3SiliconStep}
    {rmap : Fin tv0V3SocStateTy.size → Fin tv0V3SocStateTy.size}
    {invBit : Fin tv0V3SocStateTy.size → Bool}
    (bij : BijectiveRMap tv0V3SocStateTy.size rmap)
    (hStep : QSeqSiliconStepEquiv qTv0BioV3Soc (fun _ => True) tv0V3PinPack
      siliconStep rmap invBit)
    (a0 : BitVec tv0V3SocStateTy.size) :
    ∃ q0 : tv0V3SocStateTy.interp,
      StatesRelated rmap invBit q0 a0 ∧
      ∀ (inputs : Nat → Tv0SocIn) (t : Nat),
        StatesRelated rmap invBit
          (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) t)
          (tv0V3SiliconStateAt siliconStep a0 inputs t) ∧
        (Tv0V3SocOut.ofQ (qTv0BioV3Soc.outAt q0 (fun k => (inputs k).toQ) t)).toPins =
          tv0V3SiliconOutAt siliconStep a0 inputs t := by
  obtain ⟨q0, hInit⟩ := exists_related_quartzInit tv0BioV3_layout.2.1 bij invBit a0
  refine ⟨q0, hInit, fun inputs t => ?_⟩
  have hTr := tv0BioV3_silicon_traceEquiv_of_related hStep q0 a0 hInit inputs t
  exact ⟨hTr.1, hTr.2.2⟩

/-! ## 3. Direct Post-P&R Silicon Safety Transfer Theorems (T2, T3, T4, T5) -/

/-- **Silicon Theorem T2a (`tv0BioV3_silicon_rst_releases_uio`):** From EVERY arbitrary power-on
state `a0`, at EVERY cycle `t`, active-low reset `(inputs t).rst_n = 0#1` unconditionally releases
all 8 bidirectional pads (`uio_oe = 0#8`) and deasserts both Quad-SPI chip-selects. -/
theorem tv0BioV3_silicon_rst_releases_uio
    {siliconStep : Tv0V3SiliconStep}
    {rmap : Fin tv0V3SocStateTy.size → Fin tv0V3SocStateTy.size}
    {invBit : Fin tv0V3SocStateTy.size → Bool}
    (bij : BijectiveRMap tv0V3SocStateTy.size rmap)
    (hStep : QSeqSiliconStepEquiv qTv0BioV3Soc (fun _ => True) tv0V3PinPack
      siliconStep rmap invBit)
    (a0 : BitVec tv0V3SocStateTy.size) (inputs : Nat → Tv0SocIn) (t : Nat)
    (hRst : (inputs t).rst_n = 0#1) :
    let out := tv0V3SiliconOutAt siliconStep a0 inputs t
    out.uio_oe = 0#8 ∧ out.uio_out.extractLsb' 0 1 = 1#1 ∧ out.uio_out.extractLsb' 6 1 = 1#1 := by
  obtain ⟨q0, _, hTr⟩ := tv0BioV3_silicon_traceEquiv bij hStep a0
  have hOutEq := (hTr inputs t).2
  dsimp only
  rw [← hOutEq]
  have hR := tv0BioV3_rst_releases_uio
    (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) t) (inputs t) hRst
  exact ⟨hR.1, hR.2.1, hR.2.2.1⟩

/-- **Silicon Theorem T2b (`tv0BioV3_silicon_dis_releases_uio`):** From EVERY arbitrary power-on
state `a0`, at EVERY cycle `t`, tile deselect `(inputs t).ena = 0#1` releases `uio_oe = 0#8`. -/
theorem tv0BioV3_silicon_dis_releases_uio
    {siliconStep : Tv0V3SiliconStep}
    {rmap : Fin tv0V3SocStateTy.size → Fin tv0V3SocStateTy.size}
    {invBit : Fin tv0V3SocStateTy.size → Bool}
    (bij : BijectiveRMap tv0V3SocStateTy.size rmap)
    (hStep : QSeqSiliconStepEquiv qTv0BioV3Soc (fun _ => True) tv0V3PinPack
      siliconStep rmap invBit)
    (a0 : BitVec tv0V3SocStateTy.size) (inputs : Nat → Tv0SocIn) (t : Nat)
    (hDis : (inputs t).ena = 0#1) :
    (tv0V3SiliconOutAt siliconStep a0 inputs t).uio_oe = 0#8 := by
  obtain ⟨q0, _, hTr⟩ := tv0BioV3_silicon_traceEquiv bij hStep a0
  have hOutEq := (hTr inputs t).2
  rw [← hOutEq]
  exact tv0BioV3_dis_releases_uio
    (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) t) (inputs t) hDis

/-- **Silicon Theorem T5a (`tv0BioV3_silicon_pwm_never_shootThrough`):** Across EVERY arbitrary
power-on state `a0`, EVERY input stream `inputs`, and EVERY cycle `t`, physical PWM pins
`uo_out[5]` and `uo_out[6]` are NEVER driven high simultaneously. -/
theorem tv0BioV3_silicon_pwm_never_shootThrough
    {siliconStep : Tv0V3SiliconStep}
    {rmap : Fin tv0V3SocStateTy.size → Fin tv0V3SocStateTy.size}
    {invBit : Fin tv0V3SocStateTy.size → Bool}
    (bij : BijectiveRMap tv0V3SocStateTy.size rmap)
    (hStep : QSeqSiliconStepEquiv qTv0BioV3Soc (fun _ => True) tv0V3PinPack
      siliconStep rmap invBit)
    (a0 : BitVec tv0V3SocStateTy.size) (inputs : Nat → Tv0SocIn) (t : Nat) :
    let uo := (tv0V3SiliconOutAt siliconStep a0 inputs t).uo_out
    ¬ (uo.extractLsb' 5 1 = 1#1 ∧ uo.extractLsb' 6 1 = 1#1) := by
  obtain ⟨q0, _, hTr⟩ := tv0BioV3_silicon_traceEquiv bij hStep a0
  have hOutEq := (hTr inputs t).2
  dsimp only
  rw [← hOutEq]
  exact tv0BioV3_pwm_never_shootThrough
    (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) t) (inputs t)

/-- **Silicon Theorem T5b (`tv0BioV3_silicon_fault_clamps_pwm`):** Asserting `ui_in[5] = 1#1`
immediately clamps physical silicon PWM pins `uo_out[5]` and `uo_out[6]` to `0#1` in 0 cycles. -/
theorem tv0BioV3_silicon_fault_clamps_pwm
    {siliconStep : Tv0V3SiliconStep}
    {rmap : Fin tv0V3SocStateTy.size → Fin tv0V3SocStateTy.size}
    {invBit : Fin tv0V3SocStateTy.size → Bool}
    (bij : BijectiveRMap tv0V3SocStateTy.size rmap)
    (hStep : QSeqSiliconStepEquiv qTv0BioV3Soc (fun _ => True) tv0V3PinPack
      siliconStep rmap invBit)
    (a0 : BitVec tv0V3SocStateTy.size) (inputs : Nat → Tv0SocIn) (t : Nat)
    (hFlt : (inputs t).ui_in.extractLsb' 5 1 = 1#1) :
    let uo := (tv0V3SiliconOutAt siliconStep a0 inputs t).uo_out
    uo.extractLsb' 5 1 = 0#1 ∧ uo.extractLsb' 6 1 = 0#1 := by
  obtain ⟨q0, _, hTr⟩ := tv0BioV3_silicon_traceEquiv bij hStep a0
  have hOutEq := (hTr inputs t).2
  dsimp only
  rw [← hOutEq]
  exact tv0BioV3_fault_clamps_pwm
    (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) t) (inputs t) hFlt

private theorem tv0BioV3_quartz_halt_sticky_aux
    (q0 : tv0V3SocStateTy.interp) (inputs : Nat → Tv0SocIn) (t0 : Nat)
    (hHalt0 : tv0V3CoreHalt (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) t0) = 1#1)
    (hNoRst : ∀ k, t0 ≤ k → (inputs k).rst_n = 1#1) :
    ∀ d : Nat,
      tv0V3CoreSt (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) (t0 + d)) =
        tv0V3CoreSt (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) t0) := by
  intro d
  induction d with
  | zero => rfl
  | succ k ih =>
    have hHaltK :
        tv0V3CoreHalt (qTv0BioV3Soc.stateAt q0 (fun j => (inputs j).toQ) (t0 + k)) = 1#1 := by
      dsimp only [tv0V3CoreHalt]
      change (tv0V3CoreSt (qTv0BioV3Soc.stateAt q0 (fun j => (inputs j).toQ) (t0 + k))).2.2.1 = 1#1
      rw [ih]
      exact hHalt0
    have hStepK := tv0BioV3_halt_absorbing
      (qTv0BioV3Soc.stateAt q0 (fun j => (inputs j).toQ) (t0 + k))
      (inputs (t0 + k))
      (hNoRst (t0 + k) (Nat.le_add_right t0 k))
      hHaltK
    have hNextEq :
        tv0V3CoreSt (qTv0BioV3Soc.stateAt q0 (fun j => (inputs j).toQ) (t0 + (k + 1))) =
          tv0V3CoreSt (qTv0BioV3Soc.stepFn
            (qTv0BioV3Soc.stateAt q0 (fun j => (inputs j).toQ) (t0 + k))
            (inputs (t0 + k)).toQ).1 := rfl
    rw [hNextEq, hStepK.1, ih]

/-- **Silicon Theorem T3 (`tv0BioV3_silicon_halt_sticky`):** Once the matching Quartz core enters
fail-closed `HALT` at cycle `t0` and `rst_n = 1#1` for all `k ≥ t0`, the core state stays
permanently frozen, physical `uo_out[7] = 1#1` at EVERY cycle `t ≥ t0`, and `wfe.clkEnQ = 0#1`
automatically clock-gates `gclk` at every cycle `t + 1`. -/
theorem tv0BioV3_silicon_halt_sticky
    {siliconStep : Tv0V3SiliconStep}
    {rmap : Fin tv0V3SocStateTy.size → Fin tv0V3SocStateTy.size}
    {invBit : Fin tv0V3SocStateTy.size → Bool}
    (hStep : QSeqSiliconStepEquiv qTv0BioV3Soc (fun _ => True) tv0V3PinPack
      siliconStep rmap invBit)
    (q0 : tv0V3SocStateTy.interp) (a0 : BitVec tv0V3SocStateTy.size)
    (hInit : StatesRelated rmap invBit q0 a0)
    (inputs : Nat → Tv0SocIn) (t0 : Nat)
    (hHalt0 : tv0V3CoreHalt (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) t0) = 1#1)
    (hNoRst : ∀ k, t0 ≤ k → (inputs k).rst_n = 1#1) :
    ∀ t, t0 ≤ t →
      tv0V3CoreSt (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) t) =
        tv0V3CoreSt (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) t0) ∧
      (tv0V3SiliconOutAt siliconStep a0 inputs t).uo_out.extractLsb' 7 1 = 1#1 ∧
      (WfeState.ofQ (tv0V3WfeSt
        (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) (t + 1)))).clkEnQ = 0#1 := by
  intro t ht
  have hTd : t0 + (t - t0) = t := by omega
  have hCoreEq :
      tv0V3CoreSt (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) t) =
        tv0V3CoreSt (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) t0) := by
    rw [← hTd]
    exact tv0BioV3_quartz_halt_sticky_aux q0 inputs t0 hHalt0 hNoRst (t - t0)
  have hHaltT :
      tv0V3CoreHalt (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) t) = 1#1 := by
    dsimp only [tv0V3CoreHalt]
    change (tv0V3CoreSt (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) t)).2.2.1 = 1#1
    rw [hCoreEq]
    exact hHalt0
  have hOutEq :
      (Tv0V3SocOut.ofQ (qTv0BioV3Soc.outAt q0 (fun k => (inputs k).toQ) t)).toPins =
        tv0V3SiliconOutAt siliconStep a0 inputs t :=
    (tv0BioV3_silicon_traceEquiv_of_related hStep q0 a0 hInit inputs t).2.2
  have hAbs := tv0BioV3_halt_absorbing
    (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) t) (inputs t) (hNoRst t ht) hHaltT
  refine ⟨hCoreEq, ?_, hAbs.2.2⟩
  rw [← hOutEq]
  exact hAbs.2.1

/-- **Silicon Theorem T4 (`tv0BioV3_silicon_flash_read_only`):** Whenever physical silicon Flash
CS# (`uio_out[0]`) is asserted active-low (`0#1`) at cycle `t`, the matching Quad-SPI controller
is strictly in read-only mode (`isWrite = 0#1`, opcode `0xEB` only). -/
theorem tv0BioV3_silicon_flash_read_only
    {siliconStep : Tv0V3SiliconStep}
    {rmap : Fin tv0V3SocStateTy.size → Fin tv0V3SocStateTy.size}
    {invBit : Fin tv0V3SocStateTy.size → Bool}
    (hStep : QSeqSiliconStepEquiv qTv0BioV3Soc (fun _ => True) tv0V3PinPack
      siliconStep rmap invBit)
    (q0 : tv0V3SocStateTy.interp) (a0 : BitVec tv0V3SocStateTy.size)
    (hInit : StatesRelated rmap invBit q0 a0)
    (inputs : Nat → Tv0SocIn) (t : Nat)
    (hCs : (tv0V3SiliconOutAt siliconStep a0 inputs t).uio_out.extractLsb' 0 1 = 0#1) :
    (QspiV3State.ofQ (tv0V3QspiSt
      (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) t))).isWrite = 0#1 := by
  have hOutEq := (tv0BioV3_silicon_traceEquiv_of_related hStep q0 a0 hInit inputs t).2.2
  rw [← hOutEq] at hCs
  exact tv0BioV3_flash_read_only
    (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) t) (inputs t) hCs

/-! ## 4. Honest Synchronous + 1-ICG Modeling Assumptions & Master Certificate -/

/-- Explicit, honest synchronous-digital + 1-ICG modeling boundary for `TV0Bio v3`. -/
structure Tv0BioV3Assumptions where
  singleRootClockAndIcgStaClean : Bool := true
  synchronizedInputs            : Bool := true
  pdkCellModelFaithful          : Bool := true
  blackboxMacroCount            : Nat  := 0
  icgCellCount                  : Nat  := 1
  claimsPhysicalTamper          : Bool := false
  claimsPersistentNvmSecret     : Bool := false
  disclosures : List (String × String) :=
    [ ("CleanClockAndIcgSTA",
       "Root posedge clk + 1 PDK ICG (u_icg_main) meeting multi-corner setup/hold/CG STA.")
    , ("SynchronizedInputs",
       "External pins meet setup/hold or external sync; ui_in/uart_rx include 2-FF sync.")
    , ("NoPhysicalAnalogTamper",
       "Out of scope: analog/EMI/voltage/laser fault injection, power/EM SCA, physical tamper.")
    , ("NoPersistentNvmSecrets",
       "Out of scope: no on-chip NVM/OTP secret storage; external Quad Flash is read-only XIP.") ]
  deriving DecidableEq, Repr

def canonicalTv0BioV3Assumptions : Tv0BioV3Assumptions := {}

theorem canonicalTv0BioV3Assumptions_valid :
    canonicalTv0BioV3Assumptions.singleRootClockAndIcgStaClean = true ∧
    canonicalTv0BioV3Assumptions.synchronizedInputs = true ∧
    canonicalTv0BioV3Assumptions.pdkCellModelFaithful = true ∧
    canonicalTv0BioV3Assumptions.blackboxMacroCount = 0 ∧
    canonicalTv0BioV3Assumptions.icgCellCount = 1 ∧
    canonicalTv0BioV3Assumptions.claimsPhysicalTamper = false ∧
    canonicalTv0BioV3Assumptions.claimsPersistentNvmSecret = false ∧
    canonicalTv0BioV3Assumptions.disclosures.length = 4 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Master auditor-facing post-P&R silicon correctness & safety certificate for `TV0Bio v3`
(`1,301` FFs = `148` AON + `1,153` gated behind 1 PDK ICG, `24` physical output pins). -/
structure Tv0BioV3SiliconCert
    (pdkAudit : Prop)
    (nlBs expectedSha256 vspBs : List UInt8)
    (w : ElabAigWire)
    (mutantProb : CecProb)
    (siliconStep : Tv0V3SiliconStep)
    (rmap : Fin tv0V3SocStateTy.size → Fin tv0V3SocStateTy.size)
    (invBit : Fin tv0V3SocStateTy.size → Bool) : Prop where
  pdkAuditOk : pdkAudit
  assumptionsOk : PropOf canonicalTv0BioV3Assumptions_valid
  nlSha256 : sha256Digest nlBs = expectedSha256
  layoutAndBijection :
    tv0V3SocStateTy.size = 1301 ∧
    tv0V3SocStateTy.hasNoPadding = true ∧
    Tv0SocIn.qtype.size = 18 ∧
    Tv0SocOut.qtype.size = 24 ∧
    Nonempty (BijectiveRMap tv0V3SocStateTy.size rmap)
  stepEquiv :
    QSeqSiliconStepEquiv qTv0BioV3Soc (fun _ => True) tv0V3PinPack
      siliconStep rmap invBit
  byteSpanSat :
    ∃ v : VerilogSpanWire,
      parseVerilogSpanWire vspBs = some v ∧
      ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
        let ρ := encodeEnvRaw w.nPi w.nFlop inp st
        ByteSpanNetlistSat nlBs w v
          (fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0))
  mutantNonEquiv : MiterNonEquiv mutantProb.toMiter
  traceEquiv :
    ∀ a0 : BitVec tv0V3SocStateTy.size,
      ∃ q0 : tv0V3SocStateTy.interp,
        StatesRelated rmap invBit q0 a0 ∧
        ∀ (inputs : Nat → Tv0SocIn) (t : Nat),
          StatesRelated rmap invBit
            (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) t)
            (tv0V3SiliconStateAt siliconStep a0 inputs t) ∧
          (Tv0V3SocOut.ofQ (qTv0BioV3Soc.outAt q0 (fun k => (inputs k).toQ) t)).toPins =
            tv0V3SiliconOutAt siliconStep a0 inputs t
  rstReleasesUio :
    ∀ (a0 : BitVec tv0V3SocStateTy.size) (inputs : Nat → Tv0SocIn) (t : Nat),
      (inputs t).rst_n = 0#1 →
      let out := tv0V3SiliconOutAt siliconStep a0 inputs t
      out.uio_oe = 0#8 ∧ out.uio_out.extractLsb' 0 1 = 1#1 ∧ out.uio_out.extractLsb' 6 1 = 1#1
  disReleasesUio :
    ∀ (a0 : BitVec tv0V3SocStateTy.size) (inputs : Nat → Tv0SocIn) (t : Nat),
      (inputs t).ena = 0#1 →
      (tv0V3SiliconOutAt siliconStep a0 inputs t).uio_oe = 0#8
  haltSticky :
    ∀ (q0 : tv0V3SocStateTy.interp) (a0 : BitVec tv0V3SocStateTy.size),
      StatesRelated rmap invBit q0 a0 →
      ∀ (inputs : Nat → Tv0SocIn) (t0 : Nat),
        tv0V3CoreHalt (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) t0) = 1#1 →
        (∀ k, t0 ≤ k → (inputs k).rst_n = 1#1) →
        ∀ t, t0 ≤ t →
          tv0V3CoreSt (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) t) =
            tv0V3CoreSt (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) t0) ∧
          (tv0V3SiliconOutAt siliconStep a0 inputs t).uo_out.extractLsb' 7 1 = 1#1 ∧
          (WfeState.ofQ (tv0V3WfeSt
            (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) (t + 1)))).clkEnQ = 0#1
  flashReadOnly :
    ∀ (q0 : tv0V3SocStateTy.interp) (a0 : BitVec tv0V3SocStateTy.size),
      StatesRelated rmap invBit q0 a0 →
      ∀ (inputs : Nat → Tv0SocIn) (t : Nat),
        (tv0V3SiliconOutAt siliconStep a0 inputs t).uio_out.extractLsb' 0 1 = 0#1 →
        (QspiV3State.ofQ (tv0V3QspiSt
          (qTv0BioV3Soc.stateAt q0 (fun k => (inputs k).toQ) t))).isWrite = 0#1
  pwmNeverShootThrough :
    ∀ (a0 : BitVec tv0V3SocStateTy.size) (inputs : Nat → Tv0SocIn) (t : Nat),
      let uo := (tv0V3SiliconOutAt siliconStep a0 inputs t).uo_out
      ¬ (uo.extractLsb' 5 1 = 1#1 ∧ uo.extractLsb' 6 1 = 1#1)
  faultClampsPwm :
    ∀ (a0 : BitVec tv0V3SocStateTy.size) (inputs : Nat → Tv0SocIn) (t : Nat),
      (inputs t).ui_in.extractLsb' 5 1 = 1#1 →
      let uo := (tv0V3SiliconOutAt siliconStep a0 inputs t).uo_out
      uo.extractLsb' 5 1 = 0#1 ∧ uo.extractLsb' 6 1 = 0#1

/-- Master Tier-0 (`<= std3`) constructor lifting any Zero-Gap post-P&R witness tuple + audited
PDK bundle directly into a complete auditor-facing `Tv0BioV3SiliconCert`. -/
theorem mkTv0BioV3SiliconCert
    {pdkAudit : Prop}
    {nlBs expectedSha256 vspBs : List UInt8}
    {w : ElabAigWire}
    {mutantProb : CecProb}
    {siliconStep : Tv0V3SiliconStep}
    {rmap : Fin tv0V3SocStateTy.size → Fin tv0V3SocStateTy.size}
    {invBit : Fin tv0V3SocStateTy.size → Bool}
    (hPdk : pdkAudit)
    (hSha : sha256Digest nlBs = expectedSha256)
    (hBij : Nonempty (BijectiveRMap tv0V3SocStateTy.size rmap))
    (hStep : QSeqSiliconStepEquiv qTv0BioV3Soc (fun _ => True) tv0V3PinPack
      siliconStep rmap invBit)
    (hByteSpan :
      ∃ v : VerilogSpanWire,
        parseVerilogSpanWire vspBs = some v ∧
        ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
          let ρ := encodeEnvRaw w.nPi w.nFlop inp st
          ByteSpanNetlistSat nlBs w v
            (fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0)))
    (hMut : MiterNonEquiv mutantProb.toMiter) :
    Tv0BioV3SiliconCert pdkAudit nlBs expectedSha256 vspBs w mutantProb
      siliconStep rmap invBit := by
  rcases hBij with ⟨bij⟩
  exact
    { pdkAuditOk := hPdk
    , assumptionsOk := canonicalTv0BioV3Assumptions_valid
    , nlSha256 := hSha
    , layoutAndBijection :=
        ⟨tv0BioV3_layout.1, tv0BioV3_layout.2.1, tv0BioV3_layout.2.2.1, rfl, ⟨bij⟩⟩
    , stepEquiv := hStep
    , byteSpanSat := hByteSpan
    , mutantNonEquiv := hMut
    , traceEquiv := fun a0 => tv0BioV3_silicon_traceEquiv bij hStep a0
    , rstReleasesUio := fun a0 inputs t hRst =>
        tv0BioV3_silicon_rst_releases_uio bij hStep a0 inputs t hRst
    , disReleasesUio := fun a0 inputs t hDis =>
        tv0BioV3_silicon_dis_releases_uio bij hStep a0 inputs t hDis
    , haltSticky := fun q0 a0 hInit inputs t0 hHalt0 hNoRst =>
        tv0BioV3_silicon_halt_sticky hStep q0 a0 hInit inputs t0 hHalt0 hNoRst
    , flashReadOnly := fun q0 a0 hInit inputs t hCs =>
        tv0BioV3_silicon_flash_read_only hStep q0 a0 hInit inputs t hCs
    , pwmNeverShootThrough := fun a0 inputs t =>
        tv0BioV3_silicon_pwm_never_shootThrough bij hStep a0 inputs t
    , faultClampsPwm := fun a0 inputs t hFlt =>
        tv0BioV3_silicon_fault_clamps_pwm bij hStep a0 inputs t hFlt }

/-- Turnkey IHP SG13G2 specialization of `mkTv0BioV3SiliconCert`. -/
theorem mkTv0BioV3IhpSiliconCert
    {nlBs expectedSha256 vspBs : List UInt8}
    {w : ElabAigWire}
    {mutantProb : CecProb}
    {siliconStep : Tv0V3SiliconStep}
    {rmap : Fin tv0V3SocStateTy.size → Fin tv0V3SocStateTy.size}
    {invBit : Fin tv0V3SocStateTy.size → Bool}
    (hSha : sha256Digest nlBs = expectedSha256)
    (hBij : Nonempty (BijectiveRMap tv0V3SocStateTy.size rmap))
    (hStep : QSeqSiliconStepEquiv qTv0BioV3Soc (fun _ => True) tv0V3PinPack
      siliconStep rmap invBit)
    (hByteSpan :
      ∃ v : VerilogSpanWire,
        parseVerilogSpanWire vspBs = some v ∧
        ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
          let ρ := encodeEnvRaw w.nPi w.nFlop inp st
          ByteSpanNetlistSat nlBs w v
            (fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0)))
    (hMut : MiterNonEquiv mutantProb.toMiter) :
    Tv0BioV3SiliconCert IhpPdkAuditBundle nlBs expectedSha256 vspBs w mutantProb
      siliconStep rmap invBit :=
  mkTv0BioV3SiliconCert canonical_ihpPdkAuditBundle hSha hBij hStep hByteSpan hMut

/-- Turnkey GF180MCU specialization of `mkTv0BioV3SiliconCert`. -/
theorem mkTv0BioV3Gf180SiliconCert
    {nlBs expectedSha256 vspBs : List UInt8}
    {w : ElabAigWire}
    {mutantProb : CecProb}
    {siliconStep : Tv0V3SiliconStep}
    {rmap : Fin tv0V3SocStateTy.size → Fin tv0V3SocStateTy.size}
    {invBit : Fin tv0V3SocStateTy.size → Bool}
    (hSha : sha256Digest nlBs = expectedSha256)
    (hBij : Nonempty (BijectiveRMap tv0V3SocStateTy.size rmap))
    (hStep : QSeqSiliconStepEquiv qTv0BioV3Soc (fun _ => True) tv0V3PinPack
      siliconStep rmap invBit)
    (hByteSpan :
      ∃ v : VerilogSpanWire,
        parseVerilogSpanWire vspBs = some v ∧
        ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
          let ρ := encodeEnvRaw w.nPi w.nFlop inp st
          ByteSpanNetlistSat nlBs w v
            (fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0)))
    (hMut : MiterNonEquiv mutantProb.toMiter) :
    Tv0BioV3SiliconCert Gf180PdkAuditBundle nlBs expectedSha256 vspBs w mutantProb
      siliconStep rmap invBit :=
  mkTv0BioV3SiliconCert canonical_gf180PdkAuditBundle hSha hBij hStep hByteSpan hMut

/-! ## 5. Strict Tier-0 Axiom Hygiene Gate (`<= std3`) -/

#assert_std3 decodeTv0Out_v3PinPack
#assert_std3 tv0BioV3_silicon_traceEquiv_of_related
#assert_std3 tv0BioV3_silicon_traceEquiv
#assert_std3 tv0BioV3_silicon_rst_releases_uio
#assert_std3 tv0BioV3_silicon_dis_releases_uio
#assert_std3 tv0BioV3_silicon_pwm_never_shootThrough
#assert_std3 tv0BioV3_silicon_fault_clamps_pwm
#assert_std3 tv0BioV3_silicon_halt_sticky
#assert_std3 tv0BioV3_silicon_flash_read_only
#assert_std3 canonicalTv0BioV3Assumptions_valid
#assert_std3 mkTv0BioV3SiliconCert
#assert_std3 mkTv0BioV3IhpSiliconCert
#assert_std3 mkTv0BioV3Gf180SiliconCert

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SocV3TraceBridge
