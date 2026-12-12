/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc
public import LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13g2
public import LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsGf180
public import LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
public import LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
public import LeanQbe.T.Examples.Crypto.HmacHkdf.Spec
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Auditor-Facing Multi-Cycle Trace Bridge & Master Silicon Certificate for `tt_um_leanqbe_tv0bio`
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.SocTraceBridge`)

Pure Tier-0, ISA-free, solver-free, strictly `<= std3` (`0` `sorry`, `0` `bv_decide`,
`0` `native_decide`, `0` `LeanQbeAttest`/`Tier1` imports) auditor-facing specification and trace
equivalence bridge for the `TV0Bio` (`TinyVault-MCU/0-BIO`, `tt_um_leanqbe_tv0bio`) verified
Tiny Tapeout SoC (`18`-bit inputs, `1,073` FFs zero-padding, `24`-bit outputs):

1. **Multi-Cycle Silicon Evaluators (`tv0SiliconStateAt`, `tv0SiliconOutBitsAt`,
   `tv0SiliconOutAt`):** Evaluates any post-P&R silicon transition function `siliconStep` across
   infinite `Tv0SocIn` input streams, decoding `24`-bit physical output vectors back to `Tv0SocOut`
   via `Tv0SocOut.ofQ (Tv0SocOut.qtype.unpack ...)`.
2. **Inductive Multi-Cycle Trace Equivalence (`tv0Bio_silicon_traceEquiv`):** Lifts any
   `BijectiveRMap tv0SocStateTy.size rmap` + `QSeqSiliconStepEquiv qTv0BioSoc ...` directly to
   arbitrary power-on silicon flip-flop states `a0 : BitVec tv0SocStateTy.size` and infinite
   input streams `inputs : Nat → Tv0SocIn`.
3. **Post-P&R Silicon Safety Transfer Theorems (at EVERY cycle `t : Nat`):**
   - `tv0Bio_silicon_rst_releases_uio` (**Silicon T2a**): `rst_n = 0` releases `uio_oe = 0` and
     deasserts both SPI chip-selects (`uio_out[0] = 1`, `uio_out[6] = 1`).
   - `tv0Bio_silicon_dis_releases_uio` (**Silicon T2b**): `ena = 0` releases `uio_oe = 0`.
   - `tv0Bio_silicon_halt_sticky` (**Silicon T3**): sticky fail-closed `HALT` locks core state
     and holds `uo_out[7] = 1` for all `t ≥ t0` while `rst_n = 1`.
   - `tv0Bio_silicon_flash_read_only` (**Silicon T4**): active Flash CS# (`uio_out[0] = 0`)
     implies strictly read-only QSPI (`isWrite = 0`).
   - `tv0Bio_silicon_pwm_never_shootThrough` (**Silicon T5a**): unconditional hardware mutual
     exclusion on physical PWM pins `uo_out[5]` and `uo_out[6]`.
   - `tv0Bio_silicon_fault_clamps_pwm` (**Silicon T5b**): `ui_in[5] = 1` clamps both PWM pins
     `uo_out[5]` and `uo_out[6]` to `0` in 0 extra cycles.
4. **Auditable PDK TCB Bundles & Honest Modeling Boundary:**
   `IhpPdkAuditBundle`, `Gf180PdkAuditBundle`, and `Tv0BioAssumptions` (clean multi-corner STA
   clock, synchronized inputs, explicit non-claims for physical/analog tamper & persistent NVM
   secrets).
5. **Master Auditor Certificate (`Tv0BioSiliconCert`, `mkTv0BioSiliconCert`,
   `mkTv0BioIhpSiliconCert`, `mkTv0BioGf180SiliconCert`):** Unites PDK audit bundle, SHA-256
   netlist provenance, `BijectiveRMap tv0SocStateTy.size`, `QSeqSiliconStepEquiv`,
   `ByteSpanNetlistSat`, `MiterNonEquiv` negative-control non-vacuity, multi-cycle trace
   equivalence, and all Silicon T2/T3/T4/T5 theorems.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.SocTraceBridge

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
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Periphs
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc

@[expose] public section

/-! ## 1. Multi-Cycle Silicon Trajectory Evaluators -/

/-- Physical post-P&R silicon transition function type for `tt_um_leanqbe_tv0bio`
(`tv0SocStateTy.size` = `1,073` FFs, `18`-bit Tiny Tapeout input, `24`-bit physical output pins). -/
abbrev Tv0SiliconStep : Type :=
  BitVec tv0SocStateTy.size → Tv0SocIn.qtype.interp →
    BitVec tv0SocStateTy.size × BitVec Tv0SocOut.qtype.size

/-- Decode a physical `24`-bit silicon output pin vector back into structured `Tv0SocOut`. -/
def decodeTv0Out (bits : BitVec Tv0SocOut.qtype.size) : Tv0SocOut :=
  Tv0SocOut.ofQ (Tv0SocOut.qtype.unpack bits)

/-- Core sticky-halt bit (`st.core.halted`) projected from `tv0SocStateTy.interp`. -/
abbrev tv0CoreHaltedBit (st : tv0SocStateTy.interp) : BitVec 1 :=
  st.1.2.2.1

/-- Multi-cycle flip-flop state trajectory of a post-P&R `tt_um_leanqbe_tv0bio` silicon step
function starting from arbitrary power-on bitvector `a0` under input stream `inputs`. -/
def tv0SiliconStateAt (siliconStep : Tv0SiliconStep)
    (a0 : BitVec tv0SocStateTy.size) (inputs : Nat → Tv0SocIn) :
    Nat → BitVec tv0SocStateTy.size
  | 0 => a0
  | k + 1 => (siliconStep (tv0SiliconStateAt siliconStep a0 inputs k) (inputs k).toQ).1

/-- Raw `24`-bit physical silicon output pin vector at cycle `t`. -/
def tv0SiliconOutBitsAt (siliconStep : Tv0SiliconStep)
    (a0 : BitVec tv0SocStateTy.size) (inputs : Nat → Tv0SocIn) (t : Nat) :
    BitVec Tv0SocOut.qtype.size :=
  (siliconStep (tv0SiliconStateAt siliconStep a0 inputs t) (inputs t).toQ).2

/-- Structured Tiny Tapeout 24-bit output (`uo_out`, `uio_out`, `uio_oe`) at cycle `t`, decoded
via `Tv0SocOut.ofQ (Tv0SocOut.qtype.unpack ...)`. -/
def tv0SiliconOutAt (siliconStep : Tv0SiliconStep)
    (a0 : BitVec tv0SocStateTy.size) (inputs : Nat → Tv0SocIn) (t : Nat) : Tv0SocOut :=
  decodeTv0Out (tv0SiliconOutBitsAt siliconStep a0 inputs t)

theorem decodeTv0Out_pack (qOut : Tv0SocOut.qtype.interp) :
    decodeTv0Out (Tv0SocOut.qtype.pack qOut) = Tv0SocOut.ofQ qOut := by
  unfold decodeTv0Out
  rw [QType.unpack_pack]

/-! ## 2. Multi-Cycle Trace Equivalence (`tv0Bio_silicon_traceEquiv`) -/

/-- Fixed-initial-state multi-cycle bisimulation: starting from any `RMap`-related pair `(q0, a0)`,
Quartz `qTv0BioSoc` and `siliconStep` stay `RMap`-related and emit bit-identical `24`-bit outputs
(both raw packed bits and decoded `Tv0SocOut`) at EVERY cycle `t : Nat`. -/
theorem tv0Bio_silicon_traceEquiv_of_related
    {siliconStep : Tv0SiliconStep}
    {rmap : Fin tv0SocStateTy.size → Fin tv0SocStateTy.size}
    {invBit : Fin tv0SocStateTy.size → Bool}
    (hStep : QSeqSiliconStepEquiv qTv0BioSoc (fun _ => True) Tv0SocOut.qtype.pack
      siliconStep rmap invBit)
    (q0 : tv0SocStateTy.interp) (a0 : BitVec tv0SocStateTy.size)
    (hInit : StatesRelated rmap invBit q0 a0)
    (inputs : Nat → Tv0SocIn) :
    ∀ t : Nat,
      StatesRelated rmap invBit
        (qTv0BioSoc.stateAt q0 (fun k => (inputs k).toQ) t)
        (tv0SiliconStateAt siliconStep a0 inputs t) ∧
      Tv0SocOut.qtype.pack (qTv0BioSoc.outAt q0 (fun k => (inputs k).toQ) t) =
        tv0SiliconOutBitsAt siliconStep a0 inputs t ∧
      Tv0SocOut.ofQ (qTv0BioSoc.outAt q0 (fun k => (inputs k).toQ) t) =
        tv0SiliconOutAt siliconStep a0 inputs t := by
  have hSt : ∀ t : Nat,
      StatesRelated rmap invBit
        (qTv0BioSoc.stateAt q0 (fun k => (inputs k).toQ) t)
        (tv0SiliconStateAt siliconStep a0 inputs t) := by
    intro t
    induction t with
    | zero => exact hInit
    | succ k ih => exact (hStep _ _ (inputs k).toQ trivial ih).1
  intro t
  have hOutBits :
      Tv0SocOut.qtype.pack (qTv0BioSoc.outAt q0 (fun k => (inputs k).toQ) t) =
        tv0SiliconOutBitsAt siliconStep a0 inputs t :=
    (hStep _ _ (inputs t).toQ trivial (hSt t)).2
  refine ⟨hSt t, hOutBits, ?_⟩
  unfold tv0SiliconOutAt
  rw [← hOutBits, decodeTv0Out_pack]

/-- **Multi-Cycle Post-P&R Trace Equivalence (`tv0Bio_silicon_traceEquiv`):**
From any `BijectiveRMap tv0SocStateTy.size rmap` and single-step `QSeqSiliconStepEquiv`, for EVERY
arbitrary power-on flip-flop bitvector `a0 : BitVec tv0SocStateTy.size`, there exists a matching
Quartz initial state `q0 : tv0SocStateTy.interp` with `StatesRelated rmap invBit q0 a0` such that
across EVERY infinite input stream `inputs : Nat → Tv0SocIn` and EVERY cycle `t : Nat`, Quartz and
post-P&R silicon states remain `RMap`-related and all `24` physical output pins match bit-for-bit.
-/
theorem tv0Bio_silicon_traceEquiv
    {siliconStep : Tv0SiliconStep}
    {rmap : Fin tv0SocStateTy.size → Fin tv0SocStateTy.size}
    {invBit : Fin tv0SocStateTy.size → Bool}
    (bij : BijectiveRMap tv0SocStateTy.size rmap)
    (hStep : QSeqSiliconStepEquiv qTv0BioSoc (fun _ => True) Tv0SocOut.qtype.pack
      siliconStep rmap invBit)
    (a0 : BitVec tv0SocStateTy.size) :
    ∃ q0 : tv0SocStateTy.interp,
      StatesRelated rmap invBit q0 a0 ∧
      ∀ (inputs : Nat → Tv0SocIn) (t : Nat),
        StatesRelated rmap invBit
          (qTv0BioSoc.stateAt q0 (fun k => (inputs k).toQ) t)
          (tv0SiliconStateAt siliconStep a0 inputs t) ∧
        Tv0SocOut.ofQ (qTv0BioSoc.outAt q0 (fun k => (inputs k).toQ) t) =
          tv0SiliconOutAt siliconStep a0 inputs t := by
  obtain ⟨q0, hInit⟩ := exists_related_quartzInit tv0Bio_layout.2.1 bij invBit a0
  refine ⟨q0, hInit, fun inputs t => ?_⟩
  have hTr := tv0Bio_silicon_traceEquiv_of_related hStep q0 a0 hInit inputs t
  exact ⟨hTr.1, hTr.2.2⟩

/-! ## 3. Direct Post-P&R Silicon Safety Transfer Theorems (T2, T3, T4, T5) -/

/-- **Silicon Theorem T2a (`tv0Bio_silicon_rst_releases_uio`):** From EVERY arbitrary power-on
flip-flop state `a0 : BitVec tv0SocStateTy.size`, at EVERY cycle `t : Nat`, active-low reset
`(inputs t).rst_n = 0#1` unconditionally releases all 8 bidirectional pads (`uio_oe = 0#8`) and
deasserts both SPI chip-selects (`uio_out[0] = 1#1`, `uio_out[6] = 1#1`). -/
theorem tv0Bio_silicon_rst_releases_uio
    {siliconStep : Tv0SiliconStep}
    {rmap : Fin tv0SocStateTy.size → Fin tv0SocStateTy.size}
    {invBit : Fin tv0SocStateTy.size → Bool}
    (bij : BijectiveRMap tv0SocStateTy.size rmap)
    (hStep : QSeqSiliconStepEquiv qTv0BioSoc (fun _ => True) Tv0SocOut.qtype.pack
      siliconStep rmap invBit)
    (a0 : BitVec tv0SocStateTy.size) (inputs : Nat → Tv0SocIn) (t : Nat)
    (hRst : (inputs t).rst_n = 0#1) :
    let out := tv0SiliconOutAt siliconStep a0 inputs t
    out.uio_oe = 0#8 ∧ out.uio_out.extractLsb' 0 1 = 1#1 ∧ out.uio_out.extractLsb' 6 1 = 1#1 := by
  obtain ⟨q0, _, hTr⟩ := tv0Bio_silicon_traceEquiv bij hStep a0
  have hOutEq := (hTr inputs t).2
  dsimp only
  rw [← hOutEq]
  exact tv0Bio_rst_releases_uio
    (qTv0BioSoc.stateAt q0 (fun k => (inputs k).toQ) t) (inputs t) hRst

/-- **Silicon Theorem T2b (`tv0Bio_silicon_dis_releases_uio`):** From EVERY arbitrary power-on
flip-flop state `a0 : BitVec tv0SocStateTy.size`, at EVERY cycle `t : Nat`, tile deselect
`(inputs t).ena = 0#1` unconditionally releases all 8 bidirectional pads (`uio_oe = 0#8`). -/
theorem tv0Bio_silicon_dis_releases_uio
    {siliconStep : Tv0SiliconStep}
    {rmap : Fin tv0SocStateTy.size → Fin tv0SocStateTy.size}
    {invBit : Fin tv0SocStateTy.size → Bool}
    (bij : BijectiveRMap tv0SocStateTy.size rmap)
    (hStep : QSeqSiliconStepEquiv qTv0BioSoc (fun _ => True) Tv0SocOut.qtype.pack
      siliconStep rmap invBit)
    (a0 : BitVec tv0SocStateTy.size) (inputs : Nat → Tv0SocIn) (t : Nat)
    (hDis : (inputs t).ena = 0#1) :
    (tv0SiliconOutAt siliconStep a0 inputs t).uio_oe = 0#8 := by
  obtain ⟨q0, _, hTr⟩ := tv0Bio_silicon_traceEquiv bij hStep a0
  have hOutEq := (hTr inputs t).2
  rw [← hOutEq]
  exact tv0Bio_dis_releases_uio
    (qTv0BioSoc.stateAt q0 (fun k => (inputs k).toQ) t) (inputs t) hDis

/-- **Silicon Theorem T5a (`tv0Bio_silicon_pwm_never_shootThrough`):** From EVERY arbitrary
power-on flip-flop state `a0 : BitVec tv0SocStateTy.size`, across EVERY input stream `inputs` and
EVERY cycle `t : Nat`, the post-P&R silicon netlist NEVER drives physical PWM pins `uo_out[5]`
(`pwm_hi`) and `uo_out[6]` (`pwm_lo`) high simultaneously. -/
theorem tv0Bio_silicon_pwm_never_shootThrough
    {siliconStep : Tv0SiliconStep}
    {rmap : Fin tv0SocStateTy.size → Fin tv0SocStateTy.size}
    {invBit : Fin tv0SocStateTy.size → Bool}
    (bij : BijectiveRMap tv0SocStateTy.size rmap)
    (hStep : QSeqSiliconStepEquiv qTv0BioSoc (fun _ => True) Tv0SocOut.qtype.pack
      siliconStep rmap invBit)
    (a0 : BitVec tv0SocStateTy.size) (inputs : Nat → Tv0SocIn) (t : Nat) :
    let uo := (tv0SiliconOutAt siliconStep a0 inputs t).uo_out
    ¬ (uo.extractLsb' 5 1 = 1#1 ∧ uo.extractLsb' 6 1 = 1#1) := by
  obtain ⟨q0, _, hTr⟩ := tv0Bio_silicon_traceEquiv bij hStep a0
  have hOutEq := (hTr inputs t).2
  dsimp only
  rw [← hOutEq]
  exact tv0Bio_pwm_never_shootThrough
    (qTv0BioSoc.stateAt q0 (fun k => (inputs k).toQ) t) (inputs t)

/-- **Silicon Theorem T5b (`tv0Bio_silicon_fault_clamps_pwm`):** From EVERY arbitrary power-on
flip-flop state `a0 : BitVec tv0SocStateTy.size`, at EVERY cycle `t : Nat`, asserting
`(inputs t).ui_in[5] = 1#1` (`fault_in`) immediately clamps both physical silicon PWM pins
`uo_out[5]` and `uo_out[6]` to `0#1` in 0 extra cycles. -/
theorem tv0Bio_silicon_fault_clamps_pwm
    {siliconStep : Tv0SiliconStep}
    {rmap : Fin tv0SocStateTy.size → Fin tv0SocStateTy.size}
    {invBit : Fin tv0SocStateTy.size → Bool}
    (bij : BijectiveRMap tv0SocStateTy.size rmap)
    (hStep : QSeqSiliconStepEquiv qTv0BioSoc (fun _ => True) Tv0SocOut.qtype.pack
      siliconStep rmap invBit)
    (a0 : BitVec tv0SocStateTy.size) (inputs : Nat → Tv0SocIn) (t : Nat)
    (hFlt : (inputs t).ui_in.extractLsb' 5 1 = 1#1) :
    let uo := (tv0SiliconOutAt siliconStep a0 inputs t).uo_out
    uo.extractLsb' 5 1 = 0#1 ∧ uo.extractLsb' 6 1 = 0#1 := by
  obtain ⟨q0, _, hTr⟩ := tv0Bio_silicon_traceEquiv bij hStep a0
  have hOutEq := (hTr inputs t).2
  dsimp only
  rw [← hOutEq]
  exact tv0Bio_fault_clamps_pwm
    (qTv0BioSoc.stateAt q0 (fun k => (inputs k).toQ) t) (inputs t) hFlt

private theorem tv0Bio_quartz_halt_sticky_aux
    (q0 : tv0SocStateTy.interp) (inputs : Nat → Tv0SocIn) (t0 : Nat)
    (hHalt0 : tv0CoreHaltedBit (qTv0BioSoc.stateAt q0 (fun k => (inputs k).toQ) t0) = 1#1)
    (hNoRst : ∀ k, t0 ≤ k → (inputs k).rst_n = 1#1) :
    ∀ d : Nat,
      (qTv0BioSoc.stateAt q0 (fun k => (inputs k).toQ) (t0 + d)).1 =
        (qTv0BioSoc.stateAt q0 (fun k => (inputs k).toQ) t0).1 := by
  intro d
  induction d with
  | zero => rfl
  | succ k ih =>
    have hHaltK :
        tv0CoreHaltedBit (qTv0BioSoc.stateAt q0 (fun j => (inputs j).toQ) (t0 + k)) = 1#1 := by
      dsimp only [tv0CoreHaltedBit]
      rw [ih]
      exact hHalt0
    have hStepK := tv0Bio_halt_absorbing
      (qTv0BioSoc.stateAt q0 (fun j => (inputs j).toQ) (t0 + k))
      (inputs (t0 + k))
      (hNoRst (t0 + k) (Nat.le_add_right t0 k))
      hHaltK
    have hNextEq :
        (qTv0BioSoc.stateAt q0 (fun j => (inputs j).toQ) (t0 + (k + 1))).1 =
          (qTv0BioSoc.stepFn
            (qTv0BioSoc.stateAt q0 (fun j => (inputs j).toQ) (t0 + k))
            (inputs (t0 + k)).toQ).1.1 := rfl
    rw [hNextEq, hStepK.1, ih]

/-- **Silicon Theorem T3 (`tv0Bio_silicon_halt_sticky`):** Once the matching Quartz core enters
the fail-closed `HALT` state at cycle `t0` (`tv0CoreHaltedBit (qState t0) = 1#1`) and active-low
reset remains deasserted (`(inputs k).rst_n = 1#1` for all `k ≥ t0`), the core state stays
permanently frozen and the post-P&R silicon netlist unconditionally drives `uo_out[7] = 1#1`
(`halted`) at EVERY cycle `t ≥ t0`. -/
theorem tv0Bio_silicon_halt_sticky
    {siliconStep : Tv0SiliconStep}
    {rmap : Fin tv0SocStateTy.size → Fin tv0SocStateTy.size}
    {invBit : Fin tv0SocStateTy.size → Bool}
    (hStep : QSeqSiliconStepEquiv qTv0BioSoc (fun _ => True) Tv0SocOut.qtype.pack
      siliconStep rmap invBit)
    (q0 : tv0SocStateTy.interp) (a0 : BitVec tv0SocStateTy.size)
    (hInit : StatesRelated rmap invBit q0 a0)
    (inputs : Nat → Tv0SocIn) (t0 : Nat)
    (hHalt0 : tv0CoreHaltedBit (qTv0BioSoc.stateAt q0 (fun k => (inputs k).toQ) t0) = 1#1)
    (hNoRst : ∀ k, t0 ≤ k → (inputs k).rst_n = 1#1) :
    ∀ t, t0 ≤ t →
      (qTv0BioSoc.stateAt q0 (fun k => (inputs k).toQ) t).1 =
        (qTv0BioSoc.stateAt q0 (fun k => (inputs k).toQ) t0).1 ∧
      (tv0SiliconOutAt siliconStep a0 inputs t).uo_out.extractLsb' 7 1 = 1#1 := by
  intro t ht
  have hTd : t0 + (t - t0) = t := by omega
  have hCoreEq :
      (qTv0BioSoc.stateAt q0 (fun k => (inputs k).toQ) t).1 =
        (qTv0BioSoc.stateAt q0 (fun k => (inputs k).toQ) t0).1 := by
    rw [← hTd]
    exact tv0Bio_quartz_halt_sticky_aux q0 inputs t0 hHalt0 hNoRst (t - t0)
  have hHaltT :
      tv0CoreHaltedBit (qTv0BioSoc.stateAt q0 (fun k => (inputs k).toQ) t) = 1#1 := by
    dsimp only [tv0CoreHaltedBit]
    rw [hCoreEq]
    exact hHalt0
  have hOutEq : Tv0SocOut.ofQ (qTv0BioSoc.outAt q0 (fun k => (inputs k).toQ) t) =
      tv0SiliconOutAt siliconStep a0 inputs t :=
    (tv0Bio_silicon_traceEquiv_of_related hStep q0 a0 hInit inputs t).2.2
  have hAbs := tv0Bio_halt_absorbing
    (qTv0BioSoc.stateAt q0 (fun k => (inputs k).toQ) t) (inputs t) (hNoRst t ht) hHaltT
  refine ⟨hCoreEq, ?_⟩
  rw [← hOutEq]
  exact hAbs.2

/-- **Silicon Theorem T4 (`tv0Bio_silicon_flash_read_only`):** Whenever physical silicon Flash CS#
(`uio_out[0]`) is asserted active-low (`0#1`) at cycle `t`, the matching QSPI controller is
strictly in read mode (`isWrite = 0#1`), never issuing a Flash program or erase command. -/
theorem tv0Bio_silicon_flash_read_only
    {siliconStep : Tv0SiliconStep}
    {rmap : Fin tv0SocStateTy.size → Fin tv0SocStateTy.size}
    {invBit : Fin tv0SocStateTy.size → Bool}
    (hStep : QSeqSiliconStepEquiv qTv0BioSoc (fun _ => True) Tv0SocOut.qtype.pack
      siliconStep rmap invBit)
    (q0 : tv0SocStateTy.interp) (a0 : BitVec tv0SocStateTy.size)
    (hInit : StatesRelated rmap invBit q0 a0)
    (inputs : Nat → Tv0SocIn) (t : Nat)
    (hCs : (tv0SiliconOutAt siliconStep a0 inputs t).uio_out.extractLsb' 0 1 = 0#1) :
    (QspiState.ofQ (qTv0BioSoc.stateAt q0 (fun k => (inputs k).toQ) t).2.1).isWrite = 0#1 := by
  have hOutEq := (tv0Bio_silicon_traceEquiv_of_related hStep q0 a0 hInit inputs t).2.2
  rw [← hOutEq] at hCs
  exact tv0Bio_flash_read_only
    (qTv0BioSoc.stateAt q0 (fun k => (inputs k).toQ) t) (inputs t) hCs

/-! ## 4. Open-PDK Cell-Library TCB Audit Bundles & Honest Synchronous-Digital Assumptions -/

/-- Transparently project the proposition proved by an audited Tier-0 theorem. -/
abbrev PropOf {P : Prop} (_ : P) : Prop := P

/-- All `8` kernel-checked (`<= std3`) `StdCellsIhpSg13g2` TCB audit theorems (`84`-cell foundry
inventory accounting + `8` SRAM macros, duplicate-free names, tristate exclusion, combinational &
physical well-formedness, key-gate / mux / `dfrbpq` async-clear truth tables) bundled for direct
auditor inspection. -/
structure IhpPdkAuditBundle : Prop where
  inventory_ok      : PropOf StdCellsIhpSg13g2.sg13g2_inventory_accounting
  names_nodup       : PropOf StdCellsIhpSg13g2.sg13g2_names_nodup
  tristate_excluded : PropOf StdCellsIhpSg13g2.sg13g2_tristate_excluded
  comb_all_wf       : PropOf StdCellsIhpSg13g2.sg13g2_comb_all_wf
  phys_all_wf       : PropOf StdCellsIhpSg13g2.sg13g2_phys_all_wf
  key_gates_tt      : PropOf StdCellsIhpSg13g2.sg13g2_key_gates_truth_table
  mux_tt            : PropOf StdCellsIhpSg13g2.sg13g2_mux_truth_table
  dfrbpq_clear_tt   : PropOf StdCellsIhpSg13g2.sg13g2_dfrbpq_async_clear_truth_table

/-- Canonical kernel-verified IHP SG13G2 PDK TCB audit bundle (`<= std3`). -/
theorem canonical_ihpPdkAuditBundle : IhpPdkAuditBundle where
  inventory_ok      := StdCellsIhpSg13g2.sg13g2_inventory_accounting
  names_nodup       := StdCellsIhpSg13g2.sg13g2_names_nodup
  tristate_excluded := StdCellsIhpSg13g2.sg13g2_tristate_excluded
  comb_all_wf       := StdCellsIhpSg13g2.sg13g2_comb_all_wf
  phys_all_wf       := StdCellsIhpSg13g2.sg13g2_phys_all_wf
  key_gates_tt      := StdCellsIhpSg13g2.sg13g2_key_gates_truth_table
  mux_tt            := StdCellsIhpSg13g2.sg13g2_mux_truth_table
  dfrbpq_clear_tt   := StdCellsIhpSg13g2.sg13g2_dfrbpq_async_clear_truth_table

/-- All `5` kernel-checked (`<= std3`) `StdCellsGf180` TCB audit theorems (`229`-cell 7T foundry
inventory accounting + `5` SRAM macros, `37`-archetype combinational well-formedness, tristate
exclusion, key-gate & `dffrnq` async-clear truth tables) bundled for direct auditor inspection. -/
structure Gf180PdkAuditBundle : Prop where
  inventory_ok      : PropOf StdCellsGf180.gf180_inventory_accounting
  comb_all_wf       : PropOf StdCellsGf180.gf180_comb_archetypes_all_wf
  tristate_excluded : PropOf StdCellsGf180.gf180_tristate_excluded
  key_gates_tt      : PropOf StdCellsGf180.gf180_key_gates_truth_table
  dffrnq_clear_tt   : PropOf StdCellsGf180.gf180_dffrnq_async_clear_truth_table

/-- Canonical kernel-verified GF180MCU PDK TCB audit bundle (`<= std3`). -/
theorem canonical_gf180PdkAuditBundle : Gf180PdkAuditBundle where
  inventory_ok      := StdCellsGf180.gf180_inventory_accounting
  comb_all_wf       := StdCellsGf180.gf180_comb_archetypes_all_wf
  tristate_excluded := StdCellsGf180.gf180_tristate_excluded
  key_gates_tt      := StdCellsGf180.gf180_key_gates_truth_table
  dffrnq_clear_tt   := StdCellsGf180.gf180_dffrnq_async_clear_truth_table

/-- Explicit, honest synchronous-digital modeling boundary and scope limitations for
`tt_um_leanqbe_tv0bio` silicon certification. Every guarantee in `Tv0BioSiliconCert` holds strictly
within this synchronous digital model; physical/analog attacks and persistent on-chip NVM secret
storage are explicitly out of scope. -/
structure Tv0BioAssumptions where
  /-- Single synchronous rising-edge clock (`clk`) meeting multi-corner sign-off STA
  (setup/hold clean across PVT corners). -/
  singleSyncClockStaClean   : Bool := true
  /-- External primary inputs (`ui_in`, `uio_in`, `ena`, `rst_n`) meet setup/hold timing or are
  externally synchronized (`uart_rx` additionally passes through an internal 2-FF synchronizer). -/
  synchronizedInputs        : Bool := true
  /-- Standard-cell Boolean/sequential models (`StdCellsIhpSg13g2` / `StdCellsGf180`) faithfully
  describe foundry silicon under nominal operating voltage and temperature. -/
  pdkCellModelFaithful      : Bool := true
  /-- Zero unverified blackbox macros in the top-level post-P&R netlist. -/
  blackboxMacroCount        : Nat  := 0
  /-- Honest non-claim: physical/analog fault injection, power/EM side channels, and microprobing
  tamper resistance are NOT claimed. -/
  claimsPhysicalTamper      : Bool := false
  /-- Honest non-claim: no persistent on-chip NVM/OTP secret storage is present or claimed
  (external QSPI Flash is read-only XIP; external PSRAM is off-chip volatile memory). -/
  claimsPersistentNvmSecret : Bool := false
  /-- Itemized auditor-visible modeling disclosures. -/
  disclosures : List (String × String) :=
    [ ("CleanClockSTA",
       "Single synchronous posedge clk meeting multi-corner sign-off STA (setup/hold clean).")
    , ("SynchronizedInputs",
       "External pins meet setup/hold or external sync; uart_rx includes a 2-FF synchronizer.")
    , ("NoPhysicalAnalogTamper",
       "Out of scope: analog/EMI/voltage/laser fault injection, power/EM SCA, physical tamper.")
    , ("NoPersistentNvmSecrets",
       "Out of scope: no on-chip NVM/OTP secret storage; external Flash is read-only XIP.") ]
  deriving DecidableEq, Repr

/-- Canonical honest synchronous-digital assumptions for `tt_um_leanqbe_tv0bio`. -/
def canonicalTv0BioAssumptions : Tv0BioAssumptions := {}

/-- Kernel-checked sanity witness for `canonicalTv0BioAssumptions` (`<= std3`). -/
theorem canonicalTv0BioAssumptions_valid :
    canonicalTv0BioAssumptions.singleSyncClockStaClean = true ∧
    canonicalTv0BioAssumptions.synchronizedInputs = true ∧
    canonicalTv0BioAssumptions.pdkCellModelFaithful = true ∧
    canonicalTv0BioAssumptions.blackboxMacroCount = 0 ∧
    canonicalTv0BioAssumptions.claimsPhysicalTamper = false ∧
    canonicalTv0BioAssumptions.claimsPersistentNvmSecret = false ∧
    canonicalTv0BioAssumptions.disclosures.length = 4 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 5. Master Auditor-Facing Certificate (`Tv0BioSiliconCert` & `mkTv0BioSiliconCert`) -/

/-- Master auditor-facing post-P&R silicon correctness & safety certificate for
`tt_um_leanqbe_tv0bio`, parameterized over the foundry PDK audit bundle (`IhpPdkAuditBundle` or
`Gf180PdkAuditBundle`), raw post-P&R Verilog bytes `nlBs`, pinned SHA-256 digest `expectedSha256`,
elaborated netlist witness `(w, vspBs)`, negative-control mutant `mutantProb`, concrete silicon
transition function `siliconStep`, and bijective flip-flop mapping `(rmap, invBit)`. -/
structure Tv0BioSiliconCert
    (pdkAudit : Prop)
    (nlBs expectedSha256 vspBs : List UInt8)
    (w : ElabAigWire)
    (mutantProb : CecProb)
    (siliconStep : Tv0SiliconStep)
    (rmap : Fin tv0SocStateTy.size → Fin tv0SocStateTy.size)
    (invBit : Fin tv0SocStateTy.size → Bool) : Prop where
  /-- Audited foundry standard-cell library TCB (`IhpPdkAuditBundle` or `Gf180PdkAuditBundle`). -/
  pdkAuditOk : pdkAudit
  /-- Explicit, honest synchronous-digital modeling assumptions and scope disclosures. -/
  assumptionsOk : PropOf canonicalTv0BioAssumptions_valid
  /-- Cryptographic SHA-256 provenance of the raw post-P&R Verilog netlist bytes `nlBs`. -/
  nlSha256 : sha256Digest nlBs = expectedSha256
  /-- Exact `1,073`-FF zero-padding layout and kernel-checked bijective flip-flop mapping. -/
  layoutAndBijection :
    tv0SocStateTy.size = 1073 ∧
    tv0SocStateTy.hasNoPadding = true ∧
    Tv0SocIn.qtype.size = 18 ∧
    Tv0SocOut.qtype.size = 24 ∧
    Nonempty (BijectiveRMap tv0SocStateTy.size rmap)
  /-- Single-step bit-exact equivalence between `qTv0BioSoc` and `siliconStep`. -/
  stepEquiv :
    QSeqSiliconStepEquiv qTv0BioSoc (fun _ => True) Tv0SocOut.qtype.pack
      siliconStep rmap invBit
  /-- Raw Verilog byte-span satisfaction directly over `nlBs` (zero unproved front-end lowering). -/
  byteSpanSat :
    ∃ v : VerilogSpanWire,
      parseVerilogSpanWire vspBs = some v ∧
      ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
        let ρ := encodeEnvRaw w.nPi w.nFlop inp st
        ByteSpanNetlistSat nlBs w v
          (fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0))
  /-- Non-vacuity negative-control mutant witness (`MiterNonEquiv`). -/
  mutantNonEquiv : MiterNonEquiv mutantProb.toMiter
  /-- Multi-cycle trace equivalence from EVERY arbitrary power-on bitvector `a0`. -/
  traceEquiv :
    ∀ a0 : BitVec tv0SocStateTy.size,
      ∃ q0 : tv0SocStateTy.interp,
        StatesRelated rmap invBit q0 a0 ∧
        ∀ (inputs : Nat → Tv0SocIn) (t : Nat),
          StatesRelated rmap invBit
            (qTv0BioSoc.stateAt q0 (fun k => (inputs k).toQ) t)
            (tv0SiliconStateAt siliconStep a0 inputs t) ∧
          Tv0SocOut.ofQ (qTv0BioSoc.outAt q0 (fun k => (inputs k).toQ) t) =
            tv0SiliconOutAt siliconStep a0 inputs t
  /-- **Silicon T2a:** Active-low reset releases all 8 `uio_oe` pads and deasserts both CS#. -/
  rstReleasesUio :
    ∀ (a0 : BitVec tv0SocStateTy.size) (inputs : Nat → Tv0SocIn) (t : Nat),
      (inputs t).rst_n = 0#1 →
      let out := tv0SiliconOutAt siliconStep a0 inputs t
      out.uio_oe = 0#8 ∧ out.uio_out.extractLsb' 0 1 = 1#1 ∧ out.uio_out.extractLsb' 6 1 = 1#1
  /-- **Silicon T2b:** Tile deselect (`ena = 0#1`) unconditionally releases all 8 `uio_oe` pads. -/
  disReleasesUio :
    ∀ (a0 : BitVec tv0SocStateTy.size) (inputs : Nat → Tv0SocIn) (t : Nat),
      (inputs t).ena = 0#1 →
      (tv0SiliconOutAt siliconStep a0 inputs t).uio_oe = 0#8
  /-- **Silicon T3:** Sticky fail-closed `HALT` freezes core state and drives `uo_out[7] = 1`. -/
  haltSticky :
    ∀ (q0 : tv0SocStateTy.interp) (a0 : BitVec tv0SocStateTy.size),
      StatesRelated rmap invBit q0 a0 →
      ∀ (inputs : Nat → Tv0SocIn) (t0 : Nat),
        tv0CoreHaltedBit (qTv0BioSoc.stateAt q0 (fun k => (inputs k).toQ) t0) = 1#1 →
        (∀ k, t0 ≤ k → (inputs k).rst_n = 1#1) →
        ∀ t, t0 ≤ t →
          (qTv0BioSoc.stateAt q0 (fun k => (inputs k).toQ) t).1 =
            (qTv0BioSoc.stateAt q0 (fun k => (inputs k).toQ) t0).1 ∧
          (tv0SiliconOutAt siliconStep a0 inputs t).uo_out.extractLsb' 7 1 = 1#1
  /-- **Silicon T4:** Active Flash CS# (`uio_out[0] = 0#1`) guarantees strictly read-only QSPI. -/
  flashReadOnly :
    ∀ (q0 : tv0SocStateTy.interp) (a0 : BitVec tv0SocStateTy.size),
      StatesRelated rmap invBit q0 a0 →
      ∀ (inputs : Nat → Tv0SocIn) (t : Nat),
        (tv0SiliconOutAt siliconStep a0 inputs t).uio_out.extractLsb' 0 1 = 0#1 →
        (QspiState.ofQ (qTv0BioSoc.stateAt q0 (fun k => (inputs k).toQ) t).2.1).isWrite = 0#1
  /-- **Silicon T5a:** Unconditional hardware anti-shoot-through on `uo_out[5]` & `uo_out[6]`. -/
  pwmNeverShootThrough :
    ∀ (a0 : BitVec tv0SocStateTy.size) (inputs : Nat → Tv0SocIn) (t : Nat),
      let uo := (tv0SiliconOutAt siliconStep a0 inputs t).uo_out
      ¬ (uo.extractLsb' 5 1 = 1#1 ∧ uo.extractLsb' 6 1 = 1#1)
  /-- **Silicon T5b:** 0-cycle hardware fault clamp on `ui_in[5] = 1#1` -> `uo_out[5..6] = 0`. -/
  faultClampsPwm :
    ∀ (a0 : BitVec tv0SocStateTy.size) (inputs : Nat → Tv0SocIn) (t : Nat),
      (inputs t).ui_in.extractLsb' 5 1 = 1#1 →
      let uo := (tv0SiliconOutAt siliconStep a0 inputs t).uo_out
      uo.extractLsb' 5 1 = 0#1 ∧ uo.extractLsb' 6 1 = 0#1

/-- Master Tier-0 (`<= std3`) constructor lifting ANY Zero-Gap post-P&R witness tuple (such as
`Tv0BioIhpCert.Live.tv0bio_ihp_postpnr_verified` or
`Tv0BioGf180Cert.Live.tv0bio_gf180_postpnr_verified`) + an audited PDK bundle directly into a
complete auditor-facing `Tv0BioSiliconCert` with multi-cycle trace equivalence and Silicon
T2/T3/T4/T5 theorems. -/
theorem mkTv0BioSiliconCert
    {pdkAudit : Prop}
    {nlBs expectedSha256 vspBs : List UInt8}
    {w : ElabAigWire}
    {mutantProb : CecProb}
    {siliconStep : Tv0SiliconStep}
    {rmap : Fin tv0SocStateTy.size → Fin tv0SocStateTy.size}
    {invBit : Fin tv0SocStateTy.size → Bool}
    (hPdk : pdkAudit)
    (hSha : sha256Digest nlBs = expectedSha256)
    (hBij : Nonempty (BijectiveRMap tv0SocStateTy.size rmap))
    (hStep : QSeqSiliconStepEquiv qTv0BioSoc (fun _ => True) Tv0SocOut.qtype.pack
      siliconStep rmap invBit)
    (hByteSpan :
      ∃ v : VerilogSpanWire,
        parseVerilogSpanWire vspBs = some v ∧
        ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
          let ρ := encodeEnvRaw w.nPi w.nFlop inp st
          ByteSpanNetlistSat nlBs w v
            (fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0)))
    (hMut : MiterNonEquiv mutantProb.toMiter) :
    Tv0BioSiliconCert pdkAudit nlBs expectedSha256 vspBs w mutantProb siliconStep rmap invBit := by
  rcases hBij with ⟨bij⟩
  exact
    { pdkAuditOk := hPdk
    , assumptionsOk := canonicalTv0BioAssumptions_valid
    , nlSha256 := hSha
    , layoutAndBijection :=
        ⟨tv0Bio_layout.1, tv0Bio_layout.2.1, tv0Bio_layout.2.2.1, tv0Bio_layout.2.2.2.2.1, ⟨bij⟩⟩
    , stepEquiv := hStep
    , byteSpanSat := hByteSpan
    , mutantNonEquiv := hMut
    , traceEquiv := fun a0 => tv0Bio_silicon_traceEquiv bij hStep a0
    , rstReleasesUio := fun a0 inputs t hRst =>
        tv0Bio_silicon_rst_releases_uio bij hStep a0 inputs t hRst
    , disReleasesUio := fun a0 inputs t hDis =>
        tv0Bio_silicon_dis_releases_uio bij hStep a0 inputs t hDis
    , haltSticky := fun q0 a0 hInit inputs t0 hHalt0 hNoRst =>
        tv0Bio_silicon_halt_sticky hStep q0 a0 hInit inputs t0 hHalt0 hNoRst
    , flashReadOnly := fun q0 a0 hInit inputs t hCs =>
        tv0Bio_silicon_flash_read_only hStep q0 a0 hInit inputs t hCs
    , pwmNeverShootThrough := fun a0 inputs t =>
        tv0Bio_silicon_pwm_never_shootThrough bij hStep a0 inputs t
    , faultClampsPwm := fun a0 inputs t hFlt =>
        tv0Bio_silicon_fault_clamps_pwm bij hStep a0 inputs t hFlt }

/-- Turnkey IHP SG13G2 specialization of `mkTv0BioSiliconCert`, wiring `canonical_ihpPdkAuditBundle`
directly into `Tv0BioSiliconCert IhpPdkAuditBundle ...`. -/
theorem mkTv0BioIhpSiliconCert
    {nlBs expectedSha256 vspBs : List UInt8}
    {w : ElabAigWire}
    {mutantProb : CecProb}
    {siliconStep : Tv0SiliconStep}
    {rmap : Fin tv0SocStateTy.size → Fin tv0SocStateTy.size}
    {invBit : Fin tv0SocStateTy.size → Bool}
    (hSha : sha256Digest nlBs = expectedSha256)
    (hBij : Nonempty (BijectiveRMap tv0SocStateTy.size rmap))
    (hStep : QSeqSiliconStepEquiv qTv0BioSoc (fun _ => True) Tv0SocOut.qtype.pack
      siliconStep rmap invBit)
    (hByteSpan :
      ∃ v : VerilogSpanWire,
        parseVerilogSpanWire vspBs = some v ∧
        ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
          let ρ := encodeEnvRaw w.nPi w.nFlop inp st
          ByteSpanNetlistSat nlBs w v
            (fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0)))
    (hMut : MiterNonEquiv mutantProb.toMiter) :
    Tv0BioSiliconCert IhpPdkAuditBundle nlBs expectedSha256 vspBs w mutantProb
      siliconStep rmap invBit :=
  mkTv0BioSiliconCert canonical_ihpPdkAuditBundle hSha hBij hStep hByteSpan hMut

/-- Turnkey GF180MCU specialization of `mkTv0BioSiliconCert`, wiring
`canonical_gf180PdkAuditBundle` directly into `Tv0BioSiliconCert Gf180PdkAuditBundle ...`. -/
theorem mkTv0BioGf180SiliconCert
    {nlBs expectedSha256 vspBs : List UInt8}
    {w : ElabAigWire}
    {mutantProb : CecProb}
    {siliconStep : Tv0SiliconStep}
    {rmap : Fin tv0SocStateTy.size → Fin tv0SocStateTy.size}
    {invBit : Fin tv0SocStateTy.size → Bool}
    (hSha : sha256Digest nlBs = expectedSha256)
    (hBij : Nonempty (BijectiveRMap tv0SocStateTy.size rmap))
    (hStep : QSeqSiliconStepEquiv qTv0BioSoc (fun _ => True) Tv0SocOut.qtype.pack
      siliconStep rmap invBit)
    (hByteSpan :
      ∃ v : VerilogSpanWire,
        parseVerilogSpanWire vspBs = some v ∧
        ∀ (inp : Bits w.nPi) (st : Bits w.nFlop),
          let ρ := encodeEnvRaw w.nPi w.nFlop inp st
          ByteSpanNetlistSat nlBs w v
            (fun id => w.toAig.evalLit ρ (w.netToLit.getD id 0)))
    (hMut : MiterNonEquiv mutantProb.toMiter) :
    Tv0BioSiliconCert Gf180PdkAuditBundle nlBs expectedSha256 vspBs w mutantProb
      siliconStep rmap invBit :=
  mkTv0BioSiliconCert canonical_gf180PdkAuditBundle hSha hBij hStep hByteSpan hMut

/-! ## 6. Strict Tier-0 Axiom Hygiene Gate (`<= std3`) -/

#assert_std3 decodeTv0Out_pack
#assert_std3 tv0Bio_silicon_traceEquiv_of_related
#assert_std3 tv0Bio_silicon_traceEquiv
#assert_std3 tv0Bio_silicon_rst_releases_uio
#assert_std3 tv0Bio_silicon_dis_releases_uio
#assert_std3 tv0Bio_silicon_pwm_never_shootThrough
#assert_std3 tv0Bio_silicon_fault_clamps_pwm
#assert_std3 tv0Bio_silicon_halt_sticky
#assert_std3 tv0Bio_silicon_flash_read_only
#assert_std3 canonical_ihpPdkAuditBundle
#assert_std3 canonical_gf180PdkAuditBundle
#assert_std3 canonicalTv0BioAssumptions_valid
#assert_std3 mkTv0BioSiliconCert
#assert_std3 mkTv0BioIhpSiliconCert
#assert_std3 mkTv0BioGf180SiliconCert

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.SocTraceBridge
