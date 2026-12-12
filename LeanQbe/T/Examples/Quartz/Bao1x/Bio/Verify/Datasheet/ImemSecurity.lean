/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankProofs
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankTheorems
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HostSyncGlue
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue

/-!
# Baochip-1x BIO Layer L4: Host-Core Instruction Memory Exclusion & Program Loading
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.ImemSecurity`)

Composes the verified `<= std3` Quartz subsystem models for the Baochip-1x BIO per-core
instruction-memory subsystem (`bio_bdma.sv:502, 565, 1691-1869`):
- `qBioMainSfrBank` (`sfr_ctrl` @ `0x000`, `apb_ac2r`, S5): host writes `en[3:0]` and pulses
  `ctl_action`.
- `qCdcLevelToPulse` (`ctl_action_cdc`, S8): synchronizes `ctl_action` (`pclk → aclk`) into
  `ctl_action_sync`.
- `qPerCoreGlue` (`192` FF per core, `aclk`, S8): latches `en_sync[j]`, gates `core_clk[j]` via
  `ICG` (`core_clk_en = !stall || cmatpg`), resets `core_clk_count[j]` when disabled, synchronizes
  host `apbs_imem[j]` via 2-stage FFs (`psel_sync`/`pwrite_sync`/`penable_sync`/
  `host_mem_addr_sync`/`host_mem_wdata_sync`), generates the 1-cycle `host_mem_wr_stb` write pulse,
  muxes RAM ports by `imem_wr_mode = en_sync`, and captures `ram_rd_data` into
  `host_mem_rdata_capture`.
- `qImemRam ⊗ bioram1kx32Step` (`32` FF wrapper + `1024 × 32` 1-cycle registered Read-First
  synchronous macro, S2): closed-loop instruction memory.
- `qHostMemRdataMux` (`32` FF, `aclk`, S8): priority-muxes `host_mem_rdata_capture[0..3]` onto
  `apbx_imem[j].prdata`.

All headlines depend solely on `propext`, `Classical.choice`, `Quot.sound` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.ImemSecurity

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Prims
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankProofs
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankTheorems
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HostSyncGlue
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.PerCoreGlue

public section

/-! ## 1. Composed Per-Core IMEM Closed-Loop System -/

/-- Closed-loop `aclk` state for core `j`'s instruction-memory subsystem:
`PerCoreGlueState` (`192` FF) + `ImemClosedState` (`32` FF `qImemRam` wrapper + `1024×32`
`bioram1kx32` synchronous RAM) + `HostMemRdataState` (`32` FF shared readback mux). -/
structure CoreImemSysState where
  glue     : PerCoreGlueState
  imem     : ImemClosedState
  rdataMux : HostMemRdataState

/-- Per-cycle `aclk` input bundle for core `j`'s composed IMEM subsystem. -/
structure CoreImemSysIn where
  glueIn        : PerCoreGlueIn
  tickNeg       : BitVec 1
  ramtrm        : BitVec 16
  otherHostRd   : BitVec 4
  otherRdataCap : QVec (BitVec 32) 4

/-- Observable per-cycle outputs of core `j`'s composed IMEM subsystem. -/
structure CoreImemSysOut where
  glueOut          : PerCoreGlueOut
  imemQ            : BitVec 32
  apbx_imem_prdata : BitVec 32

/-- Override bit `idx` of a 4-bit vector with `b`. -/
@[expose] def setBit4 (v : BitVec 4) (idx : Fin 4) (b : BitVec 1) : BitVec 4 :=
  let mask : BitVec 4 := 1#4 <<< idx.val
  (v &&& ~~~mask) ||| (if b = 1#1 then mask else 0#4)

/-- Closed-loop `PerCoreGlueIn` wiring `core_id` and `ram_rd_data := st.imem.ram.q`. -/
@[expose] def effGlueInOf (coreIdx : Fin 4) (st : CoreImemSysState) (inp : CoreImemSysIn) :
    PerCoreGlueIn :=
  { inp.glueIn with
    core_id     := BitVec.ofNat 2 coreIdx.val
    ram_rd_data := st.imem.ram.q }

/-- Extract the `ImemAccess` pins driven by `PerCoreGlueOut` into `qImemRam ⊗ bioram1kx32`. -/
@[expose] def imemAccessOfGlueOut (gOut : PerCoreGlueOut) : ImemAccess :=
  { addr      := gOut.ram_addr
  , d         := gOut.ram_wr_data
  , wr_n      := gOut.imem_wr_n
  , ce_n      := gOut.imem_ce_n
  , wr_mask_n := gOut.imem_wr_mask_n }

/-- Single `aclk` cycle of core `coreIdx`'s closed-loop IMEM subsystem, wiring
`qPerCoreGlue` ↔ `imemClosedStep` (`qImemRam ⊗ bioram1kx32Step`) ↔ `qHostMemRdataMux`
exactly as in `bio_bdma.sv:1691-1856`. -/
@[expose] def stepCoreImemSys (coreIdx : Fin 4)
    (st : CoreImemSysState) (inp : CoreImemSysIn) :
    CoreImemSysState × CoreImemSysOut :=
  let effIn := effGlueInOf coreIdx st inp
  let glueRes := qPerCoreGlue.stepFn st.glue.toQ effIn.toQ
  let glueNext := PerCoreGlueState.ofQ glueRes.1
  let glueOut := PerCoreGlueOut.ofQ glueRes.2
  let imemRes :=
    imemClosedStep inp.tickNeg inp.ramtrm st.imem (imemAccessOfGlueOut glueOut)
  let rdVec := setBit4 inp.otherHostRd coreIdx glueOut.host_mem_rd
  let capVec := inp.otherRdataCap.set coreIdx.val glueOut.host_mem_rdata_capture
  let muxIn : HostMemRdataIn :=
    { host_mem_rd := rdVec, host_mem_rdata_capture := capVec }
  let muxRes := qHostMemRdataMux.stepFn st.rdataMux.toQ muxIn.toQ
  let muxNext := HostMemRdataState.ofQ muxRes.1
  let muxOut := HostMemRdataOut.ofQ muxRes.2
  ({ glue := glueNext, imem := imemRes.1, rdataMux := muxNext },
   { glueOut := glueOut, imemQ := imemRes.2, apbx_imem_prdata := muxOut.host_mem_rdata })

/-- Multi-cycle `aclk` state evolution of core `coreIdx`'s IMEM subsystem. -/
@[expose] def coreImemStateAt (coreIdx : Fin 4) (s0 : CoreImemSysState)
    (tr : Nat → CoreImemSysIn) : Nat → CoreImemSysState
  | 0 => s0
  | n + 1 => (stepCoreImemSys coreIdx (coreImemStateAt coreIdx s0 tr n) (tr n)).1

/-- Cycle-`t` outputs of core `coreIdx`'s IMEM subsystem. -/
@[expose] def coreImemOutAt (coreIdx : Fin 4) (s0 : CoreImemSysState)
    (tr : Nat → CoreImemSysIn) (t : Nat) : CoreImemSysOut :=
  (stepCoreImemSys coreIdx (coreImemStateAt coreIdx s0 tr t) (tr t)).2

/-- Exact IMEM subsystem flop-budget accounting (`192` per-core glue + `32` `qImemRam` wrapper +
`32` shared `HostMemRdataMux`) and well-formedness certificates for all composed modules. -/
theorem imem_subsystem_wf_and_flops :
    PerCoreGlueState.qtype.size = 192 ∧
    ImemRamState.qtype.size = 32 ∧
    HostMemRdataState.qtype.size = 32 ∧
    CdcL2pState.qtype.size = 4 ∧
    qPerCoreGlue.Wf ∧ qImemRam.Wf ∧ qHostMemRdataMux.Wf ∧
    qBioMainSfrBank.Wf ∧ qCdcLevelToPulse.Wf :=
  ⟨rfl, rfl, rfl, rfl, qPerCoreGlue_wf, qImemRam_wf, qHostMemRdataMux_wf,
   qBioMainSfrBank_wf, qCdcLevelToPulse_wf⟩

/-! ## 2. Host `sfr_ctrl` Enable/Disable Synchronization (`pclk → aclk`, `<= std3`) -/

private theorem perCoreGlue_enSync_next (st : PerCoreGlueState) (inp : PerCoreGlueIn) :
    (PerCoreGlueState.ofQ (qPerCoreGlue.stepFn st.toQ inp.toQ).1).en_sync =
      if inp.reset_n == 0#1 then 0#1
      else if inp.ctl_action_sync != 0#1 then inp.en
      else st.en_sync := by
  have h : (PerCoreGlueState.ofQ (qPerCoreGlue.stepFn st.toQ inp.toQ).1).en_sync =
      if (BitVec.ofBool (inp.reset_n == 0#1) != 0#1) = true then 0#1
      else if (inp.ctl_action_sync != 0#1) = true then inp.en
      else st.en_sync := rfl
  rw [h, bv1_ofBool_ne_zero]

/-- **Host `sfr_ctrl` (`0x000`) → `ctl_action_cdc` → `PerCoreGlue.en_sync` Enable/Disable Control
(`<= std3`):**
Composes `qBioMainSfrBank_ctrl_ac2r_side_effects` (S5) + `qCdcLevelToPulse_rising_edge_pulse` (S8)
+ `qPerCoreGlue` (S8): writing `wdata` to `sfr_ctrl` updates `en = wdata[3:0]`, pulses
`ctl_action = 1#1` → `ctl_action_sync = 1#1` for 1 `aclk` cycle, and latches
`en_sync = wdata[coreIdx]` in `qPerCoreGlue`. -/
theorem imem_sfr_ctrl_enable_disable_sync
    (coreIdx : Fin 4) (sfrSt : MainSfrState) (in0 in1 in2 in3 : MainSfrIn)
    (wdata : BitVec 32)
    (hr0 : in0.resetn = 1#1)
    (ha0 : in0.apbs = apbWriteAccessRec (BitVec.ofNat 12 addrCtrl) wdata)
    (hr1 : in1.resetn = 1#1) (ha1 : in1.apbs = apbIdleRec) (hAck1 : in1.ctlActionSyncAck = 0#1)
    (hr2 : in2.resetn = 1#1) (ha2 : in2.apbs = apbIdleRec) (hAck2 : in2.ctlActionSyncAck = 1#1)
    (rst0 rst1 rst2 rst3 : BitVec 1)
    (glueSt : PerCoreGlueState) (glueInPulse glueInHold : PerCoreGlueIn)
    (hGlueRstP : glueInPulse.reset_n = 1#1)
    (hGlueRstH : glueInHold.reset_n = 1#1)
    (hGlueEn : glueInPulse.en = wdata.extractLsb' coreIdx.val 1) :
    let s1 := (qBioMainSfrBank.stepFn sfrSt.toQ in0.toQ).1
    let o1 := MainSfrOut.ofQ (qBioMainSfrBank.stepFn s1 in1.toQ).2
    let cdc0 : CdcL2pState := { slow := { in_a_d := 0#1 }, fast := { pulse := 0#3 } }
    let ci (r : BitVec 1) : CdcL2pIn :=
      { reset := r, tick_a := 0#1, tick_faster := 1#1, in_a := o1.ctlAction }
    let c0 := qCdcLevelToPulse.stepFn cdc0.toQ (ci rst0).toQ
    let c1 := qCdcLevelToPulse.stepFn c0.1 (ci rst1).toQ
    let c2 := qCdcLevelToPulse.stepFn c1.1 (ci rst2).toQ
    let c3 := qCdcLevelToPulse.stepFn c2.1 (ci rst3).toQ
    let pulseOut := (CdcL2pOut.ofQ c2.2).out_b
    let holdOut := (CdcL2pOut.ofQ c3.2).out_b
    o1.ctlAction = 1#1 ∧
    o1.en = wdata.extractLsb' 0 4 ∧
    (CdcL2pOut.ofQ c0.2).out_b = 0#1 ∧
    (CdcL2pOut.ofQ c1.2).out_b = 0#1 ∧
    pulseOut = 1#1 ∧
    holdOut = 0#1 ∧
    (PerCoreGlueState.ofQ (qPerCoreGlue.stepFn glueSt.toQ
      ({ glueInPulse with ctl_action_sync := pulseOut } : PerCoreGlueIn).toQ).1).en_sync =
      wdata.extractLsb' coreIdx.val 1 ∧
    (PerCoreGlueState.ofQ (qPerCoreGlue.stepFn glueSt.toQ
      ({ glueInHold with ctl_action_sync := holdOut } : PerCoreGlueIn).toQ).1).en_sync =
      glueSt.en_sync := by
  have hCtrl := qBioMainSfrBank_ctrl_ac2r_side_effects sfrSt in0 in1 in2 in3 wdata
    hr0 ha0 hr1 ha1 hAck1 hr2 ha2 hAck2
  dsimp only at hCtrl ⊢
  have hAct : (MainSfrOut.ofQ (qBioMainSfrBank.stepFn
      (qBioMainSfrBank.stepFn sfrSt.toQ in0.toQ).1 in1.toQ).2).ctlAction = 1#1 := hCtrl.1
  have hEn : (MainSfrOut.ofQ (qBioMainSfrBank.stepFn
      (qBioMainSfrBank.stepFn sfrSt.toQ in0.toQ).1 in1.toQ).2).en = wdata.extractLsb' 0 4 :=
    hCtrl.2.1
  have hCdc := qCdcLevelToPulse_rising_edge_pulse rst0 rst1 rst2 rst3
  dsimp only at hCdc
  simp only [hAct]
  refine ⟨trivial, hEn, hCdc.1, hCdc.2.1, hCdc.2.2.1, hCdc.2.2.2, ?_, ?_⟩
  · rw [perCoreGlue_enSync_next]
    simp [hGlueRstP, hGlueEn, hCdc.2.2.1]
  · rw [perCoreGlue_enSync_next]
    simp [hGlueRstH, hCdc.2.2.2]

/-! ## 3. Enabled-Core Multi-Cycle IMEM Non-Interference (Security, `<= std3`) -/

/-- Core-side input agreement between two `PerCoreGlueIn` records (leaving ALL host APB pins
`apbs_imem_*` completely unconstrained). -/
@[expose] def sameCoreImemInputs (i1 i2 : PerCoreGlueIn) : Prop :=
  i1.quanta_halt = i2.quanta_halt ∧
  i1.mem_valid = i2.mem_valid ∧
  i1.mem_addr = i2.mem_addr ∧
  i1.mem_wdata = i2.mem_wdata ∧
  i1.mem_wstrb = i2.mem_wstrb ∧
  i1.mem_la_addr = i2.mem_la_addr ∧
  i1.dma_ready = i2.dma_ready ∧
  i1.dma_owner = i2.dma_owner ∧
  i1.dma_rdata = i2.dma_rdata

/-- Condition keeping `en_sync = 1#1` across a cycle of `qPerCoreGlue`. -/
@[expose] def keepsCoreEnabled (inp : PerCoreGlueIn) : Prop :=
  inp.reset_n = 1#1 ∧ (inp.ctl_action_sync = 0#1 ∨ inp.en = 1#1)

private theorem keepsCoreEnabled_preserves (st : PerCoreGlueState) (inp : PerCoreGlueIn)
    (hen : st.en_sync = 1#1) (hkeep : keepsCoreEnabled inp) :
    (PerCoreGlueState.ofQ (qPerCoreGlue.stepFn st.toQ inp.toQ).1).en_sync = 1#1 := by
  rw [perCoreGlue_enSync_next, hkeep.1, hen]
  rcases hkeep.2 with h0 | h1
  · simp [h0]
  · simp only [h1]
    cases (inp.ctl_action_sync != 0#1) <;> rfl

/-- Opaque single-step projection of `imemClosedStep` onto `simpleImemStep` (never unfolds
the caller's `acc` argument during kernel `whnf`!). -/
private theorem imemClosedStep_ram_eq_simple (tk : BitVec 1) (trm : BitVec 16)
    (cs : ImemClosedState) (acc : ImemAccess) :
    (imemClosedStep tk trm cs acc).1.ram =
      { mem := (simpleImemStep cs.toSimple acc).1.mem
      , q   := (simpleImemStep cs.toSimple acc).1.q } := by
  have h := (imemClosedStep_equiv_simple tk trm cs acc).1
  have hm : (imemClosedStep tk trm cs acc).1.ram.mem = (simpleImemStep cs.toSimple acc).1.mem :=
    congrArg SimpleImemState.mem h
  have hq : (imemClosedStep tk trm cs acc).1.ram.q = (simpleImemStep cs.toSimple acc).1.q :=
    congrArg SimpleImemState.q h
  cases hr : (imemClosedStep tk trm cs acc).1.ram with | mk m q =>
  simp only [hr] at hm hq
  rw [hm, hq]

private theorem coreImemStateAt_succ (coreIdx : Fin 4) (s0 : CoreImemSysState)
    (tr : Nat → CoreImemSysIn) (n : Nat) :
    coreImemStateAt coreIdx s0 tr (n + 1) =
      (stepCoreImemSys coreIdx (coreImemStateAt coreIdx s0 tr n) (tr n)).1 := rfl

private theorem coreImemOutAt_eq (coreIdx : Fin 4) (s0 : CoreImemSysState)
    (tr : Nat → CoreImemSysIn) (n : Nat) :
    coreImemOutAt coreIdx s0 tr n =
      (stepCoreImemSys coreIdx (coreImemStateAt coreIdx s0 tr n) (tr n)).2 := rfl

private theorem stepCoreImemSys_imem_ram (coreIdx : Fin 4)
    (st : CoreImemSysState) (inp : CoreImemSysIn) :
    (stepCoreImemSys coreIdx st inp).1.imem.ram =
      let gOut := PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn st.glue.toQ
        (effGlueInOf coreIdx st inp).toQ).2
      { mem := (simpleImemStep st.imem.toSimple (imemAccessOfGlueOut gOut)).1.mem
      , q   := (simpleImemStep st.imem.toSimple (imemAccessOfGlueOut gOut)).1.q } := by
  dsimp only [stepCoreImemSys]
  exact imemClosedStep_ram_eq_simple inp.tickNeg inp.ramtrm st.imem _

private theorem stepCoreImemSys_imemQ (coreIdx : Fin 4)
    (st : CoreImemSysState) (inp : CoreImemSysIn) :
    (stepCoreImemSys coreIdx st inp).2.imemQ =
      let gOut := PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn st.glue.toQ
        (effGlueInOf coreIdx st inp).toQ).2
      (simpleImemStep st.imem.toSimple (imemAccessOfGlueOut gOut)).2 := by
  dsimp only [stepCoreImemSys]
  exact (imemClosedStep_equiv_simple inp.tickNeg inp.ramtrm st.imem _).2

/-- Single-step enabled-core non-interference on `stepCoreImemSys`, using `stepCoreImemSys_imem_ram`
and `stepCoreImemSys_imemQ` so `qPerCoreGlue.stepFn` is NEVER unfolded during kernel checking. -/
private theorem stepCoreImemSys_enabled_noninterference
    (coreIdx : Fin 4) (s1 s2 : CoreImemSysState) (i1 i2 : CoreImemSysIn)
    (hEn1 : s1.glue.en_sync = 1#1) (hEn2 : s2.glue.en_sync = 1#1)
    (hEa : s1.glue.ext_addr = s2.glue.ext_addr)
    (hMvd : s1.glue.mem_valid_d = s2.glue.mem_valid_d)
    (hDc : s1.glue.dead_cycle = s2.glue.dead_cycle)
    (hRam : s1.imem.ram = s2.imem.ram)
    (hKeep1 : keepsCoreEnabled i1.glueIn) (hKeep2 : keepsCoreEnabled i2.glueIn)
    (hSame : sameCoreImemInputs i1.glueIn i2.glueIn) :
    let r1 := stepCoreImemSys coreIdx s1 i1
    let r2 := stepCoreImemSys coreIdx s2 i2
    r1.1.glue.en_sync = 1#1 ∧
    r2.1.glue.en_sync = 1#1 ∧
    r1.1.glue.ext_addr = r2.1.glue.ext_addr ∧
    r1.1.glue.mem_valid_d = r2.1.glue.mem_valid_d ∧
    r1.1.glue.dead_cycle = r2.1.glue.dead_cycle ∧
    r1.1.imem.ram = r2.1.imem.ram ∧
    r1.2.glueOut.imem_wr_mode = 1#1 ∧
    r1.2.glueOut.mem_ready = r2.2.glueOut.mem_ready ∧
    r1.2.glueOut.merged_mem_ready = r2.2.glueOut.merged_mem_ready ∧
    r1.2.glueOut.merged_mem_rdata = r2.2.glueOut.merged_mem_rdata ∧
    r1.2.imemQ = r2.2.imemQ := by
  have hNI := perCoreGlue_enabled_imem_host_noninterference
    s1.glue s2.glue (effGlueInOf coreIdx s1 i1) (effGlueInOf coreIdx s2 i2)
    hEn1 hEn2 hEa hMvd hDc rfl hSame.1 hSame.2.1 hSame.2.2.1 hSame.2.2.2.1
    hSame.2.2.2.2.1 hSame.2.2.2.2.2.1 (congrArg Bioram1kx32State.q hRam)
    hSame.2.2.2.2.2.2.1 hSame.2.2.2.2.2.2.2.1 hSame.2.2.2.2.2.2.2.2
  have hEn1' := keepsCoreEnabled_preserves s1.glue (effGlueInOf coreIdx s1 i1) hEn1 hKeep1
  have hEn2' := keepsCoreEnabled_preserves s2.glue (effGlueInOf coreIdx s2 i2) hEn2 hKeep2
  let gOut1 :=
    PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn s1.glue.toQ (effGlueInOf coreIdx s1 i1).toQ).2
  let gOut2 :=
    PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn s2.glue.toQ (effGlueInOf coreIdx s2 i2).toQ).2
  have hAccEq : imemAccessOfGlueOut gOut1 = imemAccessOfGlueOut gOut2 := by
    dsimp only [imemAccessOfGlueOut]
    rw [hNI.2.2.2.2.1, hNI.2.2.2.1, hNI.2.2.2.2.2.1, hNI.2.2.2.2.2.2.2.1,
        hNI.2.2.2.2.2.2.1]
  have hSimpleEq : s1.imem.toSimple = s2.imem.toSimple := by
    simp only [ImemClosedState.toSimple, hRam]
  have hRamNext :
      (stepCoreImemSys coreIdx s1 i1).1.imem.ram =
      (stepCoreImemSys coreIdx s2 i2).1.imem.ram := by
    rw [stepCoreImemSys_imem_ram, stepCoreImemSys_imem_ram]
    dsimp only
    rw [hSimpleEq, hAccEq]
  have hQEq :
      (stepCoreImemSys coreIdx s1 i1).2.imemQ =
      (stepCoreImemSys coreIdx s2 i2).2.imemQ := by
    rw [stepCoreImemSys_imemQ, stepCoreImemSys_imemQ]
    dsimp only
    rw [hSimpleEq, hAccEq]
  exact ⟨hEn1', hEn2',
    hNI.2.2.2.2.2.2.2.2.2.2.2.1,
    hNI.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hNI.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hRamNext,
    hNI.1,
    hNI.2.2.2.2.2.2.2.2.1,
    hNI.2.2.2.2.2.2.2.2.2.1,
    hNI.2.2.2.2.2.2.2.2.2.2.1,
    hQEq⟩

/-- **Multi-Cycle Enabled-Core Instruction-Memory Non-Interference (`<= std3`):**
While core `coreIdx` remains enabled (`en_sync = 1#1` initially and `keepsCoreEnabled` on every
cycle `t < k`), ANY two multi-cycle executions `tr1, tr2` agreeing on core-side state and inputs
but differing arbitrarily on host APB bus activity (`apbs_imem_*`), host synchronizers, and ATPG
observability produce **bit-for-bit identical** `1024 × 32` `bioram1kx32` contents, registered
output `q`, and core-visible memory returns (`mem_ready`, `merged_mem_ready`, `merged_mem_rdata`)
at EVERY cycle `t ≤ k`! -/
theorem imem_enabled_core_noninterference_trace
    (coreIdx : Fin 4) (s1 s2 : CoreImemSysState)
    (tr1 tr2 : Nat → CoreImemSysIn) (k : Nat)
    (hEn1 : s1.glue.en_sync = 1#1) (hEn2 : s2.glue.en_sync = 1#1)
    (hEa : s1.glue.ext_addr = s2.glue.ext_addr)
    (hMvd : s1.glue.mem_valid_d = s2.glue.mem_valid_d)
    (hDc : s1.glue.dead_cycle = s2.glue.dead_cycle)
    (hRam : s1.imem.ram = s2.imem.ram)
    (hKeep1 : ∀ t < k, keepsCoreEnabled (tr1 t).glueIn)
    (hKeep2 : ∀ t < k, keepsCoreEnabled (tr2 t).glueIn)
    (hSameIn : ∀ t < k, sameCoreImemInputs (tr1 t).glueIn (tr2 t).glueIn) :
    let st1 (t : Nat) := coreImemStateAt coreIdx s1 tr1 t
    let st2 (t : Nat) := coreImemStateAt coreIdx s2 tr2 t
    let o1 (t : Nat) := coreImemOutAt coreIdx s1 tr1 t
    let o2 (t : Nat) := coreImemOutAt coreIdx s2 tr2 t
    (∀ t ≤ k,
      (st1 t).glue.en_sync = 1#1 ∧
      (st2 t).glue.en_sync = 1#1 ∧
      (st1 t).imem.ram = (st2 t).imem.ram) ∧
    (∀ t < k,
      (o1 t).glueOut.imem_wr_mode = 1#1 ∧
      (o1 t).glueOut.mem_ready = (o2 t).glueOut.mem_ready ∧
      (o1 t).glueOut.merged_mem_ready = (o2 t).glueOut.merged_mem_ready ∧
      (o1 t).glueOut.merged_mem_rdata = (o2 t).glueOut.merged_mem_rdata ∧
      (o1 t).imemQ = (o2 t).imemQ) := by
  intro st1 st2 o1 o2
  have hInv : ∀ t ≤ k,
      (st1 t).glue.en_sync = 1#1 ∧
      (st2 t).glue.en_sync = 1#1 ∧
      (st1 t).glue.ext_addr = (st2 t).glue.ext_addr ∧
      (st1 t).glue.mem_valid_d = (st2 t).glue.mem_valid_d ∧
      (st1 t).glue.dead_cycle = (st2 t).glue.dead_cycle ∧
      (st1 t).imem.ram = (st2 t).imem.ram := by
    intro t ht
    induction t with
    | zero => exact ⟨hEn1, hEn2, hEa, hMvd, hDc, hRam⟩
    | succ m ih =>
      have hmLt : m < k := Nat.lt_of_succ_le ht
      have ⟨he1, he2, hea, hmvd, hdc, hram⟩ := ih (Nat.le_of_lt hmLt)
      have hSt := stepCoreImemSys_enabled_noninterference coreIdx (st1 m) (st2 m) (tr1 m) (tr2 m)
        he1 he2 hea hmvd hdc hram (hKeep1 m hmLt) (hKeep2 m hmLt) (hSameIn m hmLt)
      dsimp only [st1, st2] at hSt ⊢
      rw [coreImemStateAt_succ, coreImemStateAt_succ]
      exact ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2.1⟩
  refine ⟨fun t ht => let h := hInv t ht; ⟨h.1, h.2.1, h.2.2.2.2.2⟩, ?_⟩
  intro t ht
  have ⟨he1, he2, hea, hmvd, hdc, hram⟩ := hInv t (Nat.le_of_lt ht)
  have hSt := stepCoreImemSys_enabled_noninterference coreIdx (st1 t) (st2 t) (tr1 t) (tr2 t)
    he1 he2 hea hmvd hdc hram (hKeep1 t ht) (hKeep2 t ht) (hSameIn t ht)
  dsimp only [o1, o2, st1, st2] at hSt ⊢
  rw [coreImemOutAt_eq, coreImemOutAt_eq]
  exact hSt.2.2.2.2.2.2

/-! ## 4. Disabled-Core Halted Invariant & Verified Program Loading (`<= std3`) -/

/-- Condition keeping `en_sync = 0#1` across a cycle of `qPerCoreGlue`. -/
@[expose] def keepsCoreDisabled (inp : PerCoreGlueIn) : Prop :=
  inp.reset_n = 0#1 ∨ inp.ctl_action_sync = 0#1 ∨ inp.en = 0#1

private theorem keepsCoreDisabled_preserves (st : PerCoreGlueState) (inp : PerCoreGlueIn)
    (hdis : st.en_sync = 0#1) (hkeep : keepsCoreDisabled inp) :
    (PerCoreGlueState.ofQ (qPerCoreGlue.stepFn st.toQ inp.toQ).1).en_sync = 0#1 := by
  rw [perCoreGlue_enSync_next, hdis]
  rcases hkeep with hr | h0 | h0
  · simp [hr]
  · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases (inp.reset_n == 0#1) <;> rfl
  · simp only [h0]
    cases (inp.reset_n == 0#1) <;> cases (inp.ctl_action_sync != 0#1) <;> rfl

/-- **Disabled Core Halted & Cycle Counter Reset (`<= std3`):**
While core `coreIdx` is disabled (`s0.glue.en_sync = 0#1`, `keepsCoreDisabled`, `cmatpg = 0#1`),
on EVERY cycle `t < k`: `core_clk[coreIdx]` is gated off (`stall = 1#1`, `core_clk_en = 0#1`,
`icgCoreTickFunc aclkTick stall = 0#1`), `core_clk_count[coreIdx]` resets to `0#30`, and
`imem_wr_mode = 0#1`. -/
theorem imem_disabled_core_halted_and_counter_zero
    (coreIdx : Fin 4) (s0 : CoreImemSysState) (tr : Nat → CoreImemSysIn) (k : Nat)
    (hDis0 : s0.glue.en_sync = 0#1)
    (hKeep : ∀ t < k, keepsCoreDisabled (tr t).glueIn)
    (hAtpg : ∀ t < k, (tr t).glueIn.cmatpg = 0#1) :
    let st (t : Nat) := coreImemStateAt coreIdx s0 tr t
    let out (t : Nat) := coreImemOutAt coreIdx s0 tr t
    (∀ t ≤ k, (st t).glue.en_sync = 0#1) ∧
    (∀ t < k, ∀ aclkTick : BitVec 1,
      (out t).glueOut.stall = 1#1 ∧
      (out t).glueOut.core_clk_en = 0#1 ∧
      icgCoreTickFunc aclkTick (out t).glueOut.stall = 0#1 ∧
      (st (t + 1)).glue.core_clk_count = 0#30 ∧
      (out t).glueOut.imem_wr_mode = 0#1) := by
  intro st out
  have hDisAll : ∀ t ≤ k, (st t).glue.en_sync = 0#1 := by
    intro t ht
    induction t with
    | zero => exact hDis0
    | succ m ih =>
      have hmLt : m < k := Nat.lt_of_succ_le ht
      exact keepsCoreDisabled_preserves (st m).glue (effGlueInOf coreIdx (st m) (tr m))
        (ih (Nat.le_of_lt hmLt)) (hKeep m hmLt)
  refine ⟨hDisAll, ?_⟩
  intro t ht aclkTick
  have hD := perCoreGlue_disabled_host_access_and_core_halted (st t).glue
    (effGlueInOf coreIdx (st t) (tr t)) (hDisAll t (Nat.le_of_lt ht))
  have hStall : (out t).glueOut.stall = 1#1 := hD.1
  have hClkEn : (out t).glueOut.core_clk_en = 0#1 := hD.2.1 (hAtpg t ht)
  have hIcg : icgCoreTickFunc aclkTick (out t).glueOut.stall = 0#1 := by
    rw [hStall]; revert aclkTick; decide
  exact ⟨hStall, hClkEn, hIcg, hD.2.2.1, hD.2.2.2.1⟩

/-- Quiescent host APB-to-IMEM synchronizer predicate (`psel_sync0 = psel_sync1 = 0`,
`host_mem_wr = 0`, `host_mem_wr_stb = 0`). -/
@[expose] def HostImemApbQuiescent (st : PerCoreGlueState) : Prop :=
  st.psel_sync0 = 0#1 ∧ st.psel_sync1 = 0#1 ∧
  st.host_mem_wr = 0#1 ∧ st.host_mem_wr_stb = 0#1

-- Targeted 1-line `rfl` projection lemmas for `qPerCoreGlue` synchronizer flops (zero unfolding)
private theorem glue_psel0 (st : PerCoreGlueState) (inp : PerCoreGlueIn) :
    (PerCoreGlueState.ofQ (qPerCoreGlue.stepFn st.toQ inp.toQ).1).psel_sync0 =
      inp.apbs_imem_psel := rfl
private theorem glue_psel1 (st : PerCoreGlueState) (inp : PerCoreGlueIn) :
    (PerCoreGlueState.ofQ (qPerCoreGlue.stepFn st.toQ inp.toQ).1).psel_sync1 =
      st.psel_sync0 := rfl
private theorem glue_pw0 (st : PerCoreGlueState) (inp : PerCoreGlueIn) :
    (PerCoreGlueState.ofQ (qPerCoreGlue.stepFn st.toQ inp.toQ).1).pwrite_sync0 =
      inp.apbs_imem_pwrite := rfl
private theorem glue_pw1 (st : PerCoreGlueState) (inp : PerCoreGlueIn) :
    (PerCoreGlueState.ofQ (qPerCoreGlue.stepFn st.toQ inp.toQ).1).pwrite_sync1 =
      st.pwrite_sync0 := rfl
private theorem glue_pe0 (st : PerCoreGlueState) (inp : PerCoreGlueIn) :
    (PerCoreGlueState.ofQ (qPerCoreGlue.stepFn st.toQ inp.toQ).1).penable_sync0 =
      inp.apbs_imem_penable := rfl
private theorem glue_pe1 (st : PerCoreGlueState) (inp : PerCoreGlueIn) :
    (PerCoreGlueState.ofQ (qPerCoreGlue.stepFn st.toQ inp.toQ).1).penable_sync1 =
      st.penable_sync0 := rfl
private theorem glue_wd0 (st : PerCoreGlueState) (inp : PerCoreGlueIn) :
    (PerCoreGlueState.ofQ (qPerCoreGlue.stepFn st.toQ inp.toQ).1).host_mem_wdata_sync0 =
      inp.apbs_imem_pwdata := rfl
private theorem glue_wd1 (st : PerCoreGlueState) (inp : PerCoreGlueIn) :
    (PerCoreGlueState.ofQ (qPerCoreGlue.stepFn st.toQ inp.toQ).1).host_mem_wdata_sync1 =
      st.host_mem_wdata_sync0 := rfl
private theorem glue_ad0 (st : PerCoreGlueState) (inp : PerCoreGlueIn) :
    (PerCoreGlueState.ofQ (qPerCoreGlue.stepFn st.toQ inp.toQ).1).host_mem_addr_sync0 =
      inp.apbs_imem_paddr.extractLsb' 2 10 := rfl
private theorem glue_ad1 (st : PerCoreGlueState) (inp : PerCoreGlueIn) :
    (PerCoreGlueState.ofQ (qPerCoreGlue.stepFn st.toQ inp.toQ).1).host_mem_addr_sync1 =
      st.host_mem_addr_sync0 := rfl
private theorem glue_hwr (st : PerCoreGlueState) (inp : PerCoreGlueIn) :
    (PerCoreGlueState.ofQ (qPerCoreGlue.stepFn st.toQ inp.toQ).1).host_mem_wr =
      (st.psel_sync1 &&& (st.pwrite_sync1 &&& st.penable_sync1)) := rfl
private theorem glue_stb (st : PerCoreGlueState) (inp : PerCoreGlueIn) :
    (PerCoreGlueState.ofQ (qPerCoreGlue.stepFn st.toQ inp.toQ).1).host_mem_wr_stb =
      ((st.psel_sync1 &&& (st.pwrite_sync1 &&& st.penable_sync1)) &&&
        BitVec.ofBool (st.host_mem_wr == 0#1)) := rfl
private theorem glue_wdat (st : PerCoreGlueState) (inp : PerCoreGlueIn) :
    (PerCoreGlueState.ofQ (qPerCoreGlue.stepFn st.toQ inp.toQ).1).host_mem_wdata =
      (if ((st.psel_sync1 &&& (st.pwrite_sync1 &&& st.penable_sync1)) &&&
          BitVec.ofBool (st.host_mem_wr == 0#1)) != 0#1
       then st.host_mem_wdata_sync1 else st.host_mem_wdata) := rfl
private theorem glue_cap (st : PerCoreGlueState) (inp : PerCoreGlueIn) :
    (PerCoreGlueState.ofQ (qPerCoreGlue.stepFn st.toQ inp.toQ).1).host_mem_rdata_capture =
      inp.ram_rd_data := rfl
private theorem glue_cap_out (st : PerCoreGlueState) (inp : PerCoreGlueIn) :
    (PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn st.toQ inp.toQ).2).host_mem_rdata_capture =
      st.host_mem_rdata_capture := rfl
private theorem mux_out_eq (st : HostMemRdataState) (inp : HostMemRdataIn) :
    (HostMemRdataOut.ofQ (qHostMemRdataMux.stepFn st.toQ inp.toQ).2).host_mem_rdata =
      st.host_mem_rdata := rfl
private theorem sys_prdata_eq (coreIdx : Fin 4) (st : CoreImemSysState) (inp : CoreImemSysIn) :
    (stepCoreImemSys coreIdx st inp).2.apbx_imem_prdata = st.rdataMux.host_mem_rdata := by
  dsimp only [stepCoreImemSys]
  exact mux_out_eq st.rdataMux _
private theorem sys_rdataMux_next (coreIdx : Fin 4) (st : CoreImemSysState) (inp : CoreImemSysIn) :
    (stepCoreImemSys coreIdx st inp).1.rdataMux =
      HostMemRdataState.ofQ (qHostMemRdataMux.stepFn st.rdataMux.toQ
        ({ host_mem_rd := setBit4 inp.otherHostRd coreIdx
             (stepCoreImemSys coreIdx st inp).2.glueOut.host_mem_rd
         , host_mem_rdata_capture := inp.otherRdataCap.set coreIdx.val
             (stepCoreImemSys coreIdx st inp).2.glueOut.host_mem_rdata_capture } :
          HostMemRdataIn).toQ).1 := rfl
private theorem sys_glueOut_cap (coreIdx : Fin 4) (st : CoreImemSysState) (inp : CoreImemSysIn) :
    (stepCoreImemSys coreIdx st inp).2.glueOut.host_mem_rdata_capture =
      st.glue.host_mem_rdata_capture :=
  glue_cap_out st.glue (effGlueInOf coreIdx st inp)

private theorem sys_glue_next (coreIdx : Fin 4) (st : CoreImemSysState) (inp : CoreImemSysIn) :
    (stepCoreImemSys coreIdx st inp).1.glue =
      PerCoreGlueState.ofQ (qPerCoreGlue.stepFn st.glue.toQ (effGlueInOf coreIdx st inp).toQ).1 :=
  rfl

/-- **Three idle APB cycles (`apbs_imem_psel = 0`) flush any arbitrary synchronizer state to
`HostImemApbQuiescent` (`<= std3`).** -/
theorem imem_apb_quiescent_after_three_idle_cycles
    (st0 : PerCoreGlueState) (i0 i1 i2 : PerCoreGlueIn)
    (hp0 : i0.apbs_imem_psel = 0#1) (hp1 : i1.apbs_imem_psel = 0#1)
    (hp2 : i2.apbs_imem_psel = 0#1) :
    let s1 := PerCoreGlueState.ofQ (qPerCoreGlue.stepFn st0.toQ i0.toQ).1
    let s2 := PerCoreGlueState.ofQ (qPerCoreGlue.stepFn s1.toQ i1.toQ).1
    let s3 := PerCoreGlueState.ofQ (qPerCoreGlue.stepFn s2.toQ i2.toQ).1
    HostImemApbQuiescent s3 := by
  let s1 := PerCoreGlueState.ofQ (qPerCoreGlue.stepFn st0.toQ i0.toQ).1
  let s2 := PerCoreGlueState.ofQ (qPerCoreGlue.stepFn s1.toQ i1.toQ).1
  have hs1_p0 : s1.psel_sync0 = 0#1 := by rw [glue_psel0, hp0]
  have hs2_p0 : s2.psel_sync0 = 0#1 := by rw [glue_psel0, hp1]
  have hs2_p1 : s2.psel_sync1 = 0#1 := by rw [glue_psel1, hs1_p0]
  dsimp only [HostImemApbQuiescent]
  refine ⟨by rw [glue_psel0, hp2], by rw [glue_psel1, hs2_p0], ?_, ?_⟩
  · rw [glue_hwr, hs2_p1]; simp
  · rw [glue_stb, hs2_p1]; simp

private theorem disabled_ram_noop_when_stb0
    (coreIdx : Fin 4) (st : CoreImemSysState) (inp : CoreImemSysIn)
    (hDis : st.glue.en_sync = 0#1) (hStb0 : st.glue.host_mem_wr_stb = 0#1) :
    (stepCoreImemSys coreIdx st inp).1.imem.ram.mem = st.imem.ram.mem := by
  rw [stepCoreImemSys_imem_ram]
  dsimp only
  dsimp only [simpleImemStep, ImemClosedState.toSimple, imemAccessOfGlueOut]
  have hD := perCoreGlue_disabled_host_access_and_core_halted st.glue
    (effGlueInOf coreIdx st inp) hDis
  have hWrN : (PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn st.glue.toQ
      (effGlueInOf coreIdx st inp).toQ).2).imem_wr_n = 1#1 := by
    rw [hD.2.2.2.2.2.2.2.2.1, hStb0]; rfl
  by_cases hce : (PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn st.glue.toQ
      (effGlueInOf coreIdx st inp).toQ).2).imem_ce_n = 0#1
  · simp only [hce, hWrN, BitVec.reduceEq, ↓reduceIte]
    funext idx
    split
    · rw [BitVec.and_zero, BitVec.zero_or,
          show ~~~(0#32 : BitVec 32) = BitVec.allOnes 32 from rfl, BitVec.and_allOnes]
    · rfl
  · simp only [hce, ↓reduceIte]

private theorem disabled_ram_full_write
    (coreIdx : Fin 4) (st : CoreImemSysState) (inp : CoreImemSysIn)
    (hDis : st.glue.en_sync = 0#1) (hPsel : st.glue.psel_sync1 = 1#1)
    (hStb : st.glue.host_mem_wr_stb = 1#1) :
    let next := (stepCoreImemSys coreIdx st inp).1
    next.imem.ram.mem st.glue.host_mem_addr_sync1 = st.glue.host_mem_wdata ∧
    (∀ a', a' ≠ st.glue.host_mem_addr_sync1 → next.imem.ram.mem a' = st.imem.ram.mem a') := by
  dsimp only
  rw [stepCoreImemSys_imem_ram]
  dsimp only
  dsimp only [simpleImemStep, ImemClosedState.toSimple, imemAccessOfGlueOut]
  have hD := perCoreGlue_disabled_host_access_and_core_halted st.glue
    (effGlueInOf coreIdx st inp) hDis
  have hMask : (PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn st.glue.toQ
      (effGlueInOf coreIdx st inp).toQ).2).imem_wr_mask_n = 0#4 := by
    have hm : (PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn st.glue.toQ
        (effGlueInOf coreIdx st inp).toQ).2).imem_wr_mask_n =
        ~~~(PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn st.glue.toQ
        (effGlueInOf coreIdx st inp).toQ).2).ram_wr_mask := rfl
    rw [hm, hD.2.2.2.2.2.1]; decide
  have hWrN : (PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn st.glue.toQ
      (effGlueInOf coreIdx st inp).toQ).2).imem_wr_n = 0#1 := by
    rw [hD.2.2.2.2.2.2.2.2.1, hStb]; rfl
  have hCeN : (PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn st.glue.toQ
      (effGlueInOf coreIdx st inp).toQ).2).imem_ce_n = 0#1 := by
    have hc : (PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn st.glue.toQ
        (effGlueInOf coreIdx st inp).toQ).2).imem_ce_n =
        BitVec.ofBool (((effGlueInOf coreIdx st inp).mem_valid |||
          (st.glue.psel_sync1 &&& BitVec.ofBool (st.glue.en_sync == 0#1))) == 0#1) := rfl
    rw [hc, hPsel, hDis]
    exact (by decide : ∀ mv : BitVec 1,
      BitVec.ofBool ((mv ||| (1#1 &&& BitVec.ofBool (0#1 == 0#1))) == 0#1) = 0#1)
      (effGlueInOf coreIdx st inp).mem_valid
  have hAddr : (PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn st.glue.toQ
      (effGlueInOf coreIdx st inp).toQ).2).ram_addr = st.glue.host_mem_addr_sync1 :=
    hD.2.2.2.2.2.2.2.1
  have hData : (PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn st.glue.toQ
      (effGlueInOf coreIdx st inp).toQ).2).ram_wr_data = st.glue.host_mem_wdata :=
    hD.2.2.2.2.2.2.1
  simp only [hCeN, hWrN, hMask, hAddr, hData, ↓reduceIte, expandByteMask4_zero]
  refine ⟨?_, ?_⟩
  · rw [show ~~~(0#32 : BitVec 32) = BitVec.allOnes 32 from rfl,
        show ~~~(BitVec.allOnes 32) = 0#32 from by decide,
        BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero]
  · intro a' hne
    simp only [hne, ↓reduceIte]

private theorem setBit4_self (v : BitVec 4) (idx : Fin 4) (b : BitVec 1) :
    (setBit4 v idx b).getLsbD idx.val = (b == 1#1) := by
  revert v idx b; decide

private theorem setBit4_other (v : BitVec 4) (idx : Fin 4) (b : BitVec 1) (m : Nat)
    (hm : m < 4) (hne : m ≠ idx.val) :
    (setBit4 v idx b).getLsbD m = v.getLsbD m := by
  have hFin : ∀ (v : BitVec 4) (idx m : Fin 4) (b : BitVec 1),
      m.val ≠ idx.val → (setBit4 v idx b).getLsbD m.val = v.getLsbD m.val := by
    decide
  exact hFin v idx ⟨m, hm⟩ b hne

private theorem qvec4_set_getD {α : Type} (d : α) (v : QVec α 4) (idx : Fin 4) (x : α) :
    (v.set idx.val x).getD d idx.val = x := by
  rcases idx with ⟨n, hn⟩
  cases v with
  | cons a0 t1 => cases t1 with
    | cons a1 t2 => cases t2 with
      | cons a2 t3 => cases t3 with
        | cons a3 t4 => cases t4 with | nil =>
          match n with
          | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | n + 4 => omega

private theorem qvec4_eta_imem {α : Type} (d : α) (v : QVec α 4) :
    QVec.cons (v.getD d 0) (QVec.cons (v.getD d 1)
      (QVec.cons (v.getD d 2) (QVec.cons (v.getD d 3) QVec.nil))) = v := by
  cases v with
  | cons a0 t1 => cases t1 with
    | cons a1 t2 => cases t2 with
      | cons a2 t3 => cases t3 with
        | cons a3 t4 => cases t4 with | nil => rfl

private theorem sys_psel0_step (c : Fin 4) (s : CoreImemSysState) (i : CoreImemSysIn) :
    (stepCoreImemSys c s i).1.glue.psel_sync0 = i.glueIn.apbs_imem_psel := by
  dsimp only [stepCoreImemSys]; rw [glue_psel0]; rfl
private theorem sys_psel1_step (c : Fin 4) (s : CoreImemSysState) (i : CoreImemSysIn) :
    (stepCoreImemSys c s i).1.glue.psel_sync1 = s.glue.psel_sync0 := by
  dsimp only [stepCoreImemSys]; rw [glue_psel1]
private theorem sys_pw0_step (c : Fin 4) (s : CoreImemSysState) (i : CoreImemSysIn) :
    (stepCoreImemSys c s i).1.glue.pwrite_sync0 = i.glueIn.apbs_imem_pwrite := by
  dsimp only [stepCoreImemSys]; rw [glue_pw0]; rfl
private theorem sys_pw1_step (c : Fin 4) (s : CoreImemSysState) (i : CoreImemSysIn) :
    (stepCoreImemSys c s i).1.glue.pwrite_sync1 = s.glue.pwrite_sync0 := by
  dsimp only [stepCoreImemSys]; rw [glue_pw1]
private theorem sys_pe0_step (c : Fin 4) (s : CoreImemSysState) (i : CoreImemSysIn) :
    (stepCoreImemSys c s i).1.glue.penable_sync0 = i.glueIn.apbs_imem_penable := by
  dsimp only [stepCoreImemSys]; rw [glue_pe0]; rfl
private theorem sys_pe1_step (c : Fin 4) (s : CoreImemSysState) (i : CoreImemSysIn) :
    (stepCoreImemSys c s i).1.glue.penable_sync1 = s.glue.penable_sync0 := by
  dsimp only [stepCoreImemSys]; rw [glue_pe1]
private theorem sys_wd0_step (c : Fin 4) (s : CoreImemSysState) (i : CoreImemSysIn) :
    (stepCoreImemSys c s i).1.glue.host_mem_wdata_sync0 = i.glueIn.apbs_imem_pwdata := by
  dsimp only [stepCoreImemSys]; rw [glue_wd0]; rfl
private theorem sys_wd1_step (c : Fin 4) (s : CoreImemSysState) (i : CoreImemSysIn) :
    (stepCoreImemSys c s i).1.glue.host_mem_wdata_sync1 = s.glue.host_mem_wdata_sync0 := by
  dsimp only [stepCoreImemSys]; rw [glue_wd1]
private theorem sys_ad0_step (c : Fin 4) (s : CoreImemSysState) (i : CoreImemSysIn) :
    (stepCoreImemSys c s i).1.glue.host_mem_addr_sync0 =
      i.glueIn.apbs_imem_paddr.extractLsb' 2 10 := by
  dsimp only [stepCoreImemSys]; rw [glue_ad0]; rfl
private theorem sys_ad1_step (c : Fin 4) (s : CoreImemSysState) (i : CoreImemSysIn) :
    (stepCoreImemSys c s i).1.glue.host_mem_addr_sync1 = s.glue.host_mem_addr_sync0 := by
  dsimp only [stepCoreImemSys]; rw [glue_ad1]
private theorem sys_hwr_step (c : Fin 4) (s : CoreImemSysState) (i : CoreImemSysIn) :
    (stepCoreImemSys c s i).1.glue.host_mem_wr =
      (s.glue.psel_sync1 &&& (s.glue.pwrite_sync1 &&& s.glue.penable_sync1)) := by
  dsimp only [stepCoreImemSys]; rw [glue_hwr]
private theorem sys_stb_step (c : Fin 4) (s : CoreImemSysState) (i : CoreImemSysIn) :
    (stepCoreImemSys c s i).1.glue.host_mem_wr_stb =
      ((s.glue.psel_sync1 &&& (s.glue.pwrite_sync1 &&& s.glue.penable_sync1)) &&&
        BitVec.ofBool (s.glue.host_mem_wr == 0#1)) := by
  dsimp only [stepCoreImemSys]; rw [glue_stb]
private theorem sys_wdat_step (c : Fin 4) (s : CoreImemSysState) (i : CoreImemSysIn) :
    (stepCoreImemSys c s i).1.glue.host_mem_wdata =
      (if ((s.glue.psel_sync1 &&& (s.glue.pwrite_sync1 &&& s.glue.penable_sync1)) &&&
           BitVec.ofBool (s.glue.host_mem_wr == 0#1)) != 0#1
       then s.glue.host_mem_wdata_sync1 else s.glue.host_mem_wdata) := by
  dsimp only [stepCoreImemSys]; rw [glue_wdat]
private theorem sys_cap_step (c : Fin 4) (s : CoreImemSysState) (i : CoreImemSysIn) :
    (stepCoreImemSys c s i).1.glue.host_mem_rdata_capture = s.imem.ram.q := by
  dsimp only [stepCoreImemSys]; rw [glue_cap]; rfl
private theorem sys_enSync_disabled_step (c : Fin 4) (s : CoreImemSysState) (i : CoreImemSysIn)
    (hd : s.glue.en_sync = 0#1) (hk : keepsCoreDisabled i.glueIn) :
    (stepCoreImemSys c s i).1.glue.en_sync = 0#1 := by
  dsimp only [stepCoreImemSys]
  exact keepsCoreDisabled_preserves s.glue (effGlueInOf c s i) hd hk
private theorem sys_ram_read_q_step (c : Fin 4) (s : CoreImemSysState) (i : CoreImemSysIn)
    (hd : s.glue.en_sync = 0#1) (hp : s.glue.psel_sync1 = 1#1)
    (hpw : s.glue.pwrite_sync1 = 0#1) (hpe : s.glue.penable_sync1 = 1#1) :
    (stepCoreImemSys c s i).1.imem.ram.q = s.imem.ram.mem s.glue.host_mem_addr_sync1 := by
  rw [stepCoreImemSys_imem_ram]
  dsimp only
  dsimp only [simpleImemStep, ImemClosedState.toSimple, imemAccessOfGlueOut]
  have hD := perCoreGlue_disabled_host_access_and_core_halted s.glue (effGlueInOf c s i) hd
  have hCe : (PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn s.glue.toQ
      (effGlueInOf c s i).toQ).2).imem_ce_n = 0#1 :=
    (hD.2.2.2.2.2.2.2.2.2.1 hp hpw hpe).2.1
  have hAddr : (PerCoreGlueOut.ofQ (qPerCoreGlue.stepFn s.glue.toQ
      (effGlueInOf c s i).toQ).2).ram_addr = s.glue.host_mem_addr_sync1 :=
    hD.2.2.2.2.2.2.2.1
  simp only [hCe, hAddr, ↓reduceIte]
private theorem sys_mux_latch_step (c : Fin 4) (s : CoreImemSysState) (i : CoreImemSysIn)
    (w : BitVec 32) (hd : s.glue.en_sync = 0#1) (hp : s.glue.psel_sync1 = 1#1)
    (hpw : s.glue.pwrite_sync1 = 0#1) (hpe : s.glue.penable_sync1 = 1#1)
    (hcap : s.glue.host_mem_rdata_capture = w)
    (hNoHi : ∀ j : Nat, j < c.val → i.otherHostRd.getLsbD j = false) :
    (stepCoreImemSys c s i).1.rdataMux.host_mem_rdata = w := by
  rw [sys_rdataMux_next]
  have hD := perCoreGlue_disabled_host_access_and_core_halted s.glue (effGlueInOf c s i) hd
  have hRd : (stepCoreImemSys c s i).2.glueOut.host_mem_rd = 1#1 :=
    (hD.2.2.2.2.2.2.2.2.2.1 hp hpw hpe).1
  have hCapOut : (stepCoreImemSys c s i).2.glueOut.host_mem_rdata_capture = w := by
    rw [sys_glueOut_cap]; exact hcap
  let rdVec := setBit4 i.otherHostRd c (stepCoreImemSys c s i).2.glueOut.host_mem_rd
  let capVec := i.otherRdataCap.set c.val (stepCoreImemSys c s i).2.glueOut.host_mem_rdata_capture
  have hMux := hostMemRdataMux_priority s.rdataMux rdVec
    (capVec.getD 0#32 0) (capVec.getD 0#32 1) (capVec.getD 0#32 2) (capVec.getD 0#32 3)
  rw [qvec4_eta_imem 0#32 capVec] at hMux
  have hSelf : rdVec.getLsbD c.val = true := by
    dsimp only [rdVec]; rw [setBit4_self, hRd]; rfl
  have hHi (m : Nat) (hm : m < c.val) : rdVec.getLsbD m = false := by
    dsimp only [rdVec]
    rw [setBit4_other _ _ _ m (Nat.lt_trans hm c.isLt) (Nat.ne_of_lt hm)]
    exact hNoHi m hm
  have hCapAt : capVec.getD 0#32 c.val = w := by
    dsimp only [capVec]; rw [qvec4_set_getD, hCapOut]
  rw [hMux]
  rcases c with ⟨n, hn⟩
  match n with
  | 0 => simp only [hSelf, ↓reduceIte]; exact hCapAt
  | 1 =>
    have h0 : rdVec.getLsbD 0 = false := hHi 0 (Nat.zero_lt_one)
    simp only [h0, Bool.false_eq_true, ↓reduceIte, hSelf]; exact hCapAt
  | 2 =>
    have h0 : rdVec.getLsbD 0 = false := hHi 0 (by show 0 < 2; decide)
    have h1 : rdVec.getLsbD 1 = false := hHi 1 (by show 1 < 2; decide)
    simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, hSelf]; exact hCapAt
  | 3 =>
    have h0 : rdVec.getLsbD 0 = false := hHi 0 (by show 0 < 3; decide)
    have h1 : rdVec.getLsbD 1 = false := hHi 1 (by show 1 < 3; decide)
    have h2 : rdVec.getLsbD 2 = false := hHi 2 (by show 2 < 3; decide)
    simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte, hSelf]; exact hCapAt
  | n + 4 => omega

/-- Phase A over free state variables `s0..s4` (zero `coreImemStateAt` unfolding!). -/
private theorem imem_disabled_phaseA_write
    (c : Fin 4) (s0 s1 s2 s3 s4 : CoreImemSysState)
    (i0 i1 i2 i3 : CoreImemSysIn) (paddr : BitVec 12) (w : BitVec 32)
    (hs1 : s1 = (stepCoreImemSys c s0 i0).1)
    (hs2 : s2 = (stepCoreImemSys c s1 i1).1)
    (hs3 : s3 = (stepCoreImemSys c s2 i2).1)
    (hs4 : s4 = (stepCoreImemSys c s3 i3).1)
    (hDis0 : s0.glue.en_sync = 0#1)
    (hQui0 : HostImemApbQuiescent s0.glue)
    (hk0 : keepsCoreDisabled i0.glueIn) (hk1 : keepsCoreDisabled i1.glueIn)
    (hk2 : keepsCoreDisabled i2.glueIn) (hk3 : keepsCoreDisabled i3.glueIn)
    (hWr0 : i0.glueIn.apbs_imem_psel = 1#1 ∧ i0.glueIn.apbs_imem_pwrite = 1#1 ∧
            i0.glueIn.apbs_imem_penable = 1#1 ∧ i0.glueIn.apbs_imem_paddr = paddr ∧
            i0.glueIn.apbs_imem_pwdata = w)
    (hWr1 : i1.glueIn.apbs_imem_psel = 1#1 ∧ i1.glueIn.apbs_imem_pwrite = 1#1 ∧
            i1.glueIn.apbs_imem_penable = 1#1 ∧ i1.glueIn.apbs_imem_paddr = paddr ∧
            i1.glueIn.apbs_imem_pwdata = w)
    (hIdl2 : i2.glueIn.apbs_imem_psel = 0#1)
    (hIdl3 : i3.glueIn.apbs_imem_psel = 0#1) :
    let a : BitVec 10 := paddr.extractLsb' 2 10
    s4.glue.en_sync = 0#1 ∧
    s4.glue.psel_sync0 = 0#1 ∧
    s4.glue.psel_sync1 = 0#1 ∧
    s4.glue.host_mem_wr_stb = 0#1 ∧
    s4.imem.ram.mem a = w ∧
    (∀ a', a' ≠ a → s4.imem.ram.mem a' = s0.imem.ram.mem a') := by
  let a : BitVec 10 := paddr.extractLsb' 2 10
  have hd1 : s1.glue.en_sync = 0#1 := by rw [hs1]; exact sys_enSync_disabled_step c s0 i0 hDis0 hk0
  have hd2 : s2.glue.en_sync = 0#1 := by rw [hs2]; exact sys_enSync_disabled_step c s1 i1 hd1 hk1
  have hd3 : s3.glue.en_sync = 0#1 := by rw [hs3]; exact sys_enSync_disabled_step c s2 i2 hd2 hk2
  have hd4 : s4.glue.en_sync = 0#1 := by rw [hs4]; exact sys_enSync_disabled_step c s3 i3 hd3 hk3
  have hs1_ps0 : s1.glue.psel_sync0 = 1#1 := by rw [hs1, sys_psel0_step]; exact hWr0.1
  have hs1_ps1 : s1.glue.psel_sync1 = 0#1 := by rw [hs1, sys_psel1_step]; exact hQui0.1
  have hs1_pw0 : s1.glue.pwrite_sync0 = 1#1 := by rw [hs1, sys_pw0_step]; exact hWr0.2.1
  have hs1_pe0 : s1.glue.penable_sync0 = 1#1 := by rw [hs1, sys_pe0_step]; exact hWr0.2.2.1
  have hs1_wd0 : s1.glue.host_mem_wdata_sync0 = w := by rw [hs1, sys_wd0_step]; exact hWr0.2.2.2.2
  have hs1_stb : s1.glue.host_mem_wr_stb = 0#1 := by rw [hs1, sys_stb_step, hQui0.2.1]; simp
  have hm1 : s1.imem.ram.mem = s0.imem.ram.mem := by
    rw [hs1]; exact disabled_ram_noop_when_stb0 c s0 i0 hDis0 hQui0.2.2.2
  have hs2_ps0 : s2.glue.psel_sync0 = 1#1 := by rw [hs2, sys_psel0_step]; exact hWr1.1
  have hs2_ps1 : s2.glue.psel_sync1 = 1#1 := by rw [hs2, sys_psel1_step]; exact hs1_ps0
  have hs2_pw1 : s2.glue.pwrite_sync1 = 1#1 := by rw [hs2, sys_pw1_step]; exact hs1_pw0
  have hs2_pe1 : s2.glue.penable_sync1 = 1#1 := by rw [hs2, sys_pe1_step]; exact hs1_pe0
  have hs2_ad0 : s2.glue.host_mem_addr_sync0 = a := by
    rw [hs2, sys_ad0_step]; exact congrArg (BitVec.extractLsb' 2 10) hWr1.2.2.2.1
  have hs2_wd1 : s2.glue.host_mem_wdata_sync1 = w := by rw [hs2, sys_wd1_step]; exact hs1_wd0
  have hs2_hwr : s2.glue.host_mem_wr = 0#1 := by rw [hs2, sys_hwr_step, hs1_ps1]; simp
  have hs2_stb : s2.glue.host_mem_wr_stb = 0#1 := by rw [hs2, sys_stb_step, hs1_ps1]; simp
  have hm2 : s2.imem.ram.mem = s0.imem.ram.mem := by
    rw [hs2]; exact (disabled_ram_noop_when_stb0 c s1 i1 hd1 hs1_stb).trans hm1
  have hs3_ps0 : s3.glue.psel_sync0 = 0#1 := by rw [hs3, sys_psel0_step]; exact hIdl2
  have hs3_ps1 : s3.glue.psel_sync1 = 1#1 := by rw [hs3, sys_psel1_step]; exact hs2_ps0
  have hs3_ad1 : s3.glue.host_mem_addr_sync1 = a := by rw [hs3, sys_ad1_step]; exact hs2_ad0
  have hs3_hwr : s3.glue.host_mem_wr = 1#1 := by
    rw [hs3, sys_hwr_step, hs2_ps1, hs2_pw1, hs2_pe1]; decide
  have hs3_stb : s3.glue.host_mem_wr_stb = 1#1 := by
    rw [hs3, sys_stb_step, hs2_ps1, hs2_pw1, hs2_pe1, hs2_hwr]; decide
  have hs3_wdat : s3.glue.host_mem_wdata = w := by
    rw [hs3, sys_wdat_step, hs2_ps1, hs2_pw1, hs2_pe1, hs2_hwr, hs2_wd1]; simp
  have hm3 : s3.imem.ram.mem = s0.imem.ram.mem := by
    rw [hs3]; exact (disabled_ram_noop_when_stb0 c s2 i2 hd2 hs2_stb).trans hm2
  have hWrCommit : s4.imem.ram.mem a = w ∧
      (∀ a', a' ≠ a → s4.imem.ram.mem a' = s0.imem.ram.mem a') := by
    have hc := disabled_ram_full_write c s3 i3 hd3 hs3_ps1 hs3_stb
    dsimp only at hc
    rw [hs3_ad1, hs3_wdat, hm3] at hc
    rw [hs4]; exact hc
  have hs4_ps0 : s4.glue.psel_sync0 = 0#1 := by rw [hs4, sys_psel0_step]; exact hIdl3
  have hs4_ps1 : s4.glue.psel_sync1 = 0#1 := by rw [hs4, sys_psel1_step]; exact hs3_ps0
  have hs4_stb : s4.glue.host_mem_wr_stb = 0#1 := by rw [hs4, sys_stb_step, hs3_hwr]; simp
  exact ⟨hd4, hs4_ps0, hs4_ps1, hs4_stb, hWrCommit.1, hWrCommit.2⟩

/-- Phase B over free state variables `s4..s9` (zero `coreImemStateAt` unfolding!). -/
private theorem imem_disabled_phaseB_read
    (c : Fin 4) (s4 s5 s6 s7 s8 s9 : CoreImemSysState)
    (i4 i5 i6 i7 i8 i9 : CoreImemSysIn) (paddr : BitVec 12) (w : BitVec 32)
    (hs5 : s5 = (stepCoreImemSys c s4 i4).1)
    (hs6 : s6 = (stepCoreImemSys c s5 i5).1)
    (hs7 : s7 = (stepCoreImemSys c s6 i6).1)
    (hs8 : s8 = (stepCoreImemSys c s7 i7).1)
    (hs9 : s9 = (stepCoreImemSys c s8 i8).1)
    (hDis4 : s4.glue.en_sync = 0#1)
    (hPs0 : s4.glue.psel_sync0 = 0#1) (hPs1 : s4.glue.psel_sync1 = 0#1)
    (hStb4 : s4.glue.host_mem_wr_stb = 0#1)
    (hMemW : s4.imem.ram.mem (paddr.extractLsb' 2 10) = w)
    (hk4 : keepsCoreDisabled i4.glueIn) (hk5 : keepsCoreDisabled i5.glueIn)
    (hk6 : keepsCoreDisabled i6.glueIn) (hk7 : keepsCoreDisabled i7.glueIn)
    (hRd4 : i4.glueIn.apbs_imem_psel = 1#1 ∧ i4.glueIn.apbs_imem_pwrite = 0#1 ∧
            i4.glueIn.apbs_imem_penable = 1#1 ∧ i4.glueIn.apbs_imem_paddr = paddr)
    (hRd5 : i5.glueIn.apbs_imem_psel = 1#1 ∧ i5.glueIn.apbs_imem_pwrite = 0#1 ∧
            i5.glueIn.apbs_imem_penable = 1#1 ∧ i5.glueIn.apbs_imem_paddr = paddr)
    (hRd6 : i6.glueIn.apbs_imem_psel = 1#1 ∧ i6.glueIn.apbs_imem_pwrite = 0#1 ∧
            i6.glueIn.apbs_imem_penable = 1#1 ∧ i6.glueIn.apbs_imem_paddr = paddr)
    (hNoHiRd : ∀ j : Nat, j < c.val → i8.otherHostRd.getLsbD j = false) :
    s7.imem.ram.q = w ∧
    s8.glue.host_mem_rdata_capture = w ∧
    (stepCoreImemSys c s9 i9).2.apbx_imem_prdata = w := by
  let a : BitVec 10 := paddr.extractLsb' 2 10
  have hd5 : s5.glue.en_sync = 0#1 := by rw [hs5]; exact sys_enSync_disabled_step c s4 i4 hDis4 hk4
  have hd6 : s6.glue.en_sync = 0#1 := by rw [hs6]; exact sys_enSync_disabled_step c s5 i5 hd5 hk5
  have hd7 : s7.glue.en_sync = 0#1 := by rw [hs7]; exact sys_enSync_disabled_step c s6 i6 hd6 hk6
  have hd8 : s8.glue.en_sync = 0#1 := by rw [hs8]; exact sys_enSync_disabled_step c s7 i7 hd7 hk7
  have hs5_ps0 : s5.glue.psel_sync0 = 1#1 := by rw [hs5, sys_psel0_step]; exact hRd4.1
  have hs5_ps1 : s5.glue.psel_sync1 = 0#1 := by rw [hs5, sys_psel1_step]; exact hPs0
  have hs5_pw0 : s5.glue.pwrite_sync0 = 0#1 := by rw [hs5, sys_pw0_step]; exact hRd4.2.1
  have hs5_pe0 : s5.glue.penable_sync0 = 1#1 := by rw [hs5, sys_pe0_step]; exact hRd4.2.2.1
  have hs5_ad0 : s5.glue.host_mem_addr_sync0 = a := by
    rw [hs5, sys_ad0_step]; exact congrArg (BitVec.extractLsb' 2 10) hRd4.2.2.2
  have hs5_stb : s5.glue.host_mem_wr_stb = 0#1 := by rw [hs5, sys_stb_step, hPs1]; simp
  have hm5 : s5.imem.ram.mem = s4.imem.ram.mem := by
    rw [hs5]; exact disabled_ram_noop_when_stb0 c s4 i4 hDis4 hStb4
  have hs6_ps0 : s6.glue.psel_sync0 = 1#1 := by rw [hs6, sys_psel0_step]; exact hRd5.1
  have hs6_ps1 : s6.glue.psel_sync1 = 1#1 := by rw [hs6, sys_psel1_step]; exact hs5_ps0
  have hs6_pw0 : s6.glue.pwrite_sync0 = 0#1 := by rw [hs6, sys_pw0_step]; exact hRd5.2.1
  have hs6_pw1 : s6.glue.pwrite_sync1 = 0#1 := by rw [hs6, sys_pw1_step]; exact hs5_pw0
  have hs6_pe0 : s6.glue.penable_sync0 = 1#1 := by rw [hs6, sys_pe0_step]; exact hRd5.2.2.1
  have hs6_pe1 : s6.glue.penable_sync1 = 1#1 := by rw [hs6, sys_pe1_step]; exact hs5_pe0
  have hs6_ad1 : s6.glue.host_mem_addr_sync1 = a := by rw [hs6, sys_ad1_step]; exact hs5_ad0
  have hm6 : s6.imem.ram.mem = s4.imem.ram.mem := by
    rw [hs6]; exact (disabled_ram_noop_when_stb0 c s5 i5 hd5 hs5_stb).trans hm5
  have hs7_ps0 : s7.glue.psel_sync0 = 1#1 := by rw [hs7, sys_psel0_step]; exact hRd6.1
  have hs7_pw0 : s7.glue.pwrite_sync0 = 0#1 := by rw [hs7, sys_pw0_step]; exact hRd6.2.1
  have hs7_pe0 : s7.glue.penable_sync0 = 1#1 := by rw [hs7, sys_pe0_step]; exact hRd6.2.2.1
  have hq7 : s7.imem.ram.q = w := by
    rw [hs7, sys_ram_read_q_step c s6 i6 hd6 hs6_ps1 hs6_pw1 hs6_pe1, hs6_ad1, hm6]
    exact hMemW
  have hs8_ps1 : s8.glue.psel_sync1 = 1#1 := by rw [hs8, sys_psel1_step]; exact hs7_ps0
  have hs8_pw1 : s8.glue.pwrite_sync1 = 0#1 := by rw [hs8, sys_pw1_step]; exact hs7_pw0
  have hs8_pe1 : s8.glue.penable_sync1 = 1#1 := by rw [hs8, sys_pe1_step]; exact hs7_pe0
  have hCap8 : s8.glue.host_mem_rdata_capture = w := by rw [hs8, sys_cap_step]; exact hq7
  have hPrdata9 : (stepCoreImemSys c s9 i9).2.apbx_imem_prdata = w := by
    rw [sys_prdata_eq, hs9]
    exact sys_mux_latch_step c s8 i8 w hd8 hs8_ps1 hs8_pw1 hs8_pe1 hCap8 hNoHiRd
  exact ⟨hq7, hCap8, hPrdata9⟩

private theorem coreImemStateAt_one (c : Fin 4) (s0 : CoreImemSysState) (tr : Nat → CoreImemSysIn) :
    coreImemStateAt c s0 tr 1 = (stepCoreImemSys c s0 (tr 0)).1 := rfl

private theorem coreImemStateAt_eq_step {n m : Nat} (h : m = n + 1)
    (c : Fin 4) (s0 : CoreImemSysState) (tr : Nat → CoreImemSysIn) :
    coreImemStateAt c s0 tr m = (stepCoreImemSys c (coreImemStateAt c s0 tr n) (tr n)).1 := by
  subst h; rfl

/-- **Disabled-Core Verified Program Loading & Readback (`<= std3`):**
While core `coreIdx` is disabled (`s0.glue.en_sync = 0#1`, `keepsCoreDisabled`, `cmatpg = 0#1`)
starting from `HostImemApbQuiescent s0.glue`:
- **Phase A (Host APB Write of 32-bit word `w` at byte address `paddr`, word offset
  `a = paddr[11:2]`):** holding APB write access across cycles `0, 1` (explicitly capturing the
  silicon `aclk ≥ 2×pclk` condition) commits exact word `w` into `bioram1kx32` at word offset `a`
  on cycle 3, preserving all other 1,023 words and asserting a single 1-cycle write strobe.
- **Phase B (Subsequent Host APB Read at byte address `paddr`):** holding APB read access across
  cycles `4, 5, 6` (with higher-priority cores idle on cycle 8) returns `w` on `imem.ram.q` at
  `t = 7` (1-cycle registered RAM latency), `host_mem_rdata_capture` at `t = 8`, and
  `apbx_imem_prdata` at `t = 9`!
- Throughout all cycles `t < 9`, core `coreIdx` stays halted (`stall = 1, core_clk_en = 0`) and
  `core_clk_count` stays `0#30`. -/
theorem imem_disabled_core_program_load_and_readback
    (coreIdx : Fin 4) (s0 : CoreImemSysState) (tr : Nat → CoreImemSysIn)
    (paddr : BitVec 12) (w : BitVec 32)
    (hDis0 : s0.glue.en_sync = 0#1)
    (hQui0 : HostImemApbQuiescent s0.glue)
    (hKeep : ∀ t < 9, keepsCoreDisabled (tr t).glueIn)
    (hAtpg : ∀ t < 9, (tr t).glueIn.cmatpg = 0#1)
    (hWr0 : (tr 0).glueIn.apbs_imem_psel = 1#1 ∧ (tr 0).glueIn.apbs_imem_pwrite = 1#1 ∧
            (tr 0).glueIn.apbs_imem_penable = 1#1 ∧ (tr 0).glueIn.apbs_imem_paddr = paddr ∧
            (tr 0).glueIn.apbs_imem_pwdata = w)
    (hWr1 : (tr 1).glueIn.apbs_imem_psel = 1#1 ∧ (tr 1).glueIn.apbs_imem_pwrite = 1#1 ∧
            (tr 1).glueIn.apbs_imem_penable = 1#1 ∧ (tr 1).glueIn.apbs_imem_paddr = paddr ∧
            (tr 1).glueIn.apbs_imem_pwdata = w)
    (hIdl2 : (tr 2).glueIn.apbs_imem_psel = 0#1)
    (hIdl3 : (tr 3).glueIn.apbs_imem_psel = 0#1)
    (hRd4 : (tr 4).glueIn.apbs_imem_psel = 1#1 ∧ (tr 4).glueIn.apbs_imem_pwrite = 0#1 ∧
            (tr 4).glueIn.apbs_imem_penable = 1#1 ∧ (tr 4).glueIn.apbs_imem_paddr = paddr)
    (hRd5 : (tr 5).glueIn.apbs_imem_psel = 1#1 ∧ (tr 5).glueIn.apbs_imem_pwrite = 0#1 ∧
            (tr 5).glueIn.apbs_imem_penable = 1#1 ∧ (tr 5).glueIn.apbs_imem_paddr = paddr)
    (hRd6 : (tr 6).glueIn.apbs_imem_psel = 1#1 ∧ (tr 6).glueIn.apbs_imem_pwrite = 0#1 ∧
            (tr 6).glueIn.apbs_imem_penable = 1#1 ∧ (tr 6).glueIn.apbs_imem_paddr = paddr)
    (hNoHiRd : ∀ j : Nat, j < coreIdx.val → (tr 8).otherHostRd.getLsbD j = false) :
    (∀ t < 9, (coreImemOutAt coreIdx s0 tr t).glueOut.stall = 1#1 ∧
              (coreImemOutAt coreIdx s0 tr t).glueOut.core_clk_en = 0#1 ∧
              (coreImemStateAt coreIdx s0 tr (t + 1)).glue.core_clk_count = 0#30) ∧
    (coreImemStateAt coreIdx s0 tr 4).imem.ram.mem (paddr.extractLsb' 2 10) = w ∧
    (∀ a', a' ≠ paddr.extractLsb' 2 10 →
      (coreImemStateAt coreIdx s0 tr 4).imem.ram.mem a' = s0.imem.ram.mem a') ∧
    (coreImemStateAt coreIdx s0 tr 4).glue.host_mem_wr_stb = 0#1 ∧
    (coreImemStateAt coreIdx s0 tr 7).imem.ram.q = w ∧
    (coreImemStateAt coreIdx s0 tr 8).glue.host_mem_rdata_capture = w ∧
    (coreImemOutAt coreIdx s0 tr 9).apbx_imem_prdata = w := by
  have hHalt := imem_disabled_core_halted_and_counter_zero coreIdx s0 tr 9 hDis0 hKeep hAtpg
  dsimp only at hHalt
  have hA := imem_disabled_phaseA_write coreIdx
    s0 (coreImemStateAt coreIdx s0 tr 1) (coreImemStateAt coreIdx s0 tr 2)
    (coreImemStateAt coreIdx s0 tr 3) (coreImemStateAt coreIdx s0 tr 4)
    (tr 0) (tr 1) (tr 2) (tr 3) paddr w
    (coreImemStateAt_one coreIdx s0 tr)
    (coreImemStateAt_eq_step (n := 1) (m := 2) rfl coreIdx s0 tr)
    (coreImemStateAt_eq_step (n := 2) (m := 3) rfl coreIdx s0 tr)
    (coreImemStateAt_eq_step (n := 3) (m := 4) rfl coreIdx s0 tr)
    hDis0 hQui0
    (hKeep 0 (by decide)) (hKeep 1 (by decide)) (hKeep 2 (by decide)) (hKeep 3 (by decide))
    hWr0 hWr1 hIdl2 hIdl3
  dsimp only at hA
  have hB := imem_disabled_phaseB_read coreIdx
    (coreImemStateAt coreIdx s0 tr 4) (coreImemStateAt coreIdx s0 tr 5)
    (coreImemStateAt coreIdx s0 tr 6) (coreImemStateAt coreIdx s0 tr 7)
    (coreImemStateAt coreIdx s0 tr 8) (coreImemStateAt coreIdx s0 tr 9)
    (tr 4) (tr 5) (tr 6) (tr 7) (tr 8) (tr 9) paddr w
    (coreImemStateAt_eq_step (n := 4) (m := 5) rfl coreIdx s0 tr)
    (coreImemStateAt_eq_step (n := 5) (m := 6) rfl coreIdx s0 tr)
    (coreImemStateAt_eq_step (n := 6) (m := 7) rfl coreIdx s0 tr)
    (coreImemStateAt_eq_step (n := 7) (m := 8) rfl coreIdx s0 tr)
    (coreImemStateAt_eq_step (n := 8) (m := 9) rfl coreIdx s0 tr)
    hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.1 hA.2.2.2.2.1
    (hKeep 4 (by decide)) (hKeep 5 (by decide)) (hKeep 6 (by decide)) (hKeep 7 (by decide))
    hRd4 hRd5 hRd6 hNoHiRd
  refine ⟨fun t ht => let h := hHalt.2 t ht 1#1; ⟨h.1, h.2.1, h.2.2.2.1⟩,
          hA.2.2.2.2.1, hA.2.2.2.2.2, hA.2.2.2.1, hB.1, hB.2.1, ?_⟩
  rw [coreImemOutAt_eq]
  exact hB.2.2

/-! ## 5. Concrete Non-Vacuous Program-Loading Witness (`<= std3`) -/

/-- Default zeroed `PerCoreGlueState` for concrete IMEM witnesses (`en_sync = 0`). -/
@[expose] def defaultGlueState : PerCoreGlueState :=
  PerCoreGlueState.ofQ (QType.default PerCoreGlueState.qtype)

/-- Default `PerCoreGlueIn` with `reset_n = 1#1` for concrete IMEM witnesses. -/
@[expose] def defaultGlueIn : PerCoreGlueIn :=
  { PerCoreGlueIn.ofQ (QType.default PerCoreGlueIn.qtype) with reset_n := 1#1 }

/-- Helper constructing a single-cycle `CoreImemSysIn` driving host APB IMEM signals. -/
@[expose] def mkHostApbIn (psel pwrite penable : BitVec 1)
    (paddr : BitVec 12) (pwdata : BitVec 32) : CoreImemSysIn :=
  { glueIn :=
      { defaultGlueIn with
        apbs_imem_psel := psel, apbs_imem_pwrite := pwrite, apbs_imem_penable := penable,
        apbs_imem_paddr := paddr, apbs_imem_pwdata := pwdata }
  , tickNeg := 1#1, ramtrm := 0#16, otherHostRd := 0#4, otherRdataCap := QVec.replicate 4 0#32 }

/-- Core index `0` constant for concrete IMEM program-loading witnesses. -/
@[expose] def core0Idx : Fin 4 := ⟨0, by decide⟩

/-- **Concrete Non-Vacuity Witness for Disabled-Core IMEM Program Loading & Readback (`<= std3`):**
Loads `0xdeadbeef#32` into core `0`'s instruction RAM at word offset `42#10` (`paddr = 0x0a8#12`)
while core `0` is disabled (`en_sync = 0`), then reads it back through the full
`PerCoreGlue ⊗ qImemRam ⊗ bioram1kx32 ⊗ HostMemRdataMux` closed loop. -/
theorem imem_disabled_program_load_witness :
    let s0 : CoreImemSysState :=
      { glue := defaultGlueState
      , imem := { wrap := { undft_q := 0#32 },
                  ram := { mem := fun _ => 0x11223344#32, q := 0#32 } }
      , rdataMux := { host_mem_rdata := 0#32 } }
    let wrIn := mkHostApbIn 1#1 1#1 1#1 0x0a8#12 0xdeadbeef#32
    let rdIn := mkHostApbIn 1#1 0#1 1#1 0x0a8#12 0#32
    let idlIn := mkHostApbIn 0#1 0#1 0#1 0#12 0#32
    let tr : Nat → CoreImemSysIn
      | 0 => wrIn | 1 => wrIn
      | 2 => idlIn | 3 => idlIn
      | 4 => rdIn | 5 => rdIn | 6 => rdIn
      | _ => idlIn
    (coreImemOutAt core0Idx s0 tr 3).glueOut.core_clk_en = 0#1 ∧
    (coreImemStateAt core0Idx s0 tr 4).glue.core_clk_count = 0#30 ∧
    (coreImemStateAt core0Idx s0 tr 4).imem.ram.mem 42#10 = 0xdeadbeef#32 ∧
    (coreImemStateAt core0Idx s0 tr 4).imem.ram.mem 41#10 = 0x11223344#32 ∧
    (coreImemStateAt core0Idx s0 tr 7).imem.ram.q = 0xdeadbeef#32 ∧
    (coreImemStateAt core0Idx s0 tr 8).glue.host_mem_rdata_capture = 0xdeadbeef#32 ∧
    (coreImemOutAt core0Idx s0 tr 9).apbx_imem_prdata = 0xdeadbeef#32 := by
  intro s0 wrIn rdIn idlIn tr
  have hKeep : ∀ t < 9, keepsCoreDisabled (tr t).glueIn := by
    intro t ht
    match t with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => exact Or.inr (Or.inl rfl)
    | t + 9 => omega
  have hAtpg : ∀ t < 9, (tr t).glueIn.cmatpg = 0#1 := by
    intro t ht
    match t with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
    | t + 9 => omega
  have h := imem_disabled_core_program_load_and_readback core0Idx s0 tr 0x0a8#12 0xdeadbeef#32
    rfl ⟨rfl, rfl, rfl, rfl⟩ hKeep hAtpg
    ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
    (fun j hj => absurd hj (Nat.not_lt_zero j))
  have hAddr : (0x0a8#12 : BitVec 12).extractLsb' 2 10 = 42#10 := by decide
  rw [hAddr] at h
  exact ⟨(h.1 3 (by decide)).2.1, (h.1 3 (by decide)).2.2, h.2.1,
         h.2.2.1 41#10 (by decide), h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Datasheet.ImemSecurity
