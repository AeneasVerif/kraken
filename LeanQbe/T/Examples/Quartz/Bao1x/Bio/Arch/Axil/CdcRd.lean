/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
meta import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x BIO AXI4-Lite Read-Channel CDC (`axil_cdc_rd`)

Silicon-configuration Quartz model of `$BIO_EXT/lib/axil_cdc_rd.v`
(`DATA_WIDTH = 32`, `ADDR_WIDTH = 32`, `STRB_WIDTH = 4`), instantiated twice in `bio_bdma`
inside `mem_cdc/axil_cdc_rd_inst` (`aclk` → `hclk`) and `peri_cdc/axil_cdc_rd_inst`
(`aclk` → `hclk`; RTL names the port `dmaclk`, tied to `hclk` in the silicon netlist).

### Two-Clock & Reset Semantics (160 FF = 80 `s_clk` + 80 `m_clk`, zero padding)
Independent positive-edge clock ticks (`tick_s_clk`, `tick_m_clk`) follow the Bao1x multi-clock
convention and `Cec.Netlist.AigLowerCore.evalFlopNext`:
- **`s_clk` domain (`AxilCdcRdSDomState`, 80 FF):**
  - `74` FF with **active-high asynchronous clear** on `s_rst` (`s_state_reg` 2, `s_flag_reg` 1,
    `s_axil_araddr_reg` 32, `s_axil_arprot_reg` 3, `s_axil_arvalid_reg` 1, `s_axil_rdata_reg` 32,
    `s_axil_rresp_reg` 2, `s_axil_rvalid_reg` 1); cleared whenever `s_rst = 1`, regardless of
    `tick_s_clk`.
  - `6` FF with **no reset** (`m_flag_sync_reg_1` 1, `m_flag_sync_reg_2` 1, `m_clkmode_0` 2,
    `m_clkmode_1` 2); updated whenever `tick_s_clk = 1`, even while `s_rst = 1`.
- **`m_clk` domain (`AxilCdcRdMDomState`, 80 FF):**
  - `73` FF with **active-high asynchronous clear** on `m_rst` (`m_state_reg` 2, `m_flag_reg` 1,
    `m_axil_araddr_reg` 32, `m_axil_arprot_reg` 3, `m_axil_arvalid_reg` 1, `m_axil_rdata_reg` 32,
    `m_axil_rresp_reg` 2); cleared whenever `m_rst = 1`.
  - `1` FF with **active-high asynchronous preset to `1'b1`** on `m_rst` (`m_axil_rvalid_reg` 1,
    matching netlist cell `SDFSNQOPPSBD` and RTL `m_axil_rvalid_reg <= 1'b1`); set whenever
    `m_rst = 1`.
  - `6` FF with **no reset** (`s_flag_sync_reg_1` 1, `s_flag_sync_reg_2` 1, `s_clkmode_0` 2,
    `s_clkmode_1` 2); updated whenever `tick_m_clk = 1`, even while `m_rst = 1`.

All external outputs (`s_axil_arready`, `s_axil_rdata`, `s_axil_rresp`, `s_axil_rvalid`,
`m_axil_araddr`, `m_axil_arprot`, `m_axil_arvalid`, `m_axil_rready`) are pure Moore functions
of the current state (`axilCdcRdMooreOut`).

### Verification Summary (`<= std3`)
1. Exact flop accounting (`80 + 80 = 160` FF, zero padding) and `.Wf` proofs.
2. Closed-form step specification (`stepCdcRd_spec`) matching `qAxilCdcRd.stepFn`.
3. Reset + synchronizer-flushing reachability (`cdcRd_reset_reaches_inv`, non-vacuity witness).
4. Inductive 4-phase handshake invariant (`cdcRdInv_step`) under arbitrary independent
   `(tick_s_clk, tick_m_clk) ∈ {0, 1}²` ticks and all 4 `clkmode` settings (`00`, `01`, `10`, `11`).
5. **CDC payload stability:** no request payload bit (`s_axil_araddr_reg`/`s_axil_arprot_reg`) or
   response payload bit (`m_axil_rdata_reg`/`m_axil_rresp_reg`) can change on any cycle where the
   opposite clock domain samples it (`cdcRd_req_payload_stable_on_sample`,
   `cdcRd_rsp_payload_stable_on_sample`).
6. **Exactly-once request & response delivery with identical payload:** trace-level at-most-once /
   FIFO prefix safety (`cdcRd_trace_safety`) plus eventual delivery under explicit clock and
   handshake fairness (`cdcRd_req_eventually_delivered`, `cdcRd_rsp_eventually_delivered`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcRd

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types

public section

/-! ## 1. Per-Domain I/O and State Schemas (`quartz_struct!`) -/

-- Independent two-clock tick enables for `axil_cdc_rd`.
quartz_struct! AxilCdcRdTicks where
  tick_s_clk : BitVec 1
  tick_m_clk : BitVec 1

-- Slave-domain (`s_clk`) inputs to `axil_cdc_rd` (`s_rst` + `AxilRdReq`).
quartz_struct! AxilCdcRdSIn where
  s_rst : BitVec 1
  s     : AxilRdReq

-- Master-domain (`m_clk`) inputs to `axil_cdc_rd` (`m_rst` + `AxilRdRsp`).
quartz_struct! AxilCdcRdMIn where
  m_rst : BitVec 1
  m     : AxilRdRsp

-- Combined input bundle for `qAxilCdcRd`.
quartz_struct! AxilCdcRdIn where
  ticks   : AxilCdcRdTicks
  clkmode : BitVec 2
  s       : AxilCdcRdSIn
  m       : AxilCdcRdMIn

-- Combined output bundle for `qAxilCdcRd` (`s : AxilRdRsp`, `m : AxilRdReq`).
quartz_struct! AxilCdcRdOut where
  s : AxilRdRsp
  m : AxilRdReq

-- Slave-domain (`s_clk`, posedge) state: 80 FF (74 async-clear on `s_rst` + 6 no-reset sync).
quartz_struct! AxilCdcRdSDomState where
  s_state_reg        : BitVec 2
  s_flag_reg         : BitVec 1
  s_axil_araddr_reg  : BitVec 32
  s_axil_arprot_reg  : BitVec 3
  s_axil_arvalid_reg : BitVec 1
  s_axil_rdata_reg   : BitVec 32
  s_axil_rresp_reg   : BitVec 2
  s_axil_rvalid_reg  : BitVec 1
  m_flag_sync_reg_1  : BitVec 1
  m_flag_sync_reg_2  : BitVec 1
  m_clkmode_0        : BitVec 2
  m_clkmode_1        : BitVec 2

-- Master-domain (`m_clk`, posedge) state: 80 FF (73 async-clear + 1 async-set + 6 no-reset sync).
quartz_struct! AxilCdcRdMDomState where
  m_state_reg        : BitVec 2
  m_flag_reg         : BitVec 1
  m_axil_araddr_reg  : BitVec 32
  m_axil_arprot_reg  : BitVec 3
  m_axil_arvalid_reg : BitVec 1
  m_axil_rdata_reg   : BitVec 32
  m_axil_rresp_reg   : BitVec 2
  m_axil_rvalid_reg  : BitVec 1
  s_flag_sync_reg_1  : BitVec 1
  s_flag_sync_reg_2  : BitVec 1
  s_clkmode_0        : BitVec 2
  s_clkmode_1        : BitVec 2

-- Full `axil_cdc_rd` state: 160 FF = 80 `s_clk` + 80 `m_clk`.
quartz_struct! AxilCdcRdState where
  sDom : AxilCdcRdSDomState
  mDom : AxilCdcRdMDomState

/-! ## 2. Exact State-Size & Padding-Freedom Lemmas -/

theorem axilCdcRdSDomState_size : AxilCdcRdSDomState.qtype.size = 80 := rfl

theorem axilCdcRdMDomState_size : AxilCdcRdMDomState.qtype.size = 80 := rfl

theorem axilCdcRdState_size : AxilCdcRdState.qtype.size = 160 := rfl

theorem axilCdcRd_schemas_wf_noPadding :
    AxilCdcRdIn.qtype.wf = true ∧ AxilCdcRdIn.qtype.hasNoPadding = true ∧
    AxilCdcRdOut.qtype.wf = true ∧ AxilCdcRdOut.qtype.hasNoPadding = true ∧
    AxilCdcRdSDomState.qtype.wf = true ∧ AxilCdcRdSDomState.qtype.hasNoPadding = true ∧
    AxilCdcRdMDomState.qtype.wf = true ∧ AxilCdcRdMDomState.qtype.hasNoPadding = true ∧
    AxilCdcRdState.qtype.wf = true ∧ AxilCdcRdState.qtype.hasNoPadding = true ∧
    AxilCdcRdSDomState.qtype.size + AxilCdcRdMDomState.qtype.size =
      AxilCdcRdState.qtype.size := by
  decide

/-! ## 3. Synchronizer Tap Mux, Pure Moore Outputs & Per-Domain Steppers -/

/-- Synchronizer tap mux matching RTL
`~|mode ? sync2 : ^mode ? sync1 : raw` (`00` → 2-stage, `01`/`10` → 1-stage, `11` → bypass). -/
@[expose, reducible] def selectSyncFlag {var fn}
    (mode : QExpr var fn (.bits 2))
    (sync2 sync1 raw : QExpr var fn .bool) : QExpr var fn .bool :=
  (quartz| if $mode == 0#2 then $sync2 else if $mode != 3#2 then $sync1 else $raw)

/-- Pure Moore output bundle of `axil_cdc_rd` (combinational function of state only). -/
@[expose] def axilCdcRdMooreOut {var fn}
    (st : QExpr var fn AxilCdcRdState.qtype) : QEExpr var fn AxilCdcRdOut.qtype :=
  (quartz|
    let st := $st
    let sd := st.sDom
    let md := st.mDom
    { s := { arready := !sd.s_axil_arvalid_reg && !sd.s_axil_rvalid_reg,
             r       := { data  := sd.s_axil_rdata_reg,
                          resp  := sd.s_axil_rresp_reg,
                          valid := sd.s_axil_rvalid_reg } },
      m := { ar     := { addr  := md.m_axil_araddr_reg,
                         prot  := md.m_axil_arprot_reg,
                         valid := md.m_axil_arvalid_reg },
             rready := !md.m_axil_rvalid_reg } })

/-- Slave-domain (`s_clk`) next-state logic of `axil_cdc_rd` (80 FF).
Async-clear `s_rst` overrides `tick_s_clk` on the 74 resettable flops; the 6 synchronizer flops
have no reset and capture whenever `tick_s_clk = 1`. -/
@[expose] def stepAxilCdcRdSDom {var fn}
    (tickS : QExpr var fn .bool)
    (clkmode : QExpr var fn (.bits 2))
    (sIn : QExpr var fn AxilCdcRdSIn.qtype)
    (sd : QExpr var fn AxilCdcRdSDomState.qtype)
    (md : QExpr var fn AxilCdcRdMDomState.qtype) :
    QEExpr var fn AxilCdcRdSDomState.qtype :=
  (quartz|
    let tickS := $tickS; let clkmode := $clkmode
    let sIn := $sIn; let sd := $sd; let md := $md
    let sRst := sIn.s_rst
    let mFlagTarget :=
      $(selectSyncFlag (quartz| sd.m_clkmode_1)
        (quartz| sd.m_flag_sync_reg_2) (quartz| sd.m_flag_sync_reg_1) (quartz| md.m_flag_reg))
    -- Default assignments before `case (s_state_reg)`
    let rvalid0 := sd.s_axil_rvalid_reg && !sIn.s.rready
    let arCanCap := !sd.s_axil_arvalid_reg && !sd.s_axil_rvalid_reg
    let araddr0  := if arCanCap then sIn.s.ar.addr  else sd.s_axil_araddr_reg
    let arprot0  := if arCanCap then sIn.s.ar.prot  else sd.s_axil_arprot_reg
    let arvalid0 := if arCanCap then sIn.s.ar.valid else sd.s_axil_arvalid_reg
    -- `case (s_state_reg)` overrides
    let isS0 := (sd.s_state_reg == 0#2) && sd.s_axil_arvalid_reg
    let isS1 := (sd.s_state_reg == 1#2) && mFlagTarget
    let isS2 := (sd.s_state_reg == 2#2) && !mFlagTarget
    let stNext :=
      if isS0 then 1#2 else if isS1 then 2#2 else if isS2 then 0#2 else sd.s_state_reg
    let flagNext    := if isS0 then true else if isS1 then false else sd.s_flag_reg
    let rdataNext   := if isS1 then md.m_axil_rdata_reg else sd.s_axil_rdata_reg
    let rrespNext   := if isS1 then md.m_axil_rresp_reg else sd.s_axil_rresp_reg
    let rvalidNext  := if isS1 then true else rvalid0
    let arvalidNext := if isS2 then false else arvalid0
    -- Apply async-clear `s_rst` + `tickS` gating on the 74 resettable flops
    let sStateNxt   := if sRst then 0#2   else if tickS then stNext      else sd.s_state_reg
    let sFlagNxt    := if sRst then false else if tickS then flagNext    else sd.s_flag_reg
    let sAraddrNxt  := if sRst then 0#32  else if tickS then araddr0     else sd.s_axil_araddr_reg
    let sArprotNxt  := if sRst then 0#3   else if tickS then arprot0     else sd.s_axil_arprot_reg
    let sArvalidNxt := if sRst then false else if tickS then arvalidNext else sd.s_axil_arvalid_reg
    let sRdataNxt   := if sRst then 0#32  else if tickS then rdataNext   else sd.s_axil_rdata_reg
    let sRrespNxt   := if sRst then 0#2   else if tickS then rrespNext   else sd.s_axil_rresp_reg
    let sRvalidNxt  := if sRst then false else if tickS then rvalidNext  else sd.s_axil_rvalid_reg
    -- 6 no-reset synchronizer flops (`always @(posedge s_clk)`)
    let mSync1Nxt := if tickS then md.m_flag_reg        else sd.m_flag_sync_reg_1
    let mSync2Nxt := if tickS then sd.m_flag_sync_reg_1 else sd.m_flag_sync_reg_2
    let mMode0Nxt := if tickS then clkmode              else sd.m_clkmode_0
    let mMode1Nxt := if tickS then sd.m_clkmode_0       else sd.m_clkmode_1
    { s_state_reg        := sStateNxt,
      s_flag_reg         := sFlagNxt,
      s_axil_araddr_reg  := sAraddrNxt,
      s_axil_arprot_reg  := sArprotNxt,
      s_axil_arvalid_reg := sArvalidNxt,
      s_axil_rdata_reg   := sRdataNxt,
      s_axil_rresp_reg   := sRrespNxt,
      s_axil_rvalid_reg  := sRvalidNxt,
      m_flag_sync_reg_1  := mSync1Nxt,
      m_flag_sync_reg_2  := mSync2Nxt,
      m_clkmode_0        := mMode0Nxt,
      m_clkmode_1        := mMode1Nxt : AxilCdcRdSDomState })

/-- Master-domain (`m_clk`) next-state logic of `axil_cdc_rd` (80 FF).
Async `m_rst` clears 73 flops to `0` and presets `m_axil_rvalid_reg` to `1'b1`; the 6 synchronizer
flops have no reset and capture whenever `tick_m_clk = 1`. -/
@[expose] def stepAxilCdcRdMDom {var fn}
    (tickM : QExpr var fn .bool)
    (clkmode : QExpr var fn (.bits 2))
    (mIn : QExpr var fn AxilCdcRdMIn.qtype)
    (sd : QExpr var fn AxilCdcRdSDomState.qtype)
    (md : QExpr var fn AxilCdcRdMDomState.qtype) :
    QEExpr var fn AxilCdcRdMDomState.qtype :=
  (quartz|
    let tickM := $tickM; let clkmode := $clkmode
    let mIn := $mIn; let sd := $sd; let md := $md
    let mRst := mIn.m_rst
    let sFlagTarget :=
      $(selectSyncFlag (quartz| md.s_clkmode_1)
        (quartz| md.s_flag_sync_reg_2) (quartz| md.s_flag_sync_reg_1) (quartz| sd.s_flag_reg))
    -- Default assignments before `case (m_state_reg)`
    let arvalid0 := md.m_axil_arvalid_reg && !mIn.m.arready
    let rCanCap  := !md.m_axil_rvalid_reg
    let rdata0   := if rCanCap then mIn.m.r.data  else md.m_axil_rdata_reg
    let rresp0   := if rCanCap then mIn.m.r.resp  else md.m_axil_rresp_reg
    let rvalid0  := if rCanCap then mIn.m.r.valid else md.m_axil_rvalid_reg
    -- `case (m_state_reg)` overrides
    let isM0 := (md.m_state_reg == 0#2) && sFlagTarget
    let isM1 := (md.m_state_reg == 1#2) && md.m_axil_rvalid_reg
    let isM2 := (md.m_state_reg == 2#2) && !sFlagTarget
    let stNext :=
      if isM0 then 1#2 else if isM1 then 2#2 else if isM2 then 0#2 else md.m_state_reg
    let flagNext    := if isM1 then true else if isM2 then false else md.m_flag_reg
    let araddrNext  := if isM0 then sd.s_axil_araddr_reg else md.m_axil_araddr_reg
    let arprotNext  := if isM0 then sd.s_axil_arprot_reg else md.m_axil_arprot_reg
    let arvalidNext := if isM0 then true  else arvalid0
    let rvalidNext  := if isM0 then false else rvalid0
    -- Apply async `m_rst` (73 clear, 1 preset `m_axil_rvalid_reg := true`) + `tickM` gating
    let mStateNxt   := if mRst then 0#2   else if tickM then stNext      else md.m_state_reg
    let mFlagNxt    := if mRst then false else if tickM then flagNext    else md.m_flag_reg
    let mAraddrNxt  := if mRst then 0#32  else if tickM then araddrNext  else md.m_axil_araddr_reg
    let mArprotNxt  := if mRst then 0#3   else if tickM then arprotNext  else md.m_axil_arprot_reg
    let mArvalidNxt := if mRst then false else if tickM then arvalidNext else md.m_axil_arvalid_reg
    let mRdataNxt   := if mRst then 0#32  else if tickM then rdata0      else md.m_axil_rdata_reg
    let mRrespNxt   := if mRst then 0#2   else if tickM then rresp0      else md.m_axil_rresp_reg
    let mRvalidNxt  := if mRst then true  else if tickM then rvalidNext  else md.m_axil_rvalid_reg
    -- 6 no-reset synchronizer flops (`always @(posedge m_clk)`)
    let sSync1Nxt := if tickM then sd.s_flag_reg        else md.s_flag_sync_reg_1
    let sSync2Nxt := if tickM then md.s_flag_sync_reg_1 else md.s_flag_sync_reg_2
    let sMode0Nxt := if tickM then clkmode              else md.s_clkmode_0
    let sMode1Nxt := if tickM then md.s_clkmode_0       else md.s_clkmode_1
    { m_state_reg        := mStateNxt,
      m_flag_reg         := mFlagNxt,
      m_axil_araddr_reg  := mAraddrNxt,
      m_axil_arprot_reg  := mArprotNxt,
      m_axil_arvalid_reg := mArvalidNxt,
      m_axil_rdata_reg   := mRdataNxt,
      m_axil_rresp_reg   := mRrespNxt,
      m_axil_rvalid_reg  := mRvalidNxt,
      s_flag_sync_reg_1  := sSync1Nxt,
      s_flag_sync_reg_2  := sSync2Nxt,
      s_clkmode_0        := sMode0Nxt,
      s_clkmode_1        := sMode1Nxt : AxilCdcRdMDomState })

/-! ## 4. Sequential Module `qAxilCdcRd` & Well-Formedness (`<= std3`) -/

/-- Step function for `axil_cdc_rd` (160 FF = 80 `s_clk` + 80 `m_clk`). -/
@[expose] def axilCdcRdStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair AxilCdcRdState.qtype AxilCdcRdIn.qtype)
                (.pair AxilCdcRdState.qtype AxilCdcRdOut.qtype) :=
  (quartz|
    fn step_axil_cdc_rd (arg : .pair AxilCdcRdState.qtype AxilCdcRdIn.qtype) :
        .pair AxilCdcRdState.qtype AxilCdcRdOut.qtype :=
      let (st, inp) := arg
      let out     := $(axilCdcRdMooreOut (quartz| st))
      let sDomNxt := $(stepAxilCdcRdSDom (quartz| inp.ticks.tick_s_clk) (quartz| inp.clkmode)
        (quartz| inp.s) (quartz| st.sDom) (quartz| st.mDom))
      let mDomNxt := $(stepAxilCdcRdMDom (quartz| inp.ticks.tick_m_clk) (quartz| inp.clkmode)
        (quartz| inp.m) (quartz| st.sDom) (quartz| st.mDom))
      ({ sDom := sDomNxt, mDom := mDomNxt : AxilCdcRdState }, out))

/-- Canonical Quartz sequential module for `axil_cdc_rd` (160 FF). -/
@[expose] def qAxilCdcRd :
    QSeqModule AxilCdcRdIn.qtype AxilCdcRdState.qtype AxilCdcRdOut.qtype :=
  mkSeq "axil_cdc_rd" (fun {var fn} => axilCdcRdStepFn var fn)

/-- Pure Moore output combinational module for `axil_cdc_rd`. -/
@[expose] def qAxilCdcRdOut : QCombModule AxilCdcRdState.qtype AxilCdcRdOut.qtype :=
  mkCombE "axil_cdc_rd_out" fun st => axilCdcRdMooreOut (.var st)

/-- Well-formedness certificate for `axilCdcRdStepFn` (`<= std3`). -/
theorem axilCdcRdStepFn_wf : QFns.Wf axilCdcRdStepFn := by
  intro var1 var2 fn1 fn2
  dsimp only [axilCdcRdStepFn]
  fast_quartz_wf

/-- Well-formedness certificate for `qAxilCdcRd` (`<= std3`). -/
theorem qAxilCdcRd_wf : qAxilCdcRd.Wf :=
  ⟨axilCdcRdStepFn_wf, QSeqModule.wf_bads_nil⟩

/-- Well-formedness certificate for `qAxilCdcRdOut` (`<= std3`). -/
theorem qAxilCdcRdOut_wf : qAxilCdcRdOut.Wf := by
  intro var1 var2 fn1 fn2
  dsimp only [qAxilCdcRdOut, mkCombE]
  fast_quartz_wf

/-- Single-domain `s_clk` step helper (`tick_s_clk = 1`, `tick_m_clk = 0`). -/
@[expose] def stepAxilCdcRdSClk (st : AxilCdcRdState.qtype.interp)
    (clkmode : BitVec 2) (sIn : AxilCdcRdSIn.qtype.interp) (mIn : AxilCdcRdMIn.qtype.interp) :
    AxilCdcRdState.qtype.interp × AxilCdcRdOut.qtype.interp :=
  qAxilCdcRd.stepFn st ((1#1, 0#1, ()), clkmode, sIn, mIn, ())

/-- Single-domain `m_clk` step helper (`tick_s_clk = 0`, `tick_m_clk = 1`). -/
@[expose] def stepAxilCdcRdMClk (st : AxilCdcRdState.qtype.interp)
    (clkmode : BitVec 2) (sIn : AxilCdcRdSIn.qtype.interp) (mIn : AxilCdcRdMIn.qtype.interp) :
    AxilCdcRdState.qtype.interp × AxilCdcRdOut.qtype.interp :=
  qAxilCdcRd.stepFn st ((0#1, 1#1, ()), clkmode, sIn, mIn, ())

/-! ## 5. Closed-Form Step Semantics & Trace Helpers -/

/-- Typed wrapper for `qAxilCdcRd.stepFn` operating on structured Lean records. -/
@[expose] def stepCdcRd (st : AxilCdcRdState) (inp : AxilCdcRdIn) :
    AxilCdcRdState × AxilCdcRdOut :=
  let r := qAxilCdcRd.stepFn st.toQ inp.toQ
  (AxilCdcRdState.ofQ r.1, AxilCdcRdOut.ofQ r.2)

/-- Typed state at cycle `n` along input trace `tr : Nat → AxilCdcRdIn`. -/
@[expose] def cdcRdStateAt (s0 : AxilCdcRdState) (tr : Nat → AxilCdcRdIn) :
    Nat → AxilCdcRdState
  | 0 => s0
  | n + 1 => (stepCdcRd (cdcRdStateAt s0 tr n) (tr n)).1

/-- Typed output at cycle `n` along input trace `tr : Nat → AxilCdcRdIn`. -/
@[expose] def cdcRdOutAt (s0 : AxilCdcRdState) (tr : Nat → AxilCdcRdIn) (n : Nat) :
    AxilCdcRdOut :=
  (stepCdcRd (cdcRdStateAt s0 tr n) (tr n)).2

/-- `cdcRdStateAt` agrees with `qAxilCdcRd.stateAt` under `toQ`/`ofQ`. -/
theorem cdcRdStateAt_toQ (s0 : AxilCdcRdState) (tr : Nat → AxilCdcRdIn) (n : Nat) :
    (cdcRdStateAt s0 tr n).toQ = qAxilCdcRd.stateAt s0.toQ (fun k => (tr k).toQ) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [cdcRdStateAt, stepCdcRd, QSeqModule.stateAt]
    rw [AxilCdcRdState.toQ_ofQ, ih]

/-- `cdcRdOutAt` agrees with `qAxilCdcRd.outAt` under `toQ`/`ofQ`. -/
theorem cdcRdOutAt_toQ (s0 : AxilCdcRdState) (tr : Nat → AxilCdcRdIn) (n : Nat) :
    (cdcRdOutAt s0 tr n).toQ = qAxilCdcRd.outAt s0.toQ (fun k => (tr k).toQ) n := by
  dsimp only [cdcRdOutAt, stepCdcRd, QSeqModule.outAt]
  rw [AxilCdcRdOut.toQ_ofQ, cdcRdStateAt_toQ]

/-- Closed-form synchronizer tap mux (`00` → `s2`, `01`/`10` → `s1`, `11` → `raw`). -/
@[expose] def syncTap (mode : BitVec 2) (s2 s1 raw : BitVec 1) : BitVec 1 :=
  if mode == 0#2 then s2 else if mode != 3#2 then s1 else raw

/-- Closed-form pure Moore output of `axil_cdc_rd`. -/
@[expose] def rdOut (st : AxilCdcRdState) : AxilCdcRdOut :=
  let sd := st.sDom
  let md := st.mDom
  { s := { arready := ~~~sd.s_axil_arvalid_reg &&& ~~~sd.s_axil_rvalid_reg,
           r       := { data  := sd.s_axil_rdata_reg,
                        resp  := sd.s_axil_rresp_reg,
                        valid := sd.s_axil_rvalid_reg } },
    m := { ar     := { addr  := md.m_axil_araddr_reg,
                       prot  := md.m_axil_arprot_reg,
                       valid := md.m_axil_arvalid_reg },
           rready := ~~~md.m_axil_rvalid_reg } }

/-- Closed-form slave-domain (`s_clk`) next state of `axil_cdc_rd`. -/
@[expose] def rdSNext (tickS : BitVec 1) (clkmode : BitVec 2) (sIn : AxilCdcRdSIn)
    (sd : AxilCdcRdSDomState) (md : AxilCdcRdMDomState) : AxilCdcRdSDomState :=
  let mFlagTarget := syncTap sd.m_clkmode_1 sd.m_flag_sync_reg_2 sd.m_flag_sync_reg_1 md.m_flag_reg
  let rvalid0  := sd.s_axil_rvalid_reg &&& ~~~sIn.s.rready
  let arCanCap := ~~~sd.s_axil_arvalid_reg &&& ~~~sd.s_axil_rvalid_reg
  let araddr0  := if arCanCap == 1#1 then sIn.s.ar.addr  else sd.s_axil_araddr_reg
  let arprot0  := if arCanCap == 1#1 then sIn.s.ar.prot  else sd.s_axil_arprot_reg
  let arvalid0 := if arCanCap == 1#1 then sIn.s.ar.valid else sd.s_axil_arvalid_reg
  let isS0 := sd.s_state_reg == 0#2 && sd.s_axil_arvalid_reg == 1#1
  let isS1 := sd.s_state_reg == 1#2 && mFlagTarget == 1#1
  let isS2 := sd.s_state_reg == 2#2 && mFlagTarget == 0#1
  let stNext :=
    if isS0 then 1#2 else if isS1 then 2#2 else if isS2 then 0#2 else sd.s_state_reg
  let flagNext    := if isS0 then 1#1 else if isS1 then 0#1 else sd.s_flag_reg
  let rdataNext   := if isS1 then md.m_axil_rdata_reg else sd.s_axil_rdata_reg
  let rrespNext   := if isS1 then md.m_axil_rresp_reg else sd.s_axil_rresp_reg
  let rvalidNext  := if isS1 then 1#1 else rvalid0
  let arvalidNext := if isS2 then 0#1 else arvalid0
  { s_state_reg        :=
      if sIn.s_rst == 1#1 then 0#2 else if tickS == 1#1 then stNext else sd.s_state_reg,
    s_flag_reg         :=
      if sIn.s_rst == 1#1 then 0#1 else if tickS == 1#1 then flagNext else sd.s_flag_reg,
    s_axil_araddr_reg  :=
      if sIn.s_rst == 1#1 then 0#32 else if tickS == 1#1 then araddr0 else sd.s_axil_araddr_reg,
    s_axil_arprot_reg  :=
      if sIn.s_rst == 1#1 then 0#3 else if tickS == 1#1 then arprot0 else sd.s_axil_arprot_reg,
    s_axil_arvalid_reg :=
      if sIn.s_rst == 1#1 then 0#1 else if tickS == 1#1 then arvalidNext else sd.s_axil_arvalid_reg,
    s_axil_rdata_reg   :=
      if sIn.s_rst == 1#1 then 0#32 else if tickS == 1#1 then rdataNext else sd.s_axil_rdata_reg,
    s_axil_rresp_reg   :=
      if sIn.s_rst == 1#1 then 0#2 else if tickS == 1#1 then rrespNext else sd.s_axil_rresp_reg,
    s_axil_rvalid_reg  :=
      if sIn.s_rst == 1#1 then 0#1 else if tickS == 1#1 then rvalidNext else sd.s_axil_rvalid_reg,
    m_flag_sync_reg_1  := if tickS == 1#1 then md.m_flag_reg        else sd.m_flag_sync_reg_1,
    m_flag_sync_reg_2  := if tickS == 1#1 then sd.m_flag_sync_reg_1 else sd.m_flag_sync_reg_2,
    m_clkmode_0        := if tickS == 1#1 then clkmode              else sd.m_clkmode_0,
    m_clkmode_1        := if tickS == 1#1 then sd.m_clkmode_0       else sd.m_clkmode_1 }

/-- Closed-form master-domain (`m_clk`) next state of `axil_cdc_rd`. -/
@[expose] def rdMNext (tickM : BitVec 1) (clkmode : BitVec 2) (mIn : AxilCdcRdMIn)
    (sd : AxilCdcRdSDomState) (md : AxilCdcRdMDomState) : AxilCdcRdMDomState :=
  let sFlagTarget := syncTap md.s_clkmode_1 md.s_flag_sync_reg_2 md.s_flag_sync_reg_1 sd.s_flag_reg
  let arvalid0 := md.m_axil_arvalid_reg &&& ~~~mIn.m.arready
  let rCanCap  := ~~~md.m_axil_rvalid_reg
  let rdata0   := if rCanCap == 1#1 then mIn.m.r.data  else md.m_axil_rdata_reg
  let rresp0   := if rCanCap == 1#1 then mIn.m.r.resp  else md.m_axil_rresp_reg
  let rvalid0  := if rCanCap == 1#1 then mIn.m.r.valid else md.m_axil_rvalid_reg
  let isM0 := md.m_state_reg == 0#2 && sFlagTarget == 1#1
  let isM1 := md.m_state_reg == 1#2 && md.m_axil_rvalid_reg == 1#1
  let isM2 := md.m_state_reg == 2#2 && sFlagTarget == 0#1
  let stNext :=
    if isM0 then 1#2 else if isM1 then 2#2 else if isM2 then 0#2 else md.m_state_reg
  let flagNext    := if isM1 then 1#1 else if isM2 then 0#1 else md.m_flag_reg
  let araddrNext  := if isM0 then sd.s_axil_araddr_reg else md.m_axil_araddr_reg
  let arprotNext  := if isM0 then sd.s_axil_arprot_reg else md.m_axil_arprot_reg
  let arvalidNext := if isM0 then 1#1 else arvalid0
  let rvalidNext  := if isM0 then 0#1 else rvalid0
  { m_state_reg        :=
      if mIn.m_rst == 1#1 then 0#2 else if tickM == 1#1 then stNext else md.m_state_reg,
    m_flag_reg         :=
      if mIn.m_rst == 1#1 then 0#1 else if tickM == 1#1 then flagNext else md.m_flag_reg,
    m_axil_araddr_reg  :=
      if mIn.m_rst == 1#1 then 0#32 else if tickM == 1#1 then araddrNext else md.m_axil_araddr_reg,
    m_axil_arprot_reg  :=
      if mIn.m_rst == 1#1 then 0#3 else if tickM == 1#1 then arprotNext else md.m_axil_arprot_reg,
    m_axil_arvalid_reg :=
      if mIn.m_rst == 1#1 then 0#1 else if tickM == 1#1 then arvalidNext else md.m_axil_arvalid_reg,
    m_axil_rdata_reg   :=
      if mIn.m_rst == 1#1 then 0#32 else if tickM == 1#1 then rdata0 else md.m_axil_rdata_reg,
    m_axil_rresp_reg   :=
      if mIn.m_rst == 1#1 then 0#2 else if tickM == 1#1 then rresp0 else md.m_axil_rresp_reg,
    m_axil_rvalid_reg  :=
      if mIn.m_rst == 1#1 then 1#1 else if tickM == 1#1 then rvalidNext else md.m_axil_rvalid_reg,
    s_flag_sync_reg_1  := if tickM == 1#1 then sd.s_flag_reg        else md.s_flag_sync_reg_1,
    s_flag_sync_reg_2  := if tickM == 1#1 then md.s_flag_sync_reg_1 else md.s_flag_sync_reg_2,
    s_clkmode_0        := if tickM == 1#1 then clkmode              else md.s_clkmode_0,
    s_clkmode_1        := if tickM == 1#1 then md.s_clkmode_0       else md.s_clkmode_1 }

private theorem bv1_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  have := b.isLt
  have : b.toNat = 0 ∨ b.toNat = 1 := by omega
  rcases this with h0 | h1
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (BitVec.eq_of_toNat_eq h1)

private theorem bv1_ne0_eq_eq1 (b : BitVec 1) : (b != 0#1) = (b == 1#1) := by
  rcases bv1_cases b with rfl | rfl <;> rfl

private theorem bv1_and_eq1_eq (a b : BitVec 1) :
    ((a &&& b) == 1#1) = (a == 1#1 && b == 1#1) := by
  rcases bv1_cases a with rfl | rfl <;> rcases bv1_cases b with rfl | rfl <;> rfl

private theorem bv1_not_eq1 (a : BitVec 1) : ((~~~a) == 1#1) = (a == 0#1) := by
  rcases bv1_cases a with rfl | rfl <;> rfl

private theorem bv2_eq_eq1 (a b : BitVec 2) :
    (BitVec.ofBool (a == b) == 1#1) = (a == b) := by
  cases h : (a == b) <;> rfl

private theorem bv2_eq_eq0 (a b : BitVec 2) :
    (BitVec.ofBool (a == b) == 0#1) = (a != b) := by
  cases h : (a == b) <;> simp [bne, h]

private theorem bv1_isZero_eq1 (a : BitVec 1) :
    (BitVec.ofBool (a == 0#1) == 1#1) = (a == 0#1) := by
  rcases bv1_cases a with rfl | rfl <;> rfl

private theorem bv1_ofBool_eq1 (b : Bool) : (BitVec.ofBool b == 1#1) = b := by
  cases b <;> rfl

private theorem bv1_ofBool_eq0 (b : BitVec 1) : BitVec.ofBool (b == 0#1) = ~~~b := by
  rcases bv1_cases b with rfl | rfl <;> rfl

/-- Exact closed-form step theorem relating `qAxilCdcRd.stepFn` to `rdSNext`, `rdMNext`, `rdOut`. -/
theorem stepCdcRd_spec (st : AxilCdcRdState) (inp : AxilCdcRdIn) :
    stepCdcRd st inp =
      ({ sDom := rdSNext inp.ticks.tick_s_clk inp.clkmode inp.s st.sDom st.mDom,
         mDom := rdMNext inp.ticks.tick_m_clk inp.clkmode inp.m st.sDom st.mDom },
       rdOut st) := by
  dsimp only [stepCdcRd, QSeqModule.stepFn, qAxilCdcRd, mkSeq, axilCdcRdStepFn, QFns.interp,
    axilCdcRdMooreOut, stepAxilCdcRdSDom, stepAxilCdcRdMDom, selectSyncFlag,
    QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    AxilCdcRdState.qtype, AxilCdcRdSDomState.qtype, AxilCdcRdMDomState.qtype,
    AxilCdcRdOut.qtype, AxilRdRsp.qtype, AxilRdReq.qtype, AxilAddr.qtype, AxilR.qtype,
    AxilCdcRdState.toQ, AxilCdcRdSDomState.toQ, AxilCdcRdMDomState.toQ,
    AxilCdcRdIn.toQ, AxilCdcRdTicks.toQ, AxilCdcRdSIn.toQ, AxilCdcRdMIn.toQ,
    AxilRdReq.toQ, AxilRdRsp.toQ, AxilAddr.toQ, AxilR.toQ,
    AxilCdcRdState.ofQ, AxilCdcRdSDomState.ofQ, AxilCdcRdMDomState.ofQ,
    AxilCdcRdOut.ofQ, AxilRdRsp.ofQ, AxilRdReq.ofQ, AxilAddr.ofQ, AxilR.ofQ,
    rdSNext, rdMNext, rdOut, syncTap]
  simp only [bv1_ne0_eq_eq1, bv1_and_eq1_eq, bv2_eq_eq0, bv1_not_eq1, bv1_ofBool_eq1,
    bv1_ofBool_eq0]
  rfl

/-! ## 6. 4-Phase Toggle/Synchronizer Handshake Invariant & Reset Reachability (`<= std3`) -/

/-- Synchronizer settled low (`src = 0` and selected tap is guaranteed `0`). -/
@[expose] def SyncLow (mode : BitVec 2) (s1 s2 : BitVec 1) : Prop :=
  (mode = 0#2 → s1 = 0#1 ∧ s2 = 0#1) ∧ (mode ≠ 0#2 → mode ≠ 3#2 → s1 = 0#1)

/-- Synchronizer settled high (`src = 1` and selected tap is guaranteed `1`). -/
@[expose] def SyncHigh (mode : BitVec 2) (s1 s2 : BitVec 1) : Prop :=
  (mode = 0#2 → s1 = 1#1 ∧ s2 = 1#1) ∧ (mode ≠ 0#2 → mode ≠ 3#2 → s1 = 1#1)

/-- Synchronizer rising (`src = 1` propagating through 2-stage pipeline). -/
@[expose] def SyncRising (mode : BitVec 2) (s1 s2 : BitVec 1) : Prop :=
  mode = 0#2 → (s2 = 1#1 → s1 = 1#1)

/-- Synchronizer falling (`src = 0` propagating through 2-stage pipeline). -/
@[expose] def SyncFalling (mode : BitVec 2) (s1 s2 : BitVec 1) : Prop :=
  mode = 0#2 → (s1 = 1#1 → s2 = 1#1)

private theorem syncLow_tap {m : BitVec 2} {s1 s2 : BitVec 1} (h : SyncLow m s1 s2) :
    syncTap m s2 s1 0#1 = 0#1 := by
  dsimp only [syncTap]
  by_cases h0 : m = 0#2
  · simp [h0, (h.1 h0).2]
  · by_cases h3 : m = 3#2
    · simp [h3]
    · simp [h0, h3, h.2 h0 h3]

private theorem syncHigh_tap {m : BitVec 2} {s1 s2 : BitVec 1} (h : SyncHigh m s1 s2) :
    syncTap m s2 s1 1#1 = 1#1 := by
  dsimp only [syncTap]
  by_cases h0 : m = 0#2
  · simp [h0, (h.1 h0).2]
  · by_cases h3 : m = 3#2
    · simp [h3]
    · simp [h0, h3, h.2 h0 h3]

private theorem syncLow_step {m : BitVec 2} {s1 s2 : BitVec 1} (h : SyncLow m s1 s2) :
    SyncLow m 0#1 s1 :=
  ⟨fun h0 => ⟨rfl, (h.1 h0).1⟩, fun _ _ => rfl⟩

private theorem syncHigh_step {m : BitVec 2} {s1 s2 : BitVec 1} (h : SyncHigh m s1 s2) :
    SyncHigh m 1#1 s1 :=
  ⟨fun h0 => ⟨rfl, (h.1 h0).1⟩, fun _ _ => rfl⟩

private theorem syncLow_to_rising {m : BitVec 2} {s1 s2 : BitVec 1} (h : SyncLow m s1 s2) :
    SyncRising m s1 s2 :=
  fun h0 hs2 => by rw [(h.1 h0).2] at hs2; exact absurd hs2 (by decide)

private theorem syncHigh_to_falling {m : BitVec 2} {s1 s2 : BitVec 1} (h : SyncHigh m s1 s2) :
    SyncFalling m s1 s2 :=
  fun h0 _ => (h.1 h0).2

private theorem syncRising_step {m : BitVec 2} {s1 : BitVec 1} :
    SyncRising m 1#1 s1 :=
  fun _ _ => rfl

private theorem syncFalling_step {m : BitVec 2} {s1 : BitVec 1} :
    SyncFalling m 0#1 s1 :=
  fun _ h => absurd h (by decide)

private theorem syncRising_tap1_to_high {m : BitVec 2} {s1 s2 : BitVec 1}
    (hr : SyncRising m s1 s2) (ht : syncTap m s2 s1 1#1 = 1#1) :
    SyncHigh m 1#1 s1 := by
  refine ⟨fun h0 => ⟨rfl, ?_⟩, fun _ _ => rfl⟩
  dsimp only [syncTap] at ht
  simp [h0] at ht
  exact hr h0 ht

private theorem syncFalling_tap0_to_low {m : BitVec 2} {s1 s2 : BitVec 1}
    (hf : SyncFalling m s1 s2) (ht : syncTap m s2 s1 0#1 = 0#1) :
    SyncLow m 0#1 s1 := by
  refine ⟨fun h0 => ⟨rfl, ?_⟩, fun _ _ => rfl⟩
  dsimp only [syncTap] at ht
  simp [h0] at ht
  rcases bv1_cases s1 with h1 | h1
  · exact h1
  · have := hf h0 h1; rw [ht] at this; exact absurd this (by decide)

/-- The 9-phase protocol state of `axil_cdc_rd`, tracking in-flight request/response payloads. -/
inductive RdPhase where
  | idle     (rspPending : Option (BitVec 32 × BitVec 2))
  | captured (addr : BitVec 32) (prot : BitVec 3)
  | reqProp  (addr : BitVec 32) (prot : BitVec 3)
  | mArWait  (addr : BitVec 32) (prot : BitVec 3)
  | mRWait
  | mRGot    (data : BitVec 32) (resp : BitVec 2)
  | rspProp  (data : BitVec 32) (resp : BitVec 2)
  | reqClr   (rspPending : Option (BitVec 32 × BitVec 2))
  | rspClr   (rspPending : Option (BitVec 32 × BitVec 2))
  deriving DecidableEq

/-- `s_rvalid_reg` / `s_rdata_reg` / `s_rresp_reg` match optional pending slave response. -/
@[expose] def SRspMatches (sd : AxilCdcRdSDomState)
    (rsp : Option (BitVec 32 × BitVec 2)) : Prop :=
  match rsp with
  | none => sd.s_axil_rvalid_reg = 0#1
  | some (d, r) =>
      sd.s_axil_rvalid_reg = 1#1 ∧ sd.s_axil_rdata_reg = d ∧ sd.s_axil_rresp_reg = r

/-- Settled `clkmode` synchronizers on both clock domains. -/
@[expose] def ClkModeSettled (mode : BitVec 2) (st : AxilCdcRdState) : Prop :=
  st.sDom.m_clkmode_0 = mode ∧ st.sDom.m_clkmode_1 = mode ∧
  st.mDom.s_clkmode_0 = mode ∧ st.mDom.s_clkmode_1 = mode

/-- Full 4-phase toggle/synchronizer handshake invariant for `axil_cdc_rd` (all 4 `clkmode`s). -/
@[expose] def CdcRdInv (mode : BitVec 2) (st : AxilCdcRdState) (ph : RdPhase) : Prop :=
  ClkModeSettled mode st ∧
  let sd := st.sDom; let md := st.mDom
  match ph with
  | .idle rsp =>
      sd.s_state_reg = 0#2 ∧ sd.s_flag_reg = 0#1 ∧ sd.s_axil_arvalid_reg = 0#1 ∧
      SRspMatches sd rsp ∧
      md.m_state_reg = 0#2 ∧ md.m_flag_reg = 0#1 ∧ md.m_axil_arvalid_reg = 0#1 ∧
      md.m_axil_rvalid_reg = 1#1 ∧
      SyncLow mode md.s_flag_sync_reg_1 md.s_flag_sync_reg_2 ∧
      SyncLow mode sd.m_flag_sync_reg_1 sd.m_flag_sync_reg_2
  | .captured a p =>
      sd.s_state_reg = 0#2 ∧ sd.s_flag_reg = 0#1 ∧ sd.s_axil_arvalid_reg = 1#1 ∧
      sd.s_axil_araddr_reg = a ∧ sd.s_axil_arprot_reg = p ∧ sd.s_axil_rvalid_reg = 0#1 ∧
      md.m_state_reg = 0#2 ∧ md.m_flag_reg = 0#1 ∧ md.m_axil_arvalid_reg = 0#1 ∧
      md.m_axil_rvalid_reg = 1#1 ∧
      SyncLow mode md.s_flag_sync_reg_1 md.s_flag_sync_reg_2 ∧
      SyncLow mode sd.m_flag_sync_reg_1 sd.m_flag_sync_reg_2
  | .reqProp a p =>
      sd.s_state_reg = 1#2 ∧ sd.s_flag_reg = 1#1 ∧ sd.s_axil_arvalid_reg = 1#1 ∧
      sd.s_axil_araddr_reg = a ∧ sd.s_axil_arprot_reg = p ∧ sd.s_axil_rvalid_reg = 0#1 ∧
      md.m_state_reg = 0#2 ∧ md.m_flag_reg = 0#1 ∧ md.m_axil_arvalid_reg = 0#1 ∧
      md.m_axil_rvalid_reg = 1#1 ∧
      SyncRising mode md.s_flag_sync_reg_1 md.s_flag_sync_reg_2 ∧
      SyncLow mode sd.m_flag_sync_reg_1 sd.m_flag_sync_reg_2
  | .mArWait a p =>
      sd.s_state_reg = 1#2 ∧ sd.s_flag_reg = 1#1 ∧ sd.s_axil_arvalid_reg = 1#1 ∧
      sd.s_axil_rvalid_reg = 0#1 ∧
      md.m_state_reg = 1#2 ∧ md.m_flag_reg = 0#1 ∧ md.m_axil_arvalid_reg = 1#1 ∧
      md.m_axil_araddr_reg = a ∧ md.m_axil_arprot_reg = p ∧ md.m_axil_rvalid_reg = 0#1 ∧
      SyncHigh mode md.s_flag_sync_reg_1 md.s_flag_sync_reg_2 ∧
      SyncLow mode sd.m_flag_sync_reg_1 sd.m_flag_sync_reg_2
  | .mRWait =>
      sd.s_state_reg = 1#2 ∧ sd.s_flag_reg = 1#1 ∧ sd.s_axil_arvalid_reg = 1#1 ∧
      sd.s_axil_rvalid_reg = 0#1 ∧
      md.m_state_reg = 1#2 ∧ md.m_flag_reg = 0#1 ∧ md.m_axil_arvalid_reg = 0#1 ∧
      md.m_axil_rvalid_reg = 0#1 ∧
      SyncHigh mode md.s_flag_sync_reg_1 md.s_flag_sync_reg_2 ∧
      SyncLow mode sd.m_flag_sync_reg_1 sd.m_flag_sync_reg_2
  | .mRGot d r =>
      sd.s_state_reg = 1#2 ∧ sd.s_flag_reg = 1#1 ∧ sd.s_axil_arvalid_reg = 1#1 ∧
      sd.s_axil_rvalid_reg = 0#1 ∧
      md.m_state_reg = 1#2 ∧ md.m_flag_reg = 0#1 ∧ md.m_axil_arvalid_reg = 0#1 ∧
      md.m_axil_rvalid_reg = 1#1 ∧ md.m_axil_rdata_reg = d ∧ md.m_axil_rresp_reg = r ∧
      SyncHigh mode md.s_flag_sync_reg_1 md.s_flag_sync_reg_2 ∧
      SyncLow mode sd.m_flag_sync_reg_1 sd.m_flag_sync_reg_2
  | .rspProp d r =>
      sd.s_state_reg = 1#2 ∧ sd.s_flag_reg = 1#1 ∧ sd.s_axil_arvalid_reg = 1#1 ∧
      sd.s_axil_rvalid_reg = 0#1 ∧
      md.m_state_reg = 2#2 ∧ md.m_flag_reg = 1#1 ∧ md.m_axil_arvalid_reg = 0#1 ∧
      md.m_axil_rvalid_reg = 1#1 ∧ md.m_axil_rdata_reg = d ∧ md.m_axil_rresp_reg = r ∧
      SyncHigh mode md.s_flag_sync_reg_1 md.s_flag_sync_reg_2 ∧
      SyncRising mode sd.m_flag_sync_reg_1 sd.m_flag_sync_reg_2
  | .reqClr rsp =>
      sd.s_state_reg = 2#2 ∧ sd.s_flag_reg = 0#1 ∧ sd.s_axil_arvalid_reg = 1#1 ∧
      SRspMatches sd rsp ∧
      md.m_state_reg = 2#2 ∧ md.m_flag_reg = 1#1 ∧ md.m_axil_arvalid_reg = 0#1 ∧
      md.m_axil_rvalid_reg = 1#1 ∧
      SyncFalling mode md.s_flag_sync_reg_1 md.s_flag_sync_reg_2 ∧
      SyncHigh mode sd.m_flag_sync_reg_1 sd.m_flag_sync_reg_2
  | .rspClr rsp =>
      sd.s_state_reg = 2#2 ∧ sd.s_flag_reg = 0#1 ∧ sd.s_axil_arvalid_reg = 1#1 ∧
      SRspMatches sd rsp ∧
      md.m_state_reg = 0#2 ∧ md.m_flag_reg = 0#1 ∧ md.m_axil_arvalid_reg = 0#1 ∧
      md.m_axil_rvalid_reg = 1#1 ∧
      SyncLow mode md.s_flag_sync_reg_1 md.s_flag_sync_reg_2 ∧
      SyncFalling mode sd.m_flag_sync_reg_1 sd.m_flag_sync_reg_2

/-- **Reset + synchronizer-flush reachability (non-vacuity witness):**
from ANY arbitrary initial state `st0`, holding `s_rst = 1, m_rst = 1, clkmode = mode` across
3 simultaneous ticks (or 3 ticks of each domain: 1 to reset `s_flag`/`m_flag` to `0`, plus 2 to
flush the no-reset 2-stage flag and `clkmode` synchronizers) reaches a quiescent state satisfying
`CdcRdInv mode st (.idle none)` with `s_arready = 1`, `s_r.valid = 0`, `m_ar.valid = 0`,
`m_rready = 0`. -/
theorem cdcRd_reset_reaches_inv (st0 : AxilCdcRdState) (mode : BitVec 2)
    (sReq : AxilRdReq) (mRsp : AxilRdRsp) :
    let rstIn : AxilCdcRdIn :=
      { ticks := { tick_s_clk := 1#1, tick_m_clk := 1#1 },
        clkmode := mode,
        s := { s_rst := 1#1, s := sReq },
        m := { m_rst := 1#1, m := mRsp } }
    let st1 := (stepCdcRd st0 rstIn).1
    let st2 := (stepCdcRd st1 rstIn).1
    let st3 := (stepCdcRd st2 rstIn).1
    CdcRdInv mode st3 (.idle none) ∧
    (rdOut st3).s.arready = 1#1 ∧
    (rdOut st3).s.r.valid = 0#1 ∧
    (rdOut st3).m.ar.valid = 0#1 ∧
    (rdOut st3).m.rready = 0#1 := by
  dsimp only
  rw [stepCdcRd_spec, stepCdcRd_spec, stepCdcRd_spec]
  simp [CdcRdInv, ClkModeSettled, SRspMatches, SyncLow, rdOut, rdSNext, rdMNext]

/-- Next-phase transition function for `CdcRdInv`. -/
@[expose] def nextRdPhase (mode : BitVec 2) (st : AxilCdcRdState) (inp : AxilCdcRdIn) :
    RdPhase → RdPhase
  | .idle none =>
      if inp.ticks.tick_s_clk == 1#1 && inp.s.s.ar.valid == 1#1 then
        .captured inp.s.s.ar.addr inp.s.s.ar.prot
      else .idle none
  | .idle (some p) =>
      if inp.ticks.tick_s_clk == 1#1 && inp.s.s.rready == 1#1 then .idle none else .idle (some p)
  | .captured a p =>
      if inp.ticks.tick_s_clk == 1#1 then .reqProp a p else .captured a p
  | .reqProp a p =>
      let sTap := syncTap mode st.mDom.s_flag_sync_reg_2 st.mDom.s_flag_sync_reg_1 1#1
      if inp.ticks.tick_m_clk == 1#1 && sTap == 1#1 then .mArWait a p else .reqProp a p
  | .mArWait a p =>
      if inp.ticks.tick_m_clk == 1#1 && inp.m.m.arready == 1#1 then
        if inp.m.m.r.valid == 1#1 then .mRGot inp.m.m.r.data inp.m.m.r.resp else .mRWait
      else .mArWait a p
  | .mRWait =>
      if inp.ticks.tick_m_clk == 1#1 && inp.m.m.r.valid == 1#1 then
        .mRGot inp.m.m.r.data inp.m.m.r.resp
      else .mRWait
  | .mRGot d r =>
      if inp.ticks.tick_m_clk == 1#1 then .rspProp d r else .mRGot d r
  | .rspProp d r =>
      let mTap := syncTap mode st.sDom.m_flag_sync_reg_2 st.sDom.m_flag_sync_reg_1 1#1
      if inp.ticks.tick_s_clk == 1#1 && mTap == 1#1 then .reqClr (some (d, r)) else .rspProp d r
  | .reqClr rsp =>
      let rsp' := match rsp with
        | none => none
        | some p => if inp.ticks.tick_s_clk == 1#1 && inp.s.s.rready == 1#1 then none else some p
      let sTap := syncTap mode st.mDom.s_flag_sync_reg_2 st.mDom.s_flag_sync_reg_1 0#1
      if inp.ticks.tick_m_clk == 1#1 && sTap == 0#1 then .rspClr rsp' else .reqClr rsp'
  | .rspClr rsp =>
      let rsp' := match rsp with
        | none => none
        | some p => if inp.ticks.tick_s_clk == 1#1 && inp.s.s.rready == 1#1 then none else some p
      let mTap := syncTap mode st.sDom.m_flag_sync_reg_2 st.sDom.m_flag_sync_reg_1 0#1
      if inp.ticks.tick_s_clk == 1#1 && mTap == 0#1 then .idle rsp' else .rspClr rsp'

/-- AXI4-Lite protocol compliance condition for the downstream slave on a step:
in active operation (`s_rst = m_rst = 0`, constant `clkmode = mode`), the downstream slave does
not assert `m_r.valid = 1` before the `m_ar` request has handshaked (same-cycle `m_arready = 1`
with `m_r.valid = 1` is permitted). -/
@[expose] def RdStepOk (mode : BitVec 2) (st : AxilCdcRdState) (inp : AxilCdcRdIn) : Prop :=
  inp.s.s_rst = 0#1 ∧ inp.m.m_rst = 0#1 ∧ inp.clkmode = mode ∧
  (st.mDom.m_axil_arvalid_reg = 1#1 → inp.m.m.arready = 0#1 → inp.m.m.r.valid = 0#1)

private theorem clkModeSettled_step {mode : BitVec 2} {st : AxilCdcRdState} {inp : AxilCdcRdIn}
    (hSet : ClkModeSettled mode st) (hMode : inp.clkmode = mode) :
    ClkModeSettled mode
      { sDom := rdSNext inp.ticks.tick_s_clk inp.clkmode inp.s st.sDom st.mDom,
        mDom := rdMNext inp.ticks.tick_m_clk inp.clkmode inp.m st.sDom st.mDom } := by
  rcases hSet with ⟨h1, h2, h3, h4⟩
  dsimp only [ClkModeSettled, rdSNext, rdMNext]
  rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
  rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
  simp [hs, hm, h1, h2, h3, h4, hMode]

/-- **Inductive preservation of `CdcRdInv` under arbitrary independent clock ticks
`(tick_s_clk, tick_m_clk) ∈ {0, 1}²` and all 4 `clkmode` settings (`00`, `01`, `10`, `11`).** -/
theorem cdcRdInv_step (mode : BitVec 2) (st : AxilCdcRdState) (inp : AxilCdcRdIn) (ph : RdPhase)
    (hInv : CdcRdInv mode st ph) (hOk : RdStepOk mode st inp) :
    CdcRdInv mode (stepCdcRd st inp).1 (nextRdPhase mode st inp ph) := by
  rcases hOk with ⟨hsRst, hmRst, hMode, hSlave⟩
  rcases hInv with ⟨hClk, hPh⟩
  rw [stepCdcRd_spec]
  have hClk' := clkModeSettled_step hClk hMode
  rcases hClk with ⟨hcm0, hcm1, hcs0, hcs1⟩
  refine ⟨hClk', ?_⟩
  cases ph with
  | idle rsp =>
    rcases hPh with ⟨hsSt, hsFl, hsArv, hSrsp, hmSt, hmFl, hmArv, hmRv, hSL, hML⟩
    have hSTap : syncTap mode st.mDom.s_flag_sync_reg_2 st.mDom.s_flag_sync_reg_1 0#1 = 0#1 :=
      syncLow_tap hSL
    have hMTap : syncTap mode st.sDom.m_flag_sync_reg_2 st.sDom.m_flag_sync_reg_1 0#1 = 0#1 :=
      syncLow_tap hML
    have hSL' := syncLow_step hSL
    have hML' := syncLow_step hML
    cases rsp with
    | none =>
      dsimp only [SRspMatches] at hSrsp
      rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
      rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
      rcases bv1_cases inp.s.s.ar.valid with hav | hav <;>
      simp [nextRdPhase, rdSNext, rdMNext, SRspMatches, hs, hm, hav, hsRst, hmRst,
            hcm1, hcs1, hsSt, hsFl, hsArv, hSrsp, hmSt, hmFl, hmArv, hmRv, hSTap, hMTap,
            hSL, hML, hSL', hML']
    | some p =>
      rcases p with ⟨d, r⟩
      rcases hSrsp with ⟨hsRv, hsRd, hsRr⟩
      rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
      rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
      rcases bv1_cases inp.s.s.rready with hrr | hrr <;>
      simp [nextRdPhase, rdSNext, rdMNext, SRspMatches, hs, hm, hrr, hsRst, hmRst,
            hcm1, hcs1, hsSt, hsFl, hsArv, hsRv, hsRd, hsRr, hmSt, hmFl, hmArv, hmRv,
            hSTap, hMTap, hSL, hML, hSL', hML']
  | captured a p =>
    rcases hPh with ⟨hsSt, hsFl, hsArv, hsAa, hsAp, hsRv, hmSt, hmFl, hmArv, hmRv, hSL, hML⟩
    have hSTap := syncLow_tap hSL
    have hMTap := syncLow_tap hML
    have hSL' := syncLow_step hSL
    have hML' := syncLow_step hML
    have hSR0 := syncLow_to_rising hSL
    have hSR1 := syncLow_to_rising hSL'
    rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
    rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
    simp [nextRdPhase, rdSNext, rdMNext, hs, hm, hsRst, hmRst, hcm1, hcs1,
          hsSt, hsFl, hsArv, hsAa, hsAp, hsRv, hmSt, hmFl, hmArv, hmRv, hSTap, hMTap,
          hSL, hML, hSL', hML', hSR0, hSR1]
  | reqProp a p =>
    rcases hPh with ⟨hsSt, hsFl, hsArv, hsAa, hsAp, hsRv, hmSt, hmFl, hmArv, hmRv, hSR, hML⟩
    have hMTap := syncLow_tap hML
    have hML' := syncLow_step hML
    rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
    rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
    cases hST : syncTap mode st.mDom.s_flag_sync_reg_2 st.mDom.s_flag_sync_reg_1 1#1 == 1#1 with
    | false =>
      have hST0 : syncTap mode st.mDom.s_flag_sync_reg_2 st.mDom.s_flag_sync_reg_1 1#1 = 0#1 := by
        rcases bv1_cases (syncTap mode st.mDom.s_flag_sync_reg_2 st.mDom.s_flag_sync_reg_1 1#1)
          with h0 | h1
        · exact h0
        · rw [h1] at hST; exact absurd hST (by decide)
      simp [nextRdPhase, rdSNext, rdMNext, hs, hm, hST0, hsRst, hmRst, hcm1, hcs1,
            hsSt, hsFl, hsArv, hsAa, hsAp, hsRv, hmSt, hmFl, hmArv, hmRv, hMTap,
            syncRising_step, hSR, hML, hML']
    | true =>
      have hST1 : syncTap mode st.mDom.s_flag_sync_reg_2 st.mDom.s_flag_sync_reg_1 1#1 = 1#1 :=
        eq_of_beq hST
      have hSH := syncRising_tap1_to_high hSR hST1
      simp [nextRdPhase, rdSNext, rdMNext, hs, hm, hST1, hsRst, hmRst, hcm1, hcs1,
            hsSt, hsFl, hsArv, hsAa, hsAp, hsRv, hmSt, hmFl, hmArv, hmRv, hMTap,
            hSH, hSR, hML, hML']
  | mArWait a p =>
    rcases hPh with ⟨hsSt, hsFl, hsArv, hsRv, hmSt, hmFl, hmArv, hmAa, hmAp, hmRv, hSH, hML⟩
    have hSTap := syncHigh_tap hSH
    have hMTap := syncLow_tap hML
    have hSH' := syncHigh_step hSH
    have hML' := syncLow_step hML
    rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
    rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
    rcases bv1_cases inp.m.m.arready with harr | harr
    all_goals try (
      have hmrv0 : inp.m.m.r.valid = 0#1 := hSlave hmArv harr
      simp [nextRdPhase, rdSNext, rdMNext, hs, hm, harr, hmrv0, hsRst, hmRst, hcm1, hcs1,
            hsSt, hsFl, hsArv, hsRv, hmSt, hmFl, hmArv, hmAa, hmAp, hmRv, hSTap, hMTap,
            hSH, hML, hSH', hML'])
    all_goals try (
      rcases bv1_cases inp.m.m.r.valid with hmrv | hmrv <;>
      simp [nextRdPhase, rdSNext, rdMNext, hs, hm, harr, hmrv, hsRst, hmRst, hcm1, hcs1,
            hsSt, hsFl, hsArv, hsRv, hmSt, hmFl, hmArv, hmAa, hmAp, hmRv, hSTap, hMTap,
            hSH, hML, hSH', hML'])
  | mRWait =>
    rcases hPh with ⟨hsSt, hsFl, hsArv, hsRv, hmSt, hmFl, hmArv, hmRv, hSH, hML⟩
    have hSTap := syncHigh_tap hSH
    have hMTap := syncLow_tap hML
    have hSH' := syncHigh_step hSH
    have hML' := syncLow_step hML
    rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
    rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
    rcases bv1_cases inp.m.m.r.valid with hmrv | hmrv <;>
    simp [nextRdPhase, rdSNext, rdMNext, hs, hm, hmrv, hsRst, hmRst, hcm1, hcs1,
          hsSt, hsFl, hsArv, hsRv, hmSt, hmFl, hmArv, hmRv, hSTap, hMTap,
          hSH, hML, hSH', hML']
  | mRGot d r =>
    rcases hPh with ⟨hsSt, hsFl, hsArv, hsRv, hmSt, hmFl, hmArv, hmRv, hmRd, hmRr, hSH, hML⟩
    have hSTap := syncHigh_tap hSH
    have hMTap := syncLow_tap hML
    have hSH' := syncHigh_step hSH
    have hML' := syncLow_step hML
    have hMR0 := syncLow_to_rising hML
    have hMR1 := syncLow_to_rising hML'
    rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
    rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
    simp [nextRdPhase, rdSNext, rdMNext, hs, hm, hsRst, hmRst, hcm1, hcs1,
          hsSt, hsFl, hsArv, hsRv, hmSt, hmFl, hmArv, hmRv, hmRd, hmRr, hSTap, hMTap,
          hSH, hML, hSH', hML', hMR0, hMR1]
  | rspProp d r =>
    rcases hPh with ⟨hsSt, hsFl, hsArv, hsRv, hmSt, hmFl, hmArv, hmRv, hmRd, hmRr, hSH, hMR⟩
    have hSTap := syncHigh_tap hSH
    have hSH' := syncHigh_step hSH
    have hSF0 := syncHigh_to_falling hSH
    have hSF1 := syncHigh_to_falling hSH'
    rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
    rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
    cases hMT : syncTap mode st.sDom.m_flag_sync_reg_2 st.sDom.m_flag_sync_reg_1 1#1 == 1#1 with
    | false =>
      have hMT0 : syncTap mode st.sDom.m_flag_sync_reg_2 st.sDom.m_flag_sync_reg_1 1#1 = 0#1 := by
        rcases bv1_cases (syncTap mode st.sDom.m_flag_sync_reg_2 st.sDom.m_flag_sync_reg_1 1#1)
          with h0 | h1
        · exact h0
        · rw [h1] at hMT; exact absurd hMT (by decide)
      simp [nextRdPhase, rdSNext, rdMNext, hs, hm, hMT0, hsRst, hmRst, hcm1, hcs1,
            hsSt, hsFl, hsArv, hsRv, hmSt, hmFl, hmArv, hmRv, hmRd, hmRr, hSTap,
            syncRising_step, hSH, hSH', hMR]
    | true =>
      have hMT1 : syncTap mode st.sDom.m_flag_sync_reg_2 st.sDom.m_flag_sync_reg_1 1#1 = 1#1 :=
        eq_of_beq hMT
      have hMH := syncRising_tap1_to_high hMR hMT1
      simp [nextRdPhase, rdSNext, rdMNext, SRspMatches, hs, hm, hMT1, hsRst, hmRst, hcm1, hcs1,
            hsSt, hsFl, hsArv, hsRv, hmSt, hmFl, hmArv, hmRv, hmRd, hmRr, hSTap,
            hMH, hSH, hSH', hSF0, hSF1, hMR]
  | reqClr rsp =>
    rcases hPh with ⟨hsSt, hsFl, hsArv, hSrsp, hmSt, hmFl, hmArv, hmRv, hSF, hMH⟩
    have hMTap := syncHigh_tap hMH
    have hMH' := syncHigh_step hMH
    have hMF0 := syncHigh_to_falling hMH
    have hMF1 := syncHigh_to_falling hMH'
    cases hST : syncTap mode st.mDom.s_flag_sync_reg_2 st.mDom.s_flag_sync_reg_1 0#1 == 0#1 with
    | false =>
      have hST1 : syncTap mode st.mDom.s_flag_sync_reg_2 st.mDom.s_flag_sync_reg_1 0#1 = 1#1 := by
        rcases bv1_cases (syncTap mode st.mDom.s_flag_sync_reg_2 st.mDom.s_flag_sync_reg_1 0#1)
          with h0 | h1
        · rw [h0] at hST; exact absurd hST (by decide)
        · exact h1
      cases rsp with
      | none =>
        dsimp only [SRspMatches] at hSrsp
        rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
        rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
        simp [nextRdPhase, rdSNext, rdMNext, SRspMatches, hs, hm, hST1, hsRst, hmRst,
              hcm1, hcs1, hsSt, hsFl, hsArv, hSrsp, hmSt, hmFl, hmArv, hmRv, hMTap,
              syncFalling_step, hSF, hMH, hMH']
      | some p =>
        rcases p with ⟨d, r⟩; rcases hSrsp with ⟨hsRv, hsRd, hsRr⟩
        rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
        rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
        rcases bv1_cases inp.s.s.rready with hrr | hrr <;>
        simp [nextRdPhase, rdSNext, rdMNext, SRspMatches, hs, hm, hrr, hST1, hsRst, hmRst,
              hcm1, hcs1, hsSt, hsFl, hsArv, hsRv, hsRd, hsRr, hmSt, hmFl, hmArv, hmRv, hMTap,
              syncFalling_step, hSF, hMH, hMH']
    | true =>
      have hST0 : syncTap mode st.mDom.s_flag_sync_reg_2 st.mDom.s_flag_sync_reg_1 0#1 = 0#1 :=
        eq_of_beq hST
      have hSL := syncFalling_tap0_to_low hSF hST0
      cases rsp with
      | none =>
        dsimp only [SRspMatches] at hSrsp
        rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
        rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
        simp [nextRdPhase, rdSNext, rdMNext, SRspMatches, hs, hm, hST0, hsRst, hmRst,
              hcm1, hcs1, hsSt, hsFl, hsArv, hSrsp, hmSt, hmFl, hmArv, hmRv, hMTap,
              hSL, hMH, hMH', hMF0, hMF1, hSF]
      | some p =>
        rcases p with ⟨d, r⟩; rcases hSrsp with ⟨hsRv, hsRd, hsRr⟩
        rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
        rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
        rcases bv1_cases inp.s.s.rready with hrr | hrr <;>
        simp [nextRdPhase, rdSNext, rdMNext, SRspMatches, hs, hm, hrr, hST0, hsRst, hmRst,
              hcm1, hcs1, hsSt, hsFl, hsArv, hsRv, hsRd, hsRr, hmSt, hmFl, hmArv, hmRv, hMTap,
              hSL, hMH, hMH', hMF0, hMF1, hSF]
  | rspClr rsp =>
    rcases hPh with ⟨hsSt, hsFl, hsArv, hSrsp, hmSt, hmFl, hmArv, hmRv, hSL, hMF⟩
    have hSTap := syncLow_tap hSL
    have hSL' := syncLow_step hSL
    cases hMT : syncTap mode st.sDom.m_flag_sync_reg_2 st.sDom.m_flag_sync_reg_1 0#1 == 0#1 with
    | false =>
      have hMT1 : syncTap mode st.sDom.m_flag_sync_reg_2 st.sDom.m_flag_sync_reg_1 0#1 = 1#1 := by
        rcases bv1_cases (syncTap mode st.sDom.m_flag_sync_reg_2 st.sDom.m_flag_sync_reg_1 0#1)
          with h0 | h1
        · rw [h0] at hMT; exact absurd hMT (by decide)
        · exact h1
      cases rsp with
      | none =>
        dsimp only [SRspMatches] at hSrsp
        rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
        rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
        simp [nextRdPhase, rdSNext, rdMNext, SRspMatches, hs, hm, hMT1, hsRst, hmRst,
              hcm1, hcs1, hsSt, hsFl, hsArv, hSrsp, hmSt, hmFl, hmArv, hmRv, hSTap,
              syncFalling_step, hSL, hSL', hMF]
      | some p =>
        rcases p with ⟨d, r⟩; rcases hSrsp with ⟨hsRv, hsRd, hsRr⟩
        rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
        rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
        rcases bv1_cases inp.s.s.rready with hrr | hrr <;>
        simp [nextRdPhase, rdSNext, rdMNext, SRspMatches, hs, hm, hrr, hMT1, hsRst, hmRst,
              hcm1, hcs1, hsSt, hsFl, hsArv, hsRv, hsRd, hsRr, hmSt, hmFl, hmArv, hmRv, hSTap,
              syncFalling_step, hSL, hSL', hMF]
    | true =>
      have hMT0 : syncTap mode st.sDom.m_flag_sync_reg_2 st.sDom.m_flag_sync_reg_1 0#1 = 0#1 :=
        eq_of_beq hMT
      have hML := syncFalling_tap0_to_low hMF hMT0
      cases rsp with
      | none =>
        dsimp only [SRspMatches] at hSrsp
        rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
        rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
        simp [nextRdPhase, rdSNext, rdMNext, SRspMatches, hs, hm, hMT0, hsRst, hmRst,
              hcm1, hcs1, hsSt, hsFl, hsArv, hSrsp, hmSt, hmFl, hmArv, hmRv, hSTap,
              hML, hSL, hSL', hMF]
      | some p =>
        rcases p with ⟨d, r⟩; rcases hSrsp with ⟨hsRv, hsRd, hsRr⟩
        rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
        rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
        rcases bv1_cases inp.s.s.rready with hrr | hrr <;>
        simp [nextRdPhase, rdSNext, rdMNext, SRspMatches, hs, hm, hrr, hMT0, hsRst, hmRst,
              hcm1, hcs1, hsSt, hsFl, hsArv, hsRv, hsRd, hsRr, hmSt, hmFl, hmArv, hmRv, hSTap,
              hML, hSL, hSL', hMF]

/-! ## 7. CDC Payload Stability (No Bit Sampled While It Can Change) (`<= std3`) -/

/-- **Request-payload CDC stability:** on ANY step from a reachable state (`CdcRdInv`), whenever
`m_clk` samples `s_axil_araddr_reg`/`s_axil_arprot_reg` (`m_state_reg = 0 ∧ sFlagTarget = 1`),
`s_axil_arvalid_reg = 1`, so the `s_clk` domain CANNOT modify `s_axil_araddr_reg` or
`s_axil_arprot_reg` on that cycle (even on a simultaneous `(tick_s_clk = 1, tick_m_clk = 1)` step),
and `m_clk` latches the exact source payload. -/
theorem cdcRd_req_payload_stable_on_sample
    (mode : BitVec 2) (st : AxilCdcRdState) (inp : AxilCdcRdIn) (ph : RdPhase)
    (hInv : CdcRdInv mode st ph) (hOk : RdStepOk mode st inp)
    (hTickM : inp.ticks.tick_m_clk = 1#1)
    (hSample : st.mDom.m_state_reg = 0#2 ∧
      syncTap st.mDom.s_clkmode_1 st.mDom.s_flag_sync_reg_2 st.mDom.s_flag_sync_reg_1
        st.sDom.s_flag_reg = 1#1) :
    (stepCdcRd st inp).1.sDom.s_axil_araddr_reg = st.sDom.s_axil_araddr_reg ∧
    (stepCdcRd st inp).1.sDom.s_axil_arprot_reg = st.sDom.s_axil_arprot_reg ∧
    (stepCdcRd st inp).1.mDom.m_axil_araddr_reg = st.sDom.s_axil_araddr_reg ∧
    (stepCdcRd st inp).1.mDom.m_axil_arprot_reg = st.sDom.s_axil_arprot_reg := by
  rcases hOk with ⟨hsRst, hmRst, _, _⟩
  rcases hInv with ⟨⟨_, _, _, hcs1⟩, hPh⟩
  rcases hSample with ⟨hmSt0, hTap1⟩
  have hsArv1 : st.sDom.s_axil_arvalid_reg = 1#1 := by
    cases ph with
    | idle rsp =>
      rcases hPh with ⟨_, hsFl, _, _, _, _, _, _, hSL, _⟩
      rw [hcs1, hsFl, syncLow_tap hSL] at hTap1; exact absurd hTap1 (by decide)
    | captured a p =>
      rcases hPh with ⟨_, hsFl, _, _, _, _, _, _, _, _, hSL, _⟩
      rw [hcs1, hsFl, syncLow_tap hSL] at hTap1; exact absurd hTap1 (by decide)
    | reqProp a p => exact hPh.2.2.1
    | mArWait a p => rw [hPh.2.2.2.2.1] at hmSt0; exact absurd hmSt0 (by decide)
    | mRWait => rw [hPh.2.2.2.2.1] at hmSt0; exact absurd hmSt0 (by decide)
    | mRGot d r => rw [hPh.2.2.2.2.1] at hmSt0; exact absurd hmSt0 (by decide)
    | rspProp d r => rw [hPh.2.2.2.2.1] at hmSt0; exact absurd hmSt0 (by decide)
    | reqClr rsp => rw [hPh.2.2.2.2.1] at hmSt0; exact absurd hmSt0 (by decide)
    | rspClr rsp => exact hPh.2.2.1
  rw [stepCdcRd_spec]
  dsimp only [rdSNext, rdMNext]
  rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
  simp [hs, hTickM, hsRst, hmRst, hsArv1, hmSt0, hTap1]

/-- **Response-payload CDC stability:** on ANY step from a reachable state (`CdcRdInv`), whenever
`s_clk` samples `m_axil_rdata_reg`/`m_axil_rresp_reg` (`s_state_reg = 1 ∧ mFlagTarget = 1`),
`m_axil_rvalid_reg = 1`, so the `m_clk` domain CANNOT modify `m_axil_rdata_reg` or
`m_axil_rresp_reg` on that cycle (even on a simultaneous `(tick_s_clk = 1, tick_m_clk = 1)` step),
and `s_clk` latches the exact destination response payload. -/
theorem cdcRd_rsp_payload_stable_on_sample
    (mode : BitVec 2) (st : AxilCdcRdState) (inp : AxilCdcRdIn) (ph : RdPhase)
    (hInv : CdcRdInv mode st ph) (hOk : RdStepOk mode st inp)
    (hTickS : inp.ticks.tick_s_clk = 1#1)
    (hSample : st.sDom.s_state_reg = 1#2 ∧
      syncTap st.sDom.m_clkmode_1 st.sDom.m_flag_sync_reg_2 st.sDom.m_flag_sync_reg_1
        st.mDom.m_flag_reg = 1#1) :
    (stepCdcRd st inp).1.mDom.m_axil_rdata_reg = st.mDom.m_axil_rdata_reg ∧
    (stepCdcRd st inp).1.mDom.m_axil_rresp_reg = st.mDom.m_axil_rresp_reg ∧
    (stepCdcRd st inp).1.sDom.s_axil_rdata_reg = st.mDom.m_axil_rdata_reg ∧
    (stepCdcRd st inp).1.sDom.s_axil_rresp_reg = st.mDom.m_axil_rresp_reg := by
  rcases hOk with ⟨hsRst, hmRst, _, _⟩
  rcases hInv with ⟨⟨_, hcm1, _, _⟩, hPh⟩
  rcases hSample with ⟨hsSt1, hTap1⟩
  have hmRv1 : st.mDom.m_axil_rvalid_reg = 1#1 := by
    cases ph with
    | idle rsp => rw [hPh.1] at hsSt1; exact absurd hsSt1 (by decide)
    | captured a p => rw [hPh.1] at hsSt1; exact absurd hsSt1 (by decide)
    | reqProp a p =>
      rcases hPh with ⟨_, _, _, _, _, _, _, hmFl, _, _, _, hML⟩
      rw [hcm1, hmFl, syncLow_tap hML] at hTap1; exact absurd hTap1 (by decide)
    | mArWait a p =>
      rcases hPh with ⟨_, _, _, _, _, hmFl, _, _, _, _, _, hML⟩
      rw [hcm1, hmFl, syncLow_tap hML] at hTap1; exact absurd hTap1 (by decide)
    | mRWait =>
      rcases hPh with ⟨_, _, _, _, _, hmFl, _, _, _, hML⟩
      rw [hcm1, hmFl, syncLow_tap hML] at hTap1; exact absurd hTap1 (by decide)
    | mRGot d r =>
      rcases hPh with ⟨_, _, _, _, _, hmFl, _, _, _, _, _, hML⟩
      rw [hcm1, hmFl, syncLow_tap hML] at hTap1; exact absurd hTap1 (by decide)
    | rspProp d r => exact hPh.2.2.2.2.2.2.2.1
    | reqClr rsp => rw [hPh.1] at hsSt1; exact absurd hsSt1 (by decide)
    | rspClr rsp => rw [hPh.1] at hsSt1; exact absurd hsSt1 (by decide)
  rw [stepCdcRd_spec]
  dsimp only [rdSNext, rdMNext]
  rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
  simp [hTickS, hm, hsRst, hmRst, hsSt1, hmRv1, hTap1]

/-! ## 8. Trace Safety (At-Most-Once & Exact Payload Preservation) & Liveness (`<= std3`) -/

/-- Source-side AR handshake event at a cycle: returns `some (addr, prot)` when accepted. -/
@[expose] def sArEvent (st : AxilCdcRdState) (inp : AxilCdcRdIn) :
    Option (BitVec 32 × BitVec 3) :=
  if inp.ticks.tick_s_clk == 1#1 && inp.s.s.ar.valid == 1#1 && (rdOut st).s.arready == 1#1 then
    some (inp.s.s.ar.addr, inp.s.s.ar.prot)
  else none

/-- Master-side AR delivery event at a cycle: returns `some (addr, prot)` when delivered. -/
@[expose] def mArEvent (st : AxilCdcRdState) (inp : AxilCdcRdIn) :
    Option (BitVec 32 × BitVec 3) :=
  let out := rdOut st
  if inp.ticks.tick_m_clk == 1#1 && out.m.ar.valid == 1#1 && inp.m.m.arready == 1#1 then
    some (out.m.ar.addr, out.m.ar.prot)
  else none

/-- Master-side R response capture event at a cycle: returns `some (data, resp)` when accepted. -/
@[expose] def mREvent (st : AxilCdcRdState) (inp : AxilCdcRdIn) :
    Option (BitVec 32 × BitVec 2) :=
  if inp.ticks.tick_m_clk == 1#1 && inp.m.m.r.valid == 1#1 && (rdOut st).m.rready == 1#1 then
    some (inp.m.m.r.data, inp.m.m.r.resp)
  else none

/-- Slave-side R response delivery event at a cycle: returns `some (data, resp)` when delivered. -/
@[expose] def sREvent (st : AxilCdcRdState) (inp : AxilCdcRdIn) :
    Option (BitVec 32 × BitVec 2) :=
  let out := rdOut st
  if inp.ticks.tick_s_clk == 1#1 && out.s.r.valid == 1#1 && inp.s.s.rready == 1#1 then
    some (out.s.r.data, out.s.r.resp)
  else none

/-- Append an optional event to a history list. -/
@[expose] def pushOpt {α : Type} (xs : List α) : Option α → List α
  | none => xs
  | some x => xs ++ [x]

/-- Pending undelivered request in-flight according to `RdPhase` (at most 1 element). -/
@[expose] def RdPhase.pendingReq : RdPhase → List (BitVec 32 × BitVec 3)
  | .captured a p => [(a, p)]
  | .reqProp  a p => [(a, p)]
  | .mArWait  a p => [(a, p)]
  | _ => []

/-- Pending undelivered response in-flight according to `RdPhase` (at most 1 element). -/
@[expose] def RdPhase.pendingRsp : RdPhase → List (BitVec 32 × BitVec 2)
  | .mRGot d r        => [(d, r)]
  | .rspProp d r      => [(d, r)]
  | .reqClr (some p)  => [p]
  | .rspClr (some p)  => [p]
  | .idle   (some p)  => [p]
  | _ => []

/-- Trace-level phase at cycle `n`. -/
@[expose] def rdPhaseAt (mode : BitVec 2) (s0 : AxilCdcRdState) (tr : Nat → AxilCdcRdIn)
    (ph0 : RdPhase) : Nat → RdPhase
  | 0 => ph0
  | n + 1 => nextRdPhase mode (cdcRdStateAt s0 tr n) (tr n) (rdPhaseAt mode s0 tr ph0 n)

/-- Cumulative history of an optional per-cycle event across cycles `0 .. n - 1`. -/
@[expose] def eventHist {α : Type} (ev : AxilCdcRdState → AxilCdcRdIn → Option α)
    (s0 : AxilCdcRdState) (tr : Nat → AxilCdcRdIn) : Nat → List α
  | 0 => []
  | n + 1 => pushOpt (eventHist ev s0 tr n) (ev (cdcRdStateAt s0 tr n) (tr n))

/-- Single-step request/response FIFO conservation lemma. -/
theorem cdcRd_step_events (mode : BitVec 2) (st : AxilCdcRdState) (inp : AxilCdcRdIn)
    (ph : RdPhase) (hInv : CdcRdInv mode st ph) (hOk : RdStepOk mode st inp)
    {reqAcc reqDel : List (BitVec 32 × BitVec 3)}
    {rspAcc rspDel : List (BitVec 32 × BitVec 2)}
    (hReq : reqAcc = reqDel ++ ph.pendingReq)
    (hRsp : rspAcc = rspDel ++ ph.pendingRsp) :
    let ph' := nextRdPhase mode st inp ph
    pushOpt reqAcc (sArEvent st inp) = pushOpt reqDel (mArEvent st inp) ++ ph'.pendingReq ∧
    pushOpt rspAcc (mREvent st inp) = pushOpt rspDel (sREvent st inp) ++ ph'.pendingRsp := by
  rcases hOk with ⟨_, _, _, hSlave⟩
  rcases hInv with ⟨_, hPh⟩
  subst hReq; subst hRsp
  cases ph with
  | idle rsp =>
    rcases hPh with ⟨_, _, hsArv, hSrsp, _, _, hmArv, hmRv, _, _⟩
    cases rsp with
    | none =>
      dsimp only [SRspMatches] at hSrsp
      rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
      rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
      rcases bv1_cases inp.s.s.ar.valid with hav | hav <;>
      simp [nextRdPhase, sArEvent, mArEvent, mREvent, sREvent, rdOut, pushOpt,
            RdPhase.pendingReq, RdPhase.pendingRsp, hs, hm, hav, hsArv, hSrsp, hmArv, hmRv]
    | some p =>
      rcases p with ⟨d, r⟩; rcases hSrsp with ⟨hsRv, hsRd, hsRr⟩
      rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
      rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
      rcases bv1_cases inp.s.s.rready with hrr | hrr <;>
      simp [nextRdPhase, sArEvent, mArEvent, mREvent, sREvent, rdOut, pushOpt,
            RdPhase.pendingReq, RdPhase.pendingRsp, hs, hm, hrr, hsArv, hsRv, hsRd, hsRr,
            hmArv, hmRv]
  | captured a p =>
    rcases hPh with ⟨_, _, hsArv, _, _, hsRv, _, _, hmArv, hmRv, _, _⟩
    rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
    rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
    simp [nextRdPhase, sArEvent, mArEvent, mREvent, sREvent, rdOut, pushOpt,
          RdPhase.pendingReq, RdPhase.pendingRsp, hs, hm, hsArv, hsRv, hmArv, hmRv]
  | reqProp a p =>
    rcases hPh with ⟨_, _, hsArv, _, _, hsRv, _, _, hmArv, hmRv, _, _⟩
    rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
    rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
    cases hST : syncTap mode st.mDom.s_flag_sync_reg_2 st.mDom.s_flag_sync_reg_1 1#1 == 1#1 <;>
    simp [nextRdPhase, sArEvent, mArEvent, mREvent, sREvent, rdOut, pushOpt,
          RdPhase.pendingReq, RdPhase.pendingRsp, hs, hm, hST, hsArv, hsRv, hmArv, hmRv]
  | mArWait a p =>
    rcases hPh with ⟨_, _, hsArv, hsRv, _, _, hmArv, hmAa, hmAp, hmRv, _, _⟩
    rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
    rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
    rcases bv1_cases inp.m.m.arready with harr | harr
    all_goals try (
      have hmrv0 : inp.m.m.r.valid = 0#1 := hSlave hmArv harr
      simp [nextRdPhase, sArEvent, mArEvent, mREvent, sREvent, rdOut, pushOpt,
            RdPhase.pendingReq, RdPhase.pendingRsp, hs, hm, harr, hmrv0, hsArv, hsRv,
            hmArv, hmAa, hmAp, hmRv])
    all_goals (
      rcases bv1_cases inp.m.m.r.valid with hmrv | hmrv <;>
      simp [nextRdPhase, sArEvent, mArEvent, mREvent, sREvent, rdOut, pushOpt,
            RdPhase.pendingReq, RdPhase.pendingRsp, hs, hm, harr, hmrv, hsArv, hsRv,
            hmArv, hmAa, hmAp, hmRv])
  | mRWait =>
    rcases hPh with ⟨_, _, hsArv, hsRv, _, _, hmArv, hmRv, _, _⟩
    rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
    rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
    rcases bv1_cases inp.m.m.r.valid with hmrv | hmrv <;>
    simp [nextRdPhase, sArEvent, mArEvent, mREvent, sREvent, rdOut, pushOpt,
          RdPhase.pendingReq, RdPhase.pendingRsp, hs, hm, hmrv, hsArv, hsRv, hmArv, hmRv]
  | mRGot d r =>
    rcases hPh with ⟨_, _, hsArv, hsRv, _, _, hmArv, hmRv, _, _, _, _⟩
    rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
    rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
    simp [nextRdPhase, sArEvent, mArEvent, mREvent, sREvent, rdOut, pushOpt,
          RdPhase.pendingReq, RdPhase.pendingRsp, hs, hm, hsArv, hsRv, hmArv, hmRv]
  | rspProp d r =>
    rcases hPh with ⟨_, _, hsArv, hsRv, _, _, hmArv, hmRv, _, _, _, _⟩
    rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
    rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
    cases hMT : syncTap mode st.sDom.m_flag_sync_reg_2 st.sDom.m_flag_sync_reg_1 1#1 == 1#1 <;>
    simp [nextRdPhase, sArEvent, mArEvent, mREvent, sREvent, rdOut, pushOpt,
          RdPhase.pendingReq, RdPhase.pendingRsp, hs, hm, hMT, hsArv, hsRv, hmArv, hmRv]
  | reqClr rsp =>
    rcases hPh with ⟨_, _, hsArv, hSrsp, _, _, hmArv, hmRv, _, _⟩
    cases rsp with
    | none =>
      dsimp only [SRspMatches] at hSrsp
      rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
      rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
      cases hST : syncTap mode st.mDom.s_flag_sync_reg_2 st.mDom.s_flag_sync_reg_1 0#1 == 0#1 <;>
      simp [nextRdPhase, sArEvent, mArEvent, mREvent, sREvent, rdOut, pushOpt,
            RdPhase.pendingReq, RdPhase.pendingRsp, hs, hm, hST, hsArv, hSrsp, hmArv, hmRv]
    | some p =>
      rcases p with ⟨d, r⟩; rcases hSrsp with ⟨hsRv, hsRd, hsRr⟩
      rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
      rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
      rcases bv1_cases inp.s.s.rready with hrr | hrr <;>
      cases hST : syncTap mode st.mDom.s_flag_sync_reg_2 st.mDom.s_flag_sync_reg_1 0#1 == 0#1 <;>
      simp [nextRdPhase, sArEvent, mArEvent, mREvent, sREvent, rdOut, pushOpt,
            RdPhase.pendingReq, RdPhase.pendingRsp, hs, hm, hrr, hST, hsArv, hsRv, hsRd, hsRr,
            hmArv, hmRv]
  | rspClr rsp =>
    rcases hPh with ⟨_, _, hsArv, hSrsp, _, _, hmArv, hmRv, _, _⟩
    cases rsp with
    | none =>
      dsimp only [SRspMatches] at hSrsp
      rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
      rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
      cases hMT : syncTap mode st.sDom.m_flag_sync_reg_2 st.sDom.m_flag_sync_reg_1 0#1 == 0#1 <;>
      simp [nextRdPhase, sArEvent, mArEvent, mREvent, sREvent, rdOut, pushOpt,
            RdPhase.pendingReq, RdPhase.pendingRsp, hs, hm, hMT, hsArv, hSrsp, hmArv, hmRv]
    | some p =>
      rcases p with ⟨d, r⟩; rcases hSrsp with ⟨hsRv, hsRd, hsRr⟩
      rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
      rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
      rcases bv1_cases inp.s.s.rready with hrr | hrr <;>
      cases hMT : syncTap mode st.sDom.m_flag_sync_reg_2 st.sDom.m_flag_sync_reg_1 0#1 == 0#1 <;>
      simp [nextRdPhase, sArEvent, mArEvent, mREvent, sREvent, rdOut, pushOpt,
            RdPhase.pendingReq, RdPhase.pendingRsp, hs, hm, hrr, hMT, hsArv, hsRv, hsRd, hsRr,
            hmArv, hmRv]

/-- **Trace-level safety for `axil_cdc_rd`:** along ANY compliant trace starting from quiescent
`CdcRdInv mode s0 (.idle none)`, at every cycle `n`:
1. `CdcRdInv` holds at cycle `n`,
2. Every request delivered on `m_ar` matches the exact FIFO prefix of requests accepted on `s_ar`
   with at most 1 request in flight (no drop, no duplication, no payload corruption),
3. Every response delivered on `s_r` matches the exact FIFO prefix of responses accepted on `m_r`
   with at most 1 response in flight (no drop, no duplication, no payload corruption). -/
theorem cdcRd_trace_safety (mode : BitVec 2) (s0 : AxilCdcRdState) (tr : Nat → AxilCdcRdIn)
    (hInit : CdcRdInv mode s0 (.idle none))
    (hOk : ∀ t, RdStepOk mode (cdcRdStateAt s0 tr t) (tr t)) (n : Nat) :
    let ph := rdPhaseAt mode s0 tr (.idle none) n
    CdcRdInv mode (cdcRdStateAt s0 tr n) ph ∧
    eventHist sArEvent s0 tr n = eventHist mArEvent s0 tr n ++ ph.pendingReq ∧
    eventHist mREvent s0 tr n = eventHist sREvent s0 tr n ++ ph.pendingRsp := by
  induction n with
  | zero => exact ⟨hInit, rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨hInvK, hReqK, hRspK⟩
    have hInv' := cdcRdInv_step mode _ _ _ hInvK (hOk k)
    have ⟨hReq', hRsp'⟩ := cdcRd_step_events mode _ _ _ hInvK (hOk k) hReqK hRspK
    exact ⟨hInv', hReq', hRsp'⟩

/-! ### Explicit Clocking & Handshake Fairness Assumptions for Eventual Delivery -/

/-- Clock fairness: both `s_clk` and `m_clk` continue ticking infinitely often. -/
@[expose] def RdClockFair (tr : Nat → AxilCdcRdIn) : Prop :=
  (∀ t, ∃ t' ≥ t, (tr t').ticks.tick_s_clk = 1#1) ∧
  (∀ t, ∃ t' ≥ t, (tr t').ticks.tick_m_clk = 1#1)

/-- Downstream master-side `arready` fairness: if `m_ar.valid` remains asserted from `t`,
eventually `m_clk` ticks with `m_arready = 1`. -/
@[expose] def RdMArReadyFair (s0 : AxilCdcRdState) (tr : Nat → AxilCdcRdIn) : Prop :=
  ∀ t, (∀ k ≥ t, (rdOut (cdcRdStateAt s0 tr k)).m.ar.valid = 1#1) →
    ∃ t' ≥ t, (tr t').ticks.tick_m_clk = 1#1 ∧ (tr t').m.m.arready = 1#1

/-- Upstream slave-side `rready` fairness: if `s_r.valid` remains asserted from `t`,
eventually `s_clk` ticks with `s_rready = 1`. -/
@[expose] def RdSRReadyFair (s0 : AxilCdcRdState) (tr : Nat → AxilCdcRdIn) : Prop :=
  ∀ t, (∀ k ≥ t, (rdOut (cdcRdStateAt s0 tr k)).s.r.valid = 1#1) →
    ∃ t' ≥ t, (tr t').ticks.tick_s_clk = 1#1 ∧ (tr t').s.s.rready = 1#1

private theorem first_hit_ge {P : Nat → Prop} [DecidablePred P]
    {t u : Nat} (hle : t ≤ u) (hu : P u) :
    ∃ t', t ≤ t' ∧ P t' ∧ ∀ k, t ≤ k → k < t' → ¬ P k := by
  induction hd : u - t generalizing t u with
  | zero =>
    have htu : t = u := by omega
    subst htu
    exact ⟨t, Nat.le_refl _, hu, fun k h1 h2 => by omega⟩
  | succ d ih =>
    by_cases ht : P t
    · exact ⟨t, Nat.le_refl _, ht, fun k h1 h2 => by omega⟩
    · have hle' : t + 1 ≤ u := by omega
      have hd' : u - (t + 1) = d := by omega
      obtain ⟨t', hge', hp', hmin'⟩ := ih hle' hu hd'
      refine ⟨t', by omega, hp', fun k hk1 hk2 => ?_⟩
      by_cases hkt : k = t
      · subst hkt; exact ht
      · exact hmin' k (by omega) hk2

private theorem rd_wait_sTick {tr : Nat → AxilCdcRdIn}
    (hFairS : ∀ t, ∃ t' ≥ t, (tr t').ticks.tick_s_clk = 1#1) (t : Nat) :
    ∃ t', t ≤ t' ∧ (tr t').ticks.tick_s_clk = 1#1 ∧
      ∀ k, t ≤ k → k < t' → (tr k).ticks.tick_s_clk = 0#1 := by
  obtain ⟨u, hu, htu⟩ := hFairS t
  obtain ⟨t', hle, hp, hmin⟩ := first_hit_ge (P := fun k => (tr k).ticks.tick_s_clk = 1#1) hu htu
  refine ⟨t', hle, hp, fun k h1 h2 => ?_⟩
  rcases bv1_cases (tr k).ticks.tick_s_clk with h0 | h1'
  · exact h0
  · exact absurd h1' (hmin k h1 h2)

private theorem rd_wait_mTick {tr : Nat → AxilCdcRdIn}
    (hFairM : ∀ t, ∃ t' ≥ t, (tr t').ticks.tick_m_clk = 1#1) (t : Nat) :
    ∃ t', t ≤ t' ∧ (tr t').ticks.tick_m_clk = 1#1 ∧
      ∀ k, t ≤ k → k < t' → (tr k).ticks.tick_m_clk = 0#1 := by
  obtain ⟨u, hu, htu⟩ := hFairM t
  obtain ⟨t', hle, hp, hmin⟩ := first_hit_ge (P := fun k => (tr k).ticks.tick_m_clk = 1#1) hu htu
  refine ⟨t', hle, hp, fun k h1 h2 => ?_⟩
  rcases bv1_cases (tr k).ticks.tick_m_clk with h0 | h1'
  · exact h0
  · exact absurd h1' (hmin k h1 h2)

private theorem rd_hold_captured {mode : BitVec 2} {s0 : AxilCdcRdState} {tr : Nat → AxilCdcRdIn}
    {a : BitVec 32} {p : BitVec 3} {t t' : Nat}
    (hPh : rdPhaseAt mode s0 tr (.idle none) t = .captured a p)
    (hle : t ≤ t')
    (hNoS : ∀ k, t ≤ k → k < t' → (tr k).ticks.tick_s_clk = 0#1) :
    rdPhaseAt mode s0 tr (.idle none) t' = .captured a p := by
  induction hd : t' - t generalizing t' with
  | zero =>
    have ht : t' = t := by omega
    subst ht
    exact hPh
  | succ d ih =>
    have hle' : t ≤ t' - 1 := by omega
    have hprev := ih hle' (fun k h1 h2 => hNoS k h1 (by omega)) (by omega)
    have h0 : (tr (t' - 1)).ticks.tick_s_clk = 0#1 := hNoS (t' - 1) hle' (by omega)
    have hEq : t' = (t' - 1) + 1 := by omega
    rw [hEq]; dsimp only [rdPhaseAt]
    rw [hprev]; simp [nextRdPhase, h0]

private theorem rd_reqProp_reach_mArWait {mode : BitVec 2} {s0 : AxilCdcRdState}
    {tr : Nat → AxilCdcRdIn} (hInit : CdcRdInv mode s0 (.idle none))
    (hOk : ∀ t, RdStepOk mode (cdcRdStateAt s0 tr t) (tr t))
    (hFairM : ∀ t, ∃ t' ≥ t, (tr t').ticks.tick_m_clk = 1#1)
    {a : BitVec 32} {p : BitVec 3} {t : Nat}
    (hPh : rdPhaseAt mode s0 tr (.idle none) t = .reqProp a p) :
    ∃ t' ≥ t, rdPhaseAt mode s0 tr (.idle none) t' = .mArWait a p := by
  -- Helper: from `reqProp` at `u`, one `m_clk` tick enters `mArWait` or advances sync stages.
  have step1 : ∀ u, rdPhaseAt mode s0 tr (.idle none) u = .reqProp a p →
      ∃ u' > u,
        rdPhaseAt mode s0 tr (.idle none) u' = .mArWait a p ∨
        (rdPhaseAt mode s0 tr (.idle none) u' = .reqProp a p ∧
         (cdcRdStateAt s0 tr u').mDom.s_flag_sync_reg_1 = 1#1 ∧
         ((cdcRdStateAt s0 tr u).mDom.s_flag_sync_reg_1 = 1#1 →
           (cdcRdStateAt s0 tr u').mDom.s_flag_sync_reg_2 = 1#1)) := by
    intro u hU
    obtain ⟨w, hle, hm1, hNoM⟩ := rd_wait_mTick hFairM u
    -- While tick_m = 0 on u .. w-1, phase stays reqProp and mDom stays unchanged!
    have hHold : ∀ v, u ≤ v → v ≤ w →
        rdPhaseAt mode s0 tr (.idle none) v = .reqProp a p ∧
        (cdcRdStateAt s0 tr v).mDom = (cdcRdStateAt s0 tr u).mDom := by
      intro v h1 h2
      induction hd : v - u generalizing v with
      | zero =>
        have hv : v = u := by omega
        subst hv
        exact ⟨hU, rfl⟩
      | succ d ih =>
        have hle' : u ≤ v - 1 := by omega
        have ⟨hP, hM⟩ := ih (v - 1) hle' (by omega) (by omega)
        have h0 := hNoM (v - 1) hle' (by omega)
        have hEq : v = (v - 1) + 1 := by omega
        rw [hEq]
        refine ⟨?_, ?_⟩
        · dsimp only [rdPhaseAt]; rw [hP]; simp [nextRdPhase, h0]
        · dsimp only [cdcRdStateAt]; rw [stepCdcRd_spec]
          have hOkv := (hOk (v - 1)).2.1
          dsimp only [rdMNext]; simp [h0, hOkv]; exact hM
    have ⟨hPw, hMw⟩ := hHold w hle (Nat.le_refl w)
    have hInvW := (cdcRd_trace_safety mode s0 tr hInit hOk w).1
    rw [hPw] at hInvW
    have hsFl1 : (cdcRdStateAt s0 tr w).sDom.s_flag_reg = 1#1 := hInvW.2.2.1
    have hcs1 : (cdcRdStateAt s0 tr w).mDom.s_clkmode_1 = mode := hInvW.1.2.2.2
    have hmRst : (tr w).m.m_rst = 0#1 := (hOk w).2.1
    refine ⟨w + 1, by omega, ?_⟩
    cases hTap : syncTap mode (cdcRdStateAt s0 tr w).mDom.s_flag_sync_reg_2
        (cdcRdStateAt s0 tr w).mDom.s_flag_sync_reg_1 1#1 == 1#1 with
    | true =>
      left
      dsimp only [rdPhaseAt]; rw [hPw]; simp [nextRdPhase, hm1, hTap]
    | false =>
      right
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [rdPhaseAt]; rw [hPw]; simp [nextRdPhase, hm1, hTap]
      · dsimp only [cdcRdStateAt]; rw [stepCdcRd_spec]; dsimp only [rdMNext]; simp [hm1, hsFl1]
      · intro hs1
        dsimp only [cdcRdStateAt]; rw [stepCdcRd_spec]; dsimp only [rdMNext]
        simp [hm1, hMw, hs1]
  -- At most 3 `m_clk` ticks suffice in all 4 modes!
  obtain ⟨t1, ht1, h1⟩ := step1 t hPh
  rcases h1 with hDone | ⟨hP1, hs1_1, _⟩
  · exact ⟨t1, by omega, hDone⟩
  obtain ⟨t2, ht2, h2⟩ := step1 t1 hP1
  rcases h2 with hDone | ⟨hP2, hs1_2, hs2_2⟩
  · exact ⟨t2, by omega, hDone⟩
  have hs2 := hs2_2 hs1_1
  obtain ⟨w, hle, hm1, hNoM⟩ := rd_wait_mTick hFairM t2
  have hHold3 : ∀ v, t2 ≤ v → v ≤ w →
      rdPhaseAt mode s0 tr (.idle none) v = .reqProp a p ∧
      (cdcRdStateAt s0 tr v).mDom = (cdcRdStateAt s0 tr t2).mDom := by
    intro v h1 h2
    induction hd : v - t2 generalizing v with
    | zero =>
      have hv : v = t2 := by omega
      subst hv
      exact ⟨hP2, rfl⟩
    | succ d ih =>
      have hle' : t2 ≤ v - 1 := by omega
      have ⟨hP, hM⟩ := ih (v - 1) hle' (by omega) (by omega)
      have h0 := hNoM (v - 1) hle' (by omega)
      have hEq : v = (v - 1) + 1 := by omega
      rw [hEq]
      refine ⟨?_, ?_⟩
      · dsimp only [rdPhaseAt]; rw [hP]; simp [nextRdPhase, h0]
      · dsimp only [cdcRdStateAt]; rw [stepCdcRd_spec]
        have hOkv := (hOk (v - 1)).2.1
        dsimp only [rdMNext]; simp [h0, hOkv]; exact hM
  have ⟨hPw, hMw⟩ := hHold3 w hle (Nat.le_refl w)
  have hTapAll : syncTap mode (cdcRdStateAt s0 tr w).mDom.s_flag_sync_reg_2
      (cdcRdStateAt s0 tr w).mDom.s_flag_sync_reg_1 1#1 = 1#1 := by
    rw [hMw, hs1_2, hs2]
    dsimp only [syncTap]
    by_cases h0 : mode = 0#2
    · simp [h0]
    · by_cases h3 : mode = 3#2 <;> simp [h0, h3]
  refine ⟨w + 1, by omega, ?_⟩
  dsimp only [rdPhaseAt]; rw [hPw]; simp [nextRdPhase, hm1, hTapAll]

private theorem rd_rspProp_reach_reqClr {mode : BitVec 2} {s0 : AxilCdcRdState}
    {tr : Nat → AxilCdcRdIn} (hInit : CdcRdInv mode s0 (.idle none))
    (hOk : ∀ t, RdStepOk mode (cdcRdStateAt s0 tr t) (tr t))
    (hFairS : ∀ t, ∃ t' ≥ t, (tr t').ticks.tick_s_clk = 1#1)
    {d : BitVec 32} {r : BitVec 2} {t : Nat}
    (hPh : rdPhaseAt mode s0 tr (.idle none) t = .rspProp d r) :
    ∃ t' ≥ t, rdPhaseAt mode s0 tr (.idle none) t' = .reqClr (some (d, r)) ∧
      ∀ k, t ≤ k → k < t' → rdPhaseAt mode s0 tr (.idle none) k = .rspProp d r := by
  have step1 : ∀ u, rdPhaseAt mode s0 tr (.idle none) u = .rspProp d r →
      ∃ u' > u,
        (∀ k, u ≤ k → k < u' → rdPhaseAt mode s0 tr (.idle none) k = .rspProp d r) ∧
        (rdPhaseAt mode s0 tr (.idle none) u' = .reqClr (some (d, r)) ∨
         (rdPhaseAt mode s0 tr (.idle none) u' = .rspProp d r ∧
          (cdcRdStateAt s0 tr u').sDom.m_flag_sync_reg_1 = 1#1 ∧
          ((cdcRdStateAt s0 tr u).sDom.m_flag_sync_reg_1 = 1#1 →
            (cdcRdStateAt s0 tr u').sDom.m_flag_sync_reg_2 = 1#1))) := by
    intro u hU
    obtain ⟨w, hle, hs1, hNoS⟩ := rd_wait_sTick hFairS u
    have hHold : ∀ v, u ≤ v → v ≤ w →
        rdPhaseAt mode s0 tr (.idle none) v = .rspProp d r ∧
        (cdcRdStateAt s0 tr v).sDom = (cdcRdStateAt s0 tr u).sDom := by
      intro v h1 h2
      induction hd : v - u generalizing v with
      | zero =>
        have hv : v = u := by omega
        subst hv
        exact ⟨hU, rfl⟩
      | succ d' ih =>
        have hle' : u ≤ v - 1 := by omega
        have ⟨hP, hS⟩ := ih (v - 1) hle' (by omega) (by omega)
        have h0 := hNoS (v - 1) hle' (by omega)
        have hEq : v = (v - 1) + 1 := by omega
        rw [hEq]
        refine ⟨?_, ?_⟩
        · dsimp only [rdPhaseAt]; rw [hP]; simp [nextRdPhase, h0]
        · dsimp only [cdcRdStateAt]; rw [stepCdcRd_spec]
          have hOkv := (hOk (v - 1)).1
          dsimp only [rdSNext]; simp [h0, hOkv]; exact hS
    have ⟨hPw, hSw⟩ := hHold w hle (Nat.le_refl w)
    have hInvW := (cdcRd_trace_safety mode s0 tr hInit hOk w).1
    rw [hPw] at hInvW
    have hmFl1 : (cdcRdStateAt s0 tr w).mDom.m_flag_reg = 1#1 := hInvW.2.2.2.2.2.2.1
    refine ⟨w + 1, by omega, fun k hk1 hk2 => (hHold k hk1 (by omega)).1, ?_⟩
    cases hTap : syncTap mode (cdcRdStateAt s0 tr w).sDom.m_flag_sync_reg_2
        (cdcRdStateAt s0 tr w).sDom.m_flag_sync_reg_1 1#1 == 1#1 with
    | true =>
      left
      dsimp only [rdPhaseAt]; rw [hPw]; simp [nextRdPhase, hs1, hTap]
    | false =>
      right
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [rdPhaseAt]; rw [hPw]; simp [nextRdPhase, hs1, hTap]
      · dsimp only [cdcRdStateAt]; rw [stepCdcRd_spec]; dsimp only [rdSNext]; simp [hs1, hmFl1]
      · intro hm1
        dsimp only [cdcRdStateAt]; rw [stepCdcRd_spec]; dsimp only [rdSNext]
        simp [hs1, hSw, hm1]
  obtain ⟨t1, ht1, hStay1, h1⟩ := step1 t hPh
  rcases h1 with hDone | ⟨hP1, hm1_1, _⟩
  · exact ⟨t1, by omega, hDone, hStay1⟩
  obtain ⟨t2, ht2, hStay2, h2⟩ := step1 t1 hP1
  rcases h2 with hDone | ⟨hP2, hm1_2, hm2_2⟩
  · refine ⟨t2, by omega, hDone, fun k hk1 hk2 => ?_⟩
    by_cases hlt : k < t1
    · exact hStay1 k hk1 hlt
    · exact hStay2 k (by omega) hk2
  have hm2 := hm2_2 hm1_1
  obtain ⟨w, hle, hs1, hNoS⟩ := rd_wait_sTick hFairS t2
  have hHold3 : ∀ v, t2 ≤ v → v ≤ w →
      rdPhaseAt mode s0 tr (.idle none) v = .rspProp d r ∧
      (cdcRdStateAt s0 tr v).sDom = (cdcRdStateAt s0 tr t2).sDom := by
    intro v h1 h2
    induction hd : v - t2 generalizing v with
    | zero =>
      have hv : v = t2 := by omega
      subst hv
      exact ⟨hP2, rfl⟩
    | succ d' ih =>
      have hle' : t2 ≤ v - 1 := by omega
      have ⟨hP, hS⟩ := ih (v - 1) hle' (by omega) (by omega)
      have h0 := hNoS (v - 1) hle' (by omega)
      have hEq : v = (v - 1) + 1 := by omega
      rw [hEq]
      refine ⟨?_, ?_⟩
      · dsimp only [rdPhaseAt]; rw [hP]; simp [nextRdPhase, h0]
      · dsimp only [cdcRdStateAt]; rw [stepCdcRd_spec]
        have hOkv := (hOk (v - 1)).1
        dsimp only [rdSNext]; simp [h0, hOkv]; exact hS
  have ⟨hPw, hSw⟩ := hHold3 w hle (Nat.le_refl w)
  have hTapAll : syncTap mode (cdcRdStateAt s0 tr w).sDom.m_flag_sync_reg_2
      (cdcRdStateAt s0 tr w).sDom.m_flag_sync_reg_1 1#1 = 1#1 := by
    rw [hSw, hm1_2, hm2]
    dsimp only [syncTap]
    by_cases h0 : mode = 0#2
    · simp [h0]
    · by_cases h3 : mode = 3#2 <;> simp [h0, h3]
  refine ⟨w + 1, by omega, ?_, fun k hk1 hk2 => ?_⟩
  · dsimp only [rdPhaseAt]; rw [hPw]; simp [nextRdPhase, hs1, hTapAll]
  · by_cases hlt1 : k < t1
    · exact hStay1 k hk1 hlt1
    · by_cases hlt2 : k < t2
      · exact hStay2 k (by omega) hlt2
      · exact (hHold3 k (by omega) (by omega)).1

private theorem rd_reqProp_stays_in_flight {mode : BitVec 2} {s0 : AxilCdcRdState}
    {tr : Nat → AxilCdcRdIn} {a : BitVec 32} {p : BitVec 3} {u v : Nat}
    (hU : rdPhaseAt mode s0 tr (.idle none) u = .reqProp a p)
    (hFirst : ∀ k, u ≤ k → k < v → rdPhaseAt mode s0 tr (.idle none) k ≠ .mArWait a p) :
    ∀ k, u ≤ k → k < v → rdPhaseAt mode s0 tr (.idle none) k = .reqProp a p := by
  intro k hk1 hk2
  induction hd : k - u generalizing k with
  | zero =>
    have hk : k = u := by omega
    subst hk
    exact hU
  | succ d ih =>
    have hprev := ih (k - 1) (by omega) (by omega) (by omega)
    have hEq : k = (k - 1) + 1 := by omega
    rw [hEq]; dsimp only [rdPhaseAt]; rw [hprev]
    dsimp only [nextRdPhase]
    split
    · next htr =>
      exfalso
      apply hFirst k hk1 hk2
      rw [hEq]; dsimp only [rdPhaseAt]; rw [hprev]; dsimp only [nextRdPhase]; simp [htr]
    · rfl

private theorem eventHist_eq_of_none {α : Type}
    (ev : AxilCdcRdState → AxilCdcRdIn → Option α)
    (s0 : AxilCdcRdState) (tr : Nat → AxilCdcRdIn) (u v : Nat) (hle : u ≤ v)
    (hNone : ∀ k, u ≤ k → k < v → ev (cdcRdStateAt s0 tr k) (tr k) = none) :
    eventHist ev s0 tr v = eventHist ev s0 tr u := by
  induction hd : v - u generalizing v with
  | zero =>
    have hv : v = u := by omega
    subst hv
    rfl
  | succ d ih =>
    have hprev := ih (v - 1) (by omega) (fun k h1 h2 => hNone k h1 (by omega)) (by omega)
    have hEq : v = (v - 1) + 1 := by omega
    rw [hEq]; dsimp only [eventHist]
    rw [hNone (v - 1) (by omega) (by omega), pushOpt, hprev]

/-- **Exactly-once request delivery with identical payload (liveness + safety):**
if `s_ar` accepts request `(a, p)` at cycle `t0` along a compliant trace satisfying `RdClockFair`
and `RdMArReadyFair`, then there exists a cycle `t1 > t0` at which `m_ar` delivers `(a, p)`, and
across cycles `0 .. t1`, `m_ar` has delivered the exact same request sequence accepted through
`t0` (so `(a, p)` is delivered **at least once and at most once = exactly once**). -/
theorem cdcRd_req_eventually_delivered (mode : BitVec 2) (s0 : AxilCdcRdState)
    (tr : Nat → AxilCdcRdIn)
    (hInit : CdcRdInv mode s0 (.idle none))
    (hOk : ∀ t, RdStepOk mode (cdcRdStateAt s0 tr t) (tr t))
    (hClk : RdClockFair tr)
    (hArRdy : RdMArReadyFair s0 tr)
    {t0 : Nat} {a : BitVec 32} {p : BitVec 3}
    (hAcc : sArEvent (cdcRdStateAt s0 tr t0) (tr t0) = some (a, p)) :
    ∃ t1 > t0,
      mArEvent (cdcRdStateAt s0 tr t1) (tr t1) = some (a, p) ∧
      eventHist mArEvent s0 tr (t1 + 1) = eventHist sArEvent s0 tr (t0 + 1) := by
  have hSafe0 := cdcRd_trace_safety mode s0 tr hInit hOk t0
  have hCap : rdPhaseAt mode s0 tr (.idle none) (t0 + 1) = .captured a p := by
    dsimp only [sArEvent] at hAcc
    split at hAcc
    · next hCond =>
      injection hAcc with hPair
      have ha : (tr t0).s.s.ar.addr = a := congrArg Prod.fst hPair
      have hp : (tr t0).s.s.ar.prot = p := congrArg Prod.snd hPair
      simp only [Bool.and_eq_true, beq_iff_eq] at hCond
      rcases hCond with ⟨⟨hs1, hav1⟩, hrdy1⟩
      have hInv0 := hSafe0.1
      dsimp only [rdPhaseAt]
      cases hP0 : rdPhaseAt mode s0 tr (.idle none) t0 with
      | idle rsp =>
        cases rsp with
        | none => simp [nextRdPhase, hs1, hav1, ha, hp]
        | some q =>
          rw [hP0] at hInv0
          have hsr := hInv0.2.2.2.2.1.1
          dsimp only [rdOut] at hrdy1; rw [hsr] at hrdy1; simp at hrdy1
      | captured _ _ =>
        rw [hP0] at hInv0; have h1 := hInv0.2.2.2.1
        dsimp only [rdOut] at hrdy1; rw [h1] at hrdy1; simp at hrdy1
      | reqProp _ _ =>
        rw [hP0] at hInv0; have h1 := hInv0.2.2.2.1
        dsimp only [rdOut] at hrdy1; rw [h1] at hrdy1; simp at hrdy1
      | mArWait _ _ =>
        rw [hP0] at hInv0; have h1 := hInv0.2.2.2.1
        dsimp only [rdOut] at hrdy1; rw [h1] at hrdy1; simp at hrdy1
      | mRWait =>
        rw [hP0] at hInv0; have h1 := hInv0.2.2.2.1
        dsimp only [rdOut] at hrdy1; rw [h1] at hrdy1; simp at hrdy1
      | mRGot _ _ =>
        rw [hP0] at hInv0; have h1 := hInv0.2.2.2.1
        dsimp only [rdOut] at hrdy1; rw [h1] at hrdy1; simp at hrdy1
      | rspProp _ _ =>
        rw [hP0] at hInv0; have h1 := hInv0.2.2.2.1
        dsimp only [rdOut] at hrdy1; rw [h1] at hrdy1; simp at hrdy1
      | reqClr _ =>
        rw [hP0] at hInv0; have h1 := hInv0.2.2.2.1
        dsimp only [rdOut] at hrdy1; rw [h1] at hrdy1; simp at hrdy1
      | rspClr _ =>
        rw [hP0] at hInv0; have h1 := hInv0.2.2.2.1
        dsimp only [rdOut] at hrdy1; rw [h1] at hrdy1; simp at hrdy1
    · cases hAcc
  obtain ⟨ts, htsGe, hts1, htsNo⟩ := rd_wait_sTick hClk.1 (t0 + 1)
  have hCapTs := rd_hold_captured hCap htsGe htsNo
  have hReqProp : rdPhaseAt mode s0 tr (.idle none) (ts + 1) = .reqProp a p := by
    dsimp only [rdPhaseAt]; rw [hCapTs]; simp [nextRdPhase, hts1]
  obtain ⟨tmRaw, htmRawGe, hMArRaw⟩ := rd_reqProp_reach_mArWait hInit hOk hClk.2 hReqProp
  obtain ⟨tm, htmGe, hMAr, hFirstMAr⟩ :=
    first_hit_ge (P := fun k => rdPhaseAt mode s0 tr (.idle none) k = .mArWait a p) htmRawGe hMArRaw
  have hReqPropStay := rd_reqProp_stays_in_flight hReqProp hFirstMAr
  have hHoldMAr : ∀ u, tm ≤ u →
      (∀ k, tm ≤ k → k < u → ¬ ((tr k).ticks.tick_m_clk = 1#1 ∧ (tr k).m.m.arready = 1#1)) →
      rdPhaseAt mode s0 tr (.idle none) u = .mArWait a p := by
    intro u hle hNoF
    induction hd : u - tm generalizing u with
    | zero =>
      have hu : u = tm := by omega
      subst hu
      exact hMAr
    | succ d ih =>
      have hprev := ih (u - 1) (by omega) (fun k h1 h2 => hNoF k h1 (by omega)) (by omega)
      have hNotF := hNoF (u - 1) (by omega) (by omega)
      have hEq : u = (u - 1) + 1 := by omega
      rw [hEq]; dsimp only [rdPhaseAt]; rw [hprev]; dsimp only [nextRdPhase]
      split
      · next hCond =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hCond
        exact absurd hCond hNotF
      · rfl
  have hFireEx : ∃ u ≥ tm, (tr u).ticks.tick_m_clk = 1#1 ∧ (tr u).m.m.arready = 1#1 := by
    exact Classical.byContradiction fun hNo => by
      have hAllValid : ∀ k ≥ tm, (rdOut (cdcRdStateAt s0 tr k)).m.ar.valid = 1#1 := by
        intro k hk
        have hPk := hHoldMAr k hk (fun j hj _ hf => hNo ⟨j, hj, hf⟩)
        have hInvK := (cdcRd_trace_safety mode s0 tr hInit hOk k).1
        rw [hPk] at hInvK
        exact hInvK.2.2.2.2.2.2.2.1
      exact hNo (hArRdy tm hAllValid)
  obtain ⟨u, huGe, huFire⟩ := hFireEx
  obtain ⟨t1, ht1Ge, ht1Fire, hFirstFire⟩ :=
    first_hit_ge (P := fun k => (tr k).ticks.tick_m_clk = 1#1 ∧ (tr k).m.m.arready = 1#1)
      huGe huFire
  have hMArT1 := hHoldMAr t1 ht1Ge hFirstFire
  have hInvT1 := (cdcRd_trace_safety mode s0 tr hInit hOk t1).1
  rw [hMArT1] at hInvT1
  have hDeliver : mArEvent (cdcRdStateAt s0 tr t1) (tr t1) = some (a, p) := by
    rcases hInvT1 with ⟨_, _, _, _, _, _, _, hmArv, hmAa, hmAp, _, _, _⟩
    dsimp only [mArEvent, rdOut]
    simp [ht1Fire.1, ht1Fire.2, hmArv, hmAa, hmAp]
  have hNoNewAcc : ∀ k, t0 + 1 ≤ k → k < t1 + 1 →
      sArEvent (cdcRdStateAt s0 tr k) (tr k) = none := by
    intro k hk1 hk2
    have hInvK := (cdcRd_trace_safety mode s0 tr hInit hOk k).1
    have hsArv1 : (cdcRdStateAt s0 tr k).sDom.s_axil_arvalid_reg = 1#1 := by
      by_cases h1 : k ≤ ts
      · have hPk := rd_hold_captured hCap hk1 (fun j hj1 hj2 => htsNo j hj1 (by omega))
        rw [hPk] at hInvK; exact hInvK.2.2.2.1
      · by_cases h2 : k < tm
        · have hPk := hReqPropStay k (by omega) h2
          rw [hPk] at hInvK; exact hInvK.2.2.2.1
        · have hPk := hHoldMAr k (by omega) (fun j hj1 hj2 => hFirstFire j hj1 (by omega))
          rw [hPk] at hInvK; exact hInvK.2.2.2.1
    dsimp only [sArEvent, rdOut]; simp [hsArv1]
  have hAccEq := eventHist_eq_of_none sArEvent s0 tr (t0 + 1) (t1 + 1) (by omega) hNoNewAcc
  have hSafeNext := (cdcRd_trace_safety mode s0 tr hInit hOk (t1 + 1)).2.1
  have hPendEmpty : (rdPhaseAt mode s0 tr (.idle none) (t1 + 1)).pendingReq = [] := by
    dsimp only [rdPhaseAt]; rw [hMArT1]; dsimp only [nextRdPhase]
    simp [ht1Fire.1, ht1Fire.2]
    rcases bv1_cases (tr t1).m.m.r.valid with h | h <;> simp [h, RdPhase.pendingReq]
  rw [hPendEmpty, List.append_nil, hAccEq] at hSafeNext
  exact ⟨t1, by omega, hDeliver, hSafeNext.symm⟩

/-- **Exactly-once response delivery with identical payload (liveness + safety):**
if `m_r` accepts response `(d, r)` at cycle `t2` along a compliant trace satisfying `RdClockFair`
and `RdSRReadyFair`, then there exists a cycle `t3 > t2` at which `s_r` delivers `(d, r)`, and
across cycles `0 .. t3`, `s_r` has delivered the exact same response sequence accepted through
`t2` (so `(d, r)` is delivered **at least once and at most once = exactly once**). -/
theorem cdcRd_rsp_eventually_delivered (mode : BitVec 2) (s0 : AxilCdcRdState)
    (tr : Nat → AxilCdcRdIn)
    (hInit : CdcRdInv mode s0 (.idle none))
    (hOk : ∀ t, RdStepOk mode (cdcRdStateAt s0 tr t) (tr t))
    (hClk : RdClockFair tr)
    (hRRdy : RdSRReadyFair s0 tr)
    {t2 : Nat} {d : BitVec 32} {r : BitVec 2}
    (hAcc : mREvent (cdcRdStateAt s0 tr t2) (tr t2) = some (d, r)) :
    ∃ t3 > t2,
      sREvent (cdcRdStateAt s0 tr t3) (tr t3) = some (d, r) ∧
      eventHist sREvent s0 tr (t3 + 1) = eventHist mREvent s0 tr (t2 + 1) := by
  have hSafe2 := cdcRd_trace_safety mode s0 tr hInit hOk t2
  have hGot : rdPhaseAt mode s0 tr (.idle none) (t2 + 1) = .mRGot d r := by
    dsimp only [mREvent] at hAcc
    split at hAcc
    · next hCond =>
      injection hAcc with hPair
      have hd : (tr t2).m.m.r.data = d := congrArg Prod.fst hPair
      have hr : (tr t2).m.m.r.resp = r := congrArg Prod.snd hPair
      simp only [Bool.and_eq_true, beq_iff_eq] at hCond
      rcases hCond with ⟨⟨hm1, hrv1⟩, hrr1⟩
      have hInv2 := hSafe2.1
      have hSlave2 := (hOk t2).2.2.2
      dsimp only [rdPhaseAt]
      cases hP2 : rdPhaseAt mode s0 tr (.idle none) t2 with
      | mArWait a p =>
        rw [hP2] at hInv2
        have hmArv1 : (cdcRdStateAt s0 tr t2).mDom.m_axil_arvalid_reg = 1#1 :=
          hInv2.2.2.2.2.2.2.2.1
        have harr1 : (tr t2).m.m.arready = 1#1 := by
          rcases bv1_cases (tr t2).m.m.arready with h0 | h1
          · have := hSlave2 hmArv1 h0; rw [hrv1] at this; exact absurd this (by decide)
          · exact h1
        simp [nextRdPhase, hm1, harr1, hrv1, hd, hr]
      | mRWait => simp [nextRdPhase, hm1, hrv1, hd, hr]
      | idle _ =>
        rw [hP2] at hInv2
        rcases hInv2.2 with ⟨_, _, _, _, _, _, _, hmRv, _, _⟩
        dsimp only [rdOut] at hrr1; rw [hmRv] at hrr1; simp at hrr1
      | captured _ _ =>
        rw [hP2] at hInv2
        rcases hInv2.2 with ⟨_, _, _, _, _, _, _, _, _, hmRv, _, _⟩
        dsimp only [rdOut] at hrr1; rw [hmRv] at hrr1; simp at hrr1
      | reqProp _ _ =>
        rw [hP2] at hInv2
        rcases hInv2.2 with ⟨_, _, _, _, _, _, _, _, _, hmRv, _, _⟩
        dsimp only [rdOut] at hrr1; rw [hmRv] at hrr1; simp at hrr1
      | mRGot _ _ =>
        rw [hP2] at hInv2
        rcases hInv2.2 with ⟨_, _, _, _, _, _, _, hmRv, _, _, _, _⟩
        dsimp only [rdOut] at hrr1; rw [hmRv] at hrr1; simp at hrr1
      | rspProp _ _ =>
        rw [hP2] at hInv2
        rcases hInv2.2 with ⟨_, _, _, _, _, _, _, hmRv, _, _, _, _⟩
        dsimp only [rdOut] at hrr1; rw [hmRv] at hrr1; simp at hrr1
      | reqClr _ =>
        rw [hP2] at hInv2
        rcases hInv2.2 with ⟨_, _, _, _, _, _, _, hmRv, _, _⟩
        dsimp only [rdOut] at hrr1; rw [hmRv] at hrr1; simp at hrr1
      | rspClr _ =>
        rw [hP2] at hInv2
        rcases hInv2.2 with ⟨_, _, _, _, _, _, _, hmRv, _, _⟩
        dsimp only [rdOut] at hrr1; rw [hmRv] at hrr1; simp at hrr1
    · cases hAcc
  -- Next `m_clk` tick moves `.mRGot d r → .rspProp d r`
  obtain ⟨tm, htmGe, htm1, htmNo⟩ := rd_wait_mTick hClk.2 (t2 + 1)
  have hHoldGot : ∀ v, t2 + 1 ≤ v → v ≤ tm →
      rdPhaseAt mode s0 tr (.idle none) v = .mRGot d r := by
    intro v h1 h2
    induction hd : v - (t2 + 1) generalizing v with
    | zero =>
      have hv : v = t2 + 1 := by omega
      subst hv
      exact hGot
    | succ d' ih =>
      have hprev := ih (v - 1) (by omega) (by omega) (by omega)
      have h0 := htmNo (v - 1) (by omega) (by omega)
      have hEq : v = (v - 1) + 1 := by omega
      rw [hEq]; dsimp only [rdPhaseAt]; rw [hprev]; simp [nextRdPhase, h0]
  have hGotTm := hHoldGot tm htmGe (Nat.le_refl tm)
  have hRspProp : rdPhaseAt mode s0 tr (.idle none) (tm + 1) = .rspProp d r := by
    dsimp only [rdPhaseAt]; rw [hGotTm]; simp [nextRdPhase, htm1]
  -- At most 3 `s_clk` ticks move `.rspProp d r → .reqClr (some (d, r))`
  obtain ⟨ts, htsGe, hReqClr, hRspPropStay⟩ := rd_rspProp_reach_reqClr hInit hOk hClk.1 hRspProp
  -- From `ts` onwards, while `¬ (tick_s = 1 ∧ s_rready = 1)`, phase stays in
  -- `{.reqClr (some (d, r)), .rspClr (some (d, r)), .idle (some (d, r))}`!
  let RspVis (ph : RdPhase) : Prop :=
    ph = .reqClr (some (d, r)) ∨ ph = .rspClr (some (d, r)) ∨ ph = .idle (some (d, r))
  have hHoldVis : ∀ u, ts ≤ u →
      (∀ k, ts ≤ k → k < u → ¬ ((tr k).ticks.tick_s_clk = 1#1 ∧ (tr k).s.s.rready = 1#1)) →
      RspVis (rdPhaseAt mode s0 tr (.idle none) u) := by
    intro u hle hNoF
    induction hd : u - ts generalizing u with
    | zero =>
      have hu : u = ts := by omega
      subst hu
      exact Or.inl hReqClr
    | succ d' ih =>
      have hprev := ih (u - 1) (by omega) (fun k h1 h2 => hNoF k h1 (by omega)) (by omega)
      have hNotF := hNoF (u - 1) (by omega) (by omega)
      have hNotCond : ((tr (u - 1)).ticks.tick_s_clk == 1#1 && (tr (u - 1)).s.s.rready == 1#1) =
          false := by
        cases hc : ((tr (u - 1)).ticks.tick_s_clk == 1#1 && (tr (u - 1)).s.s.rready == 1#1) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          exact absurd hc hNotF
      have hEq : u = (u - 1) + 1 := by omega
      rw [hEq]; dsimp only [rdPhaseAt]
      rcases hprev with h1 | h2 | h3
      · rw [h1]; dsimp only [nextRdPhase]; simp only [hNotCond, Bool.false_eq_true, ↓reduceIte]
        split
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · rw [h2]; dsimp only [nextRdPhase]; simp only [hNotCond, Bool.false_eq_true, ↓reduceIte]
        split
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
      · rw [h3]; dsimp only [nextRdPhase]; simp only [hNotCond, Bool.false_eq_true, ↓reduceIte]
        exact Or.inr (Or.inr rfl)
  have hVisProps : ∀ k, RspVis (rdPhaseAt mode s0 tr (.idle none) k) →
      (rdOut (cdcRdStateAt s0 tr k)).s.r.valid = 1#1 ∧
      (rdOut (cdcRdStateAt s0 tr k)).s.r.data = d ∧
      (rdOut (cdcRdStateAt s0 tr k)).s.r.resp = r ∧
      (cdcRdStateAt s0 tr k).mDom.m_axil_rvalid_reg = 1#1 := by
    intro k hV
    have hInvK := (cdcRd_trace_safety mode s0 tr hInit hOk k).1
    rcases hV with h1 | h2 | h3
    · rw [h1] at hInvK
      rcases hInvK.2 with ⟨_, _, _, ⟨hrv, hrd, hrr⟩, _, _, _, hmrv, _, _⟩
      exact ⟨hrv, hrd, hrr, hmrv⟩
    · rw [h2] at hInvK
      rcases hInvK.2 with ⟨_, _, _, ⟨hrv, hrd, hrr⟩, _, _, _, hmrv, _, _⟩
      exact ⟨hrv, hrd, hrr, hmrv⟩
    · rw [h3] at hInvK
      rcases hInvK.2 with ⟨_, _, _, ⟨hrv, hrd, hrr⟩, _, _, _, hmrv, _, _⟩
      exact ⟨hrv, hrd, hrr, hmrv⟩
  have hFireEx : ∃ u ≥ ts, (tr u).ticks.tick_s_clk = 1#1 ∧ (tr u).s.s.rready = 1#1 := by
    exact Classical.byContradiction fun hNo => by
      have hAllValid : ∀ k ≥ ts, (rdOut (cdcRdStateAt s0 tr k)).s.r.valid = 1#1 := fun k hk =>
        (hVisProps k (hHoldVis k hk (fun j hj _ hf => hNo ⟨j, hj, hf⟩))).1
      exact hNo (hRRdy ts hAllValid)
  obtain ⟨u, huGe, huFire⟩ := hFireEx
  obtain ⟨t3, ht3Ge, ht3Fire, hFirstFire⟩ :=
    first_hit_ge (P := fun k => (tr k).ticks.tick_s_clk = 1#1 ∧ (tr k).s.s.rready = 1#1)
      huGe huFire
  have hVisT3 := hHoldVis t3 ht3Ge hFirstFire
  have ⟨hsRv1, hsRd, hsRr, _⟩ := hVisProps t3 hVisT3
  have hDeliver : sREvent (cdcRdStateAt s0 tr t3) (tr t3) = some (d, r) := by
    dsimp only [sREvent]; simp [ht3Fire.1, ht3Fire.2, hsRv1, hsRd, hsRr]
  have hNoNewRsp : ∀ k, t2 + 1 ≤ k → k < t3 + 1 →
      mREvent (cdcRdStateAt s0 tr k) (tr k) = none := by
    intro k hk1 hk2
    have hmRv1 : (cdcRdStateAt s0 tr k).mDom.m_axil_rvalid_reg = 1#1 := by
      have hInvK := (cdcRd_trace_safety mode s0 tr hInit hOk k).1
      by_cases h1 : k ≤ tm
      · have hPk := hHoldGot k hk1 h1; rw [hPk] at hInvK; exact hInvK.2.2.2.2.2.2.2.2.1
      · by_cases h2 : k < ts
        · have hPk := hRspPropStay k (by omega) h2
          rw [hPk] at hInvK; exact hInvK.2.2.2.2.2.2.2.2.1
        · exact (hVisProps k (hHoldVis k (by omega)
            (fun j hj1 hj2 => hFirstFire j hj1 (by omega)))).2.2.2
    dsimp only [mREvent, rdOut]; simp [hmRv1]
  have hRspAccEq := eventHist_eq_of_none mREvent s0 tr (t2 + 1) (t3 + 1) (by omega) hNoNewRsp
  have hSafeNext := (cdcRd_trace_safety mode s0 tr hInit hOk (t3 + 1)).2.2
  have hPendEmpty : (rdPhaseAt mode s0 tr (.idle none) (t3 + 1)).pendingRsp = [] := by
    dsimp only [rdPhaseAt]
    rcases hVisT3 with h1 | h2 | h3
    · rw [h1]; dsimp only [nextRdPhase]; simp [ht3Fire.1, ht3Fire.2]
      split <;> rfl
    · rw [h2]; dsimp only [nextRdPhase]; simp [ht3Fire.1, ht3Fire.2]
      split <;> rfl
    · rw [h3]; dsimp only [nextRdPhase]; simp [ht3Fire.1, ht3Fire.2, RdPhase.pendingRsp]
  rw [hPendEmpty, List.append_nil, hRspAccEq] at hSafeNext
  exact ⟨t3, by omega, hDeliver, hSafeNext.symm⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcRd
