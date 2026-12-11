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
# Baochip-1x BIO AXI4-Lite Write-Channel CDC (`axil_cdc_wr`)

Silicon-configuration Quartz model of `$BIO_EXT/lib/axil_cdc_wr.v`
(`DATA_WIDTH = 32`, `ADDR_WIDTH = 32`, `STRB_WIDTH = 4`), instantiated twice in `bio_bdma`
inside `mem_cdc/axil_cdc_wr_inst` (`aclk` → `hclk`) and `peri_cdc/axil_cdc_wr_inst`
(`aclk` → `hclk`; RTL names the port `dmaclk`, tied to `hclk` in the silicon netlist).

### Two-Clock & Reset Semantics (170 FF = 85 `s_clk` + 85 `m_clk`, zero padding)
Independent positive-edge clock ticks (`tick_s_clk`, `tick_m_clk`) follow the Bao1x multi-clock
convention and `Cec.Netlist.AigLowerCore.evalFlopNext`:
- **`s_clk` domain (`AxilCdcWrSDomState`, 85 FF):**
  - `79` FF with **active-high asynchronous clear** on `s_rst` (`s_state_reg` 2, `s_flag_reg` 1,
    `s_axil_awaddr_reg` 32, `s_axil_awprot_reg` 3, `s_axil_awvalid_reg` 1, `s_axil_wdata_reg` 32,
    `s_axil_wstrb_reg` 4, `s_axil_wvalid_reg` 1, `s_axil_bresp_reg` 2, `s_axil_bvalid_reg` 1).
  - `6` FF with **no reset** (`m_flag_sync_reg_1` 1, `m_flag_sync_reg_2` 1, `m_clkmode_0` 2,
    `m_clkmode_1` 2).
- **`m_clk` domain (`AxilCdcWrMDomState`, 85 FF):**
  - `79` FF with **active-high asynchronous clear** on `m_rst` (`m_state_reg` 2, `m_flag_reg` 1,
    `m_axil_awaddr_reg` 32, `m_axil_awprot_reg` 3, `m_axil_awvalid_reg` 1, `m_axil_wdata_reg` 32,
    `m_axil_wstrb_reg` 4, `m_axil_wvalid_reg` 1, `m_axil_bresp_reg` 2, `m_axil_bvalid_reg` 1).
    **Silicon RTL note (`axil_cdc_wr.v:233-235`):** unlike `axil_cdc_rd.v` (where
    `m_axil_rvalid_reg` async-presets to `1'b1`), `axil_cdc_wr.v` assigns
    `m_axil_bvalid_reg <= 1'b1` at line 233 and then overrides it with `m_axil_bvalid_reg <= 0`
    at line 235. Consequently, synthesis instantiated an async-clear flop (`SDFCNQOPPSBD`) and
    `m_axil_bvalid_reg` resets to `1'b0`, so `m_axil_bready = !m_axil_bvalid_reg = 1'b1` immediately
    after reset (documented in `cdcWr_reset_reaches_inv`).
  - `6` FF with **no reset** (`s_flag_sync_reg_1` 1, `s_flag_sync_reg_2` 1, `s_clkmode_0` 2,
    `s_clkmode_1` 2).

All external outputs are pure Moore functions of the current state (`axilCdcWrMooreOut`).

### Verification Summary (`<= std3`)
1. Exact flop accounting (`85 + 85 = 170` FF, zero padding) and `.Wf` proofs.
2. Closed-form step specification (`stepCdcWr_spec`) matching `qAxilCdcWr.stepFn`.
3. Reset + synchronizer-flush reachability (`cdcWr_reset_reaches_inv`, including the
   `m_bready = 1` post-reset quirk).
4. Inductive 4-phase handshake invariant (`cdcWrInv_step`) under arbitrary independent
   `(tick_s_clk, tick_m_clk) ∈ {0, 1}²` ticks and all 4 `clkmode` settings (`00`, `01`, `10`, `11`),
   handling arbitrary ordering of `AW`/`W` handshakes on both slave and master sides.
5. **CDC payload stability:** no write-request payload bit (`awaddr`, `awprot`, `wdata`, `wstrb`)
   or write-response payload bit (`bresp`) can change while the opposite clock domain samples it
   (`cdcWr_req_payload_stable_on_sample`, `cdcWr_rsp_payload_stable_on_sample`).
6. **Exactly-once AW, W, and B delivery with identical payloads:** trace-level FIFO prefix safety
   (`cdcWr_trace_safety`) plus eventual delivery under explicit clock and handshake fairness
   (`cdcWr_req_eventually_delivered`, `cdcWr_rsp_eventually_delivered`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcWr

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types

public section

/-! ## 1. Per-Domain I/O and State Schemas (`quartz_struct!`) -/

-- Independent two-clock tick enables for `axil_cdc_wr`.
quartz_struct! AxilCdcWrTicks where
  tick_s_clk : BitVec 1
  tick_m_clk : BitVec 1

-- Slave-domain (`s_clk`) inputs to `axil_cdc_wr` (`s_rst` + `AxilWrReq`).
quartz_struct! AxilCdcWrSIn where
  s_rst : BitVec 1
  s     : AxilWrReq

-- Master-domain (`m_clk`) inputs to `axil_cdc_wr` (`m_rst` + `AxilWrRsp`).
quartz_struct! AxilCdcWrMIn where
  m_rst : BitVec 1
  m     : AxilWrRsp

-- Combined input bundle for `qAxilCdcWr`.
quartz_struct! AxilCdcWrIn where
  ticks   : AxilCdcWrTicks
  clkmode : BitVec 2
  s       : AxilCdcWrSIn
  m       : AxilCdcWrMIn

-- Combined output bundle for `qAxilCdcWr` (`s : AxilWrRsp`, `m : AxilWrReq`).
quartz_struct! AxilCdcWrOut where
  s : AxilWrRsp
  m : AxilWrReq

-- Slave-domain (`s_clk`, posedge) state: 85 FF (79 async-clear on `s_rst` + 6 no-reset sync).
quartz_struct! AxilCdcWrSDomState where
  s_state_reg        : BitVec 2
  s_flag_reg         : BitVec 1
  s_axil_awaddr_reg  : BitVec 32
  s_axil_awprot_reg  : BitVec 3
  s_axil_awvalid_reg : BitVec 1
  s_axil_wdata_reg   : BitVec 32
  s_axil_wstrb_reg   : BitVec 4
  s_axil_wvalid_reg  : BitVec 1
  s_axil_bresp_reg   : BitVec 2
  s_axil_bvalid_reg  : BitVec 1
  m_flag_sync_reg_1  : BitVec 1
  m_flag_sync_reg_2  : BitVec 1
  m_clkmode_0        : BitVec 2
  m_clkmode_1        : BitVec 2

-- Master-domain (`m_clk`, posedge) state: 85 FF (79 async-clear on `m_rst` + 6 no-reset sync).
quartz_struct! AxilCdcWrMDomState where
  m_state_reg        : BitVec 2
  m_flag_reg         : BitVec 1
  m_axil_awaddr_reg  : BitVec 32
  m_axil_awprot_reg  : BitVec 3
  m_axil_awvalid_reg : BitVec 1
  m_axil_wdata_reg   : BitVec 32
  m_axil_wstrb_reg   : BitVec 4
  m_axil_wvalid_reg  : BitVec 1
  m_axil_bresp_reg   : BitVec 2
  m_axil_bvalid_reg  : BitVec 1
  s_flag_sync_reg_1  : BitVec 1
  s_flag_sync_reg_2  : BitVec 1
  s_clkmode_0        : BitVec 2
  s_clkmode_1        : BitVec 2

-- Full `axil_cdc_wr` state: 170 FF = 85 `s_clk` + 85 `m_clk`.
quartz_struct! AxilCdcWrState where
  sDom : AxilCdcWrSDomState
  mDom : AxilCdcWrMDomState

/-! ## 2. Exact State-Size & Padding-Freedom Lemmas -/

theorem axilCdcWrSDomState_size : AxilCdcWrSDomState.qtype.size = 85 := rfl

theorem axilCdcWrMDomState_size : AxilCdcWrMDomState.qtype.size = 85 := rfl

theorem axilCdcWrState_size : AxilCdcWrState.qtype.size = 170 := rfl

theorem axilCdcWr_schemas_wf_noPadding :
    AxilCdcWrIn.qtype.wf = true ∧ AxilCdcWrIn.qtype.hasNoPadding = true ∧
    AxilCdcWrOut.qtype.wf = true ∧ AxilCdcWrOut.qtype.hasNoPadding = true ∧
    AxilCdcWrSDomState.qtype.wf = true ∧ AxilCdcWrSDomState.qtype.hasNoPadding = true ∧
    AxilCdcWrMDomState.qtype.wf = true ∧ AxilCdcWrMDomState.qtype.hasNoPadding = true ∧
    AxilCdcWrState.qtype.wf = true ∧ AxilCdcWrState.qtype.hasNoPadding = true ∧
    AxilCdcWrSDomState.qtype.size + AxilCdcWrMDomState.qtype.size =
      AxilCdcWrState.qtype.size := by
  decide

/-! ## 3. Synchronizer Tap Mux, Pure Moore Outputs & Per-Domain Steppers -/

/-- Synchronizer tap mux matching RTL
`~|mode ? sync2 : ^mode ? sync1 : raw` (`00` → 2-stage, `01`/`10` → 1-stage, `11` → bypass). -/
@[expose, reducible] def selectSyncFlag {var fn}
    (mode : QExpr var fn (.bits 2))
    (sync2 sync1 raw : QExpr var fn .bool) : QExpr var fn .bool :=
  (quartz| if $mode == 0#2 then $sync2 else if $mode != 3#2 then $sync1 else $raw)

/-- Pure Moore output bundle of `axil_cdc_wr` (combinational function of state only). -/
@[expose] def axilCdcWrMooreOut {var fn}
    (st : QExpr var fn AxilCdcWrState.qtype) : QEExpr var fn AxilCdcWrOut.qtype :=
  (quartz|
    let st := $st
    let sd := st.sDom
    let md := st.mDom
    { s := { awready := !sd.s_axil_awvalid_reg && !sd.s_axil_bvalid_reg,
             wready  := !sd.s_axil_wvalid_reg  && !sd.s_axil_bvalid_reg,
             b       := { resp  := sd.s_axil_bresp_reg,
                          valid := sd.s_axil_bvalid_reg } },
      m := { aw     := { addr  := md.m_axil_awaddr_reg,
                         prot  := md.m_axil_awprot_reg,
                         valid := md.m_axil_awvalid_reg },
             w      := { data  := md.m_axil_wdata_reg,
                         strb  := md.m_axil_wstrb_reg,
                         valid := md.m_axil_wvalid_reg },
             bready := !md.m_axil_bvalid_reg } })

/-- Slave-domain (`s_clk`) next-state logic of `axil_cdc_wr` (85 FF). -/
@[expose] def stepAxilCdcWrSDom {var fn}
    (tickS : QExpr var fn .bool)
    (clkmode : QExpr var fn (.bits 2))
    (sIn : QExpr var fn AxilCdcWrSIn.qtype)
    (sd : QExpr var fn AxilCdcWrSDomState.qtype)
    (md : QExpr var fn AxilCdcWrMDomState.qtype) :
    QEExpr var fn AxilCdcWrSDomState.qtype :=
  (quartz|
    let tickS := $tickS; let clkmode := $clkmode
    let sIn := $sIn; let sd := $sd; let md := $md
    let sRst := sIn.s_rst
    let mFlagTarget :=
      $(selectSyncFlag (quartz| sd.m_clkmode_1)
        (quartz| sd.m_flag_sync_reg_2) (quartz| sd.m_flag_sync_reg_1) (quartz| md.m_flag_reg))
    -- Default assignments before `case (s_state_reg)`
    let bvalid0  := sd.s_axil_bvalid_reg && !sIn.s.bready
    let awCanCap := !sd.s_axil_awvalid_reg && !sd.s_axil_bvalid_reg
    let awaddr0  := if awCanCap then sIn.s.aw.addr  else sd.s_axil_awaddr_reg
    let awprot0  := if awCanCap then sIn.s.aw.prot  else sd.s_axil_awprot_reg
    let awvalid0 := if awCanCap then sIn.s.aw.valid else sd.s_axil_awvalid_reg
    let wCanCap  := !sd.s_axil_wvalid_reg && !sd.s_axil_bvalid_reg
    let wdata0   := if wCanCap then sIn.s.w.data  else sd.s_axil_wdata_reg
    let wstrb0   := if wCanCap then sIn.s.w.strb  else sd.s_axil_wstrb_reg
    let wvalid0  := if wCanCap then sIn.s.w.valid else sd.s_axil_wvalid_reg
    -- `case (s_state_reg)` overrides
    let isS0 := (sd.s_state_reg == 0#2) && sd.s_axil_awvalid_reg && sd.s_axil_wvalid_reg
    let isS1 := (sd.s_state_reg == 1#2) && mFlagTarget
    let isS2 := (sd.s_state_reg == 2#2) && !mFlagTarget
    let stNext :=
      if isS0 then 1#2 else if isS1 then 2#2 else if isS2 then 0#2 else sd.s_state_reg
    let flagNext    := if isS0 then true else if isS1 then false else sd.s_flag_reg
    let brespNext   := if isS1 then md.m_axil_bresp_reg else sd.s_axil_bresp_reg
    let bvalidNext  := if isS1 then true  else bvalid0
    let awvalidNext := if isS2 then false else awvalid0
    let wvalidNext  := if isS2 then false else wvalid0
    -- Apply async-clear `s_rst` + `tickS` gating on the 79 resettable flops
    let sStateNxt   := if sRst then 0#2   else if tickS then stNext      else sd.s_state_reg
    let sFlagNxt    := if sRst then false else if tickS then flagNext    else sd.s_flag_reg
    let sAwaddrNxt  := if sRst then 0#32  else if tickS then awaddr0     else sd.s_axil_awaddr_reg
    let sAwprotNxt  := if sRst then 0#3   else if tickS then awprot0     else sd.s_axil_awprot_reg
    let sAwvalidNxt := if sRst then false else if tickS then awvalidNext else sd.s_axil_awvalid_reg
    let sWdataNxt   := if sRst then 0#32  else if tickS then wdata0      else sd.s_axil_wdata_reg
    let sWstrbNxt   := if sRst then 0#4   else if tickS then wstrb0      else sd.s_axil_wstrb_reg
    let sWvalidNxt  := if sRst then false else if tickS then wvalidNext  else sd.s_axil_wvalid_reg
    let sBrespNxt   := if sRst then 0#2   else if tickS then brespNext   else sd.s_axil_bresp_reg
    let sBvalidNxt  := if sRst then false else if tickS then bvalidNext  else sd.s_axil_bvalid_reg
    -- 6 no-reset synchronizer flops (`always @(posedge s_clk)`)
    let mSync1Nxt := if tickS then md.m_flag_reg        else sd.m_flag_sync_reg_1
    let mSync2Nxt := if tickS then sd.m_flag_sync_reg_1 else sd.m_flag_sync_reg_2
    let mMode0Nxt := if tickS then clkmode              else sd.m_clkmode_0
    let mMode1Nxt := if tickS then sd.m_clkmode_0       else sd.m_clkmode_1
    { s_state_reg        := sStateNxt,
      s_flag_reg         := sFlagNxt,
      s_axil_awaddr_reg  := sAwaddrNxt,
      s_axil_awprot_reg  := sAwprotNxt,
      s_axil_awvalid_reg := sAwvalidNxt,
      s_axil_wdata_reg   := sWdataNxt,
      s_axil_wstrb_reg   := sWstrbNxt,
      s_axil_wvalid_reg  := sWvalidNxt,
      s_axil_bresp_reg   := sBrespNxt,
      s_axil_bvalid_reg  := sBvalidNxt,
      m_flag_sync_reg_1  := mSync1Nxt,
      m_flag_sync_reg_2  := mSync2Nxt,
      m_clkmode_0        := mMode0Nxt,
      m_clkmode_1        := mMode1Nxt : AxilCdcWrSDomState })

/-- Master-domain (`m_clk`) next-state logic of `axil_cdc_wr` (85 FF).
All 79 resettable flops async-clear to `0` on `m_rst` (including `m_axil_bvalid_reg`, matching
`axil_cdc_wr.v:235` and netlist cell `SDFCNQOPPSBD`). -/
@[expose] def stepAxilCdcWrMDom {var fn}
    (tickM : QExpr var fn .bool)
    (clkmode : QExpr var fn (.bits 2))
    (mIn : QExpr var fn AxilCdcWrMIn.qtype)
    (sd : QExpr var fn AxilCdcWrSDomState.qtype)
    (md : QExpr var fn AxilCdcWrMDomState.qtype) :
    QEExpr var fn AxilCdcWrMDomState.qtype :=
  (quartz|
    let tickM := $tickM; let clkmode := $clkmode
    let mIn := $mIn; let sd := $sd; let md := $md
    let mRst := mIn.m_rst
    let sFlagTarget :=
      $(selectSyncFlag (quartz| md.s_clkmode_1)
        (quartz| md.s_flag_sync_reg_2) (quartz| md.s_flag_sync_reg_1) (quartz| sd.s_flag_reg))
    -- Default assignments before `case (m_state_reg)`
    let awvalid0 := md.m_axil_awvalid_reg && !mIn.m.awready
    let wvalid0  := md.m_axil_wvalid_reg  && !mIn.m.wready
    let bCanCap  := !md.m_axil_bvalid_reg
    let bresp0   := if bCanCap then mIn.m.b.resp  else md.m_axil_bresp_reg
    let bvalid0  := if bCanCap then mIn.m.b.valid else md.m_axil_bvalid_reg
    -- `case (m_state_reg)` overrides
    let isM0 := (md.m_state_reg == 0#2) && sFlagTarget
    let isM1 := (md.m_state_reg == 1#2) && md.m_axil_bvalid_reg
    let isM2 := (md.m_state_reg == 2#2) && !sFlagTarget
    let stNext :=
      if isM0 then 1#2 else if isM1 then 2#2 else if isM2 then 0#2 else md.m_state_reg
    let flagNext    := if isM1 then true else if isM2 then false else md.m_flag_reg
    let awaddrNext  := if isM0 then sd.s_axil_awaddr_reg else md.m_axil_awaddr_reg
    let awprotNext  := if isM0 then sd.s_axil_awprot_reg else md.m_axil_awprot_reg
    let awvalidNext := if isM0 then true else awvalid0
    let wdataNext   := if isM0 then sd.s_axil_wdata_reg  else md.m_axil_wdata_reg
    let wstrbNext   := if isM0 then sd.s_axil_wstrb_reg  else md.m_axil_wstrb_reg
    let wvalidNext  := if isM0 then true  else wvalid0
    let bvalidNext  := if isM0 then false else bvalid0
    -- Apply async-clear `m_rst` (all 79 resettable flops clear to 0) + `tickM` gating
    let mStateNxt   := if mRst then 0#2   else if tickM then stNext      else md.m_state_reg
    let mFlagNxt    := if mRst then false else if tickM then flagNext    else md.m_flag_reg
    let mAwaddrNxt  := if mRst then 0#32  else if tickM then awaddrNext  else md.m_axil_awaddr_reg
    let mAwprotNxt  := if mRst then 0#3   else if tickM then awprotNext  else md.m_axil_awprot_reg
    let mAwvalidNxt := if mRst then false else if tickM then awvalidNext else md.m_axil_awvalid_reg
    let mWdataNxt   := if mRst then 0#32  else if tickM then wdataNext   else md.m_axil_wdata_reg
    let mWstrbNxt   := if mRst then 0#4   else if tickM then wstrbNext   else md.m_axil_wstrb_reg
    let mWvalidNxt  := if mRst then false else if tickM then wvalidNext  else md.m_axil_wvalid_reg
    let mBrespNxt   := if mRst then 0#2   else if tickM then bresp0      else md.m_axil_bresp_reg
    let mBvalidNxt  := if mRst then false else if tickM then bvalidNext  else md.m_axil_bvalid_reg
    -- 6 no-reset synchronizer flops (`always @(posedge m_clk)`)
    let sSync1Nxt := if tickM then sd.s_flag_reg        else md.s_flag_sync_reg_1
    let sSync2Nxt := if tickM then md.s_flag_sync_reg_1 else md.s_flag_sync_reg_2
    let sMode0Nxt := if tickM then clkmode              else md.s_clkmode_0
    let sMode1Nxt := if tickM then md.s_clkmode_0       else md.s_clkmode_1
    { m_state_reg        := mStateNxt,
      m_flag_reg         := mFlagNxt,
      m_axil_awaddr_reg  := mAwaddrNxt,
      m_axil_awprot_reg  := mAwprotNxt,
      m_axil_awvalid_reg := mAwvalidNxt,
      m_axil_wdata_reg   := mWdataNxt,
      m_axil_wstrb_reg   := mWstrbNxt,
      m_axil_wvalid_reg  := mWvalidNxt,
      m_axil_bresp_reg   := mBrespNxt,
      m_axil_bvalid_reg  := mBvalidNxt,
      s_flag_sync_reg_1  := sSync1Nxt,
      s_flag_sync_reg_2  := sSync2Nxt,
      s_clkmode_0        := sMode0Nxt,
      s_clkmode_1        := sMode1Nxt : AxilCdcWrMDomState })

/-! ## 4. Sequential Module `qAxilCdcWr` & Well-Formedness (`<= std3`) -/

/-- Step function for `axil_cdc_wr` (170 FF = 85 `s_clk` + 85 `m_clk`). -/
@[expose] def axilCdcWrStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair AxilCdcWrState.qtype AxilCdcWrIn.qtype)
                (.pair AxilCdcWrState.qtype AxilCdcWrOut.qtype) :=
  (quartz|
    fn step_axil_cdc_wr (arg : .pair AxilCdcWrState.qtype AxilCdcWrIn.qtype) :
        .pair AxilCdcWrState.qtype AxilCdcWrOut.qtype :=
      let (st, inp) := arg
      let out     := $(axilCdcWrMooreOut (quartz| st))
      let sDomNxt := $(stepAxilCdcWrSDom (quartz| inp.ticks.tick_s_clk) (quartz| inp.clkmode)
        (quartz| inp.s) (quartz| st.sDom) (quartz| st.mDom))
      let mDomNxt := $(stepAxilCdcWrMDom (quartz| inp.ticks.tick_m_clk) (quartz| inp.clkmode)
        (quartz| inp.m) (quartz| st.sDom) (quartz| st.mDom))
      ({ sDom := sDomNxt, mDom := mDomNxt : AxilCdcWrState }, out))

/-- Canonical Quartz sequential module for `axil_cdc_wr` (170 FF). -/
@[expose] def qAxilCdcWr :
    QSeqModule AxilCdcWrIn.qtype AxilCdcWrState.qtype AxilCdcWrOut.qtype :=
  mkSeq "axil_cdc_wr" (fun {var fn} => axilCdcWrStepFn var fn)

/-- Pure Moore output combinational module for `axil_cdc_wr`. -/
@[expose] def qAxilCdcWrOut : QCombModule AxilCdcWrState.qtype AxilCdcWrOut.qtype :=
  mkCombE "axil_cdc_wr_out" fun st => axilCdcWrMooreOut (.var st)

/-- Well-formedness certificate for `axilCdcWrStepFn` (`<= std3`). -/
theorem axilCdcWrStepFn_wf : QFns.Wf axilCdcWrStepFn := by
  intro var1 var2 fn1 fn2
  dsimp only [axilCdcWrStepFn]
  fast_quartz_wf

/-- Well-formedness certificate for `qAxilCdcWr` (`<= std3`). -/
theorem qAxilCdcWr_wf : qAxilCdcWr.Wf :=
  ⟨axilCdcWrStepFn_wf, QSeqModule.wf_bads_nil⟩

/-- Well-formedness certificate for `qAxilCdcWrOut` (`<= std3`). -/
theorem qAxilCdcWrOut_wf : qAxilCdcWrOut.Wf := by
  intro var1 var2 fn1 fn2
  dsimp only [qAxilCdcWrOut, mkCombE]
  fast_quartz_wf

/-- Single-domain `s_clk` step helper (`tick_s_clk = 1`, `tick_m_clk = 0`). -/
@[expose] def stepAxilCdcWrSClk (st : AxilCdcWrState.qtype.interp)
    (clkmode : BitVec 2) (sIn : AxilCdcWrSIn.qtype.interp) (mIn : AxilCdcWrMIn.qtype.interp) :
    AxilCdcWrState.qtype.interp × AxilCdcWrOut.qtype.interp :=
  qAxilCdcWr.stepFn st ((1#1, 0#1, ()), clkmode, sIn, mIn, ())

/-- Single-domain `m_clk` step helper (`tick_s_clk = 0`, `tick_m_clk = 1`). -/
@[expose] def stepAxilCdcWrMClk (st : AxilCdcWrState.qtype.interp)
    (clkmode : BitVec 2) (sIn : AxilCdcWrSIn.qtype.interp) (mIn : AxilCdcWrMIn.qtype.interp) :
    AxilCdcWrState.qtype.interp × AxilCdcWrOut.qtype.interp :=
  qAxilCdcWr.stepFn st ((0#1, 1#1, ()), clkmode, sIn, mIn, ())

/-! ## 5. Closed-Form Step Semantics & Trace Helpers -/

/-- Typed wrapper for `qAxilCdcWr.stepFn` operating on structured Lean records. -/
@[expose] def stepCdcWr (st : AxilCdcWrState) (inp : AxilCdcWrIn) :
    AxilCdcWrState × AxilCdcWrOut :=
  let r := qAxilCdcWr.stepFn st.toQ inp.toQ
  (AxilCdcWrState.ofQ r.1, AxilCdcWrOut.ofQ r.2)

/-- Typed state at cycle `n` along input trace `tr : Nat → AxilCdcWrIn`. -/
@[expose] def cdcWrStateAt (s0 : AxilCdcWrState) (tr : Nat → AxilCdcWrIn) :
    Nat → AxilCdcWrState
  | 0 => s0
  | n + 1 => (stepCdcWr (cdcWrStateAt s0 tr n) (tr n)).1

/-- Typed output at cycle `n` along input trace `tr : Nat → AxilCdcWrIn`. -/
@[expose] def cdcWrOutAt (s0 : AxilCdcWrState) (tr : Nat → AxilCdcWrIn) (n : Nat) :
    AxilCdcWrOut :=
  (stepCdcWr (cdcWrStateAt s0 tr n) (tr n)).2

/-- `cdcWrStateAt` agrees with `qAxilCdcWr.stateAt` under `toQ`/`ofQ`. -/
theorem cdcWrStateAt_toQ (s0 : AxilCdcWrState) (tr : Nat → AxilCdcWrIn) (n : Nat) :
    (cdcWrStateAt s0 tr n).toQ = qAxilCdcWr.stateAt s0.toQ (fun k => (tr k).toQ) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [cdcWrStateAt, stepCdcWr, QSeqModule.stateAt]
    rw [AxilCdcWrState.toQ_ofQ, ih]

/-- `cdcWrOutAt` agrees with `qAxilCdcWr.outAt` under `toQ`/`ofQ`. -/
theorem cdcWrOutAt_toQ (s0 : AxilCdcWrState) (tr : Nat → AxilCdcWrIn) (n : Nat) :
    (cdcWrOutAt s0 tr n).toQ = qAxilCdcWr.outAt s0.toQ (fun k => (tr k).toQ) n := by
  dsimp only [cdcWrOutAt, stepCdcWr, QSeqModule.outAt]
  rw [AxilCdcWrOut.toQ_ofQ, cdcWrStateAt_toQ]

/-- Closed-form synchronizer tap mux (`00` → `s2`, `01`/`10` → `s1`, `11` → `raw`). -/
@[expose] def syncTap (mode : BitVec 2) (s2 s1 raw : BitVec 1) : BitVec 1 :=
  if mode == 0#2 then s2 else if mode != 3#2 then s1 else raw

/-- Closed-form pure Moore output of `axil_cdc_wr`. -/
@[expose] def wrOut (st : AxilCdcWrState) : AxilCdcWrOut :=
  let sd := st.sDom
  let md := st.mDom
  { s := { awready := ~~~sd.s_axil_awvalid_reg &&& ~~~sd.s_axil_bvalid_reg,
           wready  := ~~~sd.s_axil_wvalid_reg  &&& ~~~sd.s_axil_bvalid_reg,
           b       := { resp  := sd.s_axil_bresp_reg,
                        valid := sd.s_axil_bvalid_reg } },
    m := { aw     := { addr  := md.m_axil_awaddr_reg,
                       prot  := md.m_axil_awprot_reg,
                       valid := md.m_axil_awvalid_reg },
           w      := { data  := md.m_axil_wdata_reg,
                       strb  := md.m_axil_wstrb_reg,
                       valid := md.m_axil_wvalid_reg },
           bready := ~~~md.m_axil_bvalid_reg } }

/-- Closed-form slave-domain (`s_clk`) next state of `axil_cdc_wr`. -/
@[expose] def wrSNext (tickS : BitVec 1) (clkmode : BitVec 2) (sIn : AxilCdcWrSIn)
    (sd : AxilCdcWrSDomState) (md : AxilCdcWrMDomState) : AxilCdcWrSDomState :=
  let mFlagTarget := syncTap sd.m_clkmode_1 sd.m_flag_sync_reg_2 sd.m_flag_sync_reg_1 md.m_flag_reg
  let bvalid0  := sd.s_axil_bvalid_reg &&& ~~~sIn.s.bready
  let awCanCap := ~~~sd.s_axil_awvalid_reg &&& ~~~sd.s_axil_bvalid_reg
  let awaddr0  := if awCanCap == 1#1 then sIn.s.aw.addr  else sd.s_axil_awaddr_reg
  let awprot0  := if awCanCap == 1#1 then sIn.s.aw.prot  else sd.s_axil_awprot_reg
  let awvalid0 := if awCanCap == 1#1 then sIn.s.aw.valid else sd.s_axil_awvalid_reg
  let wCanCap  := ~~~sd.s_axil_wvalid_reg &&& ~~~sd.s_axil_bvalid_reg
  let wdata0   := if wCanCap == 1#1 then sIn.s.w.data  else sd.s_axil_wdata_reg
  let wstrb0   := if wCanCap == 1#1 then sIn.s.w.strb  else sd.s_axil_wstrb_reg
  let wvalid0  := if wCanCap == 1#1 then sIn.s.w.valid else sd.s_axil_wvalid_reg
  let isS0 :=
    sd.s_state_reg == 0#2 && sd.s_axil_awvalid_reg == 1#1 && sd.s_axil_wvalid_reg == 1#1
  let isS1 := sd.s_state_reg == 1#2 && mFlagTarget == 1#1
  let isS2 := sd.s_state_reg == 2#2 && mFlagTarget == 0#1
  let stNext :=
    if isS0 then 1#2 else if isS1 then 2#2 else if isS2 then 0#2 else sd.s_state_reg
  let flagNext    := if isS0 then 1#1 else if isS1 then 0#1 else sd.s_flag_reg
  let brespNext   := if isS1 then md.m_axil_bresp_reg else sd.s_axil_bresp_reg
  let bvalidNext  := if isS1 then 1#1 else bvalid0
  let awvalidNext := if isS2 then 0#1 else awvalid0
  let wvalidNext  := if isS2 then 0#1 else wvalid0
  { s_state_reg        :=
      if sIn.s_rst == 1#1 then 0#2 else if tickS == 1#1 then stNext else sd.s_state_reg,
    s_flag_reg         :=
      if sIn.s_rst == 1#1 then 0#1 else if tickS == 1#1 then flagNext else sd.s_flag_reg,
    s_axil_awaddr_reg  :=
      if sIn.s_rst == 1#1 then 0#32 else if tickS == 1#1 then awaddr0 else sd.s_axil_awaddr_reg,
    s_axil_awprot_reg  :=
      if sIn.s_rst == 1#1 then 0#3 else if tickS == 1#1 then awprot0 else sd.s_axil_awprot_reg,
    s_axil_awvalid_reg :=
      if sIn.s_rst == 1#1 then 0#1 else if tickS == 1#1 then awvalidNext else sd.s_axil_awvalid_reg,
    s_axil_wdata_reg   :=
      if sIn.s_rst == 1#1 then 0#32 else if tickS == 1#1 then wdata0 else sd.s_axil_wdata_reg,
    s_axil_wstrb_reg   :=
      if sIn.s_rst == 1#1 then 0#4 else if tickS == 1#1 then wstrb0 else sd.s_axil_wstrb_reg,
    s_axil_wvalid_reg  :=
      if sIn.s_rst == 1#1 then 0#1 else if tickS == 1#1 then wvalidNext else sd.s_axil_wvalid_reg,
    s_axil_bresp_reg   :=
      if sIn.s_rst == 1#1 then 0#2 else if tickS == 1#1 then brespNext else sd.s_axil_bresp_reg,
    s_axil_bvalid_reg  :=
      if sIn.s_rst == 1#1 then 0#1 else if tickS == 1#1 then bvalidNext else sd.s_axil_bvalid_reg,
    m_flag_sync_reg_1  := if tickS == 1#1 then md.m_flag_reg        else sd.m_flag_sync_reg_1,
    m_flag_sync_reg_2  := if tickS == 1#1 then sd.m_flag_sync_reg_1 else sd.m_flag_sync_reg_2,
    m_clkmode_0        := if tickS == 1#1 then clkmode              else sd.m_clkmode_0,
    m_clkmode_1        := if tickS == 1#1 then sd.m_clkmode_0       else sd.m_clkmode_1 }

/-- Closed-form master-domain (`m_clk`) next state of `axil_cdc_wr`. -/
@[expose] def wrMNext (tickM : BitVec 1) (clkmode : BitVec 2) (mIn : AxilCdcWrMIn)
    (sd : AxilCdcWrSDomState) (md : AxilCdcWrMDomState) : AxilCdcWrMDomState :=
  let sFlagTarget := syncTap md.s_clkmode_1 md.s_flag_sync_reg_2 md.s_flag_sync_reg_1 sd.s_flag_reg
  let awvalid0 := md.m_axil_awvalid_reg &&& ~~~mIn.m.awready
  let wvalid0  := md.m_axil_wvalid_reg  &&& ~~~mIn.m.wready
  let bCanCap  := ~~~md.m_axil_bvalid_reg
  let bresp0   := if bCanCap == 1#1 then mIn.m.b.resp  else md.m_axil_bresp_reg
  let bvalid0  := if bCanCap == 1#1 then mIn.m.b.valid else md.m_axil_bvalid_reg
  let isM0 := md.m_state_reg == 0#2 && sFlagTarget == 1#1
  let isM1 := md.m_state_reg == 1#2 && md.m_axil_bvalid_reg == 1#1
  let isM2 := md.m_state_reg == 2#2 && sFlagTarget == 0#1
  let stNext :=
    if isM0 then 1#2 else if isM1 then 2#2 else if isM2 then 0#2 else md.m_state_reg
  let flagNext    := if isM1 then 1#1 else if isM2 then 0#1 else md.m_flag_reg
  let awaddrNext  := if isM0 then sd.s_axil_awaddr_reg else md.m_axil_awaddr_reg
  let awprotNext  := if isM0 then sd.s_axil_awprot_reg else md.m_axil_awprot_reg
  let awvalidNext := if isM0 then 1#1 else awvalid0
  let wdataNext   := if isM0 then sd.s_axil_wdata_reg  else md.m_axil_wdata_reg
  let wstrbNext   := if isM0 then sd.s_axil_wstrb_reg  else md.m_axil_wstrb_reg
  let wvalidNext  := if isM0 then 1#1 else wvalid0
  let bvalidNext  := if isM0 then 0#1 else bvalid0
  { m_state_reg        :=
      if mIn.m_rst == 1#1 then 0#2 else if tickM == 1#1 then stNext else md.m_state_reg,
    m_flag_reg         :=
      if mIn.m_rst == 1#1 then 0#1 else if tickM == 1#1 then flagNext else md.m_flag_reg,
    m_axil_awaddr_reg  :=
      if mIn.m_rst == 1#1 then 0#32 else if tickM == 1#1 then awaddrNext else md.m_axil_awaddr_reg,
    m_axil_awprot_reg  :=
      if mIn.m_rst == 1#1 then 0#3 else if tickM == 1#1 then awprotNext else md.m_axil_awprot_reg,
    m_axil_awvalid_reg :=
      if mIn.m_rst == 1#1 then 0#1 else if tickM == 1#1 then awvalidNext else md.m_axil_awvalid_reg,
    m_axil_wdata_reg   :=
      if mIn.m_rst == 1#1 then 0#32 else if tickM == 1#1 then wdataNext else md.m_axil_wdata_reg,
    m_axil_wstrb_reg   :=
      if mIn.m_rst == 1#1 then 0#4 else if tickM == 1#1 then wstrbNext else md.m_axil_wstrb_reg,
    m_axil_wvalid_reg  :=
      if mIn.m_rst == 1#1 then 0#1 else if tickM == 1#1 then wvalidNext else md.m_axil_wvalid_reg,
    m_axil_bresp_reg   :=
      if mIn.m_rst == 1#1 then 0#2 else if tickM == 1#1 then bresp0 else md.m_axil_bresp_reg,
    m_axil_bvalid_reg  :=
      if mIn.m_rst == 1#1 then 0#1 else if tickM == 1#1 then bvalidNext else md.m_axil_bvalid_reg,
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

/-- Exact closed-form step theorem relating `qAxilCdcWr.stepFn` to `wrSNext`, `wrMNext`, `wrOut`. -/
theorem stepCdcWr_spec (st : AxilCdcWrState) (inp : AxilCdcWrIn) :
    stepCdcWr st inp =
      ({ sDom := wrSNext inp.ticks.tick_s_clk inp.clkmode inp.s st.sDom st.mDom,
         mDom := wrMNext inp.ticks.tick_m_clk inp.clkmode inp.m st.sDom st.mDom },
       wrOut st) := by
  dsimp only [stepCdcWr, QSeqModule.stepFn, qAxilCdcWr, mkSeq, axilCdcWrStepFn, QFns.interp,
    axilCdcWrMooreOut, stepAxilCdcWrSDom, stepAxilCdcWrMDom, selectSyncFlag,
    QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    AxilCdcWrState.qtype, AxilCdcWrSDomState.qtype, AxilCdcWrMDomState.qtype,
    AxilCdcWrOut.qtype, AxilWrRsp.qtype, AxilWrReq.qtype, AxilAddr.qtype, AxilW.qtype, AxilB.qtype,
    AxilCdcWrState.toQ, AxilCdcWrSDomState.toQ, AxilCdcWrMDomState.toQ,
    AxilCdcWrIn.toQ, AxilCdcWrTicks.toQ, AxilCdcWrSIn.toQ, AxilCdcWrMIn.toQ,
    AxilWrReq.toQ, AxilWrRsp.toQ, AxilAddr.toQ, AxilW.toQ, AxilB.toQ,
    AxilCdcWrState.ofQ, AxilCdcWrSDomState.ofQ, AxilCdcWrMDomState.ofQ,
    AxilCdcWrOut.ofQ, AxilWrRsp.ofQ, AxilWrReq.ofQ, AxilAddr.ofQ, AxilW.ofQ, AxilB.ofQ,
    wrSNext, wrMNext, wrOut, syncTap]
  simp only [bv1_ne0_eq_eq1, bv1_and_eq1_eq, bv2_eq_eq0, bv1_not_eq1, bv1_ofBool_eq1,
    bv1_ofBool_eq0, Bool.and_assoc]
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

/-- The protocol phase of `axil_cdc_wr`, tracking independent `AW` and `W` handshakes on both
slave and master domains plus the `B` response. -/
inductive WrPhase where
  | idle     (bPend : Option (BitVec 2))
  | gotAw    (addr : BitVec 32) (prot : BitVec 3)
  | gotW     (data : BitVec 32) (strb : BitVec 4)
  | captured (addr : BitVec 32) (prot : BitVec 3) (data : BitVec 32) (strb : BitVec 4)
  | reqProp  (addr : BitVec 32) (prot : BitVec 3) (data : BitVec 32) (strb : BitVec 4)
  | mActive  (awPend : Option (BitVec 32 × BitVec 3)) (wPend : Option (BitVec 32 × BitVec 4))
  | mBGot    (resp : BitVec 2)
  | rspProp  (resp : BitVec 2)
  | reqClr   (bPend : Option (BitVec 2))
  | rspClr   (bPend : Option (BitVec 2))
  deriving DecidableEq

/-- `s_bvalid_reg` / `s_bresp_reg` match optional pending slave write response. -/
@[expose] def SBMatches (sd : AxilCdcWrSDomState) (bPend : Option (BitVec 2)) : Prop :=
  match bPend with
  | none => sd.s_axil_bvalid_reg = 0#1
  | some r => sd.s_axil_bvalid_reg = 1#1 ∧ sd.s_axil_bresp_reg = r

/-- `m_awvalid_reg` / `m_awaddr_reg` / `m_awprot_reg` match optional pending master AW request. -/
@[expose] def MAwMatches (md : AxilCdcWrMDomState) (aw : Option (BitVec 32 × BitVec 3)) : Prop :=
  match aw with
  | none => md.m_axil_awvalid_reg = 0#1
  | some (a, p) =>
      md.m_axil_awvalid_reg = 1#1 ∧ md.m_axil_awaddr_reg = a ∧ md.m_axil_awprot_reg = p

/-- `m_wvalid_reg` / `m_wdata_reg` / `m_wstrb_reg` match optional pending master W request. -/
@[expose] def MWMatches (md : AxilCdcWrMDomState) (w : Option (BitVec 32 × BitVec 4)) : Prop :=
  match w with
  | none => md.m_axil_wvalid_reg = 0#1
  | some (d, s) =>
      md.m_axil_wvalid_reg = 1#1 ∧ md.m_axil_wdata_reg = d ∧ md.m_axil_wstrb_reg = s

/-- Settled `clkmode` synchronizers on both clock domains. -/
@[expose] def ClkModeSettled (mode : BitVec 2) (st : AxilCdcWrState) : Prop :=
  st.sDom.m_clkmode_0 = mode ∧ st.sDom.m_clkmode_1 = mode ∧
  st.mDom.s_clkmode_0 = mode ∧ st.mDom.s_clkmode_1 = mode

/-- Full 4-phase toggle/synchronizer handshake invariant for `axil_cdc_wr` (all 4 `clkmode`s).
Note: in phases where `m_state_reg = 0` (`idle`, `gotAw`, `gotW`, `captured`, `reqProp`),
`m_axil_bvalid_reg` is intentionally unconstrained so the invariant unifies both the silicon
post-reset state (`m_axil_bvalid_reg = 0` from `axil_cdc_wr.v:235`) and post-transaction states
(`m_axil_bvalid_reg = 1`). -/
@[expose] def CdcWrInv (mode : BitVec 2) (st : AxilCdcWrState) (ph : WrPhase) : Prop :=
  ClkModeSettled mode st ∧
  let sd := st.sDom; let md := st.mDom
  match ph with
  | .idle bp =>
      sd.s_state_reg = 0#2 ∧ sd.s_flag_reg = 0#1 ∧
      sd.s_axil_awvalid_reg = 0#1 ∧ sd.s_axil_wvalid_reg = 0#1 ∧ SBMatches sd bp ∧
      md.m_state_reg = 0#2 ∧ md.m_flag_reg = 0#1 ∧
      md.m_axil_awvalid_reg = 0#1 ∧ md.m_axil_wvalid_reg = 0#1 ∧
      SyncLow mode md.s_flag_sync_reg_1 md.s_flag_sync_reg_2 ∧
      SyncLow mode sd.m_flag_sync_reg_1 sd.m_flag_sync_reg_2
  | .gotAw a p =>
      sd.s_state_reg = 0#2 ∧ sd.s_flag_reg = 0#1 ∧
      sd.s_axil_awvalid_reg = 1#1 ∧ sd.s_axil_awaddr_reg = a ∧ sd.s_axil_awprot_reg = p ∧
      sd.s_axil_wvalid_reg = 0#1 ∧ sd.s_axil_bvalid_reg = 0#1 ∧
      md.m_state_reg = 0#2 ∧ md.m_flag_reg = 0#1 ∧
      md.m_axil_awvalid_reg = 0#1 ∧ md.m_axil_wvalid_reg = 0#1 ∧
      SyncLow mode md.s_flag_sync_reg_1 md.s_flag_sync_reg_2 ∧
      SyncLow mode sd.m_flag_sync_reg_1 sd.m_flag_sync_reg_2
  | .gotW d s =>
      sd.s_state_reg = 0#2 ∧ sd.s_flag_reg = 0#1 ∧
      sd.s_axil_awvalid_reg = 0#1 ∧
      sd.s_axil_wvalid_reg = 1#1 ∧ sd.s_axil_wdata_reg = d ∧ sd.s_axil_wstrb_reg = s ∧
      sd.s_axil_bvalid_reg = 0#1 ∧
      md.m_state_reg = 0#2 ∧ md.m_flag_reg = 0#1 ∧
      md.m_axil_awvalid_reg = 0#1 ∧ md.m_axil_wvalid_reg = 0#1 ∧
      SyncLow mode md.s_flag_sync_reg_1 md.s_flag_sync_reg_2 ∧
      SyncLow mode sd.m_flag_sync_reg_1 sd.m_flag_sync_reg_2
  | .captured a p d s =>
      sd.s_state_reg = 0#2 ∧ sd.s_flag_reg = 0#1 ∧
      sd.s_axil_awvalid_reg = 1#1 ∧ sd.s_axil_awaddr_reg = a ∧ sd.s_axil_awprot_reg = p ∧
      sd.s_axil_wvalid_reg = 1#1 ∧ sd.s_axil_wdata_reg = d ∧ sd.s_axil_wstrb_reg = s ∧
      sd.s_axil_bvalid_reg = 0#1 ∧
      md.m_state_reg = 0#2 ∧ md.m_flag_reg = 0#1 ∧
      md.m_axil_awvalid_reg = 0#1 ∧ md.m_axil_wvalid_reg = 0#1 ∧
      SyncLow mode md.s_flag_sync_reg_1 md.s_flag_sync_reg_2 ∧
      SyncLow mode sd.m_flag_sync_reg_1 sd.m_flag_sync_reg_2
  | .reqProp a p d s =>
      sd.s_state_reg = 1#2 ∧ sd.s_flag_reg = 1#1 ∧
      sd.s_axil_awvalid_reg = 1#1 ∧ sd.s_axil_awaddr_reg = a ∧ sd.s_axil_awprot_reg = p ∧
      sd.s_axil_wvalid_reg = 1#1 ∧ sd.s_axil_wdata_reg = d ∧ sd.s_axil_wstrb_reg = s ∧
      sd.s_axil_bvalid_reg = 0#1 ∧
      md.m_state_reg = 0#2 ∧ md.m_flag_reg = 0#1 ∧
      md.m_axil_awvalid_reg = 0#1 ∧ md.m_axil_wvalid_reg = 0#1 ∧
      SyncRising mode md.s_flag_sync_reg_1 md.s_flag_sync_reg_2 ∧
      SyncLow mode sd.m_flag_sync_reg_1 sd.m_flag_sync_reg_2
  | .mActive aw w =>
      sd.s_state_reg = 1#2 ∧ sd.s_flag_reg = 1#1 ∧
      sd.s_axil_awvalid_reg = 1#1 ∧ sd.s_axil_wvalid_reg = 1#1 ∧ sd.s_axil_bvalid_reg = 0#1 ∧
      md.m_state_reg = 1#2 ∧ md.m_flag_reg = 0#1 ∧
      MAwMatches md aw ∧ MWMatches md w ∧ md.m_axil_bvalid_reg = 0#1 ∧
      SyncHigh mode md.s_flag_sync_reg_1 md.s_flag_sync_reg_2 ∧
      SyncLow mode sd.m_flag_sync_reg_1 sd.m_flag_sync_reg_2
  | .mBGot r =>
      sd.s_state_reg = 1#2 ∧ sd.s_flag_reg = 1#1 ∧
      sd.s_axil_awvalid_reg = 1#1 ∧ sd.s_axil_wvalid_reg = 1#1 ∧ sd.s_axil_bvalid_reg = 0#1 ∧
      md.m_state_reg = 1#2 ∧ md.m_flag_reg = 0#1 ∧
      md.m_axil_awvalid_reg = 0#1 ∧ md.m_axil_wvalid_reg = 0#1 ∧
      md.m_axil_bvalid_reg = 1#1 ∧ md.m_axil_bresp_reg = r ∧
      SyncHigh mode md.s_flag_sync_reg_1 md.s_flag_sync_reg_2 ∧
      SyncLow mode sd.m_flag_sync_reg_1 sd.m_flag_sync_reg_2
  | .rspProp r =>
      sd.s_state_reg = 1#2 ∧ sd.s_flag_reg = 1#1 ∧
      sd.s_axil_awvalid_reg = 1#1 ∧ sd.s_axil_wvalid_reg = 1#1 ∧ sd.s_axil_bvalid_reg = 0#1 ∧
      md.m_state_reg = 2#2 ∧ md.m_flag_reg = 1#1 ∧
      md.m_axil_awvalid_reg = 0#1 ∧ md.m_axil_wvalid_reg = 0#1 ∧
      md.m_axil_bvalid_reg = 1#1 ∧ md.m_axil_bresp_reg = r ∧
      SyncHigh mode md.s_flag_sync_reg_1 md.s_flag_sync_reg_2 ∧
      SyncRising mode sd.m_flag_sync_reg_1 sd.m_flag_sync_reg_2
  | .reqClr bp =>
      sd.s_state_reg = 2#2 ∧ sd.s_flag_reg = 0#1 ∧
      sd.s_axil_awvalid_reg = 1#1 ∧ sd.s_axil_wvalid_reg = 1#1 ∧ SBMatches sd bp ∧
      md.m_state_reg = 2#2 ∧ md.m_flag_reg = 1#1 ∧
      md.m_axil_awvalid_reg = 0#1 ∧ md.m_axil_wvalid_reg = 0#1 ∧ md.m_axil_bvalid_reg = 1#1 ∧
      SyncFalling mode md.s_flag_sync_reg_1 md.s_flag_sync_reg_2 ∧
      SyncHigh mode sd.m_flag_sync_reg_1 sd.m_flag_sync_reg_2
  | .rspClr bp =>
      sd.s_state_reg = 2#2 ∧ sd.s_flag_reg = 0#1 ∧
      sd.s_axil_awvalid_reg = 1#1 ∧ sd.s_axil_wvalid_reg = 1#1 ∧ SBMatches sd bp ∧
      md.m_state_reg = 0#2 ∧ md.m_flag_reg = 0#1 ∧
      md.m_axil_awvalid_reg = 0#1 ∧ md.m_axil_wvalid_reg = 0#1 ∧ md.m_axil_bvalid_reg = 1#1 ∧
      SyncLow mode md.s_flag_sync_reg_1 md.s_flag_sync_reg_2 ∧
      SyncFalling mode sd.m_flag_sync_reg_1 sd.m_flag_sync_reg_2

/-- **Reset + synchronizer-flush reachability & `m_bready = 1` quirk (`axil_cdc_wr.v:235`):**
from ANY arbitrary initial state `st0`, holding `s_rst = 1, m_rst = 1, clkmode = mode` across 3
ticks reaches `CdcWrInv mode st3 (.idle none)` with `s_awready = 1`, `s_wready = 1`,
`s_b.valid = 0`, `m_aw.valid = 0`, `m_w.valid = 0`, and — reflecting the silicon async-clear
override on `m_axil_bvalid_reg` — `m_bready = 1` (contrast `CdcRd`'s `m_rready = 0`). -/
theorem cdcWr_reset_reaches_inv (st0 : AxilCdcWrState) (mode : BitVec 2)
    (sReq : AxilWrReq) (mRsp : AxilWrRsp) :
    let rstIn : AxilCdcWrIn :=
      { ticks := { tick_s_clk := 1#1, tick_m_clk := 1#1 },
        clkmode := mode,
        s := { s_rst := 1#1, s := sReq },
        m := { m_rst := 1#1, m := mRsp } }
    let st1 := (stepCdcWr st0 rstIn).1
    let st2 := (stepCdcWr st1 rstIn).1
    let st3 := (stepCdcWr st2 rstIn).1
    CdcWrInv mode st3 (.idle none) ∧
    (wrOut st3).s.awready = 1#1 ∧
    (wrOut st3).s.wready = 1#1 ∧
    (wrOut st3).s.b.valid = 0#1 ∧
    (wrOut st3).m.aw.valid = 0#1 ∧
    (wrOut st3).m.w.valid = 0#1 ∧
    (wrOut st3).m.bready = 1#1 := by
  dsimp only
  rw [stepCdcWr_spec, stepCdcWr_spec, stepCdcWr_spec]
  simp [CdcWrInv, ClkModeSettled, SBMatches, SyncLow, wrOut, wrSNext, wrMNext]

/-- Next-phase transition function for `CdcWrInv`. -/
@[expose] def nextWrPhase (mode : BitVec 2) (st : AxilCdcWrState) (inp : AxilCdcWrIn) :
    WrPhase → WrPhase
  | .idle none =>
      if inp.ticks.tick_s_clk == 1#1 then
        if inp.s.s.aw.valid == 1#1 then
          if inp.s.s.w.valid == 1#1 then
            .captured inp.s.s.aw.addr inp.s.s.aw.prot inp.s.s.w.data inp.s.s.w.strb
          else .gotAw inp.s.s.aw.addr inp.s.s.aw.prot
        else if inp.s.s.w.valid == 1#1 then
          .gotW inp.s.s.w.data inp.s.s.w.strb
        else .idle none
      else .idle none
  | .idle (some r) =>
      if inp.ticks.tick_s_clk == 1#1 && inp.s.s.bready == 1#1 then .idle none else .idle (some r)
  | .gotAw a p =>
      if inp.ticks.tick_s_clk == 1#1 && inp.s.s.w.valid == 1#1 then
        .captured a p inp.s.s.w.data inp.s.s.w.strb
      else .gotAw a p
  | .gotW d s =>
      if inp.ticks.tick_s_clk == 1#1 && inp.s.s.aw.valid == 1#1 then
        .captured inp.s.s.aw.addr inp.s.s.aw.prot d s
      else .gotW d s
  | .captured a p d s =>
      if inp.ticks.tick_s_clk == 1#1 then .reqProp a p d s else .captured a p d s
  | .reqProp a p d s =>
      let sTap := syncTap mode st.mDom.s_flag_sync_reg_2 st.mDom.s_flag_sync_reg_1 1#1
      if inp.ticks.tick_m_clk == 1#1 && sTap == 1#1 then
        .mActive (some (a, p)) (some (d, s))
      else .reqProp a p d s
  | .mActive aw w =>
      if inp.ticks.tick_m_clk == 1#1 then
        let aw' := match aw with
          | none => none
          | some x => if inp.m.m.awready == 1#1 then none else some x
        let w' := match w with
          | none => none
          | some y => if inp.m.m.wready == 1#1 then none else some y
        if inp.m.m.b.valid == 1#1 then .mBGot inp.m.m.b.resp else .mActive aw' w'
      else .mActive aw w
  | .mBGot r =>
      if inp.ticks.tick_m_clk == 1#1 then .rspProp r else .mBGot r
  | .rspProp r =>
      let mTap := syncTap mode st.sDom.m_flag_sync_reg_2 st.sDom.m_flag_sync_reg_1 1#1
      if inp.ticks.tick_s_clk == 1#1 && mTap == 1#1 then .reqClr (some r) else .rspProp r
  | .reqClr bp =>
      let bp' := match bp with
        | none => none
        | some r => if inp.ticks.tick_s_clk == 1#1 && inp.s.s.bready == 1#1 then none else some r
      let sTap := syncTap mode st.mDom.s_flag_sync_reg_2 st.mDom.s_flag_sync_reg_1 0#1
      if inp.ticks.tick_m_clk == 1#1 && sTap == 0#1 then .rspClr bp' else .reqClr bp'
  | .rspClr bp =>
      let bp' := match bp with
        | none => none
        | some r => if inp.ticks.tick_s_clk == 1#1 && inp.s.s.bready == 1#1 then none else some r
      let mTap := syncTap mode st.sDom.m_flag_sync_reg_2 st.sDom.m_flag_sync_reg_1 0#1
      if inp.ticks.tick_s_clk == 1#1 && mTap == 0#1 then .idle bp' else .rspClr bp'

/-- AXI4-Lite protocol compliance condition for the downstream write slave on a step:
in active operation (`s_rst = m_rst = 0`, constant `clkmode = mode`), the downstream slave only
asserts `m_b.valid = 1` when an active write transaction has completed both `AW` and `W`
handshakes (`m_state_reg = 1`, and neither `m_awvalid_reg = 1 ∧ m_awready = 0` nor
`m_wvalid_reg = 1 ∧ m_wready = 0`). In particular, it does not emit a spurious `m_b.valid = 1`
while `m_state_reg = 0` (when `m_bready` is `1` immediately after reset). -/
@[expose] def WrStepOk (mode : BitVec 2) (st : AxilCdcWrState) (inp : AxilCdcWrIn) : Prop :=
  inp.s.s_rst = 0#1 ∧ inp.m.m_rst = 0#1 ∧ inp.clkmode = mode ∧
  (inp.m.m.b.valid = 1#1 →
    st.mDom.m_state_reg = 1#2 ∧
    (st.mDom.m_axil_awvalid_reg = 1#1 → inp.m.m.awready = 1#1) ∧
    (st.mDom.m_axil_wvalid_reg = 1#1 → inp.m.m.wready = 1#1))

private theorem clkModeSettled_step {mode : BitVec 2} {st : AxilCdcWrState} {inp : AxilCdcWrIn}
    (hSet : ClkModeSettled mode st) (hMode : inp.clkmode = mode) :
    ClkModeSettled mode
      { sDom := wrSNext inp.ticks.tick_s_clk inp.clkmode inp.s st.sDom st.mDom,
        mDom := wrMNext inp.ticks.tick_m_clk inp.clkmode inp.m st.sDom st.mDom } := by
  rcases hSet with ⟨h1, h2, h3, h4⟩
  dsimp only [ClkModeSettled, wrSNext, wrMNext]
  rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
  rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
  simp [hs, hm, h1, h2, h3, h4, hMode]

private theorem wrMNext_noTick (clkmode : BitVec 2) (mIn : AxilCdcWrMIn)
    (sd : AxilCdcWrSDomState) (md : AxilCdcWrMDomState) (hRst : mIn.m_rst = 0#1) :
    wrMNext 0#1 clkmode mIn sd md = md := by
  cases md; simp [wrMNext, hRst]

/-- **Inductive preservation of `CdcWrInv` under arbitrary independent clock ticks
`(tick_s_clk, tick_m_clk) ∈ {0, 1}²` and all 4 `clkmode` settings (`00`, `01`, `10`, `11`).** -/
theorem cdcWrInv_step (mode : BitVec 2) (st : AxilCdcWrState) (inp : AxilCdcWrIn) (ph : WrPhase)
    (hInv : CdcWrInv mode st ph) (hOk : WrStepOk mode st inp) :
    CdcWrInv mode (stepCdcWr st inp).1 (nextWrPhase mode st inp ph) := by
  rcases hOk with ⟨hsRst, hmRst, hMode, hSlave⟩
  rcases hInv with ⟨hClk, hPh⟩
  rw [stepCdcWr_spec]
  have hClk' := clkModeSettled_step hClk hMode
  rcases hClk with ⟨hcm0, hcm1, hcs0, hcs1⟩
  refine ⟨hClk', ?_⟩
  cases ph with
  | idle bp =>
    rcases hPh with ⟨hsSt, hsFl, hsAwv, hsWv, hSb, hmSt, hmFl, hmAwv, hmWv, hSL, hML⟩
    have hSTap := syncLow_tap hSL
    have hMTap := syncLow_tap hML
    have hSL' := syncLow_step hSL
    have hML' := syncLow_step hML
    cases bp with
    | none =>
      dsimp only [SBMatches] at hSb
      rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
      rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
      rcases bv1_cases inp.s.s.aw.valid with hawv | hawv <;>
      rcases bv1_cases inp.s.s.w.valid with hwv | hwv <;>
      simp [nextWrPhase, wrSNext, wrMNext, SBMatches, hs, hm, hawv, hwv, hsRst, hmRst,
            hcm1, hcs1, hsSt, hsFl, hsAwv, hsWv, hSb, hmSt, hmFl, hmAwv, hmWv, hSTap, hMTap,
            hSL, hML, hSL', hML']
    | some r =>
      rcases hSb with ⟨hsBv, hsBr⟩
      rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
      rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
      rcases bv1_cases inp.s.s.bready with hbr | hbr <;>
      simp [nextWrPhase, wrSNext, wrMNext, SBMatches, hs, hm, hbr, hsRst, hmRst,
            hcm1, hcs1, hsSt, hsFl, hsAwv, hsWv, hsBv, hsBr, hmSt, hmFl, hmAwv, hmWv,
            hSTap, hMTap, hSL, hML, hSL', hML']
  | gotAw a p =>
    rcases hPh with ⟨hsSt, hsFl, hsAwv, hsAa, hsAp, hsWv, hsBv, hmSt, hmFl, hmAwv, hmWv, hSL, hML⟩
    have hSTap := syncLow_tap hSL; have hMTap := syncLow_tap hML
    have hSL' := syncLow_step hSL; have hML' := syncLow_step hML
    rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
    rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
    rcases bv1_cases inp.s.s.w.valid with hwv | hwv <;>
    simp [nextWrPhase, wrSNext, wrMNext, hs, hm, hwv, hsRst, hmRst, hcm1, hcs1,
          hsSt, hsFl, hsAwv, hsAa, hsAp, hsWv, hsBv, hmSt, hmFl, hmAwv, hmWv,
          hSTap, hMTap, hSL, hML, hSL', hML']
  | gotW d s =>
    rcases hPh with ⟨hsSt, hsFl, hsAwv, hsWv, hsWd, hsWs, hsBv, hmSt, hmFl, hmAwv, hmWv, hSL, hML⟩
    have hSTap := syncLow_tap hSL; have hMTap := syncLow_tap hML
    have hSL' := syncLow_step hSL; have hML' := syncLow_step hML
    rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
    rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
    rcases bv1_cases inp.s.s.aw.valid with hawv | hawv <;>
    simp [nextWrPhase, wrSNext, wrMNext, hs, hm, hawv, hsRst, hmRst, hcm1, hcs1,
          hsSt, hsFl, hsAwv, hsWv, hsWd, hsWs, hsBv, hmSt, hmFl, hmAwv, hmWv,
          hSTap, hMTap, hSL, hML, hSL', hML']
  | captured a p d s =>
    rcases hPh with ⟨hsSt, hsFl, hsAwv, hsAa, hsAp, hsWv, hsWd, hsWs, hsBv,
      hmSt, hmFl, hmAwv, hmWv, hSL, hML⟩
    have hSTap := syncLow_tap hSL; have hMTap := syncLow_tap hML
    have hSL' := syncLow_step hSL; have hML' := syncLow_step hML
    have hSR0 := syncLow_to_rising hSL; have hSR1 := syncLow_to_rising hSL'
    rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
    rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
    simp [nextWrPhase, wrSNext, wrMNext, hs, hm, hsRst, hmRst, hcm1, hcs1,
          hsSt, hsFl, hsAwv, hsAa, hsAp, hsWv, hsWd, hsWs, hsBv, hmSt, hmFl, hmAwv, hmWv,
          hSTap, hMTap, hSL, hML, hSL', hML', hSR0, hSR1]
  | reqProp a p d s =>
    rcases hPh with ⟨hsSt, hsFl, hsAwv, hsAa, hsAp, hsWv, hsWd, hsWs, hsBv,
      hmSt, hmFl, hmAwv, hmWv, hSR, hML⟩
    have hMTap := syncLow_tap hML; have hML' := syncLow_step hML
    rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
    rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
    cases hST : syncTap mode st.mDom.s_flag_sync_reg_2 st.mDom.s_flag_sync_reg_1 1#1 == 1#1 with
    | false =>
      have hST0 : syncTap mode st.mDom.s_flag_sync_reg_2 st.mDom.s_flag_sync_reg_1 1#1 = 0#1 := by
        rcases bv1_cases (syncTap mode st.mDom.s_flag_sync_reg_2 st.mDom.s_flag_sync_reg_1 1#1)
          with h0 | h1
        · exact h0
        · rw [h1] at hST; exact absurd hST (by decide)
      simp [nextWrPhase, wrSNext, wrMNext, hs, hm, hST0, hsRst, hmRst, hcm1, hcs1,
            hsSt, hsFl, hsAwv, hsAa, hsAp, hsWv, hsWd, hsWs, hsBv, hmSt, hmFl, hmAwv, hmWv,
            hMTap, syncRising_step, hSR, hML, hML']
    | true =>
      have hST1 : syncTap mode st.mDom.s_flag_sync_reg_2 st.mDom.s_flag_sync_reg_1 1#1 = 1#1 :=
        eq_of_beq hST
      have hSH := syncRising_tap1_to_high hSR hST1
      simp [nextWrPhase, wrSNext, wrMNext, MAwMatches, MWMatches, hs, hm, hST1, hsRst, hmRst,
            hcm1, hcs1, hsSt, hsFl, hsAwv, hsAa, hsAp, hsWv, hsWd, hsWs, hsBv, hmSt, hmFl,
            hmAwv, hmWv, hMTap, hSH, hSR, hML, hML']
  | mActive aw w =>
    rcases hPh with ⟨hsSt, hsFl, hsAwv, hsWv, hsBv, hmSt, hmFl, hMAw, hMW, hmBv, hSH, hML⟩
    have hSTap := syncHigh_tap hSH; have hMTap := syncLow_tap hML
    have hSH' := syncHigh_step hSH; have hML' := syncLow_step hML
    rcases bv1_cases inp.ticks.tick_s_clk with hs | hs
    · rcases bv1_cases inp.ticks.tick_m_clk with hm | hm
      · dsimp only [nextWrPhase]
        rw [hm, wrMNext_noTick _ _ _ _ hmRst]
        simp [wrSNext, hs, hsRst, hsSt, hsFl, hsAwv, hsWv, hsBv,
              hmSt, hmFl, hMAw, hMW, hmBv, hSH, hML]
      · rcases bv1_cases inp.m.m.b.valid with hbv | hbv
        · cases aw with
          | none =>
            dsimp only [MAwMatches] at hMAw
            cases w with
            | none =>
              dsimp only [MWMatches] at hMW
              simp [nextWrPhase, wrSNext, wrMNext, MAwMatches, MWMatches, hs, hm, hbv, hsRst,
                    hmRst, hcs1, hsSt, hsFl, hsAwv, hsWv, hsBv, hmSt, hmFl, hMAw, hMW,
                    hmBv, hSTap, hSH', hML]
            | some y =>
              rcases y with ⟨d, s⟩; rcases hMW with ⟨hmWv, hmWd, hmWs⟩
              rcases bv1_cases inp.m.m.wready with hwr | hwr <;>
              simp [nextWrPhase, wrSNext, wrMNext, MAwMatches, MWMatches, hs, hm, hbv, hwr, hsRst,
                    hmRst, hcs1, hsSt, hsFl, hsAwv, hsWv, hsBv, hmSt, hmFl, hMAw, hmWv,
                    hmWd, hmWs, hmBv, hSTap, hSH', hML]
          | some x =>
            rcases x with ⟨a, p⟩; rcases hMAw with ⟨hmAwv, hmAa, hmAp⟩
            cases w with
            | none =>
              dsimp only [MWMatches] at hMW
              rcases bv1_cases inp.m.m.awready with hawr | hawr <;>
              simp [nextWrPhase, wrSNext, wrMNext, MAwMatches, MWMatches, hs, hm, hbv, hawr, hsRst,
                    hmRst, hcs1, hsSt, hsFl, hsAwv, hsWv, hsBv, hmSt, hmFl, hmAwv, hmAa,
                    hmAp, hMW, hmBv, hSTap, hSH', hML]
            | some y =>
              rcases y with ⟨d, s⟩; rcases hMW with ⟨hmWv, hmWd, hmWs⟩
              rcases bv1_cases inp.m.m.awready with hawr | hawr <;>
              rcases bv1_cases inp.m.m.wready with hwr | hwr <;>
              simp [nextWrPhase, wrSNext, wrMNext, MAwMatches, MWMatches, hs, hm, hbv, hawr, hwr,
                    hsRst, hmRst, hcs1, hsSt, hsFl, hsAwv, hsWv, hsBv, hmSt, hmFl, hmAwv,
                    hmAa, hmAp, hmWv, hmWd, hmWs, hmBv, hSTap, hSH', hML]
        · have ⟨_, hAwR, hWR⟩ := hSlave hbv
          have hmAw0 : (st.mDom.m_axil_awvalid_reg &&& ~~~inp.m.m.awready) = 0#1 := by
            rcases bv1_cases st.mDom.m_axil_awvalid_reg with h0 | h1
            · simp [h0]
            · simp [h1, hAwR h1]
          have hmW0 : (st.mDom.m_axil_wvalid_reg &&& ~~~inp.m.m.wready) = 0#1 := by
            rcases bv1_cases st.mDom.m_axil_wvalid_reg with h0 | h1
            · simp [h0]
            · simp [h1, hWR h1]
          simp [nextWrPhase, wrSNext, wrMNext, hs, hm, hbv, hsRst, hmRst, hcs1,
                hsSt, hsFl, hsAwv, hsWv, hsBv, hmSt, hmFl, hmAw0, hmW0, hmBv, hSTap,
                hSH', hML]
    · rcases bv1_cases inp.ticks.tick_m_clk with hm | hm
      · dsimp only [nextWrPhase]
        rw [hm, wrMNext_noTick _ _ _ _ hmRst]
        simp [wrSNext, hs, hsRst, hcm1, hsSt, hsFl, hsAwv, hsWv, hsBv,
              hmSt, hmFl, hMAw, hMW, hmBv, hMTap, hSH, hML']
      · rcases bv1_cases inp.m.m.b.valid with hbv | hbv
        · cases aw with
          | none =>
            dsimp only [MAwMatches] at hMAw
            cases w with
            | none =>
              dsimp only [MWMatches] at hMW
              simp [nextWrPhase, wrSNext, wrMNext, MAwMatches, MWMatches, hs, hm, hbv, hsRst,
                    hmRst, hcm1, hcs1, hsSt, hsFl, hsAwv, hsWv, hsBv, hmSt, hmFl, hMAw, hMW,
                    hmBv, hSTap, hMTap, hSH', hML']
            | some y =>
              rcases y with ⟨d, s⟩; rcases hMW with ⟨hmWv, hmWd, hmWs⟩
              rcases bv1_cases inp.m.m.wready with hwr | hwr <;>
              simp [nextWrPhase, wrSNext, wrMNext, MAwMatches, MWMatches, hs, hm, hbv, hwr, hsRst,
                    hmRst, hcm1, hcs1, hsSt, hsFl, hsAwv, hsWv, hsBv, hmSt, hmFl, hMAw, hmWv,
                    hmWd, hmWs, hmBv, hSTap, hMTap, hSH', hML']
          | some x =>
            rcases x with ⟨a, p⟩; rcases hMAw with ⟨hmAwv, hmAa, hmAp⟩
            cases w with
            | none =>
              dsimp only [MWMatches] at hMW
              rcases bv1_cases inp.m.m.awready with hawr | hawr <;>
              simp [nextWrPhase, wrSNext, wrMNext, MAwMatches, MWMatches, hs, hm, hbv, hawr, hsRst,
                    hmRst, hcm1, hcs1, hsSt, hsFl, hsAwv, hsWv, hsBv, hmSt, hmFl, hmAwv, hmAa,
                    hmAp, hMW, hmBv, hSTap, hMTap, hSH', hML']
            | some y =>
              rcases y with ⟨d, s⟩; rcases hMW with ⟨hmWv, hmWd, hmWs⟩
              rcases bv1_cases inp.m.m.awready with hawr | hawr <;>
              rcases bv1_cases inp.m.m.wready with hwr | hwr <;>
              simp [nextWrPhase, wrSNext, wrMNext, MAwMatches, MWMatches, hs, hm, hbv, hawr, hwr,
                    hsRst, hmRst, hcm1, hcs1, hsSt, hsFl, hsAwv, hsWv, hsBv, hmSt, hmFl, hmAwv,
                    hmAa, hmAp, hmWv, hmWd, hmWs, hmBv, hSTap, hMTap, hSH', hML']
        · have ⟨_, hAwR, hWR⟩ := hSlave hbv
          have hmAw0 : (st.mDom.m_axil_awvalid_reg &&& ~~~inp.m.m.awready) = 0#1 := by
            rcases bv1_cases st.mDom.m_axil_awvalid_reg with h0 | h1
            · simp [h0]
            · simp [h1, hAwR h1]
          have hmW0 : (st.mDom.m_axil_wvalid_reg &&& ~~~inp.m.m.wready) = 0#1 := by
            rcases bv1_cases st.mDom.m_axil_wvalid_reg with h0 | h1
            · simp [h0]
            · simp [h1, hWR h1]
          simp [nextWrPhase, wrSNext, wrMNext, hs, hm, hbv, hsRst, hmRst, hcm1, hcs1,
                hsSt, hsFl, hsAwv, hsWv, hsBv, hmSt, hmFl, hmAw0, hmW0, hmBv, hSTap, hMTap,
                hSH', hML']
  | mBGot r =>
    rcases hPh with ⟨hsSt, hsFl, hsAwv, hsWv, hsBv, hmSt, hmFl, hmAwv, hmWv, hmBv, hmBr, hSH, hML⟩
    have hSTap := syncHigh_tap hSH; have hMTap := syncLow_tap hML
    have hSH' := syncHigh_step hSH; have hML' := syncLow_step hML
    have hMR0 := syncLow_to_rising hML; have hMR1 := syncLow_to_rising hML'
    rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
    rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
    simp [nextWrPhase, wrSNext, wrMNext, hs, hm, hsRst, hmRst, hcm1, hcs1,
          hsSt, hsFl, hsAwv, hsWv, hsBv, hmSt, hmFl, hmAwv, hmWv, hmBv, hmBr, hSTap, hMTap,
          hSH, hML, hSH', hML', hMR0, hMR1]
  | rspProp r =>
    rcases hPh with ⟨hsSt, hsFl, hsAwv, hsWv, hsBv, hmSt, hmFl, hmAwv, hmWv, hmBv, hmBr, hSH, hMR⟩
    have hSTap := syncHigh_tap hSH; have hSH' := syncHigh_step hSH
    have hSF0 := syncHigh_to_falling hSH; have hSF1 := syncHigh_to_falling hSH'
    rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
    rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
    cases hMT : syncTap mode st.sDom.m_flag_sync_reg_2 st.sDom.m_flag_sync_reg_1 1#1 == 1#1 with
    | false =>
      have hMT0 : syncTap mode st.sDom.m_flag_sync_reg_2 st.sDom.m_flag_sync_reg_1 1#1 = 0#1 := by
        rcases bv1_cases (syncTap mode st.sDom.m_flag_sync_reg_2 st.sDom.m_flag_sync_reg_1 1#1)
          with h0 | h1
        · exact h0
        · rw [h1] at hMT; exact absurd hMT (by decide)
      simp [nextWrPhase, wrSNext, wrMNext, hs, hm, hMT0, hsRst, hmRst, hcm1, hcs1,
            hsSt, hsFl, hsAwv, hsWv, hsBv, hmSt, hmFl, hmAwv, hmWv, hmBv, hmBr, hSTap,
            syncRising_step, hSH, hSH', hMR]
    | true =>
      have hMT1 : syncTap mode st.sDom.m_flag_sync_reg_2 st.sDom.m_flag_sync_reg_1 1#1 = 1#1 :=
        eq_of_beq hMT
      have hMH := syncRising_tap1_to_high hMR hMT1
      simp [nextWrPhase, wrSNext, wrMNext, SBMatches, hs, hm, hMT1, hsRst, hmRst, hcm1, hcs1,
            hsSt, hsFl, hsAwv, hsWv, hsBv, hmSt, hmFl, hmAwv, hmWv, hmBv, hmBr, hSTap,
            hMH, hSH, hSH', hSF0, hSF1, hMR]
  | reqClr bp =>
    rcases hPh with ⟨hsSt, hsFl, hsAwv, hsWv, hSb, hmSt, hmFl, hmAwv, hmWv, hmBv, hSF, hMH⟩
    have hMTap := syncHigh_tap hMH; have hMH' := syncHigh_step hMH
    have hMF0 := syncHigh_to_falling hMH; have hMF1 := syncHigh_to_falling hMH'
    cases hST : syncTap mode st.mDom.s_flag_sync_reg_2 st.mDom.s_flag_sync_reg_1 0#1 == 0#1 with
    | false =>
      have hST1 : syncTap mode st.mDom.s_flag_sync_reg_2 st.mDom.s_flag_sync_reg_1 0#1 = 1#1 := by
        rcases bv1_cases (syncTap mode st.mDom.s_flag_sync_reg_2 st.mDom.s_flag_sync_reg_1 0#1)
          with h0 | h1
        · rw [h0] at hST; exact absurd hST (by decide)
        · exact h1
      cases bp with
      | none =>
        dsimp only [SBMatches] at hSb
        rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
        rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
        simp [nextWrPhase, wrSNext, wrMNext, SBMatches, hs, hm, hST1, hsRst, hmRst,
              hcm1, hcs1, hsSt, hsFl, hsAwv, hsWv, hSb, hmSt, hmFl, hmAwv, hmWv, hmBv,
              hMTap, syncFalling_step, hSF, hMH, hMH']
      | some r =>
        rcases hSb with ⟨hsBv, hsBr⟩
        rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
        rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
        rcases bv1_cases inp.s.s.bready with hbr | hbr <;>
        simp [nextWrPhase, wrSNext, wrMNext, SBMatches, hs, hm, hbr, hST1, hsRst, hmRst,
              hcm1, hcs1, hsSt, hsFl, hsAwv, hsWv, hsBv, hsBr, hmSt, hmFl, hmAwv, hmWv, hmBv,
              hMTap, syncFalling_step, hSF, hMH, hMH']
    | true =>
      have hST0 : syncTap mode st.mDom.s_flag_sync_reg_2 st.mDom.s_flag_sync_reg_1 0#1 = 0#1 :=
        eq_of_beq hST
      have hSL := syncFalling_tap0_to_low hSF hST0
      cases bp with
      | none =>
        dsimp only [SBMatches] at hSb
        rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
        rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
        simp [nextWrPhase, wrSNext, wrMNext, SBMatches, hs, hm, hST0, hsRst, hmRst,
              hcm1, hcs1, hsSt, hsFl, hsAwv, hsWv, hSb, hmSt, hmFl, hmAwv, hmWv, hmBv,
              hMTap, hSL, hMH, hMH', hMF0, hMF1, hSF]
      | some r =>
        rcases hSb with ⟨hsBv, hsBr⟩
        rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
        rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
        rcases bv1_cases inp.s.s.bready with hbr | hbr <;>
        simp [nextWrPhase, wrSNext, wrMNext, SBMatches, hs, hm, hbr, hST0, hsRst, hmRst,
              hcm1, hcs1, hsSt, hsFl, hsAwv, hsWv, hsBv, hsBr, hmSt, hmFl, hmAwv, hmWv, hmBv,
              hMTap, hSL, hMH, hMH', hMF0, hMF1, hSF]
  | rspClr bp =>
    rcases hPh with ⟨hsSt, hsFl, hsAwv, hsWv, hSb, hmSt, hmFl, hmAwv, hmWv, hmBv, hSL, hMF⟩
    have hSTap := syncLow_tap hSL; have hSL' := syncLow_step hSL
    cases hMT : syncTap mode st.sDom.m_flag_sync_reg_2 st.sDom.m_flag_sync_reg_1 0#1 == 0#1 with
    | false =>
      have hMT1 : syncTap mode st.sDom.m_flag_sync_reg_2 st.sDom.m_flag_sync_reg_1 0#1 = 1#1 := by
        rcases bv1_cases (syncTap mode st.sDom.m_flag_sync_reg_2 st.sDom.m_flag_sync_reg_1 0#1)
          with h0 | h1
        · rw [h0] at hMT; exact absurd hMT (by decide)
        · exact h1
      cases bp with
      | none =>
        dsimp only [SBMatches] at hSb
        rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
        rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
        simp [nextWrPhase, wrSNext, wrMNext, SBMatches, hs, hm, hMT1, hsRst, hmRst,
              hcm1, hcs1, hsSt, hsFl, hsAwv, hsWv, hSb, hmSt, hmFl, hmAwv, hmWv, hmBv,
              hSTap, syncFalling_step, hSL, hSL', hMF]
      | some r =>
        rcases hSb with ⟨hsBv, hsBr⟩
        rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
        rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
        rcases bv1_cases inp.s.s.bready with hbr | hbr <;>
        simp [nextWrPhase, wrSNext, wrMNext, SBMatches, hs, hm, hbr, hMT1, hsRst, hmRst,
              hcm1, hcs1, hsSt, hsFl, hsAwv, hsWv, hsBv, hsBr, hmSt, hmFl, hmAwv, hmWv, hmBv,
              hSTap, syncFalling_step, hSL, hSL', hMF]
    | true =>
      have hMT0 : syncTap mode st.sDom.m_flag_sync_reg_2 st.sDom.m_flag_sync_reg_1 0#1 = 0#1 :=
        eq_of_beq hMT
      have hML := syncFalling_tap0_to_low hMF hMT0
      cases bp with
      | none =>
        dsimp only [SBMatches] at hSb
        rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
        rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
        simp [nextWrPhase, wrSNext, wrMNext, SBMatches, hs, hm, hMT0, hsRst, hmRst,
              hcm1, hcs1, hsSt, hsFl, hsAwv, hsWv, hSb, hmSt, hmFl, hmAwv, hmWv, hmBv,
              hSTap, hML, hSL, hSL', hMF]
      | some r =>
        rcases hSb with ⟨hsBv, hsBr⟩
        rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
        rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
        rcases bv1_cases inp.s.s.bready with hbr | hbr <;>
        simp [nextWrPhase, wrSNext, wrMNext, SBMatches, hs, hm, hbr, hMT0, hsRst, hmRst,
              hcm1, hcs1, hsSt, hsFl, hsAwv, hsWv, hsBv, hsBr, hmSt, hmFl, hmAwv, hmWv, hmBv,
              hSTap, hML, hSL, hSL', hMF]

/-! ## 7. CDC Payload Stability (No Bit Sampled While It Can Change) (`<= std3`) -/

/-- **Write-request payload CDC stability:** on ANY step from a reachable state (`CdcWrInv`),
whenever `m_clk` samples `s_axil_{awaddr,awprot,wdata,wstrb}_reg`
(`m_state_reg = 0 ∧ sFlagTarget = 1`), both `s_axil_awvalid_reg = 1` and `s_axil_wvalid_reg = 1`,
so `s_clk` CANNOT modify any of the 4 request payload registers on that cycle (even on a
simultaneous `(tick_s_clk = 1, tick_m_clk = 1)` step), and `m_clk` latches the exact payload. -/
theorem cdcWr_req_payload_stable_on_sample
    (mode : BitVec 2) (st : AxilCdcWrState) (inp : AxilCdcWrIn) (ph : WrPhase)
    (hInv : CdcWrInv mode st ph) (hOk : WrStepOk mode st inp)
    (hTickM : inp.ticks.tick_m_clk = 1#1)
    (hSample : st.mDom.m_state_reg = 0#2 ∧
      syncTap st.mDom.s_clkmode_1 st.mDom.s_flag_sync_reg_2 st.mDom.s_flag_sync_reg_1
        st.sDom.s_flag_reg = 1#1) :
    (stepCdcWr st inp).1.sDom.s_axil_awaddr_reg = st.sDom.s_axil_awaddr_reg ∧
    (stepCdcWr st inp).1.sDom.s_axil_awprot_reg = st.sDom.s_axil_awprot_reg ∧
    (stepCdcWr st inp).1.sDom.s_axil_wdata_reg  = st.sDom.s_axil_wdata_reg ∧
    (stepCdcWr st inp).1.sDom.s_axil_wstrb_reg  = st.sDom.s_axil_wstrb_reg ∧
    (stepCdcWr st inp).1.mDom.m_axil_awaddr_reg = st.sDom.s_axil_awaddr_reg ∧
    (stepCdcWr st inp).1.mDom.m_axil_awprot_reg = st.sDom.s_axil_awprot_reg ∧
    (stepCdcWr st inp).1.mDom.m_axil_wdata_reg  = st.sDom.s_axil_wdata_reg ∧
    (stepCdcWr st inp).1.mDom.m_axil_wstrb_reg  = st.sDom.s_axil_wstrb_reg := by
  rcases hOk with ⟨hsRst, hmRst, _, _⟩
  rcases hInv with ⟨⟨_, _, _, hcs1⟩, hPh⟩
  rcases hSample with ⟨hmSt0, hTap1⟩
  have hValids : st.sDom.s_axil_awvalid_reg = 1#1 ∧ st.sDom.s_axil_wvalid_reg = 1#1 := by
    cases ph with
    | idle _ =>
      rcases hPh with ⟨_, hsFl, _, _, _, _, _, _, _, hSL, _⟩
      rw [hcs1, hsFl, syncLow_tap hSL] at hTap1; exact absurd hTap1 (by decide)
    | gotAw _ _ =>
      rcases hPh with ⟨_, hsFl, _, _, _, _, _, _, _, _, _, hSL, _⟩
      rw [hcs1, hsFl, syncLow_tap hSL] at hTap1; exact absurd hTap1 (by decide)
    | gotW _ _ =>
      rcases hPh with ⟨_, hsFl, _, _, _, _, _, _, _, _, _, hSL, _⟩
      rw [hcs1, hsFl, syncLow_tap hSL] at hTap1; exact absurd hTap1 (by decide)
    | captured _ _ _ _ =>
      rcases hPh with ⟨_, hsFl, _, _, _, _, _, _, _, _, _, _, _, hSL, _⟩
      rw [hcs1, hsFl, syncLow_tap hSL] at hTap1; exact absurd hTap1 (by decide)
    | reqProp _ _ _ _ =>
      rcases hPh with ⟨_, _, hsAwv, _, _, hsWv, _, _, _, _, _, _, _, _, _⟩
      exact ⟨hsAwv, hsWv⟩
    | mActive _ _ =>
      rcases hPh with ⟨_, _, _, _, _, hmSt, _, _, _, _, _, _⟩
      rw [hmSt] at hmSt0; exact absurd hmSt0 (by decide)
    | mBGot _ =>
      rcases hPh with ⟨_, _, _, _, _, hmSt, _, _, _, _, _, _, _⟩
      rw [hmSt] at hmSt0; exact absurd hmSt0 (by decide)
    | rspProp _ =>
      rcases hPh with ⟨_, _, _, _, _, hmSt, _, _, _, _, _, _, _⟩
      rw [hmSt] at hmSt0; exact absurd hmSt0 (by decide)
    | reqClr _ =>
      rcases hPh with ⟨_, _, _, _, _, hmSt, _, _, _, _, _, _⟩
      rw [hmSt] at hmSt0; exact absurd hmSt0 (by decide)
    | rspClr _ =>
      rcases hPh with ⟨_, hsFl, _, _, _, _, _, _, _, _, hSL, _⟩
      rw [hcs1, hsFl, syncLow_tap hSL] at hTap1; exact absurd hTap1 (by decide)
  rw [stepCdcWr_spec]
  dsimp only [wrSNext, wrMNext]
  rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
  simp [hs, hTickM, hsRst, hmRst, hValids.1, hValids.2, hmSt0, hTap1]

/-- **Write-response payload CDC stability:** on ANY step from a reachable state (`CdcWrInv`),
whenever `s_clk` samples `m_axil_bresp_reg` (`s_state_reg = 1 ∧ mFlagTarget = 1`),
`m_axil_bvalid_reg = 1`, so `m_clk` CANNOT modify `m_axil_bresp_reg` on that cycle (even on a
simultaneous `(tick_s_clk = 1, tick_m_clk = 1)` step), and `s_clk` latches the exact response. -/
theorem cdcWr_rsp_payload_stable_on_sample
    (mode : BitVec 2) (st : AxilCdcWrState) (inp : AxilCdcWrIn) (ph : WrPhase)
    (hInv : CdcWrInv mode st ph) (hOk : WrStepOk mode st inp)
    (hTickS : inp.ticks.tick_s_clk = 1#1)
    (hSample : st.sDom.s_state_reg = 1#2 ∧
      syncTap st.sDom.m_clkmode_1 st.sDom.m_flag_sync_reg_2 st.sDom.m_flag_sync_reg_1
        st.mDom.m_flag_reg = 1#1) :
    (stepCdcWr st inp).1.mDom.m_axil_bresp_reg = st.mDom.m_axil_bresp_reg ∧
    (stepCdcWr st inp).1.sDom.s_axil_bresp_reg = st.mDom.m_axil_bresp_reg := by
  rcases hOk with ⟨hsRst, hmRst, _, _⟩
  rcases hInv with ⟨⟨_, hcm1, _, _⟩, hPh⟩
  rcases hSample with ⟨hsSt1, hTap1⟩
  have hmBv1 : st.mDom.m_axil_bvalid_reg = 1#1 := by
    cases ph with
    | idle _ => rw [hPh.1] at hsSt1; exact absurd hsSt1 (by decide)
    | gotAw _ _ => rw [hPh.1] at hsSt1; exact absurd hsSt1 (by decide)
    | gotW _ _ => rw [hPh.1] at hsSt1; exact absurd hsSt1 (by decide)
    | captured _ _ _ _ => rw [hPh.1] at hsSt1; exact absurd hsSt1 (by decide)
    | reqProp _ _ _ _ =>
      rcases hPh with ⟨_, _, _, _, _, _, _, _, _, _, hmFl, _, _, _, hML⟩
      rw [hcm1, hmFl, syncLow_tap hML] at hTap1; exact absurd hTap1 (by decide)
    | mActive _ _ =>
      rcases hPh with ⟨_, _, _, _, _, _, hmFl, _, _, _, _, hML⟩
      rw [hcm1, hmFl, syncLow_tap hML] at hTap1; exact absurd hTap1 (by decide)
    | mBGot _ =>
      rcases hPh with ⟨_, _, _, _, _, _, hmFl, _, _, _, _, _, hML⟩
      rw [hcm1, hmFl, syncLow_tap hML] at hTap1; exact absurd hTap1 (by decide)
    | rspProp _ =>
      rcases hPh with ⟨_, _, _, _, _, _, _, _, _, hmBv, _, _, _⟩
      exact hmBv
    | reqClr _ => rw [hPh.1] at hsSt1; exact absurd hsSt1 (by decide)
    | rspClr _ => rw [hPh.1] at hsSt1; exact absurd hsSt1 (by decide)
  rw [stepCdcWr_spec]
  dsimp only [wrSNext, wrMNext]
  rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
  simp [hTickS, hm, hsRst, hmRst, hsSt1, hmBv1, hTap1]

/-! ## 8. Trace Safety (At-Most-Once AW/W/B & Exact Payload Preservation) & Liveness (`<= std3`) -/

/-- Source-side AW handshake event. -/
@[expose] def sAwEvent (st : AxilCdcWrState) (inp : AxilCdcWrIn) :
    Option (BitVec 32 × BitVec 3) :=
  if inp.ticks.tick_s_clk == 1#1 && inp.s.s.aw.valid == 1#1 && (wrOut st).s.awready == 1#1 then
    some (inp.s.s.aw.addr, inp.s.s.aw.prot)
  else none

/-- Master-side AW delivery event. -/
@[expose] def mAwEvent (st : AxilCdcWrState) (inp : AxilCdcWrIn) :
    Option (BitVec 32 × BitVec 3) :=
  let out := wrOut st
  if inp.ticks.tick_m_clk == 1#1 && out.m.aw.valid == 1#1 && inp.m.m.awready == 1#1 then
    some (out.m.aw.addr, out.m.aw.prot)
  else none

/-- Source-side W handshake event. -/
@[expose] def sWEvent (st : AxilCdcWrState) (inp : AxilCdcWrIn) :
    Option (BitVec 32 × BitVec 4) :=
  if inp.ticks.tick_s_clk == 1#1 && inp.s.s.w.valid == 1#1 && (wrOut st).s.wready == 1#1 then
    some (inp.s.s.w.data, inp.s.s.w.strb)
  else none

/-- Master-side W delivery event. -/
@[expose] def mWEvent (st : AxilCdcWrState) (inp : AxilCdcWrIn) :
    Option (BitVec 32 × BitVec 4) :=
  let out := wrOut st
  if inp.ticks.tick_m_clk == 1#1 && out.m.w.valid == 1#1 && inp.m.m.wready == 1#1 then
    some (out.m.w.data, out.m.w.strb)
  else none

/-- Master-side B response capture event. -/
@[expose] def mBEvent (st : AxilCdcWrState) (inp : AxilCdcWrIn) : Option (BitVec 2) :=
  if inp.ticks.tick_m_clk == 1#1 && inp.m.m.b.valid == 1#1 && (wrOut st).m.bready == 1#1 then
    some inp.m.m.b.resp
  else none

/-- Slave-side B response delivery event. -/
@[expose] def sBEvent (st : AxilCdcWrState) (inp : AxilCdcWrIn) : Option (BitVec 2) :=
  let out := wrOut st
  if inp.ticks.tick_s_clk == 1#1 && out.s.b.valid == 1#1 && inp.s.s.bready == 1#1 then
    some out.s.b.resp
  else none

/-- Append an optional event to a history list. -/
@[expose] def pushOpt {α : Type} (xs : List α) : Option α → List α
  | none => xs
  | some x => xs ++ [x]

/-- Pending undelivered AW payload in-flight (length 0 or 1). -/
@[expose] def WrPhase.pendingAw : WrPhase → List (BitVec 32 × BitVec 3)
  | .gotAw a p            => [(a, p)]
  | .captured a p _ _     => [(a, p)]
  | .reqProp a p _ _      => [(a, p)]
  | .mActive (some x) _   => [x]
  | _ => []

/-- Pending undelivered W payload in-flight (length 0 or 1). -/
@[expose] def WrPhase.pendingW : WrPhase → List (BitVec 32 × BitVec 4)
  | .gotW d s             => [(d, s)]
  | .captured _ _ d s     => [(d, s)]
  | .reqProp _ _ d s      => [(d, s)]
  | .mActive _ (some y)   => [y]
  | _ => []

/-- Pending undelivered B response in-flight (length 0 or 1). -/
@[expose] def WrPhase.pendingB : WrPhase → List (BitVec 2)
  | .mBGot r         => [r]
  | .rspProp r       => [r]
  | .reqClr (some r) => [r]
  | .rspClr (some r) => [r]
  | .idle (some r)   => [r]
  | _ => []

/-- Trace-level phase at cycle `n`. -/
@[expose] def wrPhaseAt (mode : BitVec 2) (s0 : AxilCdcWrState) (tr : Nat → AxilCdcWrIn)
    (ph0 : WrPhase) : Nat → WrPhase
  | 0 => ph0
  | n + 1 => nextWrPhase mode (cdcWrStateAt s0 tr n) (tr n) (wrPhaseAt mode s0 tr ph0 n)

/-- Cumulative history of an optional per-cycle event across cycles `0 .. n - 1`. -/
@[expose] def eventHist {α : Type} (ev : AxilCdcWrState → AxilCdcWrIn → Option α)
    (s0 : AxilCdcWrState) (tr : Nat → AxilCdcWrIn) : Nat → List α
  | 0 => []
  | n + 1 => pushOpt (eventHist ev s0 tr n) (ev (cdcWrStateAt s0 tr n) (tr n))

private theorem mb_zero_of_mState_ne1 {st : AxilCdcWrState} {inp : AxilCdcWrIn}
    (hSlave : inp.m.m.b.valid = 1#1 → st.mDom.m_state_reg = 1#2 ∧
      (st.mDom.m_axil_awvalid_reg = 1#1 → inp.m.m.awready = 1#1) ∧
      (st.mDom.m_axil_wvalid_reg = 1#1 → inp.m.m.wready = 1#1))
    (hNe : st.mDom.m_state_reg ≠ 1#2) : inp.m.m.b.valid = 0#1 := by
  rcases bv1_cases inp.m.m.b.valid with h0 | h1
  · exact h0
  · exact absurd (hSlave h1).1 hNe

/-- Single-step AW, W, and B FIFO conservation lemma. -/
theorem cdcWr_step_events (mode : BitVec 2) (st : AxilCdcWrState) (inp : AxilCdcWrIn)
    (ph : WrPhase) (hInv : CdcWrInv mode st ph) (hOk : WrStepOk mode st inp)
    {awAcc awDel : List (BitVec 32 × BitVec 3)}
    {wAcc wDel : List (BitVec 32 × BitVec 4)}
    {bAcc bDel : List (BitVec 2)}
    (hAw : awAcc = awDel ++ ph.pendingAw)
    (hW : wAcc = wDel ++ ph.pendingW)
    (hB : bAcc = bDel ++ ph.pendingB) :
    let ph' := nextWrPhase mode st inp ph
    pushOpt awAcc (sAwEvent st inp) = pushOpt awDel (mAwEvent st inp) ++ ph'.pendingAw ∧
    pushOpt wAcc  (sWEvent st inp)  = pushOpt wDel  (mWEvent st inp)  ++ ph'.pendingW ∧
    pushOpt bAcc  (mBEvent st inp)  = pushOpt bDel  (sBEvent st inp)  ++ ph'.pendingB := by
  rcases hOk with ⟨_, _, _, hSlave⟩
  rcases hInv with ⟨_, hPh⟩
  subst hAw; subst hW; subst hB
  cases ph with
  | idle bp =>
    rcases hPh with ⟨_, _, hsAwv, hsWv, hSb, hmSt, _, hmAwv, hmWv, _, _⟩
    have hmb0 : inp.m.m.b.valid = 0#1 := mb_zero_of_mState_ne1 hSlave (by simp [hmSt])
    cases bp with
    | none =>
      dsimp only [SBMatches] at hSb
      rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
      rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
      rcases bv1_cases inp.s.s.aw.valid with hawv | hawv <;>
      rcases bv1_cases inp.s.s.w.valid with hwv | hwv <;>
      simp [nextWrPhase, sAwEvent, mAwEvent, sWEvent, mWEvent, mBEvent, sBEvent, wrOut, pushOpt,
            WrPhase.pendingAw, WrPhase.pendingW, WrPhase.pendingB,
            hs, hm, hawv, hwv, hmb0, hsAwv, hsWv, hSb, hmAwv, hmWv]
    | some r =>
      rcases hSb with ⟨hsBv, hsBr⟩
      rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
      rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
      rcases bv1_cases inp.s.s.bready with hbr | hbr <;>
      simp [nextWrPhase, sAwEvent, mAwEvent, sWEvent, mWEvent, mBEvent, sBEvent, wrOut, pushOpt,
            WrPhase.pendingAw, WrPhase.pendingW, WrPhase.pendingB,
            hs, hm, hbr, hmb0, hsAwv, hsWv, hsBv, hsBr, hmAwv, hmWv]
  | gotAw a p =>
    rcases hPh with ⟨_, _, hsAwv, _, _, hsWv, hsBv, hmSt, _, hmAwv, hmWv, _, _⟩
    have hmb0 : inp.m.m.b.valid = 0#1 := mb_zero_of_mState_ne1 hSlave (by simp [hmSt])
    rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
    rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
    rcases bv1_cases inp.s.s.w.valid with hwv | hwv <;>
    simp [nextWrPhase, sAwEvent, mAwEvent, sWEvent, mWEvent, mBEvent, sBEvent, wrOut, pushOpt,
          WrPhase.pendingAw, WrPhase.pendingW, WrPhase.pendingB,
          hs, hm, hwv, hmb0, hsAwv, hsWv, hsBv, hmAwv, hmWv]
  | gotW d s =>
    rcases hPh with ⟨_, _, hsAwv, hsWv, _, _, hsBv, hmSt, _, hmAwv, hmWv, _, _⟩
    have hmb0 : inp.m.m.b.valid = 0#1 := mb_zero_of_mState_ne1 hSlave (by simp [hmSt])
    rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
    rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
    rcases bv1_cases inp.s.s.aw.valid with hawv | hawv <;>
    simp [nextWrPhase, sAwEvent, mAwEvent, sWEvent, mWEvent, mBEvent, sBEvent, wrOut, pushOpt,
          WrPhase.pendingAw, WrPhase.pendingW, WrPhase.pendingB,
          hs, hm, hawv, hmb0, hsAwv, hsWv, hsBv, hmAwv, hmWv]
  | captured a p d s =>
    rcases hPh with ⟨_, _, hsAwv, _, _, hsWv, _, _, hsBv, hmSt, _, hmAwv, hmWv, _, _⟩
    have hmb0 : inp.m.m.b.valid = 0#1 := mb_zero_of_mState_ne1 hSlave (by simp [hmSt])
    rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
    rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
    simp [nextWrPhase, sAwEvent, mAwEvent, sWEvent, mWEvent, mBEvent, sBEvent, wrOut, pushOpt,
          WrPhase.pendingAw, WrPhase.pendingW, WrPhase.pendingB,
          hs, hm, hmb0, hsAwv, hsWv, hsBv, hmAwv, hmWv]
  | reqProp a p d s =>
    rcases hPh with ⟨_, _, hsAwv, _, _, hsWv, _, _, hsBv, hmSt, _, hmAwv, hmWv, _, _⟩
    have hmb0 : inp.m.m.b.valid = 0#1 := mb_zero_of_mState_ne1 hSlave (by simp [hmSt])
    rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
    rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
    cases hST : syncTap mode st.mDom.s_flag_sync_reg_2 st.mDom.s_flag_sync_reg_1 1#1 == 1#1 <;>
    simp [nextWrPhase, sAwEvent, mAwEvent, sWEvent, mWEvent, mBEvent, sBEvent, wrOut, pushOpt,
          WrPhase.pendingAw, WrPhase.pendingW, WrPhase.pendingB,
          hs, hm, hST, hmb0, hsAwv, hsWv, hsBv, hmAwv, hmWv]
  | mActive aw w =>
    rcases hPh with ⟨_, _, hsAwv, hsWv, hsBv, _, _, hMAw, hMW, hmBv, _, _⟩
    rcases bv1_cases inp.ticks.tick_m_clk with hm | hm
    · simp [nextWrPhase, sAwEvent, mAwEvent, sWEvent, mWEvent, mBEvent, sBEvent, wrOut, pushOpt,
            WrPhase.pendingAw, WrPhase.pendingW, WrPhase.pendingB, hm, hsAwv, hsWv, hsBv]
    · rcases bv1_cases inp.m.m.b.valid with hbv | hbv
      · cases aw with
        | none =>
          dsimp only [MAwMatches] at hMAw
          cases w with
          | none =>
            dsimp only [MWMatches] at hMW
            simp [nextWrPhase, sAwEvent, mAwEvent, sWEvent, mWEvent, mBEvent, sBEvent, wrOut,
                  pushOpt, WrPhase.pendingAw, WrPhase.pendingW, WrPhase.pendingB,
                  hm, hbv, hsAwv, hsWv, hsBv, hMAw, hMW, hmBv]
          | some y =>
            rcases y with ⟨d, s⟩; rcases hMW with ⟨hmWv, hmWd, hmWs⟩
            rcases bv1_cases inp.m.m.wready with hwr | hwr <;>
            simp [nextWrPhase, sAwEvent, mAwEvent, sWEvent, mWEvent, mBEvent, sBEvent, wrOut,
                  pushOpt, WrPhase.pendingAw, WrPhase.pendingW, WrPhase.pendingB,
                  hm, hbv, hwr, hsAwv, hsWv, hsBv, hMAw, hmWv, hmWd, hmWs, hmBv]
        | some x =>
          rcases x with ⟨a, p⟩; rcases hMAw with ⟨hmAwv, hmAa, hmAp⟩
          cases w with
          | none =>
            dsimp only [MWMatches] at hMW
            rcases bv1_cases inp.m.m.awready with hawr | hawr <;>
            simp [nextWrPhase, sAwEvent, mAwEvent, sWEvent, mWEvent, mBEvent, sBEvent, wrOut,
                  pushOpt, WrPhase.pendingAw, WrPhase.pendingW, WrPhase.pendingB,
                  hm, hbv, hawr, hsAwv, hsWv, hsBv, hmAwv, hmAa, hmAp, hMW, hmBv]
          | some y =>
            rcases y with ⟨d, s⟩; rcases hMW with ⟨hmWv, hmWd, hmWs⟩
            rcases bv1_cases inp.m.m.awready with hawr | hawr <;>
            rcases bv1_cases inp.m.m.wready with hwr | hwr <;>
            simp [nextWrPhase, sAwEvent, mAwEvent, sWEvent, mWEvent, mBEvent, sBEvent, wrOut,
                  pushOpt, WrPhase.pendingAw, WrPhase.pendingW, WrPhase.pendingB,
                  hm, hbv, hawr, hwr, hsAwv, hsWv, hsBv, hmAwv, hmAa, hmAp, hmWv, hmWd, hmWs, hmBv]
      · have ⟨_, hAwR, hWR⟩ := hSlave hbv
        cases aw with
        | none =>
          dsimp only [MAwMatches] at hMAw
          cases w with
          | none =>
            dsimp only [MWMatches] at hMW
            simp [nextWrPhase, sAwEvent, mAwEvent, sWEvent, mWEvent, mBEvent, sBEvent, wrOut,
                  pushOpt, WrPhase.pendingAw, WrPhase.pendingW, WrPhase.pendingB,
                  hm, hbv, hsAwv, hsWv, hsBv, hMAw, hMW, hmBv]
          | some y =>
            rcases y with ⟨d, s⟩; rcases hMW with ⟨hmWv, hmWd, hmWs⟩
            have hwr1 := hWR hmWv
            simp [nextWrPhase, sAwEvent, mAwEvent, sWEvent, mWEvent, mBEvent, sBEvent, wrOut,
                  pushOpt, WrPhase.pendingAw, WrPhase.pendingW, WrPhase.pendingB,
                  hm, hbv, hwr1, hsAwv, hsWv, hsBv, hMAw, hmWv, hmWd, hmWs, hmBv]
        | some x =>
          rcases x with ⟨a, p⟩; rcases hMAw with ⟨hmAwv, hmAa, hmAp⟩
          have hawr1 := hAwR hmAwv
          cases w with
          | none =>
            dsimp only [MWMatches] at hMW
            simp [nextWrPhase, sAwEvent, mAwEvent, sWEvent, mWEvent, mBEvent, sBEvent, wrOut,
                  pushOpt, WrPhase.pendingAw, WrPhase.pendingW, WrPhase.pendingB,
                  hm, hbv, hawr1, hsAwv, hsWv, hsBv, hmAwv, hmAa, hmAp, hMW, hmBv]
          | some y =>
            rcases y with ⟨d, s⟩; rcases hMW with ⟨hmWv, hmWd, hmWs⟩
            have hwr1 := hWR hmWv
            simp [nextWrPhase, sAwEvent, mAwEvent, sWEvent, mWEvent, mBEvent, sBEvent, wrOut,
                  pushOpt, WrPhase.pendingAw, WrPhase.pendingW, WrPhase.pendingB,
                  hm, hbv, hawr1, hwr1, hsAwv, hsWv, hsBv, hmAwv, hmAa, hmAp, hmWv, hmWd,
                  hmWs, hmBv]
  | mBGot r =>
    rcases hPh with ⟨_, _, hsAwv, hsWv, hsBv, _, _, hmAwv, hmWv, hmBv, _, _, _⟩
    rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
    rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
    simp [nextWrPhase, sAwEvent, mAwEvent, sWEvent, mWEvent, mBEvent, sBEvent, wrOut, pushOpt,
          WrPhase.pendingAw, WrPhase.pendingW, WrPhase.pendingB,
          hs, hm, hsAwv, hsWv, hsBv, hmAwv, hmWv, hmBv]
  | rspProp r =>
    rcases hPh with ⟨_, _, hsAwv, hsWv, hsBv, _, _, hmAwv, hmWv, hmBv, _, _, _⟩
    rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
    rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
    cases hMT : syncTap mode st.sDom.m_flag_sync_reg_2 st.sDom.m_flag_sync_reg_1 1#1 == 1#1 <;>
    simp [nextWrPhase, sAwEvent, mAwEvent, sWEvent, mWEvent, mBEvent, sBEvent, wrOut, pushOpt,
          WrPhase.pendingAw, WrPhase.pendingW, WrPhase.pendingB,
          hs, hm, hMT, hsAwv, hsWv, hsBv, hmAwv, hmWv, hmBv]
  | reqClr bp =>
    rcases hPh with ⟨_, _, hsAwv, hsWv, hSb, _, _, hmAwv, hmWv, hmBv, _, _⟩
    cases bp with
    | none =>
      dsimp only [SBMatches] at hSb
      rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
      rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
      cases hST : syncTap mode st.mDom.s_flag_sync_reg_2 st.mDom.s_flag_sync_reg_1 0#1 == 0#1 <;>
      simp [nextWrPhase, sAwEvent, mAwEvent, sWEvent, mWEvent, mBEvent, sBEvent, wrOut, pushOpt,
            WrPhase.pendingAw, WrPhase.pendingW, WrPhase.pendingB,
            hs, hm, hST, hsAwv, hsWv, hSb, hmAwv, hmWv, hmBv]
    | some r =>
      rcases hSb with ⟨hsBv, hsBr⟩
      rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
      rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
      rcases bv1_cases inp.s.s.bready with hbr | hbr <;>
      cases hST : syncTap mode st.mDom.s_flag_sync_reg_2 st.mDom.s_flag_sync_reg_1 0#1 == 0#1 <;>
      simp [nextWrPhase, sAwEvent, mAwEvent, sWEvent, mWEvent, mBEvent, sBEvent, wrOut, pushOpt,
            WrPhase.pendingAw, WrPhase.pendingW, WrPhase.pendingB,
            hs, hm, hbr, hST, hsAwv, hsWv, hsBv, hsBr, hmAwv, hmWv, hmBv]
  | rspClr bp =>
    rcases hPh with ⟨_, _, hsAwv, hsWv, hSb, _, _, hmAwv, hmWv, hmBv, _, _⟩
    cases bp with
    | none =>
      dsimp only [SBMatches] at hSb
      rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
      rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
      cases hMT : syncTap mode st.sDom.m_flag_sync_reg_2 st.sDom.m_flag_sync_reg_1 0#1 == 0#1 <;>
      simp [nextWrPhase, sAwEvent, mAwEvent, sWEvent, mWEvent, mBEvent, sBEvent, wrOut, pushOpt,
            WrPhase.pendingAw, WrPhase.pendingW, WrPhase.pendingB,
            hs, hm, hMT, hsAwv, hsWv, hSb, hmAwv, hmWv, hmBv]
    | some r =>
      rcases hSb with ⟨hsBv, hsBr⟩
      rcases bv1_cases inp.ticks.tick_s_clk with hs | hs <;>
      rcases bv1_cases inp.ticks.tick_m_clk with hm | hm <;>
      rcases bv1_cases inp.s.s.bready with hbr | hbr <;>
      cases hMT : syncTap mode st.sDom.m_flag_sync_reg_2 st.sDom.m_flag_sync_reg_1 0#1 == 0#1 <;>
      simp [nextWrPhase, sAwEvent, mAwEvent, sWEvent, mWEvent, mBEvent, sBEvent, wrOut, pushOpt,
            WrPhase.pendingAw, WrPhase.pendingW, WrPhase.pendingB,
            hs, hm, hbr, hMT, hsAwv, hsWv, hsBv, hsBr, hmAwv, hmWv, hmBv]

/-- **Trace-level safety for `axil_cdc_wr`:** along ANY compliant trace starting from quiescent
`CdcWrInv mode s0 (.idle none)`, at every cycle `n`:
1. `CdcWrInv` holds at cycle `n`,
2. `m_aw` deliveries form the exact FIFO prefix of `s_aw` acceptances (at most 1 in flight),
3. `m_w` deliveries form the exact FIFO prefix of `s_w` acceptances (at most 1 in flight),
4. `s_b` deliveries form the exact FIFO prefix of `m_b` acceptances (at most 1 in flight). -/
theorem cdcWr_trace_safety (mode : BitVec 2) (s0 : AxilCdcWrState) (tr : Nat → AxilCdcWrIn)
    (hInit : CdcWrInv mode s0 (.idle none))
    (hOk : ∀ t, WrStepOk mode (cdcWrStateAt s0 tr t) (tr t)) (n : Nat) :
    let ph := wrPhaseAt mode s0 tr (.idle none) n
    CdcWrInv mode (cdcWrStateAt s0 tr n) ph ∧
    eventHist sAwEvent s0 tr n = eventHist mAwEvent s0 tr n ++ ph.pendingAw ∧
    eventHist sWEvent  s0 tr n = eventHist mWEvent  s0 tr n ++ ph.pendingW ∧
    eventHist mBEvent  s0 tr n = eventHist sBEvent  s0 tr n ++ ph.pendingB := by
  induction n with
  | zero => exact ⟨hInit, rfl, rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨hInvK, hAwK, hWK, hBK⟩
    have hInv' := cdcWrInv_step mode _ _ _ hInvK (hOk k)
    have ⟨hAw', hW', hB'⟩ := cdcWr_step_events mode _ _ _ hInvK (hOk k) hAwK hWK hBK
    exact ⟨hInv', hAw', hW', hB'⟩

/-! ### Explicit Clocking & Handshake Fairness Assumptions for Eventual Delivery -/

/-- Clock fairness: both `s_clk` and `m_clk` continue ticking infinitely often. -/
@[expose] def WrClockFair (tr : Nat → AxilCdcWrIn) : Prop :=
  (∀ t, ∃ t' ≥ t, (tr t').ticks.tick_s_clk = 1#1) ∧
  (∀ t, ∃ t' ≥ t, (tr t').ticks.tick_m_clk = 1#1)

/-- Downstream master-side `awready` fairness. -/
@[expose] def WrMAwReadyFair (s0 : AxilCdcWrState) (tr : Nat → AxilCdcWrIn) : Prop :=
  ∀ t, (∀ k ≥ t, (wrOut (cdcWrStateAt s0 tr k)).m.aw.valid = 1#1) →
    ∃ t' ≥ t, (tr t').ticks.tick_m_clk = 1#1 ∧ (tr t').m.m.awready = 1#1

/-- Downstream master-side `wready` fairness. -/
@[expose] def WrMWReadyFair (s0 : AxilCdcWrState) (tr : Nat → AxilCdcWrIn) : Prop :=
  ∀ t, (∀ k ≥ t, (wrOut (cdcWrStateAt s0 tr k)).m.w.valid = 1#1) →
    ∃ t' ≥ t, (tr t').ticks.tick_m_clk = 1#1 ∧ (tr t').m.m.wready = 1#1

/-- Upstream slave-side `bready` fairness. -/
@[expose] def WrSBReadyFair (s0 : AxilCdcWrState) (tr : Nat → AxilCdcWrIn) : Prop :=
  ∀ t, (∀ k ≥ t, (wrOut (cdcWrStateAt s0 tr k)).s.b.valid = 1#1) →
    ∃ t' ≥ t, (tr t').ticks.tick_s_clk = 1#1 ∧ (tr t').s.s.bready = 1#1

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

private theorem wr_wait_sTick {tr : Nat → AxilCdcWrIn}
    (hFairS : ∀ t, ∃ t' ≥ t, (tr t').ticks.tick_s_clk = 1#1) (t : Nat) :
    ∃ t', t ≤ t' ∧ (tr t').ticks.tick_s_clk = 1#1 ∧
      ∀ k, t ≤ k → k < t' → (tr k).ticks.tick_s_clk = 0#1 := by
  obtain ⟨u, hu, htu⟩ := hFairS t
  obtain ⟨t', hle, hp, hmin⟩ := first_hit_ge (P := fun k => (tr k).ticks.tick_s_clk = 1#1) hu htu
  refine ⟨t', hle, hp, fun k h1 h2 => ?_⟩
  rcases bv1_cases (tr k).ticks.tick_s_clk with h0 | h1'
  · exact h0
  · exact absurd h1' (hmin k h1 h2)

private theorem wr_wait_mTick {tr : Nat → AxilCdcWrIn}
    (hFairM : ∀ t, ∃ t' ≥ t, (tr t').ticks.tick_m_clk = 1#1) (t : Nat) :
    ∃ t', t ≤ t' ∧ (tr t').ticks.tick_m_clk = 1#1 ∧
      ∀ k, t ≤ k → k < t' → (tr k).ticks.tick_m_clk = 0#1 := by
  obtain ⟨u, hu, htu⟩ := hFairM t
  obtain ⟨t', hle, hp, hmin⟩ := first_hit_ge (P := fun k => (tr k).ticks.tick_m_clk = 1#1) hu htu
  refine ⟨t', hle, hp, fun k h1 h2 => ?_⟩
  rcases bv1_cases (tr k).ticks.tick_m_clk with h0 | h1'
  · exact h0
  · exact absurd h1' (hmin k h1 h2)

private theorem eventHist_eq_of_none {α : Type}
    (ev : AxilCdcWrState → AxilCdcWrIn → Option α)
    (s0 : AxilCdcWrState) (tr : Nat → AxilCdcWrIn) (u v : Nat) (hle : u ≤ v)
    (hNone : ∀ k, u ≤ k → k < v → ev (cdcWrStateAt s0 tr k) (tr k) = none) :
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

private theorem wr_reqProp_reach_mActive {mode : BitVec 2} {s0 : AxilCdcWrState}
    {tr : Nat → AxilCdcWrIn} (hInit : CdcWrInv mode s0 (.idle none))
    (hOk : ∀ t, WrStepOk mode (cdcWrStateAt s0 tr t) (tr t))
    (hFairM : ∀ t, ∃ t' ≥ t, (tr t').ticks.tick_m_clk = 1#1)
    {a : BitVec 32} {p : BitVec 3} {d : BitVec 32} {s : BitVec 4} {t : Nat}
    (hPh : wrPhaseAt mode s0 tr (.idle none) t = .reqProp a p d s) :
    ∃ t' ≥ t, wrPhaseAt mode s0 tr (.idle none) t' = .mActive (some (a, p)) (some (d, s)) ∧
      ∀ k, t ≤ k → k < t' → wrPhaseAt mode s0 tr (.idle none) k = .reqProp a p d s := by
  have step1 : ∀ u, wrPhaseAt mode s0 tr (.idle none) u = .reqProp a p d s →
      ∃ u' > u,
        (∀ k, u ≤ k → k < u' → wrPhaseAt mode s0 tr (.idle none) k = .reqProp a p d s) ∧
        (wrPhaseAt mode s0 tr (.idle none) u' = .mActive (some (a, p)) (some (d, s)) ∨
         (wrPhaseAt mode s0 tr (.idle none) u' = .reqProp a p d s ∧
          (cdcWrStateAt s0 tr u').mDom.s_flag_sync_reg_1 = 1#1 ∧
          ((cdcWrStateAt s0 tr u).mDom.s_flag_sync_reg_1 = 1#1 →
            (cdcWrStateAt s0 tr u').mDom.s_flag_sync_reg_2 = 1#1))) := by
    intro u hU
    obtain ⟨w, hle, hm1, hNoM⟩ := wr_wait_mTick hFairM u
    have hHold : ∀ v, u ≤ v → v ≤ w →
        wrPhaseAt mode s0 tr (.idle none) v = .reqProp a p d s ∧
        (cdcWrStateAt s0 tr v).mDom = (cdcWrStateAt s0 tr u).mDom := by
      intro v h1 h2
      induction hd : v - u generalizing v with
      | zero =>
        have hv : v = u := by omega
        subst hv
        exact ⟨hU, rfl⟩
      | succ d' ih =>
        have hle' : u ≤ v - 1 := by omega
        have ⟨hP, hM⟩ := ih (v - 1) hle' (by omega) (by omega)
        have h0 := hNoM (v - 1) hle' (by omega)
        have hEq : v = (v - 1) + 1 := by omega
        rw [hEq]
        refine ⟨?_, ?_⟩
        · dsimp only [wrPhaseAt]; rw [hP]; simp [nextWrPhase, h0]
        · dsimp only [cdcWrStateAt]; rw [stepCdcWr_spec]
          have hOkv := (hOk (v - 1)).2.1
          dsimp only [wrMNext]; simp [h0, hOkv]; exact hM
    have ⟨hPw, hMw⟩ := hHold w hle (Nat.le_refl w)
    have hInvW := (cdcWr_trace_safety mode s0 tr hInit hOk w).1
    rw [hPw] at hInvW
    have hsFl1 : (cdcWrStateAt s0 tr w).sDom.s_flag_reg = 1#1 := hInvW.2.2.1
    refine ⟨w + 1, by omega, fun k hk1 hk2 => (hHold k hk1 (by omega)).1, ?_⟩
    cases hTap : syncTap mode (cdcWrStateAt s0 tr w).mDom.s_flag_sync_reg_2
        (cdcWrStateAt s0 tr w).mDom.s_flag_sync_reg_1 1#1 == 1#1 with
    | true =>
      left; dsimp only [wrPhaseAt]; rw [hPw]; simp [nextWrPhase, hm1, hTap]
    | false =>
      right
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [wrPhaseAt]; rw [hPw]; simp [nextWrPhase, hm1, hTap]
      · dsimp only [cdcWrStateAt]; rw [stepCdcWr_spec]; dsimp only [wrMNext]; simp [hm1, hsFl1]
      · intro hs1
        dsimp only [cdcWrStateAt]; rw [stepCdcWr_spec]; dsimp only [wrMNext]
        simp [hm1, hMw, hs1]
  obtain ⟨t1, ht1, hStay1, h1⟩ := step1 t hPh
  rcases h1 with hDone | ⟨hP1, hs1_1, _⟩
  · exact ⟨t1, by omega, hDone, hStay1⟩
  obtain ⟨t2, ht2, hStay2, h2⟩ := step1 t1 hP1
  rcases h2 with hDone | ⟨hP2, hs1_2, hs2_2⟩
  · refine ⟨t2, by omega, hDone, fun k hk1 hk2 => ?_⟩
    by_cases hlt : k < t1
    · exact hStay1 k hk1 hlt
    · exact hStay2 k (by omega) hk2
  have hs2 := hs2_2 hs1_1
  obtain ⟨w, hle, hm1, hNoM⟩ := wr_wait_mTick hFairM t2
  have hHold3 : ∀ v, t2 ≤ v → v ≤ w →
      wrPhaseAt mode s0 tr (.idle none) v = .reqProp a p d s ∧
      (cdcWrStateAt s0 tr v).mDom = (cdcWrStateAt s0 tr t2).mDom := by
    intro v h1 h2
    induction hd : v - t2 generalizing v with
    | zero =>
      have hv : v = t2 := by omega
      subst hv
      exact ⟨hP2, rfl⟩
    | succ d' ih =>
      have hle' : t2 ≤ v - 1 := by omega
      have ⟨hP, hM⟩ := ih (v - 1) hle' (by omega) (by omega)
      have h0 := hNoM (v - 1) hle' (by omega)
      have hEq : v = (v - 1) + 1 := by omega
      rw [hEq]
      refine ⟨?_, ?_⟩
      · dsimp only [wrPhaseAt]; rw [hP]; simp [nextWrPhase, h0]
      · dsimp only [cdcWrStateAt]; rw [stepCdcWr_spec]
        have hOkv := (hOk (v - 1)).2.1
        dsimp only [wrMNext]; simp [h0, hOkv]; exact hM
  have ⟨hPw, hMw⟩ := hHold3 w hle (Nat.le_refl w)
  have hTapAll : syncTap mode (cdcWrStateAt s0 tr w).mDom.s_flag_sync_reg_2
      (cdcWrStateAt s0 tr w).mDom.s_flag_sync_reg_1 1#1 = 1#1 := by
    rw [hMw, hs1_2, hs2]
    dsimp only [syncTap]
    by_cases h0 : mode = 0#2
    · simp [h0]
    · by_cases h3 : mode = 3#2 <;> simp [h0, h3]
  refine ⟨w + 1, by omega, ?_, fun k hk1 hk2 => ?_⟩
  · dsimp only [wrPhaseAt]; rw [hPw]; simp [nextWrPhase, hm1, hTapAll]
  · by_cases hlt1 : k < t1
    · exact hStay1 k hk1 hlt1
    · by_cases hlt2 : k < t2
      · exact hStay2 k (by omega) hlt2
      · exact (hHold3 k (by omega) (by omega)).1

private theorem wr_rspProp_reach_reqClr {mode : BitVec 2} {s0 : AxilCdcWrState}
    {tr : Nat → AxilCdcWrIn} (hInit : CdcWrInv mode s0 (.idle none))
    (hOk : ∀ t, WrStepOk mode (cdcWrStateAt s0 tr t) (tr t))
    (hFairS : ∀ t, ∃ t' ≥ t, (tr t').ticks.tick_s_clk = 1#1)
    {r : BitVec 2} {t : Nat}
    (hPh : wrPhaseAt mode s0 tr (.idle none) t = .rspProp r) :
    ∃ t' ≥ t, wrPhaseAt mode s0 tr (.idle none) t' = .reqClr (some r) ∧
      ∀ k, t ≤ k → k < t' → wrPhaseAt mode s0 tr (.idle none) k = .rspProp r := by
  have step1 : ∀ u, wrPhaseAt mode s0 tr (.idle none) u = .rspProp r →
      ∃ u' > u,
        (∀ k, u ≤ k → k < u' → wrPhaseAt mode s0 tr (.idle none) k = .rspProp r) ∧
        (wrPhaseAt mode s0 tr (.idle none) u' = .reqClr (some r) ∨
         (wrPhaseAt mode s0 tr (.idle none) u' = .rspProp r ∧
          (cdcWrStateAt s0 tr u').sDom.m_flag_sync_reg_1 = 1#1 ∧
          ((cdcWrStateAt s0 tr u).sDom.m_flag_sync_reg_1 = 1#1 →
            (cdcWrStateAt s0 tr u').sDom.m_flag_sync_reg_2 = 1#1))) := by
    intro u hU
    obtain ⟨w, hle, hs1, hNoS⟩ := wr_wait_sTick hFairS u
    have hHold : ∀ v, u ≤ v → v ≤ w →
        wrPhaseAt mode s0 tr (.idle none) v = .rspProp r ∧
        (cdcWrStateAt s0 tr v).sDom = (cdcWrStateAt s0 tr u).sDom := by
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
        · dsimp only [wrPhaseAt]; rw [hP]; simp [nextWrPhase, h0]
        · dsimp only [cdcWrStateAt]; rw [stepCdcWr_spec]
          have hOkv := (hOk (v - 1)).1
          dsimp only [wrSNext]; simp [h0, hOkv]; exact hS
    have ⟨hPw, hSw⟩ := hHold w hle (Nat.le_refl w)
    have hInvW := (cdcWr_trace_safety mode s0 tr hInit hOk w).1
    rw [hPw] at hInvW
    have hmFl1 : (cdcWrStateAt s0 tr w).mDom.m_flag_reg = 1#1 := hInvW.2.2.2.2.2.2.2.1
    refine ⟨w + 1, by omega, fun k hk1 hk2 => (hHold k hk1 (by omega)).1, ?_⟩
    cases hTap : syncTap mode (cdcWrStateAt s0 tr w).sDom.m_flag_sync_reg_2
        (cdcWrStateAt s0 tr w).sDom.m_flag_sync_reg_1 1#1 == 1#1 with
    | true =>
      left; dsimp only [wrPhaseAt]; rw [hPw]; simp [nextWrPhase, hs1, hTap]
    | false =>
      right
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [wrPhaseAt]; rw [hPw]; simp [nextWrPhase, hs1, hTap]
      · dsimp only [cdcWrStateAt]; rw [stepCdcWr_spec]; dsimp only [wrSNext]; simp [hs1, hmFl1]
      · intro hm1
        dsimp only [cdcWrStateAt]; rw [stepCdcWr_spec]; dsimp only [wrSNext]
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
  obtain ⟨w, hle, hs1, hNoS⟩ := wr_wait_sTick hFairS t2
  have hHold3 : ∀ v, t2 ≤ v → v ≤ w →
      wrPhaseAt mode s0 tr (.idle none) v = .rspProp r ∧
      (cdcWrStateAt s0 tr v).sDom = (cdcWrStateAt s0 tr t2).sDom := by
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
      · dsimp only [wrPhaseAt]; rw [hP]; simp [nextWrPhase, h0]
      · dsimp only [cdcWrStateAt]; rw [stepCdcWr_spec]
        have hOkv := (hOk (v - 1)).1
        dsimp only [wrSNext]; simp [h0, hOkv]; exact hS
  have ⟨hPw, hSw⟩ := hHold3 w hle (Nat.le_refl w)
  have hTapAll : syncTap mode (cdcWrStateAt s0 tr w).sDom.m_flag_sync_reg_2
      (cdcWrStateAt s0 tr w).sDom.m_flag_sync_reg_1 1#1 = 1#1 := by
    rw [hSw, hm1_2, hm2]
    dsimp only [syncTap]
    by_cases h0 : mode = 0#2
    · simp [h0]
    · by_cases h3 : mode = 3#2 <;> simp [h0, h3]
  refine ⟨w + 1, by omega, ?_, fun k hk1 hk2 => ?_⟩
  · dsimp only [wrPhaseAt]; rw [hPw]; simp [nextWrPhase, hs1, hTapAll]
  · by_cases hlt1 : k < t1
    · exact hStay1 k hk1 hlt1
    · by_cases hlt2 : k < t2
      · exact hStay2 k (by omega) hlt2
      · exact (hHold3 k (by omega) (by omega)).1

/-- **Exactly-once write request (`AW` and `W`) delivery with identical payloads:**
once both `AW` `(a, p)` and `W` `(d, s)` of a write request have been accepted on the slave side
(entering `.captured a p d s` at cycle `tCap`), under `WrClockFair`, `WrMAwReadyFair`, and
`WrMWReadyFair`:
1. There exists `tAw ≥ tCap` at which `m_aw` delivers `(a, p)`, with
   `eventHist mAwEvent s0 tr (tAw + 1) = eventHist sAwEvent s0 tr tCap` (exact 1-to-1 delivery),
2. There exists `tW ≥ tCap` at which `m_w` delivers `(d, s)`, with
   `eventHist mWEvent s0 tr (tW + 1) = eventHist sWEvent s0 tr tCap` (exact 1-to-1 delivery). -/
theorem cdcWr_req_eventually_delivered (mode : BitVec 2) (s0 : AxilCdcWrState)
    (tr : Nat → AxilCdcWrIn)
    (hInit : CdcWrInv mode s0 (.idle none))
    (hOk : ∀ t, WrStepOk mode (cdcWrStateAt s0 tr t) (tr t))
    (hClk : WrClockFair tr)
    (hAwRdy : WrMAwReadyFair s0 tr)
    (hWRdy : WrMWReadyFair s0 tr)
    {tCap : Nat} {a : BitVec 32} {p : BitVec 3} {d : BitVec 32} {s : BitVec 4}
    (hCap : wrPhaseAt mode s0 tr (.idle none) tCap = .captured a p d s) :
    (∃ tAw ≥ tCap,
      mAwEvent (cdcWrStateAt s0 tr tAw) (tr tAw) = some (a, p) ∧
      eventHist mAwEvent s0 tr (tAw + 1) = eventHist sAwEvent s0 tr tCap) ∧
    (∃ tW ≥ tCap,
      mWEvent (cdcWrStateAt s0 tr tW) (tr tW) = some (d, s) ∧
      eventHist mWEvent s0 tr (tW + 1) = eventHist sWEvent s0 tr tCap) := by
  -- 1. Advance `.captured → .reqProp` on next `s_clk`, then `.reqProp → .mActive` in ≤ 3 `m_clk`.
  obtain ⟨ts, htsGe, hts1, htsNo⟩ := wr_wait_sTick hClk.1 tCap
  have hHoldCap : ∀ v, tCap ≤ v → v ≤ ts →
      wrPhaseAt mode s0 tr (.idle none) v = .captured a p d s := by
    intro v h1 h2
    induction hd : v - tCap generalizing v with
    | zero =>
      have hv : v = tCap := by omega
      subst hv
      exact hCap
    | succ d' ih =>
      have hprev := ih (v - 1) (by omega) (by omega) (by omega)
      have h0 := htsNo (v - 1) (by omega) (by omega)
      have hEq : v = (v - 1) + 1 := by omega
      rw [hEq]; dsimp only [wrPhaseAt]; rw [hprev]; simp [nextWrPhase, h0]
  have hReqProp : wrPhaseAt mode s0 tr (.idle none) (ts + 1) = .reqProp a p d s := by
    dsimp only [wrPhaseAt]; rw [hHoldCap ts htsGe (Nat.le_refl ts)]; simp [nextWrPhase, hts1]
  obtain ⟨tm, htmGe, hMAct, hReqPropStay⟩ :=
    wr_reqProp_reach_mActive hInit hOk hClk.2 hReqProp
  -- Helper: while AW has not fired since `tm`, phase stays `mActive (some (a, p)) _`!
  have hHoldAw : ∀ u, tm ≤ u →
      (∀ k, tm ≤ k → k < u → ¬ ((tr k).ticks.tick_m_clk = 1#1 ∧ (tr k).m.m.awready = 1#1)) →
      ∃ wOpt, wrPhaseAt mode s0 tr (.idle none) u = .mActive (some (a, p)) wOpt := by
    intro u hle hNoF
    induction hd : u - tm generalizing u with
    | zero =>
      have hu : u = tm := by omega
      subst hu
      exact ⟨some (d, s), hMAct⟩
    | succ d' ih =>
      obtain ⟨wOpt, hprev⟩ :=
        ih (u - 1) (by omega) (fun k h1 h2 => hNoF k h1 (by omega)) (by omega)
      have hNotF := hNoF (u - 1) (by omega) (by omega)
      have hInvPrev := (cdcWr_trace_safety mode s0 tr hInit hOk (u - 1)).1
      rw [hprev] at hInvPrev
      have hmAwv1 : (cdcWrStateAt s0 tr (u - 1)).mDom.m_axil_awvalid_reg = 1#1 :=
        hInvPrev.2.2.2.2.2.2.2.2.1.1
      have hEq : u = (u - 1) + 1 := by omega
      rw [hEq]; dsimp only [wrPhaseAt]; rw [hprev]; dsimp only [nextWrPhase]
      rcases bv1_cases (tr (u - 1)).ticks.tick_m_clk with hm0 | hm1
      · exact ⟨wOpt, by simp [hm0]⟩
      · have hawr0 : (tr (u - 1)).m.m.awready = 0#1 := by
          rcases bv1_cases (tr (u - 1)).m.m.awready with h0 | h1
          · exact h0
          · exact absurd ⟨hm1, h1⟩ hNotF
        have hbv0 : (tr (u - 1)).m.m.b.valid = 0#1 := by
          rcases bv1_cases (tr (u - 1)).m.m.b.valid with h0 | h1
          · exact h0
          · have := ((hOk (u - 1)).2.2.2 h1).2.1 hmAwv1
            rw [hawr0] at this; exact absurd this (by decide)
        cases wOpt with
        | none => exact ⟨none, by simp [hm1, hawr0, hbv0]⟩
        | some y =>
          exact ⟨if (tr (u - 1)).m.m.wready == 1#1 then none else some y,
            by simp [hm1, hawr0, hbv0]⟩
  -- Symmetric helper for W!
  have hHoldW : ∀ u, tm ≤ u →
      (∀ k, tm ≤ k → k < u → ¬ ((tr k).ticks.tick_m_clk = 1#1 ∧ (tr k).m.m.wready = 1#1)) →
      ∃ awOpt, wrPhaseAt mode s0 tr (.idle none) u = .mActive awOpt (some (d, s)) := by
    intro u hle hNoF
    induction hd : u - tm generalizing u with
    | zero =>
      have hu : u = tm := by omega
      subst hu
      exact ⟨some (a, p), hMAct⟩
    | succ d' ih =>
      obtain ⟨awOpt, hprev⟩ :=
        ih (u - 1) (by omega) (fun k h1 h2 => hNoF k h1 (by omega)) (by omega)
      have hNotF := hNoF (u - 1) (by omega) (by omega)
      have hInvPrev := (cdcWr_trace_safety mode s0 tr hInit hOk (u - 1)).1
      rw [hprev] at hInvPrev
      have hmWv1 : (cdcWrStateAt s0 tr (u - 1)).mDom.m_axil_wvalid_reg = 1#1 :=
        hInvPrev.2.2.2.2.2.2.2.2.2.1.1
      have hEq : u = (u - 1) + 1 := by omega
      rw [hEq]; dsimp only [wrPhaseAt]; rw [hprev]; dsimp only [nextWrPhase]
      rcases bv1_cases (tr (u - 1)).ticks.tick_m_clk with hm0 | hm1
      · exact ⟨awOpt, by simp [hm0]⟩
      · have hwr0 : (tr (u - 1)).m.m.wready = 0#1 := by
          rcases bv1_cases (tr (u - 1)).m.m.wready with h0 | h1
          · exact h0
          · exact absurd ⟨hm1, h1⟩ hNotF
        have hbv0 : (tr (u - 1)).m.m.b.valid = 0#1 := by
          rcases bv1_cases (tr (u - 1)).m.m.b.valid with h0 | h1
          · exact h0
          · have := ((hOk (u - 1)).2.2.2 h1).2.2 hmWv1
            rw [hwr0] at this; exact absurd this (by decide)
        cases awOpt with
        | none => exact ⟨none, by simp [hm1, hwr0, hbv0]⟩
        | some x =>
          exact ⟨if (tr (u - 1)).m.m.awready == 1#1 then none else some x,
            by simp [hm1, hwr0, hbv0]⟩
  constructor
  · -- AW delivery
    have hFireEx : ∃ u ≥ tm, (tr u).ticks.tick_m_clk = 1#1 ∧ (tr u).m.m.awready = 1#1 := by
      exact Classical.byContradiction fun hNo => by
        have hAllV : ∀ k ≥ tm, (wrOut (cdcWrStateAt s0 tr k)).m.aw.valid = 1#1 := by
          intro k hk
          obtain ⟨wOpt, hPk⟩ := hHoldAw k hk (fun j hj _ hf => hNo ⟨j, hj, hf⟩)
          have hInvK := (cdcWr_trace_safety mode s0 tr hInit hOk k).1
          rw [hPk] at hInvK; exact hInvK.2.2.2.2.2.2.2.2.1.1
        exact hNo (hAwRdy tm hAllV)
    obtain ⟨u, huGe, huFire⟩ := hFireEx
    obtain ⟨tAw, htAwGe, htAwFire, hFirstFire⟩ :=
      first_hit_ge (P := fun k => (tr k).ticks.tick_m_clk = 1#1 ∧ (tr k).m.m.awready = 1#1)
        huGe huFire
    obtain ⟨wOpt, hPhAw⟩ := hHoldAw tAw htAwGe hFirstFire
    have hInvAw := (cdcWr_trace_safety mode s0 tr hInit hOk tAw).1
    rw [hPhAw] at hInvAw
    have hDeliver : mAwEvent (cdcWrStateAt s0 tr tAw) (tr tAw) = some (a, p) := by
      rcases hInvAw.2.2.2.2.2.2.2.2.1 with ⟨hmAwv, hmAa, hmAp⟩
      dsimp only [mAwEvent, wrOut]; simp [htAwFire.1, htAwFire.2, hmAwv, hmAa, hmAp]
    have hNoNewAw : ∀ k, tCap ≤ k → k < tAw + 1 →
        sAwEvent (cdcWrStateAt s0 tr k) (tr k) = none := by
      intro k hk1 hk2
      have hInvK := (cdcWr_trace_safety mode s0 tr hInit hOk k).1
      have hsAwv1 : (cdcWrStateAt s0 tr k).sDom.s_axil_awvalid_reg = 1#1 := by
        by_cases h1 : k ≤ ts
        · rw [hHoldCap k hk1 h1] at hInvK; exact hInvK.2.2.2.1
        · by_cases h2 : k < tm
          · rw [hReqPropStay k (by omega) h2] at hInvK; exact hInvK.2.2.2.1
          · obtain ⟨_, hPk⟩ := hHoldAw k (by omega) (fun j hj1 hj2 => hFirstFire j hj1 (by omega))
            rw [hPk] at hInvK; exact hInvK.2.2.2.1
      dsimp only [sAwEvent, wrOut]; simp [hsAwv1]
    have hAccEq := eventHist_eq_of_none sAwEvent s0 tr tCap (tAw + 1) (by omega) hNoNewAw
    have hSafeNext := (cdcWr_trace_safety mode s0 tr hInit hOk (tAw + 1)).2.1
    have hPendEmpty : (wrPhaseAt mode s0 tr (.idle none) (tAw + 1)).pendingAw = [] := by
      dsimp only [wrPhaseAt]; rw [hPhAw]; dsimp only [nextWrPhase]
      simp [htAwFire.1, htAwFire.2]
      rcases bv1_cases (tr tAw).m.m.b.valid with h | h <;> simp [h, WrPhase.pendingAw]
    rw [hPendEmpty, List.append_nil, hAccEq] at hSafeNext
    exact ⟨tAw, by omega, hDeliver, hSafeNext.symm⟩
  · -- W delivery
    have hFireEx : ∃ u ≥ tm, (tr u).ticks.tick_m_clk = 1#1 ∧ (tr u).m.m.wready = 1#1 := by
      exact Classical.byContradiction fun hNo => by
        have hAllV : ∀ k ≥ tm, (wrOut (cdcWrStateAt s0 tr k)).m.w.valid = 1#1 := by
          intro k hk
          obtain ⟨awOpt, hPk⟩ := hHoldW k hk (fun j hj _ hf => hNo ⟨j, hj, hf⟩)
          have hInvK := (cdcWr_trace_safety mode s0 tr hInit hOk k).1
          rw [hPk] at hInvK; exact hInvK.2.2.2.2.2.2.2.2.2.1.1
        exact hNo (hWRdy tm hAllV)
    obtain ⟨u, huGe, huFire⟩ := hFireEx
    obtain ⟨tW, htWGe, htWFire, hFirstFire⟩ :=
      first_hit_ge (P := fun k => (tr k).ticks.tick_m_clk = 1#1 ∧ (tr k).m.m.wready = 1#1)
        huGe huFire
    obtain ⟨awOpt, hPhW⟩ := hHoldW tW htWGe hFirstFire
    have hInvW := (cdcWr_trace_safety mode s0 tr hInit hOk tW).1
    rw [hPhW] at hInvW
    have hDeliver : mWEvent (cdcWrStateAt s0 tr tW) (tr tW) = some (d, s) := by
      rcases hInvW.2.2.2.2.2.2.2.2.2.1 with ⟨hmWv, hmWd, hmWs⟩
      dsimp only [mWEvent, wrOut]; simp [htWFire.1, htWFire.2, hmWv, hmWd, hmWs]
    have hNoNewW : ∀ k, tCap ≤ k → k < tW + 1 →
        sWEvent (cdcWrStateAt s0 tr k) (tr k) = none := by
      intro k hk1 hk2
      have hInvK := (cdcWr_trace_safety mode s0 tr hInit hOk k).1
      have hsWv1 : (cdcWrStateAt s0 tr k).sDom.s_axil_wvalid_reg = 1#1 := by
        by_cases h1 : k ≤ ts
        · rw [hHoldCap k hk1 h1] at hInvK; exact hInvK.2.2.2.2.2.2.1
        · by_cases h2 : k < tm
          · rw [hReqPropStay k (by omega) h2] at hInvK; exact hInvK.2.2.2.2.2.2.1
          · obtain ⟨_, hPk⟩ := hHoldW k (by omega) (fun j hj1 hj2 => hFirstFire j hj1 (by omega))
            rw [hPk] at hInvK; exact hInvK.2.2.2.2.1
      dsimp only [sWEvent, wrOut]; simp [hsWv1]
    have hAccEq := eventHist_eq_of_none sWEvent s0 tr tCap (tW + 1) (by omega) hNoNewW
    have hSafeNext := (cdcWr_trace_safety mode s0 tr hInit hOk (tW + 1)).2.2.1
    have hPendEmpty : (wrPhaseAt mode s0 tr (.idle none) (tW + 1)).pendingW = [] := by
      dsimp only [wrPhaseAt]; rw [hPhW]; dsimp only [nextWrPhase]
      simp [htWFire.1, htWFire.2]
      rcases bv1_cases (tr tW).m.m.b.valid with h | h <;> simp [h, WrPhase.pendingW]
    rw [hPendEmpty, List.append_nil, hAccEq] at hSafeNext
    exact ⟨tW, by omega, hDeliver, hSafeNext.symm⟩

/-- **Exactly-once write response (`B`) delivery with identical `bresp` (liveness + safety):**
if `m_b` accepts response `r` at cycle `t2` along a compliant trace satisfying `WrClockFair`
and `WrSBReadyFair`, then there exists `t3 > t2` at which `s_b` delivers `r` with
`eventHist sBEvent s0 tr (t3 + 1) = eventHist mBEvent s0 tr (t2 + 1)`. -/
theorem cdcWr_rsp_eventually_delivered (mode : BitVec 2) (s0 : AxilCdcWrState)
    (tr : Nat → AxilCdcWrIn)
    (hInit : CdcWrInv mode s0 (.idle none))
    (hOk : ∀ t, WrStepOk mode (cdcWrStateAt s0 tr t) (tr t))
    (hClk : WrClockFair tr)
    (hBRdy : WrSBReadyFair s0 tr)
    {t2 : Nat} {r : BitVec 2}
    (hAcc : mBEvent (cdcWrStateAt s0 tr t2) (tr t2) = some r) :
    ∃ t3 > t2,
      sBEvent (cdcWrStateAt s0 tr t3) (tr t3) = some r ∧
      eventHist sBEvent s0 tr (t3 + 1) = eventHist mBEvent s0 tr (t2 + 1) := by
  have hSafe2 := cdcWr_trace_safety mode s0 tr hInit hOk t2
  have hGot : wrPhaseAt mode s0 tr (.idle none) (t2 + 1) = .mBGot r := by
    dsimp only [mBEvent] at hAcc
    split at hAcc
    · next hCond =>
      injection hAcc with hr
      simp only [Bool.and_eq_true, beq_iff_eq] at hCond
      rcases hCond with ⟨⟨hm1, hbv1⟩, hbr1⟩
      have hInv2 := hSafe2.1
      have hmSt1 : (cdcWrStateAt s0 tr t2).mDom.m_state_reg = 1#2 := ((hOk t2).2.2.2 hbv1).1
      dsimp only [wrPhaseAt]
      cases hP2 : wrPhaseAt mode s0 tr (.idle none) t2 with
      | mActive _ _ => simp [nextWrPhase, hm1, hbv1, hr]
      | mBGot _ =>
        rw [hP2] at hInv2
        rcases hInv2.2 with ⟨_, _, _, _, _, _, _, _, _, hmBv, _, _, _⟩
        dsimp only [wrOut] at hbr1; rw [hmBv] at hbr1; simp at hbr1
      | idle _ =>
        rw [hP2] at hInv2
        rcases hInv2.2 with ⟨_, _, _, _, _, hmSt, _, _, _, _, _⟩
        rw [hmSt] at hmSt1; exact absurd hmSt1 (by decide)
      | gotAw _ _ =>
        rw [hP2] at hInv2
        rcases hInv2.2 with ⟨_, _, _, _, _, _, _, hmSt, _, _, _, _, _⟩
        rw [hmSt] at hmSt1; exact absurd hmSt1 (by decide)
      | gotW _ _ =>
        rw [hP2] at hInv2
        rcases hInv2.2 with ⟨_, _, _, _, _, _, _, hmSt, _, _, _, _, _⟩
        rw [hmSt] at hmSt1; exact absurd hmSt1 (by decide)
      | captured _ _ _ _ =>
        rw [hP2] at hInv2
        rcases hInv2.2 with ⟨_, _, _, _, _, _, _, _, _, hmSt, _, _, _, _, _⟩
        rw [hmSt] at hmSt1; exact absurd hmSt1 (by decide)
      | reqProp _ _ _ _ =>
        rw [hP2] at hInv2
        rcases hInv2.2 with ⟨_, _, _, _, _, _, _, _, _, hmSt, _, _, _, _, _⟩
        rw [hmSt] at hmSt1; exact absurd hmSt1 (by decide)
      | rspProp _ =>
        rw [hP2] at hInv2
        rcases hInv2.2 with ⟨_, _, _, _, _, hmSt, _, _, _, _, _, _, _⟩
        rw [hmSt] at hmSt1; exact absurd hmSt1 (by decide)
      | reqClr _ =>
        rw [hP2] at hInv2
        rcases hInv2.2 with ⟨_, _, _, _, _, hmSt, _, _, _, _, _, _⟩
        rw [hmSt] at hmSt1; exact absurd hmSt1 (by decide)
      | rspClr _ =>
        rw [hP2] at hInv2
        rcases hInv2.2 with ⟨_, _, _, _, _, hmSt, _, _, _, _, _, _⟩
        rw [hmSt] at hmSt1; exact absurd hmSt1 (by decide)
    · cases hAcc
  obtain ⟨tm, htmGe, htm1, htmNo⟩ := wr_wait_mTick hClk.2 (t2 + 1)
  have hHoldGot : ∀ v, t2 + 1 ≤ v → v ≤ tm →
      wrPhaseAt mode s0 tr (.idle none) v = .mBGot r := by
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
      rw [hEq]; dsimp only [wrPhaseAt]; rw [hprev]; simp [nextWrPhase, h0]
  have hRspProp : wrPhaseAt mode s0 tr (.idle none) (tm + 1) = .rspProp r := by
    dsimp only [wrPhaseAt]; rw [hHoldGot tm htmGe (Nat.le_refl tm)]; simp [nextWrPhase, htm1]
  obtain ⟨ts, htsGe, hReqClr, hRspPropStay⟩ := wr_rspProp_reach_reqClr hInit hOk hClk.1 hRspProp
  let BVis (ph : WrPhase) : Prop :=
    ph = .reqClr (some r) ∨ ph = .rspClr (some r) ∨ ph = .idle (some r)
  have hHoldVis : ∀ u, ts ≤ u →
      (∀ k, ts ≤ k → k < u → ¬ ((tr k).ticks.tick_s_clk = 1#1 ∧ (tr k).s.s.bready = 1#1)) →
      BVis (wrPhaseAt mode s0 tr (.idle none) u) := by
    intro u hle hNoF
    induction hd : u - ts generalizing u with
    | zero =>
      have hu : u = ts := by omega
      subst hu
      exact Or.inl hReqClr
    | succ d' ih =>
      have hprev := ih (u - 1) (by omega) (fun k h1 h2 => hNoF k h1 (by omega)) (by omega)
      have hNotF := hNoF (u - 1) (by omega) (by omega)
      have hNotCond : ((tr (u - 1)).ticks.tick_s_clk == 1#1 && (tr (u - 1)).s.s.bready == 1#1) =
          false := by
        cases hc : ((tr (u - 1)).ticks.tick_s_clk == 1#1 && (tr (u - 1)).s.s.bready == 1#1) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          exact absurd hc hNotF
      have hEq : u = (u - 1) + 1 := by omega
      rw [hEq]; dsimp only [wrPhaseAt]
      rcases hprev with h1 | h2 | h3
      · rw [h1]; dsimp only [nextWrPhase]; simp only [hNotCond, Bool.false_eq_true, ↓reduceIte]
        split
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · rw [h2]; dsimp only [nextWrPhase]; simp only [hNotCond, Bool.false_eq_true, ↓reduceIte]
        split
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
      · rw [h3]; dsimp only [nextWrPhase]; simp only [hNotCond, Bool.false_eq_true, ↓reduceIte]
        exact Or.inr (Or.inr rfl)
  have hVisProps : ∀ k, BVis (wrPhaseAt mode s0 tr (.idle none) k) →
      (wrOut (cdcWrStateAt s0 tr k)).s.b.valid = 1#1 ∧
      (wrOut (cdcWrStateAt s0 tr k)).s.b.resp = r ∧
      (cdcWrStateAt s0 tr k).mDom.m_state_reg ≠ 1#2 := by
    intro k hV
    have hInvK := (cdcWr_trace_safety mode s0 tr hInit hOk k).1
    rcases hV with h1 | h2 | h3
    · rw [h1] at hInvK
      rcases hInvK.2 with ⟨_, _, _, _, ⟨hbv, hbr⟩, hmSt, _, _, _, _, _, _⟩
      exact ⟨hbv, hbr, by simp [hmSt]⟩
    · rw [h2] at hInvK
      rcases hInvK.2 with ⟨_, _, _, _, ⟨hbv, hbr⟩, hmSt, _, _, _, _, _, _⟩
      exact ⟨hbv, hbr, by simp [hmSt]⟩
    · rw [h3] at hInvK
      rcases hInvK.2 with ⟨_, _, _, _, ⟨hbv, hbr⟩, hmSt, _, _, _, _, _⟩
      exact ⟨hbv, hbr, by simp [hmSt]⟩
  have hFireEx : ∃ u ≥ ts, (tr u).ticks.tick_s_clk = 1#1 ∧ (tr u).s.s.bready = 1#1 := by
    exact Classical.byContradiction fun hNo => by
      have hAllV : ∀ k ≥ ts, (wrOut (cdcWrStateAt s0 tr k)).s.b.valid = 1#1 := fun k hk =>
        (hVisProps k (hHoldVis k hk (fun j hj _ hf => hNo ⟨j, hj, hf⟩))).1
      exact hNo (hBRdy ts hAllV)
  obtain ⟨u, huGe, huFire⟩ := hFireEx
  obtain ⟨t3, ht3Ge, ht3Fire, hFirstFire⟩ :=
    first_hit_ge (P := fun k => (tr k).ticks.tick_s_clk = 1#1 ∧ (tr k).s.s.bready = 1#1)
      huGe huFire
  have hVisT3 := hHoldVis t3 ht3Ge hFirstFire
  have ⟨hsBv1, hsBr, _⟩ := hVisProps t3 hVisT3
  have hDeliver : sBEvent (cdcWrStateAt s0 tr t3) (tr t3) = some r := by
    dsimp only [sBEvent]; simp [ht3Fire.1, ht3Fire.2, hsBv1, hsBr]
  have hNoNewB : ∀ k, t2 + 1 ≤ k → k < t3 + 1 →
      mBEvent (cdcWrStateAt s0 tr k) (tr k) = none := by
    intro k hk1 hk2
    have hInvK := (cdcWr_trace_safety mode s0 tr hInit hOk k).1
    by_cases h1 : k ≤ tm
    · rw [hHoldGot k hk1 h1] at hInvK
      have hmBv1 : (cdcWrStateAt s0 tr k).mDom.m_axil_bvalid_reg = 1#1 :=
        hInvK.2.2.2.2.2.2.2.2.2.2.1
      dsimp only [mBEvent, wrOut]; simp [hmBv1]
    · by_cases h2 : k < ts
      · rw [hRspPropStay k (by omega) h2] at hInvK
        have hmBv1 : (cdcWrStateAt s0 tr k).mDom.m_axil_bvalid_reg = 1#1 :=
          hInvK.2.2.2.2.2.2.2.2.2.2.1
        dsimp only [mBEvent, wrOut]; simp [hmBv1]
      · have hNe1 := (hVisProps k (hHoldVis k (by omega)
          (fun j hj1 hj2 => hFirstFire j hj1 (by omega)))).2.2
        have hmb0 : (tr k).m.m.b.valid = 0#1 :=
          mb_zero_of_mState_ne1 (hOk k).2.2.2 hNe1
        dsimp only [mBEvent]; simp [hmb0]
  have hBAccEq := eventHist_eq_of_none mBEvent s0 tr (t2 + 1) (t3 + 1) (by omega) hNoNewB
  have hSafeNext := (cdcWr_trace_safety mode s0 tr hInit hOk (t3 + 1)).2.2.2
  have hPendEmpty : (wrPhaseAt mode s0 tr (.idle none) (t3 + 1)).pendingB = [] := by
    dsimp only [wrPhaseAt]
    rcases hVisT3 with h1 | h2 | h3
    · rw [h1]; dsimp only [nextWrPhase]; simp [ht3Fire.1, ht3Fire.2]
      split <;> rfl
    · rw [h2]; dsimp only [nextWrPhase]; simp [ht3Fire.1, ht3Fire.2]
      split <;> rfl
    · rw [h3]; dsimp only [nextWrPhase]; simp [ht3Fire.1, ht3Fire.2, WrPhase.pendingB]
  rw [hPendEmpty, List.append_nil, hBAccEq] at hSafeNext
  exact ⟨t3, by omega, hDeliver, hSafeNext.symm⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcWr
