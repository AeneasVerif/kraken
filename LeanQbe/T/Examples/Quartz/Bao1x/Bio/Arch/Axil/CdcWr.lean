/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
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
    after reset.
  - `6` FF with **no reset** (`s_flag_sync_reg_1` 1, `s_flag_sync_reg_2` 1, `s_clkmode_0` 2,
    `s_clkmode_1` 2).

All external outputs are pure Moore functions of the current state (`axilCdcWrMooreOut`).

Note: local AXI-Lite channel structs (`AxilAwCh`, `AxilWCh`, `AxilBCh`) will be replaced by
`Bio.Arch.Axil.Types` once sibling S6a's interface commit lands.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcWr

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf

public section

/-! ## 1. Channel, Per-Domain I/O, and State Schemas (`quartz_struct!`) -/

-- Local AXI4-Lite AW channel (36 bits; temporary until S6a's `Bio.Arch.Axil.Types` merges).
quartz_struct! AxilAwCh where
  addr  : BitVec 32
  prot  : BitVec 3
  valid : BitVec 1

-- Local AXI4-Lite W channel (37 bits; temporary until S6a's `Bio.Arch.Axil.Types` merges).
quartz_struct! AxilWCh where
  data  : BitVec 32
  strb  : BitVec 4
  valid : BitVec 1

-- Local AXI4-Lite B channel (3 bits; temporary until S6a's `Bio.Arch.Axil.Types` merges).
quartz_struct! AxilBCh where
  resp  : BitVec 2
  valid : BitVec 1

-- Independent two-clock tick enables for `axil_cdc_wr`.
quartz_struct! AxilCdcWrTicks where
  tick_s_clk : BitVec 1
  tick_m_clk : BitVec 1

-- Slave-domain (`s_clk`) inputs to `axil_cdc_wr`.
quartz_struct! AxilCdcWrSIn where
  s_rst    : BitVec 1
  s_aw     : AxilAwCh
  s_w      : AxilWCh
  s_bready : BitVec 1

-- Slave-domain (`s_clk`) outputs from `axil_cdc_wr`.
quartz_struct! AxilCdcWrSOut where
  s_awready : BitVec 1
  s_wready  : BitVec 1
  s_b       : AxilBCh

-- Master-domain (`m_clk`) inputs to `axil_cdc_wr`.
quartz_struct! AxilCdcWrMIn where
  m_rst     : BitVec 1
  m_awready : BitVec 1
  m_wready  : BitVec 1
  m_b       : AxilBCh

-- Master-domain (`m_clk`) outputs from `axil_cdc_wr`.
quartz_struct! AxilCdcWrMOut where
  m_aw     : AxilAwCh
  m_w      : AxilWCh
  m_bready : BitVec 1

-- Combined input bundle for `qAxilCdcWr`.
quartz_struct! AxilCdcWrIn where
  ticks   : AxilCdcWrTicks
  clkmode : BitVec 2
  s       : AxilCdcWrSIn
  m       : AxilCdcWrMIn

-- Combined output bundle for `qAxilCdcWr`.
quartz_struct! AxilCdcWrOut where
  s : AxilCdcWrSOut
  m : AxilCdcWrMOut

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
    AxilAwCh.qtype.wf = true ∧ AxilAwCh.qtype.hasNoPadding = true ∧
    AxilWCh.qtype.wf = true ∧ AxilWCh.qtype.hasNoPadding = true ∧
    AxilBCh.qtype.wf = true ∧ AxilBCh.qtype.hasNoPadding = true ∧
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
    { s := { s_awready := !sd.s_axil_awvalid_reg && !sd.s_axil_bvalid_reg,
             s_wready  := !sd.s_axil_wvalid_reg  && !sd.s_axil_bvalid_reg,
             s_b       := { resp  := sd.s_axil_bresp_reg,
                            valid := sd.s_axil_bvalid_reg } },
      m := { m_aw     := { addr  := md.m_axil_awaddr_reg,
                           prot  := md.m_axil_awprot_reg,
                           valid := md.m_axil_awvalid_reg },
             m_w      := { data  := md.m_axil_wdata_reg,
                           strb  := md.m_axil_wstrb_reg,
                           valid := md.m_axil_wvalid_reg },
             m_bready := !md.m_axil_bvalid_reg } })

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
    let bvalid0  := sd.s_axil_bvalid_reg && !sIn.s_bready
    let awCanCap := !sd.s_axil_awvalid_reg && !sd.s_axil_bvalid_reg
    let awaddr0  := if awCanCap then sIn.s_aw.addr  else sd.s_axil_awaddr_reg
    let awprot0  := if awCanCap then sIn.s_aw.prot  else sd.s_axil_awprot_reg
    let awvalid0 := if awCanCap then sIn.s_aw.valid else sd.s_axil_awvalid_reg
    let wCanCap  := !sd.s_axil_wvalid_reg && !sd.s_axil_bvalid_reg
    let wdata0   := if wCanCap then sIn.s_w.data  else sd.s_axil_wdata_reg
    let wstrb0   := if wCanCap then sIn.s_w.strb  else sd.s_axil_wstrb_reg
    let wvalid0  := if wCanCap then sIn.s_w.valid else sd.s_axil_wvalid_reg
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
    let sState'   := if sRst then 0#2   else if tickS then stNext      else sd.s_state_reg
    let sFlag'    := if sRst then false else if tickS then flagNext    else sd.s_flag_reg
    let sAwaddr'  := if sRst then 0#32  else if tickS then awaddr0     else sd.s_axil_awaddr_reg
    let sAwprot'  := if sRst then 0#3   else if tickS then awprot0     else sd.s_axil_awprot_reg
    let sAwvalid' := if sRst then false else if tickS then awvalidNext else sd.s_axil_awvalid_reg
    let sWdata'   := if sRst then 0#32  else if tickS then wdata0      else sd.s_axil_wdata_reg
    let sWstrb'   := if sRst then 0#4   else if tickS then wstrb0      else sd.s_axil_wstrb_reg
    let sWvalid'  := if sRst then false else if tickS then wvalidNext  else sd.s_axil_wvalid_reg
    let sBresp'   := if sRst then 0#2   else if tickS then brespNext   else sd.s_axil_bresp_reg
    let sBvalid'  := if sRst then false else if tickS then bvalidNext  else sd.s_axil_bvalid_reg
    -- 6 no-reset synchronizer flops (`always @(posedge s_clk)`)
    let mSync1' := if tickS then md.m_flag_reg        else sd.m_flag_sync_reg_1
    let mSync2' := if tickS then sd.m_flag_sync_reg_1 else sd.m_flag_sync_reg_2
    let mMode0' := if tickS then clkmode              else sd.m_clkmode_0
    let mMode1' := if tickS then sd.m_clkmode_0       else sd.m_clkmode_1
    { s_state_reg        := sState',
      s_flag_reg         := sFlag',
      s_axil_awaddr_reg  := sAwaddr',
      s_axil_awprot_reg  := sAwprot',
      s_axil_awvalid_reg := sAwvalid',
      s_axil_wdata_reg   := sWdata',
      s_axil_wstrb_reg   := sWstrb',
      s_axil_wvalid_reg  := sWvalid',
      s_axil_bresp_reg   := sBresp',
      s_axil_bvalid_reg  := sBvalid',
      m_flag_sync_reg_1  := mSync1',
      m_flag_sync_reg_2  := mSync2',
      m_clkmode_0        := mMode0',
      m_clkmode_1        := mMode1' : AxilCdcWrSDomState })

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
    let awvalid0 := md.m_axil_awvalid_reg && !mIn.m_awready
    let wvalid0  := md.m_axil_wvalid_reg  && !mIn.m_wready
    let bCanCap  := !md.m_axil_bvalid_reg
    let bresp0   := if bCanCap then mIn.m_b.resp  else md.m_axil_bresp_reg
    let bvalid0  := if bCanCap then mIn.m_b.valid else md.m_axil_bvalid_reg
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
    let mState'   := if mRst then 0#2   else if tickM then stNext      else md.m_state_reg
    let mFlag'    := if mRst then false else if tickM then flagNext    else md.m_flag_reg
    let mAwaddr'  := if mRst then 0#32  else if tickM then awaddrNext  else md.m_axil_awaddr_reg
    let mAwprot'  := if mRst then 0#3   else if tickM then awprotNext  else md.m_axil_awprot_reg
    let mAwvalid' := if mRst then false else if tickM then awvalidNext else md.m_axil_awvalid_reg
    let mWdata'   := if mRst then 0#32  else if tickM then wdataNext   else md.m_axil_wdata_reg
    let mWstrb'   := if mRst then 0#4   else if tickM then wstrbNext   else md.m_axil_wstrb_reg
    let mWvalid'  := if mRst then false else if tickM then wvalidNext  else md.m_axil_wvalid_reg
    let mBresp'   := if mRst then 0#2   else if tickM then bresp0      else md.m_axil_bresp_reg
    let mBvalid'  := if mRst then false else if tickM then bvalidNext  else md.m_axil_bvalid_reg
    -- 6 no-reset synchronizer flops (`always @(posedge m_clk)`)
    let sSync1' := if tickM then sd.s_flag_reg        else md.s_flag_sync_reg_1
    let sSync2' := if tickM then md.s_flag_sync_reg_1 else md.s_flag_sync_reg_2
    let sMode0' := if tickM then clkmode              else md.s_clkmode_0
    let sMode1' := if tickM then md.s_clkmode_0       else md.s_clkmode_1
    { m_state_reg        := mState',
      m_flag_reg         := mFlag',
      m_axil_awaddr_reg  := mAwaddr',
      m_axil_awprot_reg  := mAwprot',
      m_axil_awvalid_reg := mAwvalid',
      m_axil_wdata_reg   := mWdata',
      m_axil_wstrb_reg   := mWstrb',
      m_axil_wvalid_reg  := mWvalid',
      m_axil_bresp_reg   := mBresp',
      m_axil_bvalid_reg  := mBvalid',
      s_flag_sync_reg_1  := sSync1',
      s_flag_sync_reg_2  := sSync2',
      s_clkmode_0        := sMode0',
      s_clkmode_1        := sMode1' : AxilCdcWrMDomState })

/-! ## 4. Sequential Module `qAxilCdcWr` & Well-Formedness (`<= std3`) -/

/-- Step function for `axil_cdc_wr` (170 FF = 85 `s_clk` + 85 `m_clk`). -/
@[expose] def axilCdcWrStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair AxilCdcWrState.qtype AxilCdcWrIn.qtype)
                (.pair AxilCdcWrState.qtype AxilCdcWrOut.qtype) :=
  (quartz|
    fn step_axil_cdc_wr (arg : .pair AxilCdcWrState.qtype AxilCdcWrIn.qtype) :
        .pair AxilCdcWrState.qtype AxilCdcWrOut.qtype :=
      let (st, inp) := arg
      let out  := $(axilCdcWrMooreOut (quartz| st))
      let sDom' := $(stepAxilCdcWrSDom (quartz| inp.ticks.tick_s_clk) (quartz| inp.clkmode)
        (quartz| inp.s) (quartz| st.sDom) (quartz| st.mDom))
      let mDom' := $(stepAxilCdcWrMDom (quartz| inp.ticks.tick_m_clk) (quartz| inp.clkmode)
        (quartz| inp.m) (quartz| st.sDom) (quartz| st.mDom))
      ({ sDom := sDom', mDom := mDom' : AxilCdcWrState }, out))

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

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcWr
