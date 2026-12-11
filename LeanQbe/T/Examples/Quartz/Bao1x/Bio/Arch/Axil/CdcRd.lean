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

Note: local AXI-Lite channel structs (`AxilArCh`, `AxilRCh`) will be replaced by
`Bio.Arch.Axil.Types` once sibling S6a's interface commit lands.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcRd

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf

public section

/-! ## 1. Channel, Per-Domain I/O, and State Schemas (`quartz_struct!`) -/

-- Local AXI4-Lite AR channel (36 bits; temporary until S6a's `Bio.Arch.Axil.Types` merges).
quartz_struct! AxilArCh where
  addr  : BitVec 32
  prot  : BitVec 3
  valid : BitVec 1

-- Local AXI4-Lite R channel (35 bits; temporary until S6a's `Bio.Arch.Axil.Types` merges).
quartz_struct! AxilRCh where
  data  : BitVec 32
  resp  : BitVec 2
  valid : BitVec 1

-- Independent two-clock tick enables for `axil_cdc_rd`.
quartz_struct! AxilCdcRdTicks where
  tick_s_clk : BitVec 1
  tick_m_clk : BitVec 1

-- Slave-domain (`s_clk`) inputs to `axil_cdc_rd`.
quartz_struct! AxilCdcRdSIn where
  s_rst    : BitVec 1
  s_ar     : AxilArCh
  s_rready : BitVec 1

-- Slave-domain (`s_clk`) outputs from `axil_cdc_rd`.
quartz_struct! AxilCdcRdSOut where
  s_arready : BitVec 1
  s_r       : AxilRCh

-- Master-domain (`m_clk`) inputs to `axil_cdc_rd`.
quartz_struct! AxilCdcRdMIn where
  m_rst     : BitVec 1
  m_arready : BitVec 1
  m_r       : AxilRCh

-- Master-domain (`m_clk`) outputs from `axil_cdc_rd`.
quartz_struct! AxilCdcRdMOut where
  m_ar     : AxilArCh
  m_rready : BitVec 1

-- Combined input bundle for `qAxilCdcRd`.
quartz_struct! AxilCdcRdIn where
  ticks   : AxilCdcRdTicks
  clkmode : BitVec 2
  s       : AxilCdcRdSIn
  m       : AxilCdcRdMIn

-- Combined output bundle for `qAxilCdcRd`.
quartz_struct! AxilCdcRdOut where
  s : AxilCdcRdSOut
  m : AxilCdcRdMOut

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
    AxilArCh.qtype.wf = true ∧ AxilArCh.qtype.hasNoPadding = true ∧
    AxilRCh.qtype.wf = true ∧ AxilRCh.qtype.hasNoPadding = true ∧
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
    { s := { s_arready := !sd.s_axil_arvalid_reg && !sd.s_axil_rvalid_reg,
             s_r       := { data  := sd.s_axil_rdata_reg,
                            resp  := sd.s_axil_rresp_reg,
                            valid := sd.s_axil_rvalid_reg } },
      m := { m_ar     := { addr  := md.m_axil_araddr_reg,
                           prot  := md.m_axil_arprot_reg,
                           valid := md.m_axil_arvalid_reg },
             m_rready := !md.m_axil_rvalid_reg } })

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
    let rvalid0 := sd.s_axil_rvalid_reg && !sIn.s_rready
    let arCanCap := !sd.s_axil_arvalid_reg && !sd.s_axil_rvalid_reg
    let araddr0  := if arCanCap then sIn.s_ar.addr  else sd.s_axil_araddr_reg
    let arprot0  := if arCanCap then sIn.s_ar.prot  else sd.s_axil_arprot_reg
    let arvalid0 := if arCanCap then sIn.s_ar.valid else sd.s_axil_arvalid_reg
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
    let sState'   := if sRst then 0#2   else if tickS then stNext      else sd.s_state_reg
    let sFlag'    := if sRst then false else if tickS then flagNext    else sd.s_flag_reg
    let sAraddr'  := if sRst then 0#32  else if tickS then araddr0     else sd.s_axil_araddr_reg
    let sArprot'  := if sRst then 0#3   else if tickS then arprot0     else sd.s_axil_arprot_reg
    let sArvalid' := if sRst then false else if tickS then arvalidNext else sd.s_axil_arvalid_reg
    let sRdata'   := if sRst then 0#32  else if tickS then rdataNext   else sd.s_axil_rdata_reg
    let sRresp'   := if sRst then 0#2   else if tickS then rrespNext   else sd.s_axil_rresp_reg
    let sRvalid'  := if sRst then false else if tickS then rvalidNext  else sd.s_axil_rvalid_reg
    -- 6 no-reset synchronizer flops (`always @(posedge s_clk)`)
    let mSync1' := if tickS then md.m_flag_reg       else sd.m_flag_sync_reg_1
    let mSync2' := if tickS then sd.m_flag_sync_reg_1 else sd.m_flag_sync_reg_2
    let mMode0' := if tickS then clkmode             else sd.m_clkmode_0
    let mMode1' := if tickS then sd.m_clkmode_0      else sd.m_clkmode_1
    { s_state_reg        := sState',
      s_flag_reg         := sFlag',
      s_axil_araddr_reg  := sAraddr',
      s_axil_arprot_reg  := sArprot',
      s_axil_arvalid_reg := sArvalid',
      s_axil_rdata_reg   := sRdata',
      s_axil_rresp_reg   := sRresp',
      s_axil_rvalid_reg  := sRvalid',
      m_flag_sync_reg_1  := mSync1',
      m_flag_sync_reg_2  := mSync2',
      m_clkmode_0        := mMode0',
      m_clkmode_1        := mMode1' : AxilCdcRdSDomState })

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
    let arvalid0 := md.m_axil_arvalid_reg && !mIn.m_arready
    let rCanCap  := !md.m_axil_rvalid_reg
    let rdata0   := if rCanCap then mIn.m_r.data  else md.m_axil_rdata_reg
    let rresp0   := if rCanCap then mIn.m_r.resp  else md.m_axil_rresp_reg
    let rvalid0  := if rCanCap then mIn.m_r.valid else md.m_axil_rvalid_reg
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
    let mState'   := if mRst then 0#2   else if tickM then stNext      else md.m_state_reg
    let mFlag'    := if mRst then false else if tickM then flagNext    else md.m_flag_reg
    let mAraddr'  := if mRst then 0#32  else if tickM then araddrNext  else md.m_axil_araddr_reg
    let mArprot'  := if mRst then 0#3   else if tickM then arprotNext  else md.m_axil_arprot_reg
    let mArvalid' := if mRst then false else if tickM then arvalidNext else md.m_axil_arvalid_reg
    let mRdata'   := if mRst then 0#32  else if tickM then rdata0      else md.m_axil_rdata_reg
    let mRresp'   := if mRst then 0#2   else if tickM then rresp0      else md.m_axil_rresp_reg
    let mRvalid'  := if mRst then true  else if tickM then rvalidNext  else md.m_axil_rvalid_reg
    -- 6 no-reset synchronizer flops (`always @(posedge m_clk)`)
    let sSync1' := if tickM then sd.s_flag_reg        else md.s_flag_sync_reg_1
    let sSync2' := if tickM then md.s_flag_sync_reg_1 else md.s_flag_sync_reg_2
    let sMode0' := if tickM then clkmode              else md.s_clkmode_0
    let sMode1' := if tickM then md.s_clkmode_0       else md.s_clkmode_1
    { m_state_reg        := mState',
      m_flag_reg         := mFlag',
      m_axil_araddr_reg  := mAraddr',
      m_axil_arprot_reg  := mArprot',
      m_axil_arvalid_reg := mArvalid',
      m_axil_rdata_reg   := mRdata',
      m_axil_rresp_reg   := mRresp',
      m_axil_rvalid_reg  := mRvalid',
      s_flag_sync_reg_1  := sSync1',
      s_flag_sync_reg_2  := sSync2',
      s_clkmode_0        := sMode0',
      s_clkmode_1        := sMode1' : AxilCdcRdMDomState })

/-! ## 4. Sequential Module `qAxilCdcRd` & Well-Formedness (`<= std3`) -/

/-- Step function for `axil_cdc_rd` (160 FF = 80 `s_clk` + 80 `m_clk`). -/
@[expose] def axilCdcRdStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair AxilCdcRdState.qtype AxilCdcRdIn.qtype)
                (.pair AxilCdcRdState.qtype AxilCdcRdOut.qtype) :=
  (quartz|
    fn step_axil_cdc_rd (arg : .pair AxilCdcRdState.qtype AxilCdcRdIn.qtype) :
        .pair AxilCdcRdState.qtype AxilCdcRdOut.qtype :=
      let (st, inp) := arg
      let out  := $(axilCdcRdMooreOut (quartz| st))
      let sDom' := $(stepAxilCdcRdSDom (quartz| inp.ticks.tick_s_clk) (quartz| inp.clkmode)
        (quartz| inp.s) (quartz| st.sDom) (quartz| st.mDom))
      let mDom' := $(stepAxilCdcRdMDom (quartz| inp.ticks.tick_m_clk) (quartz| inp.clkmode)
        (quartz| inp.m) (quartz| st.sDom) (quartz| st.mDom))
      ({ sDom := sDom', mDom := mDom' : AxilCdcRdState }, out))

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

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcRd
