/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x BIO AXI4-Lite Shared Channel, Crossbar & Adapter Types
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types`)

Single source of truth for the Baochip-1x BIO subsystem (`bio_bdma`) AXI4-Lite fabric
channel records, PicoRV32 native memory interface records, address-window constants, and
exact fabricated flip-flop state schemas (`619` FF in `/axil_demux` + `5` FF in `/prv_axil`).

Shared between workstream S6a (core-side adapter, register slices, arbiter, priority encoder,
1×2 crossbar) and workstream S6b (host-side `axil_cdc` and `axil_filter`).

Address map of `/axil_demux` (`bio_bdma.sv` `axil_crossbar` instance):
- Master 0 (`m0`, `peri_axil`): base `0x4000_0000`, width `29` (`0x4000_0000 .. 0x5FFF_FFFF`,
  `addr[31:29] == 3'b010`).
- Master 1 (`m1`, `mem_axil`):  base `0x6000_0000`, width `29` (`0x6000_0000 .. 0x7FFF_FFFF`,
  `addr[31:29] == 3'b011`).
- Any other address produces `DECERR` (`2'b11`) on the response channel and reaches no master.

Strictly RTL schemas, address-window helpers, and `wf` / `hasNoPadding` / `size` proofs
(`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch

public section

/-! ## 1. AXI4-Lite Response Codes & Crossbar Address-Window Constants -/

/-- AXI4-Lite `OKAY` response (`2'b00`). -/
@[expose] def axilRespOkay : BitVec 2 := 0#2

/-- AXI4-Lite `EXOKAY` response (`2'b01`). -/
@[expose] def axilRespExokay : BitVec 2 := 1#2

/-- AXI4-Lite `SLVERR` response (`2'b10`). -/
@[expose] def axilRespSlverr : BitVec 2 := 2#2

/-- AXI4-Lite `DECERR` response (`2'b11`). -/
@[expose] def axilRespDecerr : BitVec 2 := 3#2

/-- Master 0 (`peri_axil`) base address (`0x4000_0000`, `/29` window). -/
@[expose] def periBaseAddr : BitVec 32 := 0x40000000#32

/-- Master 1 (`mem_axil`) base address (`0x6000_0000`, `/29` window). -/
@[expose] def memBaseAddr : BitVec 32 := 0x60000000#32

/-- Per-master address window width in bits (`M_ADDR_WIDTH = {32'd29, 32'd29}`). -/
@[expose] def windowAddrWidth : Nat := 29

/-- Top 3 address bits selecting Master 0 (`peri_axil`, `0x4000_0000 .. 0x5FFF_FFFF`). -/
@[expose] def periAddrPrefix : BitVec 3 := 0b010#3

/-- Top 3 address bits selecting Master 1 (`mem_axil`, `0x6000_0000 .. 0x7FFF_FFFF`). -/
@[expose] def memAddrPrefix : BitVec 3 := 0b011#3

/-- Decidable check: address falls in Master 0 (`peri_axil`) window `0x4000_0000/29`. -/
@[expose] def inPeriWindow (addr : BitVec 32) : Bool :=
  addr.extractLsb' 29 3 == periAddrPrefix

/-- Decidable check: address falls in Master 1 (`mem_axil`) window `0x6000_0000/29`. -/
@[expose] def inMemWindow (addr : BitVec 32) : Bool :=
  addr.extractLsb' 29 3 == memAddrPrefix

/-- Decidable check: address falls in either mapped master window (`peri` or `mem`). -/
@[expose] def inAnyWindow (addr : BitVec 32) : Bool :=
  inPeriWindow addr || inMemWindow addr

/-- Quartz combinational check for Master 0 (`peri_axil`) window (`addr[31:29] == 3'b010`). -/
@[expose, reducible] def qInPeriWindow {var fn}
    (addr : QExpr var fn (.bits 32)) : QExpr var fn .bool :=
  (quartz| ($addr)[31:29] == 0b010#3)

/-- Quartz combinational check for Master 1 (`mem_axil`) window (`addr[31:29] == 3'b011`). -/
@[expose, reducible] def qInMemWindow {var fn}
    (addr : QExpr var fn (.bits 32)) : QExpr var fn .bool :=
  (quartz| ($addr)[31:29] == 0b011#3)

/-! ## 2. Shared AXI4-Lite 32-bit Channel Records (S6a + S6b) -/

-- AXI4-Lite address channel (`AW` or `AR`, `36` bits).
quartz_struct! AxilAddr where
  addr  : BitVec 32
  prot  : BitVec 3
  valid : BitVec 1

-- AXI4-Lite write-data channel (`W`, `37` bits).
quartz_struct! AxilW where
  data  : BitVec 32
  strb  : BitVec 4
  valid : BitVec 1

-- AXI4-Lite write-response channel (`B`, `3` bits).
quartz_struct! AxilB where
  resp  : BitVec 2
  valid : BitVec 1

-- AXI4-Lite read-data channel (`R`, `35` bits).
quartz_struct! AxilR where
  data  : BitVec 32
  resp  : BitVec 2
  valid : BitVec 1

-- AXI4-Lite read-side master-to-slave bundle (`AR` + `rready`, `37` bits).
quartz_struct! AxilRdReq where
  ar     : AxilAddr
  rready : BitVec 1

-- AXI4-Lite read-side slave-to-master bundle (`arready` + `R`, `36` bits).
quartz_struct! AxilRdRsp where
  arready : BitVec 1
  r       : AxilR

-- AXI4-Lite write-side master-to-slave bundle (`AW` + `W` + `bready`, `74` bits).
quartz_struct! AxilWrReq where
  aw     : AxilAddr
  w      : AxilW
  bready : BitVec 1

-- AXI4-Lite write-side slave-to-master bundle (`awready` + `wready` + `B`, `5` bits).
quartz_struct! AxilWrRsp where
  awready : BitVec 1
  wready  : BitVec 1
  b       : AxilB

-- Complete AXI4-Lite master-to-slave request bundle (`AW`, `W`, `bready`, `AR`, `rready`,
-- `111` bits). Shared directly with S6b (`axil_cdc`, `axil_filter`).
quartz_struct! AxilReq where
  aw     : AxilAddr
  w      : AxilW
  bready : BitVec 1
  ar     : AxilAddr
  rready : BitVec 1

-- Complete AXI4-Lite slave-to-master response bundle (`awready`, `wready`, `B`, `arready`, `R`,
-- `41` bits). Shared directly with S6b (`axil_cdc`, `axil_filter`).
quartz_struct! AxilRsp where
  awready : BitVec 1
  wready  : BitVec 1
  b       : AxilB
  arready : BitVec 1
  r       : AxilR

/-! ## 3. Native PicoRV32 Memory Interface & Adapter Records (`/prv_axil`, `5` FF) -/

-- PicoRV32 native memory request bundle (`70` bits).
quartz_struct! PicoMemReq where
  mem_valid : BitVec 1
  mem_instr : BitVec 1
  mem_addr  : BitVec 32
  mem_wdata : BitVec 32
  mem_wstrb : BitVec 4

-- PicoRV32 native memory response bundle (`33` bits).
quartz_struct! PicoMemRsp where
  mem_ready : BitVec 1
  mem_rdata : BitVec 32

-- Fabricated state of `/prv_axil` (`picorv32_axi_adapter_PIPELINE_AXI_MEM_READY1`, `5` FF).
-- Synchronous active-low `resetn`: `ack_awvalid` and `mem_ready_reg` clear to `0`;
-- `ack_arvalid`, `ack_wvalid`, and `xfer_done` hold their value during `!resetn`.
quartz_struct! PicoAxilAdapterState where
  ack_awvalid   : BitVec 1
  ack_arvalid   : BitVec 1
  ack_wvalid    : BitVec 1
  xfer_done     : BitVec 1
  mem_ready_reg : BitVec 1

-- Inputs to `picorv32_axi_adapter` (`PIPELINE_AXI_MEM_READY = 1`, `108` bits).
-- Mirrors RTL ports directly (`bresp`/`rresp` are absent from `picorv32_axi_adapter`).
quartz_struct! PicoAxilAdapterIn where
  resetn          : BitVec 1
  mem_axi_awready : BitVec 1
  mem_axi_wready  : BitVec 1
  mem_axi_bvalid  : BitVec 1
  mem_axi_arready : BitVec 1
  mem_axi_rvalid  : BitVec 1
  mem_axi_rdata   : BitVec 32
  mem             : PicoMemReq

-- Outputs of `picorv32_axi_adapter` (`144` bits = `111` AXI-Lite request + `33` PicoRV32 rsp).
quartz_struct! PicoAxilAdapterOut where
  axi : AxilReq
  mem : PicoMemRsp

/-! ## 4. Priority Encoder & 1-Port Blocking Arbiter Records (`3` FF) -/

-- Combinational input to `priority_encoder` (`WIDTH = 1, LSB_HIGH_PRIORITY = 1`).
quartz_struct! PriorityEncoder1In where
  input_unencoded : BitVec 1

-- Combinational output of `priority_encoder` (`WIDTH = 1, LSB_HIGH_PRIORITY = 1`, `3` bits).
quartz_struct! PriorityEncoder1Out where
  output_valid     : BitVec 1
  output_encoded   : BitVec 1
  output_unencoded : BitVec 1

-- Fabricated state of `arbiter` (`PORTS = 1`, `ARB_TYPE_ROUND_ROBIN = 1`, `ARB_BLOCK = 1`,
-- `ARB_BLOCK_ACK = 1`, `ARB_LSB_HIGH_PRIORITY = 1`, `3` FF).
-- RTL `mask_reg` (`1` bit) is constant `0` for `PORTS = 1` and removed by synthesis.
-- Reset style: synchronous active-high `rst`.
quartz_struct! Arbiter1State where
  grant_reg         : BitVec 1
  grant_valid_reg   : BitVec 1
  grant_encoded_reg : BitVec 1

-- Inputs to 1-port `arbiter` (`3` bits).
quartz_struct! Arbiter1In where
  rst         : BitVec 1
  request     : BitVec 1
  acknowledge : BitVec 1

-- Outputs of 1-port `arbiter` (`3` bits).
quartz_struct! Arbiter1Out where
  grant         : BitVec 1
  grant_valid   : BitVec 1
  grant_encoded : BitVec 1

/-! ## 5. AXI4-Lite Register-Slice Records (`4` / `37` / `71` / `112` FF) -/

-- Simple register slice (`REG_TYPE = 1`) for an AXI4-Lite address channel (`AR` or `AW`, `37` FF).
-- Used by `axil_register_rd_32_32_4_1_0{0,1}` (`37` FF) and AW half of
-- `axil_register_wr_32_32_4_1_2_0{0,1}`. Async active-high `rst` clears all flops to `0`.
quartz_struct! AxilAddrSimpleSliceState where
  s_axil_aready_reg : BitVec 1
  m_axil_aaddr_reg  : BitVec 32
  m_axil_aprot_reg  : BitVec 3
  m_axil_avalid_reg : BitVec 1

-- Simple register slice (`REG_TYPE = 1`) for the AXI4-Lite `B` channel (`4` FF).
-- Fabricated state of `axil_register_wr_32_32_4_0_0_1` (`s_ifaces_0__reg_inst` in `wr`).
-- Async active-high `rst` clears all flops to `0`.
quartz_struct! AxilBSimpleSliceState where
  m_axil_bready_reg : BitVec 1
  s_axil_bresp_reg  : BitVec 2
  s_axil_bvalid_reg : BitVec 1

-- Full-throughput skid buffer (`REG_TYPE = 2`) for the AXI4-Lite `W` channel (`75` FF).
-- Used by the W half of `axil_register_wr_32_32_4_1_2_0{0,1}`. Async active-high `rst`.
quartz_struct! AxilWSkidSliceState where
  s_axil_wready_reg       : BitVec 1
  m_axil_wdata_reg        : BitVec 32
  m_axil_wstrb_reg        : BitVec 4
  m_axil_wvalid_reg       : BitVec 1
  temp_m_axil_wdata_reg   : BitVec 32
  temp_m_axil_wstrb_reg   : BitVec 4
  temp_m_axil_wvalid_reg  : BitVec 1

-- Full-throughput skid buffer (`REG_TYPE = 2`) for the AXI4-Lite `R` channel (`71` FF).
-- Fabricated state of `axil_register_rd_32_32_4_0_2` (`s_ifaces_0__reg_inst` in `rd`,
-- `USE_ECO = 1`). Async active-high `rst` clears all flops to `0`.
quartz_struct! AxilRSkidSliceState where
  m_axil_rready_reg       : BitVec 1
  s_axil_rdata_reg        : BitVec 32
  s_axil_rresp_reg        : BitVec 2
  s_axil_rvalid_reg       : BitVec 1
  temp_s_axil_rdata_reg   : BitVec 32
  temp_s_axil_rresp_reg   : BitVec 2
  temp_s_axil_rvalid_reg  : BitVec 1

-- Fabricated state of `axil_register_wr_32_32_4_1_2_0{0,1}` (`m_ifaces_{0,1}__reg_inst` in `wr`,
-- `AW_REG_TYPE = 1, W_REG_TYPE = 2, B_REG_TYPE = 0`, `112` FF = `37` AW + `75` W).
quartz_struct! AxilRegWrMState where
  aw : AxilAddrSimpleSliceState
  w  : AxilWSkidSliceState

-- Inputs to `axil_register_rd` (`74` bits).
quartz_struct! AxilRegRdIn where
  rst : BitVec 1
  s   : AxilRdReq
  m   : AxilRdRsp

-- Outputs of `axil_register_rd` (`73` bits).
quartz_struct! AxilRegRdOut where
  s : AxilRdRsp
  m : AxilRdReq

-- Inputs to `axil_register_wr` (`80` bits).
quartz_struct! AxilRegWrIn where
  rst : BitVec 1
  s   : AxilWrReq
  m   : AxilWrRsp

-- Outputs of `axil_register_wr` (`79` bits).
quartz_struct! AxilRegWrOut where
  s : AxilWrRsp
  m : AxilWrReq

/-! ## 6. Crossbar Address-Decode & Admission-Control Records (`6` / `7` FF) -/

-- Fabricated state of `axil_crossbar_addr` with `WC_OUTPUT = 0` (`rd` side, `6` FF).
-- RTL `state_reg[2:1]` (`2` bits) and `m_wc_valid_reg` (`1` bit) are constant `0` and removed
-- by synthesis. Async active-high `rst` clears all flops to `0`.
quartz_struct! CrossbarAddrRdState where
  state_reg         : BitVec 1
  s_axil_aready_reg : BitVec 1
  m_select_reg      : BitVec 1
  m_axil_avalid_reg : BitVec 1
  m_decerr_reg      : BitVec 1
  m_rc_valid_reg    : BitVec 1

-- Fabricated state of `axil_crossbar_addr` with `WC_OUTPUT = 1` (`wr` side, `7` FF).
-- RTL `state_reg[2:1]` (`2` bits) are constant `0` and removed by synthesis.
-- Async active-high `rst` clears all flops to `0`.
quartz_struct! CrossbarAddrWrState where
  state_reg         : BitVec 1
  s_axil_aready_reg : BitVec 1
  m_select_reg      : BitVec 1
  m_axil_avalid_reg : BitVec 1
  m_decerr_reg      : BitVec 1
  m_wc_valid_reg    : BitVec 1
  m_rc_valid_reg    : BitVec 1

-- Inputs to `axil_crossbar_addr` (`40` bits).
quartz_struct! CrossbarAddrIn where
  rst           : BitVec 1
  s_axil_a      : AxilAddr
  m_axil_aready : BitVec 1
  m_wc_ready    : BitVec 1
  m_rc_ready    : BitVec 1

-- Outputs of `axil_crossbar_addr` (`9` bits).
quartz_struct! CrossbarAddrOut where
  s_axil_aready : BitVec 1
  m_select      : BitVec 1
  m_axil_avalid : BitVec 1
  m_wc_select   : BitVec 1
  m_wc_decerr   : BitVec 1
  m_wc_valid    : BitVec 1
  m_rc_select   : BitVec 1
  m_rc_decerr   : BitVec 1
  m_rc_valid    : BitVec 1

/-! ## 7. 1×2 AXI4-Lite Crossbar State & IO Records (`619` FF = `356` Wr + `263` Rd) -/

-- Slave-side response-routing FIFO state (`S_ACCEPT = 16`, `FIFO_ADDR_WIDTH = 5`, `80` FF).
-- Identical structure in `axil_crossbar_rd` and `axil_crossbar_wr`. Async active-high `rst`.
quartz_struct! CrossbarSlaveRespFifoState where
  fifo_wr_ptr_reg    : BitVec 6
  fifo_rd_ptr_reg    : BitVec 6
  fifo_select        : QVec (BitVec 1) 32
  fifo_decerr        : QVec (BitVec 1) 32
  fifo_rd_select_reg : BitVec 1
  fifo_rd_decerr_reg : BitVec 1
  fifo_rd_valid_reg  : BitVec 1
  fifo_half_full_reg : BitVec 1

-- Master-side response-tracking FIFO state (`M_ISSUE = 16`, `FIFO_ADDR_WIDTH = 5`, `13` FF).
-- RTL `fifo_select[31:0]` (`32` bits per master) is unread when `S_COUNT = 1` and removed by
-- synthesis. Async active-high `rst`.
quartz_struct! CrossbarMasterFifoState where
  fifo_wr_ptr_reg    : BitVec 6
  fifo_rd_ptr_reg    : BitVec 6
  fifo_half_full_reg : BitVec 1

-- Slave-side write-data routing control (`3` FF, `s_ifaces_0` in `axil_crossbar_wr`).
-- Async active-high `rst` clears all flops to `0`.
quartz_struct! CrossbarWrSlaveWState where
  w_select_reg       : BitVec 1
  w_drop_reg         : BitVec 1
  w_select_valid_reg : BitVec 1

-- Master-side write-data routing control (`3` FF, `m_ifaces_{0,1}` in `axil_crossbar_wr`).
-- Async active-high `rst`: `w_select_new_reg` sets to `1`; `w_select_reg` and
-- `w_select_valid_reg` clear to `0`.
quartz_struct! CrossbarWrMasterWState where
  w_select_reg       : BitVec 1
  w_select_valid_reg : BitVec 1
  w_select_new_reg   : BitVec 1

-- Per-master Read crossbar state (`53` FF = `13` fifo + `3` arb + `37` reg).
quartz_struct! CrossbarRdMasterState where
  fifo : CrossbarMasterFifoState
  arb  : Arbiter1State
  reg  : AxilAddrSimpleSliceState

-- Complete 1×2 Read crossbar state (`263` FF = `80` sFifo + `6` sAddr + `71` sReg + `2 × 53` m).
quartz_struct! CrossbarRdState where
  sFifo : CrossbarSlaveRespFifoState
  sAddr : CrossbarAddrRdState
  sReg  : AxilRSkidSliceState
  m0    : CrossbarRdMasterState
  m1    : CrossbarRdMasterState

-- Per-master Write crossbar state (`131` FF = `13` fifo + `3` wCtl + `3` arb + `112` reg).
quartz_struct! CrossbarWrMasterState where
  fifo : CrossbarMasterFifoState
  wCtl : CrossbarWrMasterWState
  arb  : Arbiter1State
  reg  : AxilRegWrMState

-- Complete 1×2 Write crossbar state (`356` FF = `80` sFifo + `7` sAddr + `3` sWCtl + `4` sReg
-- + `2 × 131` m).
quartz_struct! CrossbarWrState where
  sFifo : CrossbarSlaveRespFifoState
  sAddr : CrossbarAddrWrState
  sWCtl : CrossbarWrSlaveWState
  sReg  : AxilBSimpleSliceState
  m0    : CrossbarWrMasterState
  m1    : CrossbarWrMasterState

-- Complete `/axil_demux` 1×2 AXI4-Lite crossbar state (`619` FF = `356` Wr + `263` Rd).
quartz_struct! CrossbarState where
  wr : CrossbarWrState
  rd : CrossbarRdState

-- Inputs to `axil_crossbar_rd` (`1×2`, `110` bits; `m0` = `peri_axil`, `m1` = `mem_axil`).
quartz_struct! CrossbarRdIn where
  rst : BitVec 1
  s   : AxilRdReq
  m0  : AxilRdRsp
  m1  : AxilRdRsp

-- Outputs of `axil_crossbar_rd` (`1×2`, `110` bits).
quartz_struct! CrossbarRdOut where
  s  : AxilRdRsp
  m0 : AxilRdReq
  m1 : AxilRdReq

-- Inputs to `axil_crossbar_wr` (`1×2`, `85` bits; `m0` = `peri_axil`, `m1` = `mem_axil`).
quartz_struct! CrossbarWrIn where
  rst : BitVec 1
  s   : AxilWrReq
  m0  : AxilWrRsp
  m1  : AxilWrRsp

-- Outputs of `axil_crossbar_wr` (`1×2`, `153` bits).
quartz_struct! CrossbarWrOut where
  s  : AxilWrRsp
  m0 : AxilWrReq
  m1 : AxilWrReq

-- Inputs to `axil_crossbar` (`/axil_demux`, `1×2`, `194` bits).
-- `m0` connects to `peri_cdc` (`0x4000_0000/29`), `m1` connects to `mem_cdc` (`0x6000_0000/29`).
quartz_struct! CrossbarIn where
  rst : BitVec 1
  s   : AxilReq
  m0  : AxilRsp
  m1  : AxilRsp

-- Outputs of `axil_crossbar` (`/axil_demux`, `1×2`, `263` bits).
quartz_struct! CrossbarOut where
  s  : AxilRsp
  m0 : AxilReq
  m1 : AxilReq

/-! ## 8. Schema Well-Formedness, Padding-Freedom & Exact State-Size Lemmas (`<= std3`) -/

/-- All shared AXI4-Lite and PicoRV32 channel schemas are well-formed and padding-free. -/
theorem axilChannels_wf_noPadding :
    (AxilAddr.qtype.wf = true ∧ AxilAddr.qtype.hasNoPadding = true) ∧
    (AxilW.qtype.wf = true ∧ AxilW.qtype.hasNoPadding = true) ∧
    (AxilB.qtype.wf = true ∧ AxilB.qtype.hasNoPadding = true) ∧
    (AxilR.qtype.wf = true ∧ AxilR.qtype.hasNoPadding = true) ∧
    (AxilRdReq.qtype.wf = true ∧ AxilRdReq.qtype.hasNoPadding = true) ∧
    (AxilRdRsp.qtype.wf = true ∧ AxilRdRsp.qtype.hasNoPadding = true) ∧
    (AxilWrReq.qtype.wf = true ∧ AxilWrReq.qtype.hasNoPadding = true) ∧
    (AxilWrRsp.qtype.wf = true ∧ AxilWrRsp.qtype.hasNoPadding = true) ∧
    (AxilReq.qtype.wf = true ∧ AxilReq.qtype.hasNoPadding = true) ∧
    (AxilRsp.qtype.wf = true ∧ AxilRsp.qtype.hasNoPadding = true) ∧
    (PicoMemReq.qtype.wf = true ∧ PicoMemReq.qtype.hasNoPadding = true) ∧
    (PicoMemRsp.qtype.wf = true ∧ PicoMemRsp.qtype.hasNoPadding = true) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
   ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- Exact bitwidths of all shared AXI4-Lite and PicoRV32 channel records. -/
theorem axilChannels_sizes :
    AxilAddr.qtype.size = 36 ∧ AxilW.qtype.size = 37 ∧
    AxilB.qtype.size = 3 ∧ AxilR.qtype.size = 35 ∧
    AxilRdReq.qtype.size = 37 ∧ AxilRdRsp.qtype.size = 36 ∧
    AxilWrReq.qtype.size = 74 ∧ AxilWrRsp.qtype.size = 5 ∧
    AxilReq.qtype.size = 111 ∧ AxilRsp.qtype.size = 41 ∧
    PicoMemReq.qtype.size = 70 ∧ PicoMemRsp.qtype.size = 33 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact flop counts for every S6a state schema (`5` adapter + `619` crossbar = `624` FF). -/
theorem axilStates_sizes :
    PicoAxilAdapterState.qtype.size = 5 ∧
    Arbiter1State.qtype.size = 3 ∧
    AxilAddrSimpleSliceState.qtype.size = 37 ∧
    AxilBSimpleSliceState.qtype.size = 4 ∧
    AxilWSkidSliceState.qtype.size = 75 ∧
    AxilRSkidSliceState.qtype.size = 71 ∧
    AxilRegWrMState.qtype.size = 112 ∧
    CrossbarAddrRdState.qtype.size = 6 ∧
    CrossbarAddrWrState.qtype.size = 7 ∧
    CrossbarSlaveRespFifoState.qtype.size = 80 ∧
    CrossbarMasterFifoState.qtype.size = 13 ∧
    CrossbarWrSlaveWState.qtype.size = 3 ∧
    CrossbarWrMasterWState.qtype.size = 3 ∧
    CrossbarRdMasterState.qtype.size = 53 ∧
    CrossbarRdState.qtype.size = 263 ∧
    CrossbarWrMasterState.qtype.size = 131 ∧
    CrossbarWrState.qtype.size = 356 ∧
    CrossbarState.qtype.size = 619 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- All S6a state and top-level IO schemas are well-formed and padding-free. -/
theorem axilStates_wf_noPadding :
    (PicoAxilAdapterState.qtype.wf = true ∧ PicoAxilAdapterState.qtype.hasNoPadding = true) ∧
    (Arbiter1State.qtype.wf = true ∧ Arbiter1State.qtype.hasNoPadding = true) ∧
    (AxilAddrSimpleSliceState.qtype.wf = true ∧
      AxilAddrSimpleSliceState.qtype.hasNoPadding = true) ∧
    (AxilBSimpleSliceState.qtype.wf = true ∧ AxilBSimpleSliceState.qtype.hasNoPadding = true) ∧
    (AxilWSkidSliceState.qtype.wf = true ∧ AxilWSkidSliceState.qtype.hasNoPadding = true) ∧
    (AxilRSkidSliceState.qtype.wf = true ∧ AxilRSkidSliceState.qtype.hasNoPadding = true) ∧
    (AxilRegWrMState.qtype.wf = true ∧ AxilRegWrMState.qtype.hasNoPadding = true) ∧
    (CrossbarAddrRdState.qtype.wf = true ∧ CrossbarAddrRdState.qtype.hasNoPadding = true) ∧
    (CrossbarAddrWrState.qtype.wf = true ∧ CrossbarAddrWrState.qtype.hasNoPadding = true) ∧
    (CrossbarRdState.qtype.wf = true ∧ CrossbarRdState.qtype.hasNoPadding = true) ∧
    (CrossbarWrState.qtype.wf = true ∧ CrossbarWrState.qtype.hasNoPadding = true) ∧
    (CrossbarState.qtype.wf = true ∧ CrossbarState.qtype.hasNoPadding = true) ∧
    (CrossbarIn.qtype.wf = true ∧ CrossbarIn.qtype.hasNoPadding = true) ∧
    (CrossbarOut.qtype.wf = true ∧ CrossbarOut.qtype.hasNoPadding = true) ∧
    (PicoAxilAdapterIn.qtype.wf = true ∧ PicoAxilAdapterIn.qtype.hasNoPadding = true) ∧
    (PicoAxilAdapterOut.qtype.wf = true ∧ PicoAxilAdapterOut.qtype.hasNoPadding = true) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
   ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- Individual state-size lemmas for convenient downstream reference. -/
theorem picoAxilAdapterState_size : PicoAxilAdapterState.qtype.size = 5 := rfl
theorem arbiter1State_size : Arbiter1State.qtype.size = 3 := rfl
theorem axilAddrSimpleSliceState_size : AxilAddrSimpleSliceState.qtype.size = 37 := rfl
theorem axilBSimpleSliceState_size : AxilBSimpleSliceState.qtype.size = 4 := rfl
theorem axilWSkidSliceState_size : AxilWSkidSliceState.qtype.size = 75 := rfl
theorem axilRSkidSliceState_size : AxilRSkidSliceState.qtype.size = 71 := rfl
theorem axilRegWrMState_size : AxilRegWrMState.qtype.size = 112 := rfl
theorem crossbarAddrRdState_size : CrossbarAddrRdState.qtype.size = 6 := rfl
theorem crossbarAddrWrState_size : CrossbarAddrWrState.qtype.size = 7 := rfl
theorem crossbarRdState_size : CrossbarRdState.qtype.size = 263 := rfl
theorem crossbarWrState_size : CrossbarWrState.qtype.size = 356 := rfl
theorem crossbarState_size : CrossbarState.qtype.size = 619 := rfl

/-- The peripheral and memory address windows are disjoint. -/
theorem window_disjoint (addr : BitVec 32) :
    ¬(inPeriWindow addr = true ∧ inMemWindow addr = true) := by
  intro ⟨h0, h1⟩
  simp [inPeriWindow, inMemWindow, periAddrPrefix, memAddrPrefix] at h0 h1
  rw [h0] at h1
  exact absurd h1 (by decide)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
