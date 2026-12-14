/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Register
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.AmbaBus
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Open-Source `pxbar` Peripheral AXI4-Lite Crossbar (`oss-sim` `bao_common.py`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Pxbar`)

Bit-exact Tier-0 (`<= std3`) Quartz RTL models and BIO routing/conservation theorems for the
Path 1 open-source peripheral crossbar (`deps/verilog-axi/rtl/axil_crossbar*.v`, clean Alex
Forencich RTL with NO ECO #13) synthesized from `baochip/baochip-1x` (`oss-sim` @ `40a7b05be`):

## Parameterization & M8 Alignment
- Slave-side register slices (passed by `bao_common.py` / `axil_crossbar.py`):
  `S_AW = 1` (`34` FF, prot-pruned), `S_W = 2` (`75` FF), `S_B = 1` (`4` FF),
  `S_AR = 1` (`34` FF, prot-pruned), `S_R = 2` (`71` FF, clean `USE_ECO = 0`).
- Master-side register slices (**M8**: `axil_crossbar.v` omits forwarding `M_*_REG_TYPE`,
  so `axil_crossbar_{wr,rd}` use defaults):
  `M_AW = 1` (`34` FF, prot-pruned), `M_W = 2` (`75` FF), `M_B = 0` (bypass),
  `M_AR = 1` (`34` FF, prot-pruned), `M_R = 0` (bypass).
- Migen ties `s_axil_{aw,ar}prot = 3'd0` and leaves `m_axil_{aw,ar}prot` unconnected, so
  Yosys prunes all 3-bit `prot` slice registers (`37 → 34` FF per AW/AR simple slice).
- Reuses `Bio.Arch.Axil.{Types, Register}` (`AxilW`, `AxilB`, `AxilR`, `stepWSkidSlice`,
  `stepBSimpleSlice`, `stepRSkidSliceClean`, `CrossbarMasterFifoState`, `CrossbarWrMasterWState`)
  and shares leaf `QSeqModule`s via `bindQFns` `.call` across all 9/15 master ports.

## Exact Synthesized Models & Flop Counts
1. `qOssPxbar1x9Bio` (`S_COUNT=1, M_COUNT=9`, **`2,158` FF exact** = `1,433` Wr + `725` Rd),
   matching `oss_pxbar_1x9_bio_gl.v` (`18` `DFF` + `2,131` `DFF_ARST` + `9` `DFF_ASET`).
2. `qOssPxbar2x9Bio` (`S_COUNT=2, M_COUNT=9`, **`3,416` FF exact** = `2,074` Wr + `1,342` Rd),
   matching `oss_pxbar_2x9_bio_gl.v` (`90` `DFF` + `3,317` `DFF_ARST` + `9` `DFF_ASET`).
3. `qOssPxbar2x15Full` (`S_COUNT=2, M_COUNT=15`, **`4,892` FF exact** = `3,046` Wr + `1,846` Rd),
   matching `oss_pxbar_2x15_full_gl.v` (`150` `DFF` + `4,727` `DFF_ARST` + `15` `DFF_ASET`,
   exact `bao_common.py` `p_axil + dma_axil → 15 peripherals`, BIO slots `2..10`).

## BIO Routing & Conservation Theorems (`<= std3`)
- `qOssPxbar2x15Full_bio_read_exact` & `qOssPxbar2x15Full_bio_write_exact` (plus `1x9`
  equivalents): under single-outstanding `p_axil` traffic with `dma_axil` quiescent
  (`A3 SoleBioHost`), every aligned 32-bit BIO access (`IsBioM0Addr addr`) decodes to the
  exact port matching `AmbaBus.decodeBioPort addr`, forwards `(addr, data, strb)` 1:1 with
  zero crosstalk on all other master ports, returns `(bresp, rdata, rresp)` 1:1, and asserts
  `p_axil.b.valid` / `p_axil.r.valid` **only after** the selected BIO channel returns
  `m_bvalid` / `m_rvalid`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Register
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

public section

/-! ## 1. Prot-Free AXI4-Lite Channel, Slice, Arbiter, FIFO & Crossbar Schemas -/

-- Prot-free AXI4-Lite address channel (`33` bits: `addr` + `valid`).
quartz_struct! AxilAddrNP where
  addr  : BitVec 32
  valid : BitVec 1

-- Prot-free AXI4-Lite read-side request (`34` bits).
quartz_struct! AxilRdReqNP where
  ar     : AxilAddrNP
  rready : BitVec 1

-- Prot-free AXI4-Lite write-side request (`71` bits).
quartz_struct! AxilWrReqNP where
  aw     : AxilAddrNP
  w      : AxilW
  bready : BitVec 1

-- Prot-free complete AXI4-Lite master-to-slave request (`105` bits).
quartz_struct! AxilReqNP where
  aw     : AxilAddrNP
  w      : AxilW
  bready : BitVec 1
  ar     : AxilAddrNP
  rready : BitVec 1

-- Prot-pruned simple address register slice (`REG_TYPE = 1`, `34` FF, async active-high `rst`).
quartz_struct! AxilAddrNPSliceState where
  s_axil_aready_reg : BitVec 1
  m_axil_aaddr_reg  : BitVec 32
  m_axil_avalid_reg : BitVec 1

-- Slave-side read register slice (`S_AR = 1, S_R = 2`, `105` FF = `34` AR + `71` clean R skid).
quartz_struct! PxbarSlaveRegRdState where
  ar : AxilAddrNPSliceState
  r  : AxilRSkidSliceState

-- Slave-side write register slice (`S_AW = 1, S_W = 2, S_B = 1`, `113` FF).
quartz_struct! PxbarSlaveRegWrState where
  aw : AxilAddrNPSliceState
  w  : AxilWSkidSliceState
  b  : AxilBSimpleSliceState

-- Master-side write register slice (`M_AW = 1, M_W = 2, M_B = 0`, `109` FF).
quartz_struct! PxbarMasterRegWrState where
  aw : AxilAddrNPSliceState
  w  : AxilWSkidSliceState

-- Yosys-merged 1-port blocking arbiter (`PORTS = 1`, `1` FF `DFF`, sync active-high `rst`).
-- `grant_reg` and `grant_valid_reg` are merged; `grant_encoded_reg` and `mask_reg` are constant 0.
quartz_struct! Arbiter1CompactState where
  grant_reg : BitVec 1

-- Yosys-merged 2-port round-robin blocking arbiter (`PORTS = 2`, `5` FF `DFF`, sync `rst`).
-- `grant_reg[1]` and `grant_encoded_reg` are merged into `grant_encoded`.
quartz_struct! Arbiter2State where
  grant0        : BitVec 1
  grant_encoded : BitVec 1
  grant_valid   : BitVec 1
  mask_reg      : BitVec 2

-- Slave-side response-routing FIFO (`S_ACCEPT = 16`, `CL_M_COUNT = 4`, `179` FF, async `rst`).
quartz_struct! PxbarSlaveFifoState where
  fifo_wr_ptr_reg    : BitVec 6
  fifo_rd_ptr_reg    : BitVec 6
  fifo_select        : QVec (BitVec 4) 32
  fifo_decerr        : QVec (BitVec 1) 32
  fifo_rd_select_reg : BitVec 4
  fifo_rd_decerr_reg : BitVec 1
  fifo_rd_valid_reg  : BitVec 1
  fifo_half_full_reg : BitVec 1

-- Master-side response-tracking FIFO for `S_COUNT = 2` (`M_ISSUE = 16`, `45` FF, async `rst`).
quartz_struct! PxbarMasterFifoS2State where
  fifo_wr_ptr_reg    : BitVec 6
  fifo_rd_ptr_reg    : BitVec 6
  fifo_select        : QVec (BitVec 1) 32
  fifo_half_full_reg : BitVec 1

-- Address decode & admission control (`WC_OUTPUT = 0`, `CL_M_COUNT = 4`, `9` FF, async `rst`).
quartz_struct! PxbarAddrRdState where
  state_reg         : BitVec 1
  s_axil_aready_reg : BitVec 1
  m_select_reg      : BitVec 4
  m_axil_avalid_reg : BitVec 1
  m_decerr_reg      : BitVec 1
  m_rc_valid_reg    : BitVec 1

-- Address decode & admission control (`WC_OUTPUT = 1`, `CL_M_COUNT = 4`, `10` FF, async `rst`).
quartz_struct! PxbarAddrWrState where
  state_reg         : BitVec 1
  s_axil_aready_reg : BitVec 1
  m_select_reg      : BitVec 4
  m_axil_avalid_reg : BitVec 1
  m_decerr_reg      : BitVec 1
  m_wc_valid_reg    : BitVec 1
  m_rc_valid_reg    : BitVec 1

-- Slave-side write-data routing control (`CL_M_COUNT = 4`, `6` FF, async `rst`).
quartz_struct! PxbarWrSlaveWState where
  w_select_reg       : BitVec 4
  w_drop_reg         : BitVec 1
  w_select_valid_reg : BitVec 1

-- Master-side write-data routing control for `S_COUNT = 1` (`2` FF; `w_select_reg` pruned).
-- `w_select_new_reg` uses `DFF_ASET` (resets to `1`).
quartz_struct! PxbarWrMasterWS1State where
  w_select_valid_reg : BitVec 1
  w_select_new_reg   : BitVec 1

-- Per-slave read state (`293` FF = `179` sFifo + `9` sAddr + `105` sReg).
quartz_struct! PxbarSlaveRdState where
  sFifo : PxbarSlaveFifoState
  sAddr : PxbarAddrRdState
  sReg  : PxbarSlaveRegRdState

-- Per-slave write state (`308` FF = `179` sFifo + `10` sAddr + `6` sWCtl + `113` sReg).
quartz_struct! PxbarSlaveWrState where
  sFifo : PxbarSlaveFifoState
  sAddr : PxbarAddrWrState
  sWCtl : PxbarWrSlaveWState
  sReg  : PxbarSlaveRegWrState

-- Per-master read state for `S_COUNT = 1` (`48` FF = `13` fifo + `1` arb + `34` reg).
quartz_struct! PxbarMasterRdS1State where
  fifo : CrossbarMasterFifoState
  arb  : Arbiter1CompactState
  reg  : AxilAddrNPSliceState

-- Per-master write state for `S_COUNT = 1` (`125` FF = `13` fifo + `2` wCtl + `1` arb + `109` reg).
quartz_struct! PxbarMasterWrS1State where
  fifo : CrossbarMasterFifoState
  wCtl : PxbarWrMasterWS1State
  arb  : Arbiter1CompactState
  reg  : PxbarMasterRegWrState

-- Per-master read state for `S_COUNT = 2` (`84` FF = `45` fifo + `5` arb + `34` reg).
quartz_struct! PxbarMasterRdS2State where
  fifo : PxbarMasterFifoS2State
  arb  : Arbiter2State
  reg  : AxilAddrNPSliceState

-- Per-master write state for `S_COUNT = 2` (`162` FF = `45` fifo + `3` wCtl + `5` arb + `109` reg).
quartz_struct! PxbarMasterWrS2State where
  fifo : PxbarMasterFifoS2State
  wCtl : CrossbarWrMasterWState
  arb  : Arbiter2State
  reg  : PxbarMasterRegWrState

-- Leaf module IO bundles for `bindQFns` `.call` reuse.
quartz_struct! PxbarSlaveFifoIn where
  rst      : BitVec 1
  wr_en    : BitVec 1
  wr_sel   : BitVec 4
  wr_dec   : BitVec 1
  rd_en    : BitVec 1

quartz_struct! PxbarAddrIn where
  rst           : BitVec 1
  s_axil_a      : AxilAddrNP
  m_axil_aready : BitVec 1
  m_wc_ready    : BitVec 1
  m_rc_ready    : BitVec 1

quartz_struct! PxbarAddrOut where
  s_axil_aready : BitVec 1
  m_select      : BitVec 4
  m_axil_avalid : BitVec 1
  m_wc_select   : BitVec 4
  m_wc_decerr   : BitVec 1
  m_wc_valid    : BitVec 1
  m_rc_select   : BitVec 4
  m_rc_decerr   : BitVec 1
  m_rc_valid    : BitVec 1

quartz_struct! PxbarSlaveRegRdIn where
  rst : BitVec 1
  s   : AxilRdReqNP
  m   : AxilRdRsp

quartz_struct! PxbarSlaveRegRdOut where
  s : AxilRdRsp
  m : AxilRdReqNP

quartz_struct! PxbarSlaveRegWrIn where
  rst : BitVec 1
  s   : AxilWrReqNP
  m   : AxilWrRsp

quartz_struct! PxbarSlaveRegWrOut where
  s : AxilWrRsp
  m : AxilWrReqNP

quartz_struct! PxbarMasterRdS1In where
  rst       : BitVec 1
  s_araddr  : BitVec 32
  int_arval : BitVec 1
  int_rrdy  : BitVec 1
  m_rsp     : AxilRdRsp

quartz_struct! PxbarMasterRdS1Out where
  int_arrdy : BitVec 1
  int_rval  : BitVec 1
  m_req     : AxilRdReqNP

quartz_struct! PxbarMasterWrS1In where
  rst       : BitVec 1
  s_awaddr  : BitVec 32
  s_wdata   : BitVec 32
  s_wstrb   : BitVec 4
  int_awval : BitVec 1
  int_wval  : BitVec 1
  int_brdy  : BitVec 1
  m_rsp     : AxilWrRsp

quartz_struct! PxbarMasterWrS1Out where
  int_awrdy : BitVec 1
  int_wrdy  : BitVec 1
  int_bval  : BitVec 1
  m_req     : AxilWrReqNP

quartz_struct! PxbarMasterRdS2In where
  rst        : BitVec 1
  s0_araddr  : BitVec 32
  s1_araddr  : BitVec 32
  int_arval0 : BitVec 1
  int_arval1 : BitVec 1
  int_rrdy0  : BitVec 1
  int_rrdy1  : BitVec 1
  m_rsp      : AxilRdRsp

quartz_struct! PxbarMasterRdS2Out where
  int_arrdy0 : BitVec 1
  int_arrdy1 : BitVec 1
  int_rval0  : BitVec 1
  int_rval1  : BitVec 1
  m_req      : AxilRdReqNP

quartz_struct! PxbarMasterWrS2In where
  rst        : BitVec 1
  s0_awaddr  : BitVec 32
  s1_awaddr  : BitVec 32
  s0_wdata   : BitVec 32
  s1_wdata   : BitVec 32
  s0_wstrb   : BitVec 4
  s1_wstrb   : BitVec 4
  int_awval0 : BitVec 1
  int_awval1 : BitVec 1
  int_wval0  : BitVec 1
  int_wval1  : BitVec 1
  int_brdy0  : BitVec 1
  int_brdy1  : BitVec 1
  m_rsp      : AxilWrRsp

quartz_struct! PxbarMasterWrS2Out where
  int_awrdy0 : BitVec 1
  int_awrdy1 : BitVec 1
  int_wrdy0  : BitVec 1
  int_wrdy1  : BitVec 1
  int_bval0  : BitVec 1
  int_bval1  : BitVec 1
  m_req      : AxilWrReqNP

-- 1×9 BIO crossbar state & IO (`2,158` FF = `1,433` Wr + `725` Rd).
quartz_struct! Pxbar1x9RdState where
  s : PxbarSlaveRdState
  m : QVec PxbarMasterRdS1State 9

quartz_struct! Pxbar1x9WrState where
  s : PxbarSlaveWrState
  m : QVec PxbarMasterWrS1State 9

quartz_struct! Pxbar1x9State where
  wr : Pxbar1x9WrState
  rd : Pxbar1x9RdState

quartz_struct! Pxbar1x9RdIn where
  rst : BitVec 1
  s   : AxilRdReqNP
  m   : QVec AxilRdRsp 9

quartz_struct! Pxbar1x9RdOut where
  s : AxilRdRsp
  m : QVec AxilRdReqNP 9

quartz_struct! Pxbar1x9WrIn where
  rst : BitVec 1
  s   : AxilWrReqNP
  m   : QVec AxilWrRsp 9

quartz_struct! Pxbar1x9WrOut where
  s : AxilWrRsp
  m : QVec AxilWrReqNP 9

quartz_struct! Pxbar1x9In where
  rst : BitVec 1
  s   : AxilReqNP
  m   : QVec AxilRsp 9

quartz_struct! Pxbar1x9Out where
  s : AxilRsp
  m : QVec AxilReqNP 9

-- 2×9 BIO crossbar state & IO (`3,416` FF = `2,074` Wr + `1,342` Rd).
quartz_struct! Pxbar2x9RdState where
  s0 : PxbarSlaveRdState
  s1 : PxbarSlaveRdState
  m  : QVec PxbarMasterRdS2State 9

quartz_struct! Pxbar2x9WrState where
  s0 : PxbarSlaveWrState
  s1 : PxbarSlaveWrState
  m  : QVec PxbarMasterWrS2State 9

quartz_struct! Pxbar2x9State where
  wr : Pxbar2x9WrState
  rd : Pxbar2x9RdState

quartz_struct! Pxbar2x9RdIn where
  rst : BitVec 1
  s0  : AxilRdReqNP
  s1  : AxilRdReqNP
  m   : QVec AxilRdRsp 9

quartz_struct! Pxbar2x9RdOut where
  s0 : AxilRdRsp
  s1 : AxilRdRsp
  m  : QVec AxilRdReqNP 9

quartz_struct! Pxbar2x9WrIn where
  rst : BitVec 1
  s0  : AxilWrReqNP
  s1  : AxilWrReqNP
  m   : QVec AxilWrRsp 9

quartz_struct! Pxbar2x9WrOut where
  s0 : AxilWrRsp
  s1 : AxilWrRsp
  m  : QVec AxilWrReqNP 9

quartz_struct! Pxbar2x9In where
  rst : BitVec 1
  s0  : AxilReqNP
  s1  : AxilReqNP
  m   : QVec AxilRsp 9

quartz_struct! Pxbar2x9Out where
  s0 : AxilRsp
  s1 : AxilRsp
  m  : QVec AxilReqNP 9

-- 2×15 full `bao_common.py` crossbar state & IO (`4,892` FF = `3,046` Wr + `1,846` Rd).
-- `s0` = `p_axil`, `s1` = `dma_axil`, `m[2..10]` = 9 BIO channels.
quartz_struct! Pxbar2x15RdState where
  s0 : PxbarSlaveRdState
  s1 : PxbarSlaveRdState
  m  : QVec PxbarMasterRdS2State 15

quartz_struct! Pxbar2x15WrState where
  s0 : PxbarSlaveWrState
  s1 : PxbarSlaveWrState
  m  : QVec PxbarMasterWrS2State 15

quartz_struct! Pxbar2x15State where
  wr : Pxbar2x15WrState
  rd : Pxbar2x15RdState

quartz_struct! Pxbar2x15RdIn where
  rst : BitVec 1
  s0  : AxilRdReqNP
  s1  : AxilRdReqNP
  m   : QVec AxilRdRsp 15

quartz_struct! Pxbar2x15RdOut where
  s0 : AxilRdRsp
  s1 : AxilRdRsp
  m  : QVec AxilRdReqNP 15

quartz_struct! Pxbar2x15WrIn where
  rst : BitVec 1
  s0  : AxilWrReqNP
  s1  : AxilWrReqNP
  m   : QVec AxilWrRsp 15

quartz_struct! Pxbar2x15WrOut where
  s0 : AxilWrRsp
  s1 : AxilWrRsp
  m  : QVec AxilWrReqNP 15

quartz_struct! Pxbar2x15In where
  rst : BitVec 1
  s0  : AxilReqNP
  s1  : AxilReqNP
  m   : QVec AxilRsp 15

quartz_struct! Pxbar2x15Out where
  s0 : AxilRsp
  s1 : AxilRsp
  m  : QVec AxilReqNP 15

/-! ## 2. Exact Synthesized Flop-Count & Zero-Padding Theorems (`<= std3`) -/

theorem pxbar_exact_flop_counts :
    (Pxbar1x9State.qtype.size = 2158 ∧ Pxbar1x9State.qtype.hasNoPadding = true) ∧
    (Pxbar1x9WrState.qtype.size = 1433 ∧ Pxbar1x9RdState.qtype.size = 725) ∧
    (Pxbar2x9State.qtype.size = 3416 ∧ Pxbar2x9State.qtype.hasNoPadding = true) ∧
    (Pxbar2x9WrState.qtype.size = 2074 ∧ Pxbar2x9RdState.qtype.size = 1342) ∧
    (Pxbar2x15State.qtype.size = 4892 ∧ Pxbar2x15State.qtype.hasNoPadding = true) ∧
    (Pxbar2x15WrState.qtype.size = 3046 ∧ Pxbar2x15RdState.qtype.size = 1846) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem pxbar1x9State_size : Pxbar1x9State.qtype.size = 2158 := rfl
theorem pxbar2x9State_size : Pxbar2x9State.qtype.size = 3416 := rfl
theorem pxbar2x15State_size : Pxbar2x15State.qtype.size = 4892 := rfl

/-! ## 3. Shared Primitive Combinators & Leaf `QSeqModule`s -/

/-- Prot-free simple address register slice (`REG_TYPE = 1`, `34` FF, async active-high `rst`). -/
@[expose] def stepAddrNPSlice {var fn}
    (rst : QExpr var fn .bool)
    (sAddr : QExpr var fn AxilAddrNP.qtype)
    (mReady : QExpr var fn .bool)
    (st : QExpr var fn AxilAddrNPSliceState.qtype) :
    QEExpr var fn (.pair AxilAddrNPSliceState.qtype (.pair .bool AxilAddrNP.qtype)) :=
  (quartz|
    let s := $st
    let a := $sAddr
    let sRdy := s.s_axil_aready_reg
    let mValNext := if sRdy then a.valid else if $mReady then false else s.m_axil_avalid_reg
    let nxt : AxilAddrNPSliceState :=
      if $rst then default
      else
        { s_axil_aready_reg := !mValNext
        , m_axil_aaddr_reg  := if sRdy then a.addr else s.m_axil_aaddr_reg
        , m_axil_avalid_reg := mValNext }
    let mOut : AxilAddrNP := { addr := s.m_axil_aaddr_reg, valid := s.m_axil_avalid_reg }
    (nxt, (sRdy, mOut)))

/-- Balanced 9-way mux matching Yosys `techmap` (clamps `sel ≥ 8` to index `8`). -/
@[expose, reducible] def qMux9 {var fn} {t : QType}
    (sel : QExpr var fn (.bits 4)) (v : QExpr var fn (.array t 9)) : QExpr var fn t :=
  (quartz|
    if ($sel)[3] then ($v)[8]
    else if ($sel)[2] then
      (if ($sel)[1] then (if ($sel)[0] then ($v)[7] else ($v)[6])
       else (if ($sel)[0] then ($v)[5] else ($v)[4]))
    else
      (if ($sel)[1] then (if ($sel)[0] then ($v)[3] else ($v)[2])
       else (if ($sel)[0] then ($v)[1] else ($v)[0])))

/-- Balanced 15-way mux matching Yosys `techmap` (clamps `sel == 15` to index `14`). -/
@[expose, reducible] def qMux15 {var fn} {t : QType}
    (sel : QExpr var fn (.bits 4)) (v : QExpr var fn (.array t 15)) : QExpr var fn t :=
  (quartz|
    if ($sel)[3] then
      (if ($sel)[2] then (if ($sel)[1] then ($v)[14]
                          else (if ($sel)[0] then ($v)[13] else ($v)[12]))
       else (if ($sel)[1] then (if ($sel)[0] then ($v)[11] else ($v)[10])
             else (if ($sel)[0] then ($v)[9] else ($v)[8])))
    else
      (if ($sel)[2] then
        (if ($sel)[1] then (if ($sel)[0] then ($v)[7] else ($v)[6])
         else (if ($sel)[0] then ($v)[5] else ($v)[4]))
       else
        (if ($sel)[1] then (if ($sel)[0] then ($v)[3] else ($v)[2])
         else (if ($sel)[0] then ($v)[1] else ($v)[0]))))

/-- Combinational 9-port BIO address decoder (`0x5012_4000..CFFF` → `0..8`). -/
@[expose] def qDecodeAddr9 {var fn} (addr : QExpr var fn (.bits 32)) :
    QEExpr var fn (.pair .bool (.bits 4)) :=
  (quartz|
    let hi := ($addr)[31:16] == 0x5012#16
    let sl := ($addr)[15:12]
    let m0 := hi && (sl == 0x4#4)
    let m1 := hi && (sl == 0x5#4)
    let m2 := hi && (sl == 0x6#4)
    let m3 := hi && (sl == 0x7#4)
    let m4 := hi && (sl == 0x8#4)
    let m5 := hi && (sl == 0x9#4)
    let m6 := hi && (sl == 0xA#4)
    let m7 := hi && (sl == 0xB#4)
    let m8 := hi && (sl == 0xC#4)
    let hit := m0 || m1 || m2 || m3 || m4 || m5 || m6 || m7 || m8
    let idx : .bits 4 :=
      if m8 then 8#4 else if m7 then 7#4 else if m6 then 6#4 else if m5 then 5#4
      else if m4 then 4#4 else if m3 then 3#4 else if m2 then 2#4 else if m1 then 1#4
      else 0#4
    (hit, idx))

/-- Combinational 15-port `bao_common.py` `pxbar` address decoder (`M[0..14]`, BIO = `M[2..10]`). -/
@[expose] def qDecodeAddr15 {var fn} (addr : QExpr var fn (.bits 32)) :
    QEExpr var fn (.pair .bool (.bits 4)) :=
  (quartz|
    let p20 := ($addr)[31:12]
    let p16 := ($addr)[31:16]
    let p15 := ($addr)[31:17]
    let m0  := p16 == 0x4008#16
    let m1  := p20 == 0x40042#20
    let m2  := p20 == 0x50124#20
    let m3  := p20 == 0x50125#20
    let m4  := p20 == 0x50126#20
    let m5  := p20 == 0x50127#20
    let m6  := p20 == 0x50128#20
    let m7  := p20 == 0x50129#20
    let m8  := p20 == 0x5012A#20
    let m9  := p20 == 0x5012B#20
    let m10 := p20 == 0x5012C#20
    let m11 := p20 == 0x40013#20
    let m12 := p20 == 0x5012F#20
    let m13 := p15 == 0x2800#15
    let m14 := p15 == 0x2801#15
    let hit :=
      m0 || m1 || m2 || m3 || m4 || m5 || m6 || m7 ||
      m8 || m9 || m10 || m11 || m12 || m13 || m14
    let idx : .bits 4 :=
      if m14 then 14#4 else if m13 then 13#4 else if m12 then 12#4 else if m11 then 11#4
      else if m10 then 10#4 else if m9 then 9#4 else if m8 then 8#4 else if m7 then 7#4
      else if m6 then 6#4 else if m5 then 5#4 else if m4 then 4#4 else if m3 then 3#4
      else if m2 then 2#4 else if m1 then 1#4 else 0#4
    (hit, idx))

/-- Shared slave response-routing FIFO module (`179` FF, async active-high `rst`). -/
@[expose] def qPxbarSlaveFifo :
    QSeqModule PxbarSlaveFifoIn.qtype PxbarSlaveFifoState.qtype QType.unit :=
  mkSeq "pxbar_slave_fifo" fun {_ _} =>
    (quartz|
      fn step (arg) :=
        let (s, i) := arg
        let wrIdx := s.fifo_wr_ptr_reg[4:0]
        let rdIdx := s.fifo_rd_ptr_reg[4:0]
        let notEmpty := s.fifo_rd_ptr_reg != s.fifo_wr_ptr_reg
        let doPop := notEmpty && (!s.fifo_rd_valid_reg || i.rd_en)
        let selUpd := s.fifo_select[wrIdx := i.wr_sel]
        let decUpd := s.fifo_decerr[wrIdx := i.wr_dec]
        let diff := s.fifo_wr_ptr_reg - s.fifo_rd_ptr_reg
        let hfNext := diff[5] || diff[4]
        let nxt : PxbarSlaveFifoState :=
          if i.rst then default
          else
            { fifo_wr_ptr_reg    := if i.wr_en then s.fifo_wr_ptr_reg + 1#6 else s.fifo_wr_ptr_reg
            , fifo_rd_ptr_reg    := if doPop then s.fifo_rd_ptr_reg + 1#6 else s.fifo_rd_ptr_reg
            , fifo_select        := if i.wr_en then selUpd else s.fifo_select
            , fifo_decerr        := if i.wr_en then decUpd else s.fifo_decerr
            , fifo_rd_select_reg := if doPop then s.fifo_select[rdIdx] else s.fifo_rd_select_reg
            , fifo_rd_decerr_reg := if doPop then s.fifo_decerr[rdIdx] else s.fifo_rd_decerr_reg
            , fifo_rd_valid_reg  := if doPop then true else (s.fifo_rd_valid_reg && !i.rd_en)
            , fifo_half_full_reg := hfNext }
        (nxt, ()))

/-- Shared address-decode core for `WC_OUTPUT = 0` (`9` FF). -/
@[expose] def stepPxbarAddrRdCore {var fn}
    (hit : QExpr var fn .bool) (decIdx : QExpr var fn (.bits 4))
    (st : QExpr var fn PxbarAddrRdState.qtype) (inp : QExpr var fn PxbarAddrIn.qtype) :
    QEExpr var fn (.pair PxbarAddrRdState.qtype PxbarAddrOut.qtype) :=
  (quartz|
    let s := $st
    let i := $inp
    let h := $hit
    let idx := $decIdx
    let avalHold := s.m_axil_avalid_reg && !i.m_axil_aready
    let rcHold   := s.m_rc_valid_reg && !i.m_rc_ready
    let inDec    := s.state_reg
    let idleTrig := !inDec && i.s_axil_a.valid && !s.s_axil_aready_reg
    let decDone  := !avalHold && !rcHold
    let nxt : PxbarAddrRdState :=
      if i.rst then default
      else
        { state_reg         := if inDec then !decDone else idleTrig
        , s_axil_aready_reg := inDec && decDone
        , m_select_reg      := if idleTrig then (if h then idx else s.m_select_reg)
                               else s.m_select_reg
        , m_axil_avalid_reg := if idleTrig then h else avalHold
        , m_decerr_reg      := if idleTrig then !h else s.m_decerr_reg
        , m_rc_valid_reg    := if idleTrig then true else rcHold }
    let out : PxbarAddrOut :=
      { s_axil_aready := s.s_axil_aready_reg, m_select := s.m_select_reg
      , m_axil_avalid := s.m_axil_avalid_reg, m_wc_select := s.m_select_reg
      , m_wc_decerr := s.m_decerr_reg, m_wc_valid := false
      , m_rc_select := s.m_select_reg, m_rc_decerr := s.m_decerr_reg
      , m_rc_valid := s.m_rc_valid_reg }
    (nxt, out))

/-- Shared address-decode core for `WC_OUTPUT = 1` (`10` FF). -/
@[expose] def stepPxbarAddrWrCore {var fn}
    (hit : QExpr var fn .bool) (decIdx : QExpr var fn (.bits 4))
    (st : QExpr var fn PxbarAddrWrState.qtype) (inp : QExpr var fn PxbarAddrIn.qtype) :
    QEExpr var fn (.pair PxbarAddrWrState.qtype PxbarAddrOut.qtype) :=
  (quartz|
    let s := $st
    let i := $inp
    let h := $hit
    let idx := $decIdx
    let avalHold := s.m_axil_avalid_reg && !i.m_axil_aready
    let wcHold   := s.m_wc_valid_reg && !i.m_wc_ready
    let rcHold   := s.m_rc_valid_reg && !i.m_rc_ready
    let inDec    := s.state_reg
    let idleTrig := !inDec && i.s_axil_a.valid && !s.s_axil_aready_reg
    let decDone  := !avalHold && !wcHold && !rcHold
    let nxt : PxbarAddrWrState :=
      if i.rst then default
      else
        { state_reg         := if inDec then !decDone else idleTrig
        , s_axil_aready_reg := inDec && decDone
        , m_select_reg      := if idleTrig then (if h then idx else s.m_select_reg)
                               else s.m_select_reg
        , m_axil_avalid_reg := if idleTrig then h else avalHold
        , m_decerr_reg      := if idleTrig then !h else s.m_decerr_reg
        , m_wc_valid_reg    := if idleTrig then true else wcHold
        , m_rc_valid_reg    := if idleTrig then true else rcHold }
    let out : PxbarAddrOut :=
      { s_axil_aready := s.s_axil_aready_reg, m_select := s.m_select_reg
      , m_axil_avalid := s.m_axil_avalid_reg, m_wc_select := s.m_select_reg
      , m_wc_decerr := s.m_decerr_reg, m_wc_valid := s.m_wc_valid_reg
      , m_rc_select := s.m_select_reg, m_rc_decerr := s.m_decerr_reg
      , m_rc_valid := s.m_rc_valid_reg }
    (nxt, out))

@[expose] def qPxbarAddr9Rd :
    QSeqModule PxbarAddrIn.qtype PxbarAddrRdState.qtype PxbarAddrOut.qtype :=
  mkSeq "pxbar_addr_9_rd" fun {_ _} =>
    (quartz|
      fn step (arg) :=
        let (st, inp) := arg
        let (h, idx) := $qDecodeAddr9(inp.s_axil_a.addr)
        $stepPxbarAddrRdCore(h, idx, st, inp))

@[expose] def qPxbarAddr9Wr :
    QSeqModule PxbarAddrIn.qtype PxbarAddrWrState.qtype PxbarAddrOut.qtype :=
  mkSeq "pxbar_addr_9_wr" fun {_ _} =>
    (quartz|
      fn step (arg) :=
        let (st, inp) := arg
        let (h, idx) := $qDecodeAddr9(inp.s_axil_a.addr)
        $stepPxbarAddrWrCore(h, idx, st, inp))

@[expose] def qPxbarAddr15Rd :
    QSeqModule PxbarAddrIn.qtype PxbarAddrRdState.qtype PxbarAddrOut.qtype :=
  mkSeq "pxbar_addr_15_rd" fun {_ _} =>
    (quartz|
      fn step (arg) :=
        let (st, inp) := arg
        let (h, idx) := $qDecodeAddr15(inp.s_axil_a.addr)
        $stepPxbarAddrRdCore(h, idx, st, inp))

@[expose] def qPxbarAddr15Wr :
    QSeqModule PxbarAddrIn.qtype PxbarAddrWrState.qtype PxbarAddrOut.qtype :=
  mkSeq "pxbar_addr_15_wr" fun {_ _} =>
    (quartz|
      fn step (arg) :=
        let (st, inp) := arg
        let (h, idx) := $qDecodeAddr15(inp.s_axil_a.addr)
        $stepPxbarAddrWrCore(h, idx, st, inp))

/-- Slave-side read register slice (`S_AR = 1, S_R = 2` clean, `105` FF).
Reuses `Register.stepRSkidSliceClean` directly. -/
@[expose] def qPxbarSlaveRegRd :
    QSeqModule PxbarSlaveRegRdIn.qtype PxbarSlaveRegRdState.qtype PxbarSlaveRegRdOut.qtype :=
  mkSeq "pxbar_sreg_rd" fun {_ _} =>
    (quartz|
      fn step (arg) :=
        let (st, inp) := arg
        let (arNext, (sArRdy, mAr)) := $stepAddrNPSlice(inp.rst, inp.s.ar, inp.m.arready, st.ar)
        let (rNext, (mRRdy, sR))    := $stepRSkidSliceClean(inp.rst, inp.m.r, inp.s.rready, st.r)
        let stNext : PxbarSlaveRegRdState := { ar := arNext, r := rNext }
        let out : PxbarSlaveRegRdOut :=
          { s := { arready := sArRdy, r := sR }, m := { ar := mAr, rready := mRRdy } }
        (stNext, out))

/-- Slave-side write register slice (`S_AW = 1, S_W = 2, S_B = 1`, `113` FF).
Reuses `Register.stepWSkidSlice` and `Register.stepBSimpleSlice` directly. -/
@[expose] def qPxbarSlaveRegWr :
    QSeqModule PxbarSlaveRegWrIn.qtype PxbarSlaveRegWrState.qtype PxbarSlaveRegWrOut.qtype :=
  mkSeq "pxbar_sreg_wr" fun {_ _} =>
    (quartz|
      fn step (arg) :=
        let (st, inp) := arg
        let (awNext, (sAwRdy, mAw)) := $stepAddrNPSlice(inp.rst, inp.s.aw, inp.m.awready, st.aw)
        let (wNext, (sWRdy, mW))    := $stepWSkidSlice(inp.rst, inp.s.w, inp.m.wready, st.w)
        let (bNext, (mBRdy, sB))    := $stepBSimpleSlice(inp.rst, inp.m.b, inp.s.bready, st.b)
        let stNext : PxbarSlaveRegWrState := { aw := awNext, w := wNext, b := bNext }
        let out : PxbarSlaveRegWrOut :=
          { s := { awready := sAwRdy, wready := sWRdy, b := sB }
          , m := { aw := mAw, w := mW, bready := mBRdy } }
        (stNext, out))

/-- Shared 2-port round-robin blocking arbiter step (`5` FF `DFF`, sync active-high `rst`). -/
@[expose] def stepArbiter2 {var fn}
    (rst req0 req1 ack0 ack1 : QExpr var fn .bool)
    (st : QExpr var fn Arbiter2State.qtype) : QEExpr var fn Arbiter2State.qtype :=
  (quartz|
    let s := $st
    let g0 := s.grant0
    let g1 := s.grant_encoded
    let gv := s.grant_valid
    let blocked := gv && !((g0 && $ack0) || (g1 && $ack1))
    let rv := $req0 || $req1
    let mreq0 := $req0 && s.mask_reg[0]
    let mreq1 := $req1 && s.mask_reg[1]
    let mv := mreq0 || mreq1
    let grant0Next :=
      if blocked then g0
      else if rv then (if mv then mreq0 else $req0)
      else false
    let gencNext :=
      if blocked then g1
      else if rv then (if mv then !mreq0 else !$req0)
      else false
    let gvNext := if blocked then gv else rv
    let maskNext : .bits 2 :=
      if blocked then s.mask_reg
      else if rv then (if gencNext then 0#2 else 2#2)
      else s.mask_reg
    if $rst then default
    else
      { grant0 := grant0Next, grant_encoded := gencNext
      , grant_valid := gvNext, mask_reg := maskNext : Arbiter2State })

/-- Per-master read interface for `S_COUNT = 1` (`48` FF = `13` fifo + `1` arb + `34` reg). -/
@[expose] def qPxbarMasterRdS1 :
    QSeqModule PxbarMasterRdS1In.qtype PxbarMasterRdS1State.qtype PxbarMasterRdS1Out.qtype :=
  mkSeq "pxbar_m_rd_s1" fun {_ _} =>
    (quartz|
      fn step (arg) :=
        let (s, i) := arg
        let g := s.arb.grant_reg
        let arRdyMux := s.reg.s_axil_aready_reg
        let arValMux := i.int_arval && g
        let intArRdy := g && arRdyMux
        let aReq := i.int_arval && !g && !s.fifo.fifo_half_full_reg
        let aAck := g && i.int_arval && arRdyMux
        let fifoWrEn := arValMux && arRdyMux && g
        let fifoRdEn := i.m_rsp.r.valid && i.int_rrdy
        let diff := s.fifo.fifo_wr_ptr_reg - s.fifo.fifo_rd_ptr_reg
        let fifoNext : CrossbarMasterFifoState :=
          if i.rst then default
          else
            { fifo_wr_ptr_reg    := if fifoWrEn then s.fifo.fifo_wr_ptr_reg + 1#6
                                    else s.fifo.fifo_wr_ptr_reg
            , fifo_rd_ptr_reg    := if fifoRdEn then s.fifo.fifo_rd_ptr_reg + 1#6
                                    else s.fifo.fifo_rd_ptr_reg
            , fifo_half_full_reg := diff[5] || diff[4] }
        let arbNext : Arbiter1CompactState :=
          if i.rst then default
          else { grant_reg := if g && !aAck then true else aReq }
        let arIn : AxilAddrNP := { addr := i.s_araddr, valid := arValMux }
        let (regNext, (_, mArOut)) := $stepAddrNPSlice(i.rst, arIn, i.m_rsp.arready, s.reg)
        let stNext : PxbarMasterRdS1State := { fifo := fifoNext, arb := arbNext, reg := regNext }
        let out : PxbarMasterRdS1Out :=
          { int_arrdy := intArRdy, int_rval := i.m_rsp.r.valid
          , m_req := { ar := mArOut, rready := i.int_rrdy } }
        (stNext, out))

/-- Per-master write interface for `S_COUNT = 1` (`125` FF: 13 fifo, 2 wCtl, 1 arb, 109 reg). -/
@[expose] def qPxbarMasterWrS1 :
    QSeqModule PxbarMasterWrS1In.qtype PxbarMasterWrS1State.qtype PxbarMasterWrS1Out.qtype :=
  mkSeq "pxbar_m_wr_s1" fun {_ _} =>
    (quartz|
      fn step (arg) :=
        let (s, i) := arg
        let g := s.arb.grant_reg
        let awRdyMux := s.reg.aw.s_axil_aready_reg
        let wRdyMux  := s.reg.w.s_axil_wready_reg
        let awValMux := i.int_awval && g
        let wValMux  := i.int_wval && s.wCtl.w_select_valid_reg
        let intAwRdy := g && awRdyMux
        let intWRdy  := s.wCtl.w_select_valid_reg && wRdyMux
        let aAck := g && i.int_awval && awRdyMux
        let wLoad := g && !s.wCtl.w_select_valid_reg && s.wCtl.w_select_new_reg
        let wValNext := if wLoad then true
                        else s.wCtl.w_select_valid_reg && !(wValMux && wRdyMux)
        let wNewNext := if wLoad then false
                        else s.wCtl.w_select_new_reg || !g || aAck
        let aReq := i.int_awval && !g && !s.fifo.fifo_half_full_reg && !wValNext
        let fifoWrEn := awValMux && awRdyMux && g
        let fifoRdEn := i.m_rsp.b.valid && i.int_brdy
        let diff := s.fifo.fifo_wr_ptr_reg - s.fifo.fifo_rd_ptr_reg
        let fifoNext : CrossbarMasterFifoState :=
          if i.rst then default
          else
            { fifo_wr_ptr_reg    := if fifoWrEn then s.fifo.fifo_wr_ptr_reg + 1#6
                                    else s.fifo.fifo_wr_ptr_reg
            , fifo_rd_ptr_reg    := if fifoRdEn then s.fifo.fifo_rd_ptr_reg + 1#6
                                    else s.fifo.fifo_rd_ptr_reg
            , fifo_half_full_reg := diff[5] || diff[4] }
        let wCtlNext : PxbarWrMasterWS1State :=
          if i.rst then { w_select_valid_reg := false, w_select_new_reg := true }
          else { w_select_valid_reg := wValNext, w_select_new_reg := wNewNext }
        let arbNext : Arbiter1CompactState :=
          if i.rst then default
          else { grant_reg := if g && !aAck then true else aReq }
        let awIn : AxilAddrNP := { addr := i.s_awaddr, valid := awValMux }
        let (awNext, (_, mAwOut)) := $stepAddrNPSlice(i.rst, awIn, i.m_rsp.awready, s.reg.aw)
        let wIn : AxilW := { data := i.s_wdata, strb := i.s_wstrb, valid := wValMux }
        let (wNext, (_, mWOut))   := $stepWSkidSlice(i.rst, wIn, i.m_rsp.wready, s.reg.w)
        let stNext : PxbarMasterWrS1State :=
          { fifo := fifoNext, wCtl := wCtlNext, arb := arbNext
          , reg := { aw := awNext, w := wNext } }
        let out : PxbarMasterWrS1Out :=
          { int_awrdy := intAwRdy, int_wrdy := intWRdy, int_bval := i.m_rsp.b.valid
          , m_req := { aw := mAwOut, w := mWOut, bready := i.int_brdy } }
        (stNext, out))

/-- Per-master read interface for `S_COUNT = 2` (`84` FF = `45` fifo + `5` arb + `34` reg). -/
@[expose] def qPxbarMasterRdS2 :
    QSeqModule PxbarMasterRdS2In.qtype PxbarMasterRdS2State.qtype PxbarMasterRdS2Out.qtype :=
  mkSeq "pxbar_m_rd_s2" fun {_ _} =>
    (quartz|
      fn step (arg) :=
        let (s, i) := arg
        let g0 := s.arb.grant0
        let g1 := s.arb.grant_encoded
        let gv := s.arb.grant_valid
        let ge := s.arb.grant_encoded
        let arRdyMux := s.reg.s_axil_aready_reg
        let arAddrMux := if ge then i.s1_araddr else i.s0_araddr
        let arValSel  := if ge then i.int_arval1 else i.int_arval0
        let arValMux  := arValSel && gv
        let intArRdy0 := gv && arRdyMux && !ge
        let intArRdy1 := gv && arRdyMux && ge
        let aReq0 := i.int_arval0 && !g0 && !s.fifo.fifo_half_full_reg
        let aReq1 := i.int_arval1 && !g1 && !s.fifo.fifo_half_full_reg
        let aAck0 := g0 && i.int_arval0 && arRdyMux
        let aAck1 := g1 && i.int_arval1 && arRdyMux
        let rdIdx := s.fifo.fifo_rd_ptr_reg[4:0]
        let rSel  := s.fifo.fifo_select[rdIdx]
        let mRRdy := if rSel then i.int_rrdy1 else i.int_rrdy0
        let intRVal0 := i.m_rsp.r.valid && !rSel
        let intRVal1 := i.m_rsp.r.valid && rSel
        let fifoWrEn := arValMux && arRdyMux && gv
        let fifoRdEn := i.m_rsp.r.valid && mRRdy
        let wrIdx := s.fifo.fifo_wr_ptr_reg[4:0]
        let selUpd := s.fifo.fifo_select[wrIdx := ge]
        let diff := s.fifo.fifo_wr_ptr_reg - s.fifo.fifo_rd_ptr_reg
        let fifoNext : PxbarMasterFifoS2State :=
          if i.rst then default
          else
            { fifo_wr_ptr_reg    := if fifoWrEn then s.fifo.fifo_wr_ptr_reg + 1#6
                                    else s.fifo.fifo_wr_ptr_reg
            , fifo_rd_ptr_reg    := if fifoRdEn then s.fifo.fifo_rd_ptr_reg + 1#6
                                    else s.fifo.fifo_rd_ptr_reg
            , fifo_select        := if fifoWrEn then selUpd else s.fifo.fifo_select
            , fifo_half_full_reg := diff[5] || diff[4] }
        let arbNext := $stepArbiter2(i.rst, aReq0, aReq1, aAck0, aAck1, s.arb)
        let arIn : AxilAddrNP := { addr := arAddrMux, valid := arValMux }
        let (regNext, (_, mArOut)) := $stepAddrNPSlice(i.rst, arIn, i.m_rsp.arready, s.reg)
        let stNext : PxbarMasterRdS2State := { fifo := fifoNext, arb := arbNext, reg := regNext }
        let out : PxbarMasterRdS2Out :=
          { int_arrdy0 := intArRdy0, int_arrdy1 := intArRdy1
          , int_rval0 := intRVal0, int_rval1 := intRVal1
          , m_req := { ar := mArOut, rready := mRRdy } }
        (stNext, out))

/-- Per-master write interface for `S_COUNT = 2` (`162` FF: 45 fifo, 3 wCtl, 5 arb, 109 reg). -/
@[expose] def qPxbarMasterWrS2 :
    QSeqModule PxbarMasterWrS2In.qtype PxbarMasterWrS2State.qtype PxbarMasterWrS2Out.qtype :=
  mkSeq "pxbar_m_wr_s2" fun {_ _} =>
    (quartz|
      fn step (arg) :=
        let (s, i) := arg
        let g0 := s.arb.grant0
        let g1 := s.arb.grant_encoded
        let gv := s.arb.grant_valid
        let ge := s.arb.grant_encoded
        let awRdyMux  := s.reg.aw.s_axil_aready_reg
        let wRdyMux   := s.reg.w.s_axil_wready_reg
        let awAddrMux := if ge then i.s1_awaddr else i.s0_awaddr
        let awValSel  := if ge then i.int_awval1 else i.int_awval0
        let awValMux  := awValSel && gv
        let intAwRdy0 := gv && awRdyMux && !ge
        let intAwRdy1 := gv && awRdyMux && ge
        let ws := s.wCtl.w_select_reg
        let wv := s.wCtl.w_select_valid_reg
        let wn := s.wCtl.w_select_new_reg
        let wDataMux := if ws then i.s1_wdata else i.s0_wdata
        let wStrbMux := if ws then i.s1_wstrb else i.s0_wstrb
        let wValSel  := if ws then i.int_wval1 else i.int_wval0
        let wValMux  := wValSel && wv
        let intWRdy0 := wv && wRdyMux && !ws
        let intWRdy1 := wv && wRdyMux && ws
        let aAck0 := g0 && i.int_awval0 && awRdyMux
        let aAck1 := g1 && i.int_awval1 && awRdyMux
        let wLoad := gv && !wv && wn
        let wSelNext := if wLoad then ge else ws
        let wValNext := if wLoad then gv else wv && !(wValMux && wRdyMux)
        let wNewNext := if wLoad then false else wn || !gv || aAck0 || aAck1
        let aReq0 := i.int_awval0 && !g0 && !s.fifo.fifo_half_full_reg && !wValNext
        let aReq1 := i.int_awval1 && !g1 && !s.fifo.fifo_half_full_reg && !wValNext
        let rdIdx := s.fifo.fifo_rd_ptr_reg[4:0]
        let bSel  := s.fifo.fifo_select[rdIdx]
        let mBRdy := if bSel then i.int_brdy1 else i.int_brdy0
        let intBVal0 := i.m_rsp.b.valid && !bSel
        let intBVal1 := i.m_rsp.b.valid && bSel
        let fifoWrEn := awValMux && awRdyMux && gv
        let fifoRdEn := i.m_rsp.b.valid && mBRdy
        let wrIdx := s.fifo.fifo_wr_ptr_reg[4:0]
        let selUpd := s.fifo.fifo_select[wrIdx := ge]
        let diff := s.fifo.fifo_wr_ptr_reg - s.fifo.fifo_rd_ptr_reg
        let fifoNext : PxbarMasterFifoS2State :=
          if i.rst then default
          else
            { fifo_wr_ptr_reg    := if fifoWrEn then s.fifo.fifo_wr_ptr_reg + 1#6
                                    else s.fifo.fifo_wr_ptr_reg
            , fifo_rd_ptr_reg    := if fifoRdEn then s.fifo.fifo_rd_ptr_reg + 1#6
                                    else s.fifo.fifo_rd_ptr_reg
            , fifo_select        := if fifoWrEn then selUpd else s.fifo.fifo_select
            , fifo_half_full_reg := diff[5] || diff[4] }
        let wCtlNext : CrossbarWrMasterWState :=
          if i.rst then { w_select_reg := false, w_select_valid_reg := false
                        , w_select_new_reg := true }
          else { w_select_reg := wSelNext, w_select_valid_reg := wValNext
               , w_select_new_reg := wNewNext }
        let arbNext := $stepArbiter2(i.rst, aReq0, aReq1, aAck0, aAck1, s.arb)
        let awIn : AxilAddrNP := { addr := awAddrMux, valid := awValMux }
        let (awNext, (_, mAwOut)) := $stepAddrNPSlice(i.rst, awIn, i.m_rsp.awready, s.reg.aw)
        let wIn : AxilW := { data := wDataMux, strb := wStrbMux, valid := wValMux }
        let (wNext, (_, mWOut))   := $stepWSkidSlice(i.rst, wIn, i.m_rsp.wready, s.reg.w)
        let stNext : PxbarMasterWrS2State :=
          { fifo := fifoNext, wCtl := wCtlNext, arb := arbNext
          , reg := { aw := awNext, w := wNext } }
        let out : PxbarMasterWrS2Out :=
          { int_awrdy0 := intAwRdy0, int_awrdy1 := intAwRdy1
          , int_wrdy0 := intWRdy0, int_wrdy1 := intWRdy1
          , int_bval0 := intBVal0, int_bval1 := intBVal1
          , m_req := { aw := mAwOut, w := mWOut, bready := mBRdy } }
        (stNext, out))

/-! ## 4. Leaf Well-Formedness Certificates (`<= std3`) -/

theorem qPxbarSlaveFifo_wf : qPxbarSlaveFifo.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)
theorem qPxbarAddr9Rd_wf : qPxbarAddr9Rd.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)
theorem qPxbarAddr9Wr_wf : qPxbarAddr9Wr.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)
theorem qPxbarAddr15Rd_wf : qPxbarAddr15Rd.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)
theorem qPxbarAddr15Wr_wf : qPxbarAddr15Wr.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)
theorem qPxbarSlaveRegRd_wf : qPxbarSlaveRegRd.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)
theorem qPxbarSlaveRegWr_wf : qPxbarSlaveRegWr.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)
theorem qPxbarMasterRdS1_wf : qPxbarMasterRdS1.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)
theorem qPxbarMasterWrS1_wf : qPxbarMasterWrS1.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)
theorem qPxbarMasterRdS2_wf : qPxbarMasterRdS2.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)
theorem qPxbarMasterWrS2_wf : qPxbarMasterWrS2.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

/-! ## 5. Composed `qOssPxbar1x9Bio` (`2,158` FF), `qOssPxbar2x9Bio` (`3,416` FF),
and `qOssPxbar2x15Full` (`4,892` FF) via Modular `bindQFns` `.call` Reuse -/

/-- Compact helper calling `qPxbarMasterRdS1` for slot `k` given slave state `ss`. -/
abbrev callMasterRdS1 {var fn}
    (mRdFn : fn (.pair PxbarMasterRdS1State.qtype PxbarMasterRdS1In.qtype)
                (.pair PxbarMasterRdS1State.qtype PxbarMasterRdS1Out.qtype))
    (k : BitVec 4)
    (arg : QExpr var fn (.pair .bool (.pair PxbarSlaveRdState.qtype
      (.pair PxbarMasterRdS1State.qtype AxilRdRsp.qtype)))) :
    QEExpr var fn (.pair PxbarMasterRdS1State.qtype PxbarMasterRdS1Out.qtype) :=
  (quartz|
    let (rst, (s, (ms, mr))) := $arg
    let mIn : PxbarMasterRdS1In :=
      { rst := rst, s_araddr := s.sReg.ar.m_axil_aaddr_reg
      , int_arval := s.sAddr.m_axil_avalid_reg && (s.sAddr.m_select_reg == $(QExpr.const k))
      , int_rrdy := s.sFifo.fifo_rd_valid_reg && s.sReg.r.m_axil_rready_reg &&
                    (s.sFifo.fifo_rd_select_reg == $(QExpr.const k))
      , m_rsp := mr }
    $mRdFn((ms, mIn)))

/-- Compact helper calling `qPxbarMasterWrS1` for slot `k` given slave state `ss`. -/
abbrev callMasterWrS1 {var fn}
    (mWrFn : fn (.pair PxbarMasterWrS1State.qtype PxbarMasterWrS1In.qtype)
                (.pair PxbarMasterWrS1State.qtype PxbarMasterWrS1Out.qtype))
    (k : BitVec 4)
    (arg : QExpr var fn (.pair .bool (.pair PxbarSlaveWrState.qtype
      (.pair PxbarMasterWrS1State.qtype AxilWrRsp.qtype)))) :
    QEExpr var fn (.pair PxbarMasterWrS1State.qtype PxbarMasterWrS1Out.qtype) :=
  (quartz|
    let (rst, (s, (ms, mr))) := $arg
    let wFwd := s.sReg.w.m_axil_wvalid_reg && s.sWCtl.w_select_valid_reg && !s.sWCtl.w_drop_reg
    let mIn : PxbarMasterWrS1In :=
      { rst := rst, s_awaddr := s.sReg.aw.m_axil_aaddr_reg
      , s_wdata := s.sReg.w.m_axil_wdata_reg, s_wstrb := s.sReg.w.m_axil_wstrb_reg
      , int_awval := s.sAddr.m_axil_avalid_reg && (s.sAddr.m_select_reg == $(QExpr.const k))
      , int_wval := wFwd && (s.sWCtl.w_select_reg == $(QExpr.const k))
      , int_brdy := s.sFifo.fifo_rd_valid_reg && s.sReg.b.m_axil_bready_reg &&
                    (s.sFifo.fifo_rd_select_reg == $(QExpr.const k))
      , m_rsp := mr }
    $mWrFn((ms, mIn)))

/-- Compact helper calling `qPxbarMasterRdS2` for slot `k` given both slave states `s0`, `s1`. -/
abbrev callMasterRdS2 {var fn}
    (mRdFn : fn (.pair PxbarMasterRdS2State.qtype PxbarMasterRdS2In.qtype)
                (.pair PxbarMasterRdS2State.qtype PxbarMasterRdS2Out.qtype))
    (k : BitVec 4)
    (arg : QExpr var fn (.pair .bool (.pair PxbarSlaveRdState.qtype
      (.pair PxbarSlaveRdState.qtype (.pair PxbarMasterRdS2State.qtype AxilRdRsp.qtype))))) :
    QEExpr var fn (.pair PxbarMasterRdS2State.qtype PxbarMasterRdS2Out.qtype) :=
  (quartz|
    let (rst, (a, (b, (ms, mr)))) := $arg
    let mIn : PxbarMasterRdS2In :=
      { rst := rst
      , s0_araddr := a.sReg.ar.m_axil_aaddr_reg, s1_araddr := b.sReg.ar.m_axil_aaddr_reg
      , int_arval0 := a.sAddr.m_axil_avalid_reg && (a.sAddr.m_select_reg == $(QExpr.const k))
      , int_arval1 := b.sAddr.m_axil_avalid_reg && (b.sAddr.m_select_reg == $(QExpr.const k))
      , int_rrdy0 := a.sFifo.fifo_rd_valid_reg && a.sReg.r.m_axil_rready_reg &&
                     (a.sFifo.fifo_rd_select_reg == $(QExpr.const k))
      , int_rrdy1 := b.sFifo.fifo_rd_valid_reg && b.sReg.r.m_axil_rready_reg &&
                     (b.sFifo.fifo_rd_select_reg == $(QExpr.const k))
      , m_rsp := mr }
    $mRdFn((ms, mIn)))

/-- Compact helper calling `qPxbarMasterWrS2` for slot `k` given both slave states `s0`, `s1`. -/
abbrev callMasterWrS2 {var fn}
    (mWrFn : fn (.pair PxbarMasterWrS2State.qtype PxbarMasterWrS2In.qtype)
                (.pair PxbarMasterWrS2State.qtype PxbarMasterWrS2Out.qtype))
    (k : BitVec 4)
    (arg : QExpr var fn (.pair .bool (.pair PxbarSlaveWrState.qtype
      (.pair PxbarSlaveWrState.qtype (.pair PxbarMasterWrS2State.qtype AxilWrRsp.qtype))))) :
    QEExpr var fn (.pair PxbarMasterWrS2State.qtype PxbarMasterWrS2Out.qtype) :=
  (quartz|
    let (rst, (a, (b, (ms, mr)))) := $arg
    let wf0 := a.sReg.w.m_axil_wvalid_reg && a.sWCtl.w_select_valid_reg && !a.sWCtl.w_drop_reg
    let wf1 := b.sReg.w.m_axil_wvalid_reg && b.sWCtl.w_select_valid_reg && !b.sWCtl.w_drop_reg
    let mIn : PxbarMasterWrS2In :=
      { rst := rst
      , s0_awaddr := a.sReg.aw.m_axil_aaddr_reg, s1_awaddr := b.sReg.aw.m_axil_aaddr_reg
      , s0_wdata := a.sReg.w.m_axil_wdata_reg, s1_wdata := b.sReg.w.m_axil_wdata_reg
      , s0_wstrb := a.sReg.w.m_axil_wstrb_reg, s1_wstrb := b.sReg.w.m_axil_wstrb_reg
      , int_awval0 := a.sAddr.m_axil_avalid_reg && (a.sAddr.m_select_reg == $(QExpr.const k))
      , int_awval1 := b.sAddr.m_axil_avalid_reg && (b.sAddr.m_select_reg == $(QExpr.const k))
      , int_wval0 := wf0 && (a.sWCtl.w_select_reg == $(QExpr.const k))
      , int_wval1 := wf1 && (b.sWCtl.w_select_reg == $(QExpr.const k))
      , int_brdy0 := a.sFifo.fifo_rd_valid_reg && a.sReg.b.m_axil_bready_reg &&
                     (a.sFifo.fifo_rd_select_reg == $(QExpr.const k))
      , int_brdy1 := b.sFifo.fifo_rd_valid_reg && b.sReg.b.m_axil_bready_reg &&
                     (b.sFifo.fifo_rd_select_reg == $(QExpr.const k))
      , m_rsp := mr }
    $mWrFn((ms, mIn)))

/-- Shared slave-side read step helper (parameterized by mux over `N` masters). -/
@[expose] def stepSlaveRdHelper {var fn} {N : Nat}
    (muxBool : QExpr var fn (.bits 4) → QExpr var fn (.array .bool N) → QExpr var fn .bool)
    (muxRsp : QExpr var fn (.bits 4) → QExpr var fn (.array AxilRdRsp.qtype N) →
              QExpr var fn AxilRdRsp.qtype)
    (sFifoFn : fn (.pair PxbarSlaveFifoState.qtype PxbarSlaveFifoIn.qtype)
                  (.pair PxbarSlaveFifoState.qtype QType.unit))
    (sAddrFn : fn (.pair PxbarAddrRdState.qtype PxbarAddrIn.qtype)
                  (.pair PxbarAddrRdState.qtype PxbarAddrOut.qtype))
    (sRegFn : fn (.pair PxbarSlaveRegRdState.qtype PxbarSlaveRegRdIn.qtype)
                 (.pair PxbarSlaveRegRdState.qtype PxbarSlaveRegRdOut.qtype))
    (rst : QExpr var fn .bool)
    (mRsps : QExpr var fn (.array AxilRdRsp.qtype N))
    (ss : QExpr var fn PxbarSlaveRdState.qtype)
    (sIn : QExpr var fn AxilRdReqNP.qtype)
    (arrV rvV : QExpr var fn (.array .bool N)) :
    QEExpr var fn (.pair PxbarSlaveRdState.qtype AxilRdRsp.qtype) :=
  (quartz|
    let ss := $ss
    let aS := ss.sAddr.m_select_reg
    let rS := ss.sFifo.fifo_rd_select_reg
    let rD := ss.sFifo.fifo_rd_decerr_reg
    let rV := ss.sFifo.fifo_rd_valid_reg
    let rr := ss.sReg.r.m_axil_rready_reg
    let mArRdy := $(muxBool (quartz| aS) arrV)
    let mRSel  := $(muxRsp (quartz| rS) mRsps)
    let rDataM := if rD then 0#32 else mRSel.r.data
    let rRespM := if rD then 3#2 else mRSel.r.resp
    let rValM  := (if rD then true else $(muxBool (quartz| rS) rvV)) && rV
    let (sa', saO) := $sAddrFn((ss.sAddr,
      { rst := $rst
      , s_axil_a := { addr := ss.sReg.ar.m_axil_aaddr_reg
                    , valid := ss.sReg.ar.m_axil_avalid_reg }
      , m_axil_aready := mArRdy, m_wc_ready := true
      , m_rc_ready := !ss.sFifo.fifo_half_full_reg : PxbarAddrIn }))
    let (sf', _) := $sFifoFn((ss.sFifo,
      { rst := $rst, wr_en := ss.sAddr.m_rc_valid_reg && !ss.sFifo.fifo_half_full_reg
      , wr_sel := ss.sAddr.m_select_reg, wr_dec := ss.sAddr.m_decerr_reg
      , rd_en := rValM && rr && rV : PxbarSlaveFifoIn }))
    let (sr', srO) := $sRegFn((ss.sReg,
      { rst := $rst, s := $sIn
      , m := { arready := saO.s_axil_aready
             , r := { data := rDataM, resp := rRespM, valid := rValM } }
        : PxbarSlaveRegRdIn }))
    ({ sFifo := sf', sAddr := sa', sReg := sr' : PxbarSlaveRdState }, srO.s))

/-- Shared slave-side write step helper (parameterized by mux over `N` masters). -/
@[expose] def stepSlaveWrHelper {var fn} {N : Nat}
    (muxBool : QExpr var fn (.bits 4) → QExpr var fn (.array .bool N) → QExpr var fn .bool)
    (muxRsp : QExpr var fn (.bits 4) → QExpr var fn (.array AxilWrRsp.qtype N) →
              QExpr var fn AxilWrRsp.qtype)
    (sFifoFn : fn (.pair PxbarSlaveFifoState.qtype PxbarSlaveFifoIn.qtype)
                  (.pair PxbarSlaveFifoState.qtype QType.unit))
    (sAddrFn : fn (.pair PxbarAddrWrState.qtype PxbarAddrIn.qtype)
                  (.pair PxbarAddrWrState.qtype PxbarAddrOut.qtype))
    (sRegFn : fn (.pair PxbarSlaveRegWrState.qtype PxbarSlaveRegWrIn.qtype)
                 (.pair PxbarSlaveRegWrState.qtype PxbarSlaveRegWrOut.qtype))
    (rst : QExpr var fn .bool)
    (mRsps : QExpr var fn (.array AxilWrRsp.qtype N))
    (ss : QExpr var fn PxbarSlaveWrState.qtype)
    (sIn : QExpr var fn AxilWrReqNP.qtype)
    (awrV wrV bvV : QExpr var fn (.array .bool N)) :
    QEExpr var fn (.pair PxbarSlaveWrState.qtype AxilWrRsp.qtype) :=
  (quartz|
    let ss := $ss
    let aS := ss.sAddr.m_select_reg
    let wS := ss.sWCtl.w_select_reg
    let wD := ss.sWCtl.w_drop_reg
    let wV := ss.sWCtl.w_select_valid_reg
    let bS := ss.sFifo.fifo_rd_select_reg
    let bD := ss.sFifo.fifo_rd_decerr_reg
    let bV := ss.sFifo.fifo_rd_valid_reg
    let br := ss.sReg.b.m_axil_bready_reg
    let mAwRdy := $(muxBool (quartz| aS) awrV)
    let intSWRdy := $(muxBool (quartz| wS) wrV) || wD
    let mBSel := $(muxRsp (quartz| bS) mRsps)
    let bRespM := if bD then 3#2 else mBSel.b.resp
    let bValM  := (if bD then true else $(muxBool (quartz| bS) bvV)) && bV
    let wHs := ss.sReg.w.m_axil_wvalid_reg && intSWRdy
    let wcLd := ss.sAddr.m_wc_valid_reg && !wV
    let swc' : PxbarWrSlaveWState :=
      if $rst then default
      else
        { w_select_reg       := if wcLd then ss.sAddr.m_select_reg else wS
        , w_drop_reg         := if wcLd then ss.sAddr.m_decerr_reg else wD && !wHs
        , w_select_valid_reg := if wcLd then true else wV && !wHs }
    let (sa', saO) := $sAddrFn((ss.sAddr,
      { rst := $rst
      , s_axil_a := { addr := ss.sReg.aw.m_axil_aaddr_reg
                    , valid := ss.sReg.aw.m_axil_avalid_reg }
      , m_axil_aready := mAwRdy, m_wc_ready := !wV
      , m_rc_ready := !ss.sFifo.fifo_half_full_reg : PxbarAddrIn }))
    let (sf', _) := $sFifoFn((ss.sFifo,
      { rst := $rst, wr_en := ss.sAddr.m_rc_valid_reg && !ss.sFifo.fifo_half_full_reg
      , wr_sel := ss.sAddr.m_select_reg, wr_dec := ss.sAddr.m_decerr_reg
      , rd_en := bValM && br && bV : PxbarSlaveFifoIn }))
    let (sr', srO) := $sRegFn((ss.sReg,
      { rst := $rst, s := $sIn
      , m := { awready := saO.s_axil_aready, wready := intSWRdy
             , b := { resp := bRespM, valid := bValM } }
        : PxbarSlaveRegWrIn }))
    ({ sFifo := sf', sAddr := sa', sWCtl := swc', sReg := sr' : PxbarSlaveWrState }, srO.s))

abbrev qProjWrRsp {var fn}
    (r : QExpr var fn AxilRsp.qtype) : QEExpr var fn AxilWrRsp.qtype :=
  (quartz| let r := $r; { awready := r.awready, wready := r.wready, b := r.b : AxilWrRsp })

abbrev qProjRdRsp {var fn}
    (r : QExpr var fn AxilRsp.qtype) : QEExpr var fn AxilRdRsp.qtype :=
  (quartz| let r := $r; { arready := r.arready, r := r.r : AxilRdRsp })

abbrev qCombSRsp {var fn} (w : QExpr var fn AxilWrRsp.qtype)
    (r : QExpr var fn AxilRdRsp.qtype) : QEExpr var fn AxilRsp.qtype :=
  (quartz|
    let w := $w; let r := $r
    { awready := w.awready, wready := w.wready, b := w.b
    , arready := r.arready, r := r.r : AxilRsp })

abbrev qCombMReq {var fn} (w : QExpr var fn AxilWrReqNP.qtype)
    (r : QExpr var fn AxilRdReqNP.qtype) : QEExpr var fn AxilReqNP.qtype :=
  (quartz|
    let w := $w; let r := $r
    { aw := w.aw, w := w.w, bready := w.bready, ar := r.ar, rready := r.rready : AxilReqNP })

/-- `1×9` BIO read crossbar (`725` FF), sharing leaf `QFns` across all 9 master ports. -/
@[expose] def qOssPxbar1x9BioRd :
    QSeqModule Pxbar1x9RdIn.qtype Pxbar1x9RdState.qtype Pxbar1x9RdOut.qtype :=
  mkSeq "oss_pxbar_1x9_bio_rd" fun {var fn} =>
    bindQFns (qPxbarSlaveFifo.step var fn) fun sFifoFn =>
    bindQFns (qPxbarAddr9Rd.step var fn) fun sAddrFn =>
    bindQFns (qPxbarSlaveRegRd.step var fn) fun sRegFn =>
    bindQFns (qPxbarMasterRdS1.step var fn) fun mRdFn =>
      (quartz|
        fn step (arg : .pair Pxbar1x9RdState.qtype Pxbar1x9RdIn.qtype) :
            .pair Pxbar1x9RdState.qtype Pxbar1x9RdOut.qtype :=
          let (st, i) := arg
          let ss := st.s
          let (m0', o0) := $(callMasterRdS1 mRdFn 0#4 (quartz| (i.rst, (ss, (st.m[0], i.m[0])))))
          let (m1', o1) := $(callMasterRdS1 mRdFn 1#4 (quartz| (i.rst, (ss, (st.m[1], i.m[1])))))
          let (m2', o2) := $(callMasterRdS1 mRdFn 2#4 (quartz| (i.rst, (ss, (st.m[2], i.m[2])))))
          let (m3', o3) := $(callMasterRdS1 mRdFn 3#4 (quartz| (i.rst, (ss, (st.m[3], i.m[3])))))
          let (m4', o4) := $(callMasterRdS1 mRdFn 4#4 (quartz| (i.rst, (ss, (st.m[4], i.m[4])))))
          let (m5', o5) := $(callMasterRdS1 mRdFn 5#4 (quartz| (i.rst, (ss, (st.m[5], i.m[5])))))
          let (m6', o6) := $(callMasterRdS1 mRdFn 6#4 (quartz| (i.rst, (ss, (st.m[6], i.m[6])))))
          let (m7', o7) := $(callMasterRdS1 mRdFn 7#4 (quartz| (i.rst, (ss, (st.m[7], i.m[7])))))
          let (m8', o8) := $(callMasterRdS1 mRdFn 8#4 (quartz| (i.rst, (ss, (st.m[8], i.m[8])))))
          let arrVec : .array .bool 9 :=
            #[o0.int_arrdy, o1.int_arrdy, o2.int_arrdy, o3.int_arrdy, o4.int_arrdy,
              o5.int_arrdy, o6.int_arrdy, o7.int_arrdy, o8.int_arrdy]
          let rvVec : .array .bool 9 :=
            #[o0.int_rval, o1.int_rval, o2.int_rval, o3.int_rval, o4.int_rval,
              o5.int_rval, o6.int_rval, o7.int_rval, o8.int_rval]
          let (s', sO) := $(stepSlaveRdHelper qMux9 qMux9 sFifoFn sAddrFn sRegFn
            (quartz| i.rst) (quartz| i.m) (quartz| ss) (quartz| i.s)
            (quartz| arrVec) (quartz| rvVec))
          let stNext : Pxbar1x9RdState :=
            { s := s', m := #[m0', m1', m2', m3', m4', m5', m6', m7', m8'] }
          let out : Pxbar1x9RdOut :=
            { s := sO
            , m := #[o0.m_req, o1.m_req, o2.m_req, o3.m_req, o4.m_req,
                     o5.m_req, o6.m_req, o7.m_req, o8.m_req] }
          (stNext, out))

/-- `1×9` BIO write crossbar (`1,433` FF), sharing leaf `QFns` across all 9 master ports. -/
@[expose] def qOssPxbar1x9BioWr :
    QSeqModule Pxbar1x9WrIn.qtype Pxbar1x9WrState.qtype Pxbar1x9WrOut.qtype :=
  mkSeq "oss_pxbar_1x9_bio_wr" fun {var fn} =>
    bindQFns (qPxbarSlaveFifo.step var fn) fun sFifoFn =>
    bindQFns (qPxbarAddr9Wr.step var fn) fun sAddrFn =>
    bindQFns (qPxbarSlaveRegWr.step var fn) fun sRegFn =>
    bindQFns (qPxbarMasterWrS1.step var fn) fun mWrFn =>
      (quartz|
        fn step (arg : .pair Pxbar1x9WrState.qtype Pxbar1x9WrIn.qtype) :
            .pair Pxbar1x9WrState.qtype Pxbar1x9WrOut.qtype :=
          let (st, i) := arg
          let ss := st.s
          let (m0', o0) := $(callMasterWrS1 mWrFn 0#4 (quartz| (i.rst, (ss, (st.m[0], i.m[0])))))
          let (m1', o1) := $(callMasterWrS1 mWrFn 1#4 (quartz| (i.rst, (ss, (st.m[1], i.m[1])))))
          let (m2', o2) := $(callMasterWrS1 mWrFn 2#4 (quartz| (i.rst, (ss, (st.m[2], i.m[2])))))
          let (m3', o3) := $(callMasterWrS1 mWrFn 3#4 (quartz| (i.rst, (ss, (st.m[3], i.m[3])))))
          let (m4', o4) := $(callMasterWrS1 mWrFn 4#4 (quartz| (i.rst, (ss, (st.m[4], i.m[4])))))
          let (m5', o5) := $(callMasterWrS1 mWrFn 5#4 (quartz| (i.rst, (ss, (st.m[5], i.m[5])))))
          let (m6', o6) := $(callMasterWrS1 mWrFn 6#4 (quartz| (i.rst, (ss, (st.m[6], i.m[6])))))
          let (m7', o7) := $(callMasterWrS1 mWrFn 7#4 (quartz| (i.rst, (ss, (st.m[7], i.m[7])))))
          let (m8', o8) := $(callMasterWrS1 mWrFn 8#4 (quartz| (i.rst, (ss, (st.m[8], i.m[8])))))
          let awrVec : .array .bool 9 :=
            #[o0.int_awrdy, o1.int_awrdy, o2.int_awrdy, o3.int_awrdy, o4.int_awrdy,
              o5.int_awrdy, o6.int_awrdy, o7.int_awrdy, o8.int_awrdy]
          let wrVec : .array .bool 9 :=
            #[o0.int_wrdy, o1.int_wrdy, o2.int_wrdy, o3.int_wrdy, o4.int_wrdy,
              o5.int_wrdy, o6.int_wrdy, o7.int_wrdy, o8.int_wrdy]
          let bvVec : .array .bool 9 :=
            #[o0.int_bval, o1.int_bval, o2.int_bval, o3.int_bval, o4.int_bval,
              o5.int_bval, o6.int_bval, o7.int_bval, o8.int_bval]
          let (s', sO) := $(stepSlaveWrHelper qMux9 qMux9 sFifoFn sAddrFn sRegFn
            (quartz| i.rst) (quartz| i.m) (quartz| ss) (quartz| i.s)
            (quartz| awrVec) (quartz| wrVec) (quartz| bvVec))
          let stNext : Pxbar1x9WrState :=
            { s := s', m := #[m0', m1', m2', m3', m4', m5', m6', m7', m8'] }
          let out : Pxbar1x9WrOut :=
            { s := sO
            , m := #[o0.m_req, o1.m_req, o2.m_req, o3.m_req, o4.m_req,
                     o5.m_req, o6.m_req, o7.m_req, o8.m_req] }
          (stNext, out))

/-- Composed `1×9` BIO AXI4-Lite crossbar (`2,158` FF exact, matching `oss_pxbar_1x9_bio_gl.v`). -/
@[expose] def qOssPxbar1x9Bio :
    QSeqModule Pxbar1x9In.qtype Pxbar1x9State.qtype Pxbar1x9Out.qtype :=
  mkSeq "oss_pxbar_1x9_bio" fun {var fn} =>
    bindQFns (qOssPxbar1x9BioWr.step var fn) fun wrStep =>
    bindQFns (qOssPxbar1x9BioRd.step var fn) fun rdStep =>
      (quartz|
        fn step (arg : .pair Pxbar1x9State.qtype Pxbar1x9In.qtype) :
            .pair Pxbar1x9State.qtype Pxbar1x9Out.qtype :=
          let (s, i) := arg
          let wrIn : Pxbar1x9WrIn :=
            { rst := i.rst, s := { aw := i.s.aw, w := i.s.w, bready := i.s.bready }
            , m := #[$(qProjWrRsp (quartz| i.m[0])), $(qProjWrRsp (quartz| i.m[1])),
                     $(qProjWrRsp (quartz| i.m[2])), $(qProjWrRsp (quartz| i.m[3])),
                     $(qProjWrRsp (quartz| i.m[4])), $(qProjWrRsp (quartz| i.m[5])),
                     $(qProjWrRsp (quartz| i.m[6])), $(qProjWrRsp (quartz| i.m[7])),
                     $(qProjWrRsp (quartz| i.m[8]))] }
          let rdIn : Pxbar1x9RdIn :=
            { rst := i.rst, s := { ar := i.s.ar, rready := i.s.rready }
            , m := #[$(qProjRdRsp (quartz| i.m[0])), $(qProjRdRsp (quartz| i.m[1])),
                     $(qProjRdRsp (quartz| i.m[2])), $(qProjRdRsp (quartz| i.m[3])),
                     $(qProjRdRsp (quartz| i.m[4])), $(qProjRdRsp (quartz| i.m[5])),
                     $(qProjRdRsp (quartz| i.m[6])), $(qProjRdRsp (quartz| i.m[7])),
                     $(qProjRdRsp (quartz| i.m[8]))] }
          let (wr', wO) := wrStep((s.wr, wrIn))
          let (rd', rO) := rdStep((s.rd, rdIn))
          let out : Pxbar1x9Out :=
            { s := $(qCombSRsp (quartz| wO.s) (quartz| rO.s))
            , m := #[$(qCombMReq (quartz| wO.m[0]) (quartz| rO.m[0])),
                     $(qCombMReq (quartz| wO.m[1]) (quartz| rO.m[1])),
                     $(qCombMReq (quartz| wO.m[2]) (quartz| rO.m[2])),
                     $(qCombMReq (quartz| wO.m[3]) (quartz| rO.m[3])),
                     $(qCombMReq (quartz| wO.m[4]) (quartz| rO.m[4])),
                     $(qCombMReq (quartz| wO.m[5]) (quartz| rO.m[5])),
                     $(qCombMReq (quartz| wO.m[6]) (quartz| rO.m[6])),
                     $(qCombMReq (quartz| wO.m[7]) (quartz| rO.m[7])),
                     $(qCombMReq (quartz| wO.m[8]) (quartz| rO.m[8]))] }
          ({ wr := wr', rd := rd' }, out))

/-- `2×9` BIO read crossbar (`1,342` FF), sharing leaf `QFns` across both slaves and 9 masters. -/
@[expose] def qOssPxbar2x9BioRd :
    QSeqModule Pxbar2x9RdIn.qtype Pxbar2x9RdState.qtype Pxbar2x9RdOut.qtype :=
  mkSeq "oss_pxbar_2x9_bio_rd" fun {var fn} =>
    bindQFns (qPxbarSlaveFifo.step var fn) fun sFifoFn =>
    bindQFns (qPxbarAddr9Rd.step var fn) fun sAddrFn =>
    bindQFns (qPxbarSlaveRegRd.step var fn) fun sRegFn =>
    bindQFns (qPxbarMasterRdS2.step var fn) fun mRdFn =>
      (quartz|
        fn step (arg : .pair Pxbar2x9RdState.qtype Pxbar2x9RdIn.qtype) :
            .pair Pxbar2x9RdState.qtype Pxbar2x9RdOut.qtype :=
          let (st, i) := arg
          let s0 := st.s0; let s1 := st.s1
          let (m0', o0) := $(callMasterRdS2 mRdFn 0#4 (quartz| (i.rst,(s0,(s1,(st.m[0],i.m[0]))))))
          let (m1', o1) := $(callMasterRdS2 mRdFn 1#4 (quartz| (i.rst,(s0,(s1,(st.m[1],i.m[1]))))))
          let (m2', o2) := $(callMasterRdS2 mRdFn 2#4 (quartz| (i.rst,(s0,(s1,(st.m[2],i.m[2]))))))
          let (m3', o3) := $(callMasterRdS2 mRdFn 3#4 (quartz| (i.rst,(s0,(s1,(st.m[3],i.m[3]))))))
          let (m4', o4) := $(callMasterRdS2 mRdFn 4#4 (quartz| (i.rst,(s0,(s1,(st.m[4],i.m[4]))))))
          let (m5', o5) := $(callMasterRdS2 mRdFn 5#4 (quartz| (i.rst,(s0,(s1,(st.m[5],i.m[5]))))))
          let (m6', o6) := $(callMasterRdS2 mRdFn 6#4 (quartz| (i.rst,(s0,(s1,(st.m[6],i.m[6]))))))
          let (m7', o7) := $(callMasterRdS2 mRdFn 7#4 (quartz| (i.rst,(s0,(s1,(st.m[7],i.m[7]))))))
          let (m8', o8) := $(callMasterRdS2 mRdFn 8#4 (quartz| (i.rst,(s0,(s1,(st.m[8],i.m[8]))))))
          let arr0 : .array .bool 9 :=
            #[o0.int_arrdy0, o1.int_arrdy0, o2.int_arrdy0, o3.int_arrdy0, o4.int_arrdy0,
              o5.int_arrdy0, o6.int_arrdy0, o7.int_arrdy0, o8.int_arrdy0]
          let arr1 : .array .bool 9 :=
            #[o0.int_arrdy1, o1.int_arrdy1, o2.int_arrdy1, o3.int_arrdy1, o4.int_arrdy1,
              o5.int_arrdy1, o6.int_arrdy1, o7.int_arrdy1, o8.int_arrdy1]
          let rv0 : .array .bool 9 :=
            #[o0.int_rval0, o1.int_rval0, o2.int_rval0, o3.int_rval0, o4.int_rval0,
              o5.int_rval0, o6.int_rval0, o7.int_rval0, o8.int_rval0]
          let rv1 : .array .bool 9 :=
            #[o0.int_rval1, o1.int_rval1, o2.int_rval1, o3.int_rval1, o4.int_rval1,
              o5.int_rval1, o6.int_rval1, o7.int_rval1, o8.int_rval1]
          let (s0', s0O) := $(stepSlaveRdHelper qMux9 qMux9 sFifoFn sAddrFn sRegFn
            (quartz| i.rst) (quartz| i.m) (quartz| s0) (quartz| i.s0) (quartz| arr0) (quartz| rv0))
          let (s1', s1O) := $(stepSlaveRdHelper qMux9 qMux9 sFifoFn sAddrFn sRegFn
            (quartz| i.rst) (quartz| i.m) (quartz| s1) (quartz| i.s1) (quartz| arr1) (quartz| rv1))
          let stNext : Pxbar2x9RdState :=
            { s0 := s0', s1 := s1', m := #[m0', m1', m2', m3', m4', m5', m6', m7', m8'] }
          let out : Pxbar2x9RdOut :=
            { s0 := s0O, s1 := s1O
            , m := #[o0.m_req, o1.m_req, o2.m_req, o3.m_req, o4.m_req,
                     o5.m_req, o6.m_req, o7.m_req, o8.m_req] }
          (stNext, out))

/-- `2×9` BIO write crossbar (`2,074` FF), sharing leaf `QFns` across both slaves and 9 masters. -/
@[expose] def qOssPxbar2x9BioWr :
    QSeqModule Pxbar2x9WrIn.qtype Pxbar2x9WrState.qtype Pxbar2x9WrOut.qtype :=
  mkSeq "oss_pxbar_2x9_bio_wr" fun {var fn} =>
    bindQFns (qPxbarSlaveFifo.step var fn) fun sFifoFn =>
    bindQFns (qPxbarAddr9Wr.step var fn) fun sAddrFn =>
    bindQFns (qPxbarSlaveRegWr.step var fn) fun sRegFn =>
    bindQFns (qPxbarMasterWrS2.step var fn) fun mWrFn =>
      (quartz|
        fn step (arg : .pair Pxbar2x9WrState.qtype Pxbar2x9WrIn.qtype) :
            .pair Pxbar2x9WrState.qtype Pxbar2x9WrOut.qtype :=
          let (st, i) := arg
          let s0 := st.s0; let s1 := st.s1
          let (m0', o0) := $(callMasterWrS2 mWrFn 0#4 (quartz| (i.rst,(s0,(s1,(st.m[0],i.m[0]))))))
          let (m1', o1) := $(callMasterWrS2 mWrFn 1#4 (quartz| (i.rst,(s0,(s1,(st.m[1],i.m[1]))))))
          let (m2', o2) := $(callMasterWrS2 mWrFn 2#4 (quartz| (i.rst,(s0,(s1,(st.m[2],i.m[2]))))))
          let (m3', o3) := $(callMasterWrS2 mWrFn 3#4 (quartz| (i.rst,(s0,(s1,(st.m[3],i.m[3]))))))
          let (m4', o4) := $(callMasterWrS2 mWrFn 4#4 (quartz| (i.rst,(s0,(s1,(st.m[4],i.m[4]))))))
          let (m5', o5) := $(callMasterWrS2 mWrFn 5#4 (quartz| (i.rst,(s0,(s1,(st.m[5],i.m[5]))))))
          let (m6', o6) := $(callMasterWrS2 mWrFn 6#4 (quartz| (i.rst,(s0,(s1,(st.m[6],i.m[6]))))))
          let (m7', o7) := $(callMasterWrS2 mWrFn 7#4 (quartz| (i.rst,(s0,(s1,(st.m[7],i.m[7]))))))
          let (m8', o8) := $(callMasterWrS2 mWrFn 8#4 (quartz| (i.rst,(s0,(s1,(st.m[8],i.m[8]))))))
          let awr0 : .array .bool 9 :=
            #[o0.int_awrdy0, o1.int_awrdy0, o2.int_awrdy0, o3.int_awrdy0, o4.int_awrdy0,
              o5.int_awrdy0, o6.int_awrdy0, o7.int_awrdy0, o8.int_awrdy0]
          let awr1 : .array .bool 9 :=
            #[o0.int_awrdy1, o1.int_awrdy1, o2.int_awrdy1, o3.int_awrdy1, o4.int_awrdy1,
              o5.int_awrdy1, o6.int_awrdy1, o7.int_awrdy1, o8.int_awrdy1]
          let wr0 : .array .bool 9 :=
            #[o0.int_wrdy0, o1.int_wrdy0, o2.int_wrdy0, o3.int_wrdy0, o4.int_wrdy0,
              o5.int_wrdy0, o6.int_wrdy0, o7.int_wrdy0, o8.int_wrdy0]
          let wr1 : .array .bool 9 :=
            #[o0.int_wrdy1, o1.int_wrdy1, o2.int_wrdy1, o3.int_wrdy1, o4.int_wrdy1,
              o5.int_wrdy1, o6.int_wrdy1, o7.int_wrdy1, o8.int_wrdy1]
          let bv0 : .array .bool 9 :=
            #[o0.int_bval0, o1.int_bval0, o2.int_bval0, o3.int_bval0, o4.int_bval0,
              o5.int_bval0, o6.int_bval0, o7.int_bval0, o8.int_bval0]
          let bv1 : .array .bool 9 :=
            #[o0.int_bval1, o1.int_bval1, o2.int_bval1, o3.int_bval1, o4.int_bval1,
              o5.int_bval1, o6.int_bval1, o7.int_bval1, o8.int_bval1]
          let (s0', s0O) := $(stepSlaveWrHelper qMux9 qMux9 sFifoFn sAddrFn sRegFn
            (quartz| i.rst) (quartz| i.m) (quartz| s0) (quartz| i.s0)
            (quartz| awr0) (quartz| wr0) (quartz| bv0))
          let (s1', s1O) := $(stepSlaveWrHelper qMux9 qMux9 sFifoFn sAddrFn sRegFn
            (quartz| i.rst) (quartz| i.m) (quartz| s1) (quartz| i.s1)
            (quartz| awr1) (quartz| wr1) (quartz| bv1))
          let stNext : Pxbar2x9WrState :=
            { s0 := s0', s1 := s1', m := #[m0', m1', m2', m3', m4', m5', m6', m7', m8'] }
          let out : Pxbar2x9WrOut :=
            { s0 := s0O, s1 := s1O
            , m := #[o0.m_req, o1.m_req, o2.m_req, o3.m_req, o4.m_req,
                     o5.m_req, o6.m_req, o7.m_req, o8.m_req] }
          (stNext, out))

/-- Composed `2×9` BIO AXI4-Lite crossbar (`3,416` FF exact, matching `oss_pxbar_2x9_bio_gl.v`). -/
@[expose] def qOssPxbar2x9Bio :
    QSeqModule Pxbar2x9In.qtype Pxbar2x9State.qtype Pxbar2x9Out.qtype :=
  mkSeq "oss_pxbar_2x9_bio" fun {var fn} =>
    bindQFns (qOssPxbar2x9BioWr.step var fn) fun wrStep =>
    bindQFns (qOssPxbar2x9BioRd.step var fn) fun rdStep =>
      (quartz|
        fn step (arg : .pair Pxbar2x9State.qtype Pxbar2x9In.qtype) :
            .pair Pxbar2x9State.qtype Pxbar2x9Out.qtype :=
          let (s, i) := arg
          let wrIn : Pxbar2x9WrIn :=
            { rst := i.rst
            , s0 := { aw := i.s0.aw, w := i.s0.w, bready := i.s0.bready }
            , s1 := { aw := i.s1.aw, w := i.s1.w, bready := i.s1.bready }
            , m := #[$(qProjWrRsp (quartz| i.m[0])), $(qProjWrRsp (quartz| i.m[1])),
                     $(qProjWrRsp (quartz| i.m[2])), $(qProjWrRsp (quartz| i.m[3])),
                     $(qProjWrRsp (quartz| i.m[4])), $(qProjWrRsp (quartz| i.m[5])),
                     $(qProjWrRsp (quartz| i.m[6])), $(qProjWrRsp (quartz| i.m[7])),
                     $(qProjWrRsp (quartz| i.m[8]))] }
          let rdIn : Pxbar2x9RdIn :=
            { rst := i.rst
            , s0 := { ar := i.s0.ar, rready := i.s0.rready }
            , s1 := { ar := i.s1.ar, rready := i.s1.rready }
            , m := #[$(qProjRdRsp (quartz| i.m[0])), $(qProjRdRsp (quartz| i.m[1])),
                     $(qProjRdRsp (quartz| i.m[2])), $(qProjRdRsp (quartz| i.m[3])),
                     $(qProjRdRsp (quartz| i.m[4])), $(qProjRdRsp (quartz| i.m[5])),
                     $(qProjRdRsp (quartz| i.m[6])), $(qProjRdRsp (quartz| i.m[7])),
                     $(qProjRdRsp (quartz| i.m[8]))] }
          let (wr', wO) := wrStep((s.wr, wrIn))
          let (rd', rO) := rdStep((s.rd, rdIn))
          let out : Pxbar2x9Out :=
            { s0 := $(qCombSRsp (quartz| wO.s0) (quartz| rO.s0))
            , s1 := $(qCombSRsp (quartz| wO.s1) (quartz| rO.s1))
            , m := #[$(qCombMReq (quartz| wO.m[0]) (quartz| rO.m[0])),
                     $(qCombMReq (quartz| wO.m[1]) (quartz| rO.m[1])),
                     $(qCombMReq (quartz| wO.m[2]) (quartz| rO.m[2])),
                     $(qCombMReq (quartz| wO.m[3]) (quartz| rO.m[3])),
                     $(qCombMReq (quartz| wO.m[4]) (quartz| rO.m[4])),
                     $(qCombMReq (quartz| wO.m[5]) (quartz| rO.m[5])),
                     $(qCombMReq (quartz| wO.m[6]) (quartz| rO.m[6])),
                     $(qCombMReq (quartz| wO.m[7]) (quartz| rO.m[7])),
                     $(qCombMReq (quartz| wO.m[8]) (quartz| rO.m[8]))] }
          ({ wr := wr', rd := rd' }, out))

/-- Full `2×15` `bao_common.py` read crossbar (`1,846` FF), sharing leaf `QFns` across masters. -/
@[expose] def qOssPxbar2x15FullRd :
    QSeqModule Pxbar2x15RdIn.qtype Pxbar2x15RdState.qtype Pxbar2x15RdOut.qtype :=
  mkSeq "oss_pxbar_2x15_full_rd" fun {var fn} =>
    bindQFns (qPxbarSlaveFifo.step var fn) fun sFifoFn =>
    bindQFns (qPxbarAddr15Rd.step var fn) fun sAddrFn =>
    bindQFns (qPxbarSlaveRegRd.step var fn) fun sRegFn =>
    bindQFns (qPxbarMasterRdS2.step var fn) fun mRdFn =>
      (quartz|
        fn step (arg : .pair Pxbar2x15RdState.qtype Pxbar2x15RdIn.qtype) :
            .pair Pxbar2x15RdState.qtype Pxbar2x15RdOut.qtype :=
          let (st, i) := arg
          let s0 := st.s0; let s1 := st.s1
          let (m0', o0) := $(callMasterRdS2 mRdFn 0#4 (quartz| (i.rst,(s0,(s1,(st.m[0],i.m[0]))))))
          let (m1', o1) := $(callMasterRdS2 mRdFn 1#4 (quartz| (i.rst,(s0,(s1,(st.m[1],i.m[1]))))))
          let (m2', o2) := $(callMasterRdS2 mRdFn 2#4 (quartz| (i.rst,(s0,(s1,(st.m[2],i.m[2]))))))
          let (m3', o3) := $(callMasterRdS2 mRdFn 3#4 (quartz| (i.rst,(s0,(s1,(st.m[3],i.m[3]))))))
          let (m4', o4) := $(callMasterRdS2 mRdFn 4#4 (quartz| (i.rst,(s0,(s1,(st.m[4],i.m[4]))))))
          let (m5', o5) := $(callMasterRdS2 mRdFn 5#4 (quartz| (i.rst,(s0,(s1,(st.m[5],i.m[5]))))))
          let (m6', o6) := $(callMasterRdS2 mRdFn 6#4 (quartz| (i.rst,(s0,(s1,(st.m[6],i.m[6]))))))
          let (m7', o7) := $(callMasterRdS2 mRdFn 7#4 (quartz| (i.rst,(s0,(s1,(st.m[7],i.m[7]))))))
          let (m8', o8) := $(callMasterRdS2 mRdFn 8#4 (quartz| (i.rst,(s0,(s1,(st.m[8],i.m[8]))))))
          let (m9', o9) := $(callMasterRdS2 mRdFn 9#4 (quartz| (i.rst,(s0,(s1,(st.m[9],i.m[9]))))))
          let (m10', o10) :=
            $(callMasterRdS2 mRdFn 10#4 (quartz| (i.rst,(s0,(s1,(st.m[10],i.m[10]))))))
          let (m11', o11) :=
            $(callMasterRdS2 mRdFn 11#4 (quartz| (i.rst,(s0,(s1,(st.m[11],i.m[11]))))))
          let (m12', o12) :=
            $(callMasterRdS2 mRdFn 12#4 (quartz| (i.rst,(s0,(s1,(st.m[12],i.m[12]))))))
          let (m13', o13) :=
            $(callMasterRdS2 mRdFn 13#4 (quartz| (i.rst,(s0,(s1,(st.m[13],i.m[13]))))))
          let (m14', o14) :=
            $(callMasterRdS2 mRdFn 14#4 (quartz| (i.rst,(s0,(s1,(st.m[14],i.m[14]))))))
          let arr0 : .array .bool 15 :=
            #[o0.int_arrdy0, o1.int_arrdy0, o2.int_arrdy0, o3.int_arrdy0, o4.int_arrdy0,
              o5.int_arrdy0, o6.int_arrdy0, o7.int_arrdy0, o8.int_arrdy0, o9.int_arrdy0,
              o10.int_arrdy0, o11.int_arrdy0, o12.int_arrdy0, o13.int_arrdy0, o14.int_arrdy0]
          let arr1 : .array .bool 15 :=
            #[o0.int_arrdy1, o1.int_arrdy1, o2.int_arrdy1, o3.int_arrdy1, o4.int_arrdy1,
              o5.int_arrdy1, o6.int_arrdy1, o7.int_arrdy1, o8.int_arrdy1, o9.int_arrdy1,
              o10.int_arrdy1, o11.int_arrdy1, o12.int_arrdy1, o13.int_arrdy1, o14.int_arrdy1]
          let rv0 : .array .bool 15 :=
            #[o0.int_rval0, o1.int_rval0, o2.int_rval0, o3.int_rval0, o4.int_rval0,
              o5.int_rval0, o6.int_rval0, o7.int_rval0, o8.int_rval0, o9.int_rval0,
              o10.int_rval0, o11.int_rval0, o12.int_rval0, o13.int_rval0, o14.int_rval0]
          let rv1 : .array .bool 15 :=
            #[o0.int_rval1, o1.int_rval1, o2.int_rval1, o3.int_rval1, o4.int_rval1,
              o5.int_rval1, o6.int_rval1, o7.int_rval1, o8.int_rval1, o9.int_rval1,
              o10.int_rval1, o11.int_rval1, o12.int_rval1, o13.int_rval1, o14.int_rval1]
          let (s0', s0O) := $(stepSlaveRdHelper qMux15 qMux15 sFifoFn sAddrFn sRegFn
            (quartz| i.rst) (quartz| i.m) (quartz| s0) (quartz| i.s0) (quartz| arr0) (quartz| rv0))
          let (s1', s1O) := $(stepSlaveRdHelper qMux15 qMux15 sFifoFn sAddrFn sRegFn
            (quartz| i.rst) (quartz| i.m) (quartz| s1) (quartz| i.s1) (quartz| arr1) (quartz| rv1))
          let stNext : Pxbar2x15RdState :=
            { s0 := s0', s1 := s1'
            , m := #[m0', m1', m2', m3', m4', m5', m6', m7', m8', m9',
                     m10', m11', m12', m13', m14'] }
          let out : Pxbar2x15RdOut :=
            { s0 := s0O, s1 := s1O
            , m := #[o0.m_req, o1.m_req, o2.m_req, o3.m_req, o4.m_req,
                     o5.m_req, o6.m_req, o7.m_req, o8.m_req, o9.m_req,
                     o10.m_req, o11.m_req, o12.m_req, o13.m_req, o14.m_req] }
          (stNext, out))

/-- Full `2×15` `bao_common.py` write crossbar (`3,046` FF), sharing leaf `QFns` across masters. -/
@[expose] def qOssPxbar2x15FullWr :
    QSeqModule Pxbar2x15WrIn.qtype Pxbar2x15WrState.qtype Pxbar2x15WrOut.qtype :=
  mkSeq "oss_pxbar_2x15_full_wr" fun {var fn} =>
    bindQFns (qPxbarSlaveFifo.step var fn) fun sFifoFn =>
    bindQFns (qPxbarAddr15Wr.step var fn) fun sAddrFn =>
    bindQFns (qPxbarSlaveRegWr.step var fn) fun sRegFn =>
    bindQFns (qPxbarMasterWrS2.step var fn) fun mWrFn =>
      (quartz|
        fn step (arg : .pair Pxbar2x15WrState.qtype Pxbar2x15WrIn.qtype) :
            .pair Pxbar2x15WrState.qtype Pxbar2x15WrOut.qtype :=
          let (st, i) := arg
          let s0 := st.s0; let s1 := st.s1
          let (m0', o0) := $(callMasterWrS2 mWrFn 0#4 (quartz| (i.rst,(s0,(s1,(st.m[0],i.m[0]))))))
          let (m1', o1) := $(callMasterWrS2 mWrFn 1#4 (quartz| (i.rst,(s0,(s1,(st.m[1],i.m[1]))))))
          let (m2', o2) := $(callMasterWrS2 mWrFn 2#4 (quartz| (i.rst,(s0,(s1,(st.m[2],i.m[2]))))))
          let (m3', o3) := $(callMasterWrS2 mWrFn 3#4 (quartz| (i.rst,(s0,(s1,(st.m[3],i.m[3]))))))
          let (m4', o4) := $(callMasterWrS2 mWrFn 4#4 (quartz| (i.rst,(s0,(s1,(st.m[4],i.m[4]))))))
          let (m5', o5) := $(callMasterWrS2 mWrFn 5#4 (quartz| (i.rst,(s0,(s1,(st.m[5],i.m[5]))))))
          let (m6', o6) := $(callMasterWrS2 mWrFn 6#4 (quartz| (i.rst,(s0,(s1,(st.m[6],i.m[6]))))))
          let (m7', o7) := $(callMasterWrS2 mWrFn 7#4 (quartz| (i.rst,(s0,(s1,(st.m[7],i.m[7]))))))
          let (m8', o8) := $(callMasterWrS2 mWrFn 8#4 (quartz| (i.rst,(s0,(s1,(st.m[8],i.m[8]))))))
          let (m9', o9) := $(callMasterWrS2 mWrFn 9#4 (quartz| (i.rst,(s0,(s1,(st.m[9],i.m[9]))))))
          let (m10', o10) :=
            $(callMasterWrS2 mWrFn 10#4 (quartz| (i.rst,(s0,(s1,(st.m[10],i.m[10]))))))
          let (m11', o11) :=
            $(callMasterWrS2 mWrFn 11#4 (quartz| (i.rst,(s0,(s1,(st.m[11],i.m[11]))))))
          let (m12', o12) :=
            $(callMasterWrS2 mWrFn 12#4 (quartz| (i.rst,(s0,(s1,(st.m[12],i.m[12]))))))
          let (m13', o13) :=
            $(callMasterWrS2 mWrFn 13#4 (quartz| (i.rst,(s0,(s1,(st.m[13],i.m[13]))))))
          let (m14', o14) :=
            $(callMasterWrS2 mWrFn 14#4 (quartz| (i.rst,(s0,(s1,(st.m[14],i.m[14]))))))
          let awr0 : .array .bool 15 :=
            #[o0.int_awrdy0, o1.int_awrdy0, o2.int_awrdy0, o3.int_awrdy0, o4.int_awrdy0,
              o5.int_awrdy0, o6.int_awrdy0, o7.int_awrdy0, o8.int_awrdy0, o9.int_awrdy0,
              o10.int_awrdy0, o11.int_awrdy0, o12.int_awrdy0, o13.int_awrdy0, o14.int_awrdy0]
          let awr1 : .array .bool 15 :=
            #[o0.int_awrdy1, o1.int_awrdy1, o2.int_awrdy1, o3.int_awrdy1, o4.int_awrdy1,
              o5.int_awrdy1, o6.int_awrdy1, o7.int_awrdy1, o8.int_awrdy1, o9.int_awrdy1,
              o10.int_awrdy1, o11.int_awrdy1, o12.int_awrdy1, o13.int_awrdy1, o14.int_awrdy1]
          let wr0 : .array .bool 15 :=
            #[o0.int_wrdy0, o1.int_wrdy0, o2.int_wrdy0, o3.int_wrdy0, o4.int_wrdy0,
              o5.int_wrdy0, o6.int_wrdy0, o7.int_wrdy0, o8.int_wrdy0, o9.int_wrdy0,
              o10.int_wrdy0, o11.int_wrdy0, o12.int_wrdy0, o13.int_wrdy0, o14.int_wrdy0]
          let wr1 : .array .bool 15 :=
            #[o0.int_wrdy1, o1.int_wrdy1, o2.int_wrdy1, o3.int_wrdy1, o4.int_wrdy1,
              o5.int_wrdy1, o6.int_wrdy1, o7.int_wrdy1, o8.int_wrdy1, o9.int_wrdy1,
              o10.int_wrdy1, o11.int_wrdy1, o12.int_wrdy1, o13.int_wrdy1, o14.int_wrdy1]
          let bv0 : .array .bool 15 :=
            #[o0.int_bval0, o1.int_bval0, o2.int_bval0, o3.int_bval0, o4.int_bval0,
              o5.int_bval0, o6.int_bval0, o7.int_bval0, o8.int_bval0, o9.int_bval0,
              o10.int_bval0, o11.int_bval0, o12.int_bval0, o13.int_bval0, o14.int_bval0]
          let bv1 : .array .bool 15 :=
            #[o0.int_bval1, o1.int_bval1, o2.int_bval1, o3.int_bval1, o4.int_bval1,
              o5.int_bval1, o6.int_bval1, o7.int_bval1, o8.int_bval1, o9.int_bval1,
              o10.int_bval1, o11.int_bval1, o12.int_bval1, o13.int_bval1, o14.int_bval1]
          let (s0', s0O) := $(stepSlaveWrHelper qMux15 qMux15 sFifoFn sAddrFn sRegFn
            (quartz| i.rst) (quartz| i.m) (quartz| s0) (quartz| i.s0)
            (quartz| awr0) (quartz| wr0) (quartz| bv0))
          let (s1', s1O) := $(stepSlaveWrHelper qMux15 qMux15 sFifoFn sAddrFn sRegFn
            (quartz| i.rst) (quartz| i.m) (quartz| s1) (quartz| i.s1)
            (quartz| awr1) (quartz| wr1) (quartz| bv1))
          let stNext : Pxbar2x15WrState :=
            { s0 := s0', s1 := s1'
            , m := #[m0', m1', m2', m3', m4', m5', m6', m7', m8', m9',
                     m10', m11', m12', m13', m14'] }
          let out : Pxbar2x15WrOut :=
            { s0 := s0O, s1 := s1O
            , m := #[o0.m_req, o1.m_req, o2.m_req, o3.m_req, o4.m_req,
                     o5.m_req, o6.m_req, o7.m_req, o8.m_req, o9.m_req,
                     o10.m_req, o11.m_req, o12.m_req, o13.m_req, o14.m_req] }
          (stNext, out))

/-- Composed full `2×15` `bao_common.py` AXI4-Lite crossbar (`4,892` FF exact,
matching `oss_pxbar_2x15_full_gl.v`). `s0 = p_axil`, `s1 = dma_axil`. -/
@[expose] def qOssPxbar2x15Full :
    QSeqModule Pxbar2x15In.qtype Pxbar2x15State.qtype Pxbar2x15Out.qtype :=
  mkSeq "oss_pxbar_2x15_full" fun {var fn} =>
    bindQFns (qOssPxbar2x15FullWr.step var fn) fun wrStep =>
    bindQFns (qOssPxbar2x15FullRd.step var fn) fun rdStep =>
      (quartz|
        fn step (arg : .pair Pxbar2x15State.qtype Pxbar2x15In.qtype) :
            .pair Pxbar2x15State.qtype Pxbar2x15Out.qtype :=
          let (s, i) := arg
          let wrIn : Pxbar2x15WrIn :=
            { rst := i.rst
            , s0 := { aw := i.s0.aw, w := i.s0.w, bready := i.s0.bready }
            , s1 := { aw := i.s1.aw, w := i.s1.w, bready := i.s1.bready }
            , m := #[$(qProjWrRsp (quartz| i.m[0])), $(qProjWrRsp (quartz| i.m[1])),
                     $(qProjWrRsp (quartz| i.m[2])), $(qProjWrRsp (quartz| i.m[3])),
                     $(qProjWrRsp (quartz| i.m[4])), $(qProjWrRsp (quartz| i.m[5])),
                     $(qProjWrRsp (quartz| i.m[6])), $(qProjWrRsp (quartz| i.m[7])),
                     $(qProjWrRsp (quartz| i.m[8])), $(qProjWrRsp (quartz| i.m[9])),
                     $(qProjWrRsp (quartz| i.m[10])), $(qProjWrRsp (quartz| i.m[11])),
                     $(qProjWrRsp (quartz| i.m[12])), $(qProjWrRsp (quartz| i.m[13])),
                     $(qProjWrRsp (quartz| i.m[14]))] }
          let rdIn : Pxbar2x15RdIn :=
            { rst := i.rst
            , s0 := { ar := i.s0.ar, rready := i.s0.rready }
            , s1 := { ar := i.s1.ar, rready := i.s1.rready }
            , m := #[$(qProjRdRsp (quartz| i.m[0])), $(qProjRdRsp (quartz| i.m[1])),
                     $(qProjRdRsp (quartz| i.m[2])), $(qProjRdRsp (quartz| i.m[3])),
                     $(qProjRdRsp (quartz| i.m[4])), $(qProjRdRsp (quartz| i.m[5])),
                     $(qProjRdRsp (quartz| i.m[6])), $(qProjRdRsp (quartz| i.m[7])),
                     $(qProjRdRsp (quartz| i.m[8])), $(qProjRdRsp (quartz| i.m[9])),
                     $(qProjRdRsp (quartz| i.m[10])), $(qProjRdRsp (quartz| i.m[11])),
                     $(qProjRdRsp (quartz| i.m[12])), $(qProjRdRsp (quartz| i.m[13])),
                     $(qProjRdRsp (quartz| i.m[14]))] }
          let (wr', wO) := wrStep((s.wr, wrIn))
          let (rd', rO) := rdStep((s.rd, rdIn))
          let out : Pxbar2x15Out :=
            { s0 := $(qCombSRsp (quartz| wO.s0) (quartz| rO.s0))
            , s1 := $(qCombSRsp (quartz| wO.s1) (quartz| rO.s1))
            , m := #[$(qCombMReq (quartz| wO.m[0]) (quartz| rO.m[0])),
                     $(qCombMReq (quartz| wO.m[1]) (quartz| rO.m[1])),
                     $(qCombMReq (quartz| wO.m[2]) (quartz| rO.m[2])),
                     $(qCombMReq (quartz| wO.m[3]) (quartz| rO.m[3])),
                     $(qCombMReq (quartz| wO.m[4]) (quartz| rO.m[4])),
                     $(qCombMReq (quartz| wO.m[5]) (quartz| rO.m[5])),
                     $(qCombMReq (quartz| wO.m[6]) (quartz| rO.m[6])),
                     $(qCombMReq (quartz| wO.m[7]) (quartz| rO.m[7])),
                     $(qCombMReq (quartz| wO.m[8]) (quartz| rO.m[8])),
                     $(qCombMReq (quartz| wO.m[9]) (quartz| rO.m[9])),
                     $(qCombMReq (quartz| wO.m[10]) (quartz| rO.m[10])),
                     $(qCombMReq (quartz| wO.m[11]) (quartz| rO.m[11])),
                     $(qCombMReq (quartz| wO.m[12]) (quartz| rO.m[12])),
                     $(qCombMReq (quartz| wO.m[13]) (quartz| rO.m[13])),
                     $(qCombMReq (quartz| wO.m[14]) (quartz| rO.m[14]))] }
          ({ wr := wr', rd := rd' }, out))

/-! ## 6. O(1) Modular Well-Formedness Certificates (`<= std3`) -/

theorem qOssPxbar1x9BioRd_wf : qOssPxbar1x9BioRd.Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  unfold qOssPxbar1x9BioRd mkSeq; dsimp only
  refine FastWf.QFnsRel.bindClosed qPxbarSlaveFifo_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qPxbarAddr9Rd_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qPxbarSlaveRegRd_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qPxbarMasterRdS1_wf.1 fun _ _ => ?_
  dsimp only [stepSlaveRdHelper]; fast_quartz_wf

theorem qOssPxbar1x9BioWr_wf : qOssPxbar1x9BioWr.Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  unfold qOssPxbar1x9BioWr mkSeq; dsimp only
  refine FastWf.QFnsRel.bindClosed qPxbarSlaveFifo_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qPxbarAddr9Wr_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qPxbarSlaveRegWr_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qPxbarMasterWrS1_wf.1 fun _ _ => ?_
  dsimp only [stepSlaveWrHelper]; fast_quartz_wf

theorem qOssPxbar1x9Bio_wf : qOssPxbar1x9Bio.Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  unfold qOssPxbar1x9Bio mkSeq; dsimp only
  refine FastWf.QFnsRel.bindClosed qOssPxbar1x9BioWr_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qOssPxbar1x9BioRd_wf.1 fun _ _ => ?_
  fast_quartz_wf

theorem qOssPxbar2x9BioRd_wf : qOssPxbar2x9BioRd.Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  unfold qOssPxbar2x9BioRd mkSeq; dsimp only
  refine FastWf.QFnsRel.bindClosed qPxbarSlaveFifo_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qPxbarAddr9Rd_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qPxbarSlaveRegRd_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qPxbarMasterRdS2_wf.1 fun _ _ => ?_
  dsimp only [stepSlaveRdHelper]; fast_quartz_wf

theorem qOssPxbar2x9BioWr_wf : qOssPxbar2x9BioWr.Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  unfold qOssPxbar2x9BioWr mkSeq; dsimp only
  refine FastWf.QFnsRel.bindClosed qPxbarSlaveFifo_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qPxbarAddr9Wr_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qPxbarSlaveRegWr_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qPxbarMasterWrS2_wf.1 fun _ _ => ?_
  dsimp only [stepSlaveWrHelper]; fast_quartz_wf

theorem qOssPxbar2x9Bio_wf : qOssPxbar2x9Bio.Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  unfold qOssPxbar2x9Bio mkSeq; dsimp only
  refine FastWf.QFnsRel.bindClosed qOssPxbar2x9BioWr_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qOssPxbar2x9BioRd_wf.1 fun _ _ => ?_
  fast_quartz_wf

theorem qOssPxbar2x15FullRd_wf : qOssPxbar2x15FullRd.Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  unfold qOssPxbar2x15FullRd mkSeq; dsimp only
  refine FastWf.QFnsRel.bindClosed qPxbarSlaveFifo_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qPxbarAddr15Rd_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qPxbarSlaveRegRd_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qPxbarMasterRdS2_wf.1 fun _ _ => ?_
  dsimp only [stepSlaveRdHelper]; fast_quartz_wf

theorem qOssPxbar2x15FullWr_wf : qOssPxbar2x15FullWr.Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  unfold qOssPxbar2x15FullWr mkSeq; dsimp only
  refine FastWf.QFnsRel.bindClosed qPxbarSlaveFifo_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qPxbarAddr15Wr_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qPxbarSlaveRegWr_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qPxbarMasterWrS2_wf.1 fun _ _ => ?_
  dsimp only [stepSlaveWrHelper]; fast_quartz_wf

theorem qOssPxbar2x15Full_wf : qOssPxbar2x15Full.Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  unfold qOssPxbar2x15Full mkSeq; dsimp only
  refine FastWf.QFnsRel.bindClosed qOssPxbar2x15FullWr_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qOssPxbar2x15FullRd_wf.1 fun _ _ => ?_
  fast_quartz_wf

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus
