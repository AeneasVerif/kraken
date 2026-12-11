/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
meta import LeanQbe.T.Examples.Quartz.Elab.EnumElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x Canonical AXI4 & AXI4-Lite Types (`LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes`)

Single source of truth for totalized AXI4 / AXI4-Lite / CSR-bridge hardware enumerations
(`quartz_enum!`) and canonical channel / ready-valid / multi-master `QVec`
hardware structures (`quartz_struct!`& 10), unifying `IBus`, `DBus`,
`AxiFabric`, and `CsrBridge`.

Strictly RTL schemas, `isArch` predicates, and `wf` / `hasNoPadding` proofs only (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch

public section

/-! ## 1. Totalized AXI4, Crossbar & Bridge Enumerations (`quartz_enum!`) -/

-- Standard AXI4 / AXI4-Lite 2-bit response codes (bijective 2-bit encoding).
quartz_enum! (width := 2) AxiResp where
  | okay   := 0
  | exokay := 1
  | slverr := 2
  | decerr := 3

-- Standard AXI4 2-bit burst types (`reserved3` totalizes the 2-bit encoding).
quartz_enum! (width := 2) AxiBurst where
  | fixed     := 0
  | incr      := 1
  | wrap      := 2
  | reserved3 := 3

-- Baochip-1x 1→3 AXI4 crossbar master aperture indices (`decerr` = internal unmapped sink).
quartz_enum! (width := 2) AxiAperture where
  | m0     := 0
  | m1     := 1
  | m2     := 2
  | decerr := 3

-- `axi_axil_adapter` read-channel FSM state (totalized 1-bit encoding).
quartz_enum! (width := 1) AdapterRdFsm where
  | idle  := 0
  | burst := 1

-- `axi_axil_adapter` write-channel FSM state (`reserved2` totalizes the 2-bit encoding).
quartz_enum! (width := 2) AdapterWrFsm where
  | idle      := 0
  | data      := 1
  | reserved2 := 2
  | resp      := 3

-- LiteX `csr_bridge` AXI-Lite→CSR FSM state (`reserved3` totalizes the 2-bit encoding).
quartz_enum! (width := 2) CsrBridgeFsm where
  | idle      := 0
  | readRsp   := 1
  | writeRsp  := 2
  | reserved3 := 3

/-! ## 2. Canonical AXI4 Channel Payloads & Ready/Valid Bundles (`quartz_struct!`) -/

-- Full AXI4 address payload (`62` bits, with 4-bit `region` for crossbar/master ports).
quartz_struct! AxiAddrPayload where
  id     : BitVec 1
  addr   : BitVec 32
  len    : BitVec 8
  size   : BitVec 3
  burst  : AxiBurst
  lock   : BitVec 1
  cache  : BitVec 4
  prot   : BitVec 3
  qos    : BitVec 4
  region : BitVec 4

-- AXI4 address channel with sideband `user` and `valid` (`64` bits).
quartz_struct! AxiAddrChan where
  payload : AxiAddrPayload
  user    : BitVec 1
  valid   : BitVec 1

-- AXI4 CPU-side / crossbar-slave address channel (no `region`, `60` bits, used by
-- IBus/DBus/Crossbar S0).
quartz_struct! AxiSlaveAddrChan where
  id    : BitVec 1
  addr  : BitVec 32
  len   : BitVec 8
  size  : BitVec 3
  burst : AxiBurst
  lock  : BitVec 1
  cache : BitVec 4
  prot  : BitVec 3
  qos   : BitVec 4
  user  : BitVec 1
  valid : BitVec 1

-- AXI4 adapter slave address channel (no `qos`/`region`/`user`, `55` bits).
quartz_struct! AxiAdapterAddrChan where
  id    : BitVec 1
  addr  : BitVec 32
  len   : BitVec 8
  size  : BitVec 3
  burst : AxiBurst
  lock  : BitVec 1
  cache : BitVec 4
  prot  : BitVec 3
  valid : BitVec 1

-- AXI4 CPU master address output (valid-first, no `region`/`user`, `59` bits, used by IBus/DBus).
quartz_struct! AxiMasterAddrOut where
  valid : BitVec 1
  id    : BitVec 1
  addr  : BitVec 32
  len   : BitVec 8
  size  : BitVec 3
  burst : AxiBurst
  lock  : BitVec 1
  cache : BitVec 4
  prot  : BitVec 3
  qos   : BitVec 4

-- AXI4 write-data payload (`37` bits, shared across DBus, Crossbar, and Register Slices).
quartz_struct! AxiWPayload where
  data : BitVec 32
  strb : BitVec 4
  last : BitVec 1

-- AXI4 write-data channel with sideband `user` and `valid` (`39` bits).
quartz_struct! AxiWChan where
  payload : AxiWPayload
  user    : BitVec 1
  valid   : BitVec 1

-- AXI4 adapter write-data channel (no `user`, `38` bits).
quartz_struct! AxiAdapterWChan where
  data  : BitVec 32
  strb  : BitVec 4
  last  : BitVec 1
  valid : BitVec 1

-- AXI4 write-response (`B`) channel (`5` bits).
quartz_struct! AxiBChan where
  id    : BitVec 1
  resp  : AxiResp
  user  : BitVec 1
  valid : BitVec 1

-- AXI4 read-data (`R`) channel (`38` bits).
quartz_struct! AxiRChan where
  id    : BitVec 1
  data  : BitVec 32
  resp  : AxiResp
  last  : BitVec 1
  user  : BitVec 1
  valid : BitVec 1

-- AXI4 read-data (`R`) channel without `user` (`37` bits, adapter slave R port).
quartz_struct! AxiRNoUserChan where
  rid    : BitVec 1
  rdata  : BitVec 32
  rresp  : AxiResp
  rlast  : BitVec 1
  rvalid : BitVec 1

-- AXI4 write-slave response & ready bundle (`6` bits, adapter slave W/B port).
quartz_struct! AxiWrSlaveOut where
  awready : BitVec 1
  wready  : BitVec 1
  bid     : BitVec 1
  bresp   : AxiResp
  bvalid  : BitVec 1

/-! ## 3. Canonical AXI4-Lite Channel Bundles (`quartz_struct!`) -/

-- AXI4-Lite address channel (`AW`/`AR`, `36` bits).
quartz_struct! AxiLiteAddr where
  addr  : BitVec 32
  prot  : BitVec 3
  valid : BitVec 1

-- AXI4-Lite write-data channel (`W`, `37` bits).
quartz_struct! AxiLiteW where
  data  : BitVec 32
  strb  : BitVec 4
  valid : BitVec 1

-- AXI4-Lite write-response channel (`B`, `3` bits).
quartz_struct! AxiLiteB where
  resp  : AxiResp
  valid : BitVec 1

-- AXI4-Lite read-data channel (`R`, `35` bits).
quartz_struct! AxiLiteR where
  data  : BitVec 32
  resp  : AxiResp
  valid : BitVec 1

-- Complete AXI4-Lite master-to-slave request bundle (`AW`, `W`, `B.ready`, `AR`, `R.ready`, `111`
-- bits).
quartz_struct! AxiLiteReq where
  aw     : AxiLiteAddr
  w      : AxiLiteW
  bready : BitVec 1
  ar     : AxiLiteAddr
  rready : BitVec 1

-- Complete AXI4-Lite slave-to-master response bundle (`AW.ready`, `W.ready`, `B`, `AR.ready`, `R`,
-- `41` bits).
quartz_struct! AxiLiteRsp where
  awready : BitVec 1
  wready  : BitVec 1
  b       : AxiLiteB
  arready : BitVec 1
  r       : AxiLiteR

/-! ## 4. Array-Indexed Multi-Master & Thread-Tracker Bundles (`QVec`) -/

-- Crossbar per-thread ID→master tracking slot (`8` bits).
quartz_struct! AxiThreadSlot where
  id    : BitVec 1
  m     : AxiAperture
  count : BitVec 5

-- Crossbar 2-thread tracker state (`21` bits = `5` + `2 × 8`, `.array`-indexed).
quartz_struct! AxiThreadTrack2 where
  transCount : BitVec 5
  threads    : QVec AxiThreadSlot 2

-- Per-master write-side return signals into the 1→3 crossbar (`7` bits).
quartz_struct! AxiMasterWrIn where
  awready : BitVec 1
  wready  : BitVec 1
  bid     : BitVec 1
  bresp   : AxiResp
  buser   : BitVec 1
  bvalid  : BitVec 1

-- Per-master read-side return signals into the 1→3 crossbar (`39` bits).
quartz_struct! AxiMasterRdIn where
  arready : BitVec 1
  rid     : BitVec 1
  rdata   : BitVec 32
  rresp   : AxiResp
  rlast   : BitVec 1
  ruser   : BitVec 1
  rvalid  : BitVec 1

-- 3-master crossbar address output array (`3 × 64 = 192` bits).
quartz_struct! AxiMasterAddrArray3 where
  ports : QVec AxiAddrChan 3

-- 3-master crossbar write-data + B-ready output array (`3 × 39 + 3 = 120` bits).
quartz_struct! AxiMasterWArray3 where
  w      : QVec AxiWChan 3
  bready : QVec (BitVec 1) 3

-- 3-master crossbar write-return array (`3 × 7 = 21` bits).
quartz_struct! AxiMasterWrInArray3 where
  ports : QVec AxiMasterWrIn 3

-- 3-master crossbar read-return array (`3 × 39 = 117` bits).
quartz_struct! AxiMasterRdInArray3 where
  ports : QVec AxiMasterRdIn 3

end

@[expose] public section

/-! ## 5. Architectural-Encoding Predicates (`isArch`) -/

/-- All 4 AXI response codes are architectural. -/
def AxiResp.isArch : AxiResp → Prop
  | _ => True

/-- `AxiBurst` architectural encodings (`fixed`, `incr`, `wrap`; `reserved3` is excluded). -/
def AxiBurst.isArch : AxiBurst → Prop
  | .reserved3 => False
  | _          => True

/-- All 4 crossbar aperture targets (`m0`, `m1`, `m2`, `decerr`) are architectural. -/
def AxiAperture.isArch : AxiAperture → Prop
  | _ => True

/-- Both `AdapterRdFsm` states (`idle`, `burst`) are architectural. -/
def AdapterRdFsm.isArch : AdapterRdFsm → Prop
  | _ => True

/-- `AdapterWrFsm` reachable architectural states (`idle`, `data`, `resp`; `reserved2` excluded). -/
def AdapterWrFsm.isArch : AdapterWrFsm → Prop
  | .reserved2 => False
  | _          => True

/-- `CsrBridgeFsm` reachable architectural states (`idle`, `readRsp`, `writeRsp`; `reserved3`
  excluded). -/
def CsrBridgeFsm.isArch : CsrBridgeFsm → Prop
  | .reserved3 => False
  | _          => True

/-! ## 6. Schema Well-Formedness, Padding-Freedom & Bitwidth Theorems (`<= std3`) -/

theorem axiTypes_enums_wf_noPadding :
    (AxiResp.qtype.wf = true ∧ AxiResp.qtype.hasNoPadding = true) ∧
    (AxiBurst.qtype.wf = true ∧ AxiBurst.qtype.hasNoPadding = true) ∧
    (AxiAperture.qtype.wf = true ∧ AxiAperture.qtype.hasNoPadding = true) ∧
    (AdapterRdFsm.qtype.wf = true ∧ AdapterRdFsm.qtype.hasNoPadding = true) ∧
    (AdapterWrFsm.qtype.wf = true ∧ AdapterWrFsm.qtype.hasNoPadding = true) ∧
    (CsrBridgeFsm.qtype.wf = true ∧ CsrBridgeFsm.qtype.hasNoPadding = true) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem axiTypes_channels_wf_noPadding :
    (AxiAddrPayload.qtype.wf = true ∧ AxiAddrPayload.qtype.hasNoPadding = true) ∧
    (AxiAddrChan.qtype.wf = true ∧ AxiAddrChan.qtype.hasNoPadding = true) ∧
    (AxiSlaveAddrChan.qtype.wf = true ∧ AxiSlaveAddrChan.qtype.hasNoPadding = true) ∧
    (AxiAdapterAddrChan.qtype.wf = true ∧ AxiAdapterAddrChan.qtype.hasNoPadding = true) ∧
    (AxiMasterAddrOut.qtype.wf = true ∧ AxiMasterAddrOut.qtype.hasNoPadding = true) ∧
    (AxiWPayload.qtype.wf = true ∧ AxiWPayload.qtype.hasNoPadding = true) ∧
    (AxiWChan.qtype.wf = true ∧ AxiWChan.qtype.hasNoPadding = true) ∧
    (AxiAdapterWChan.qtype.wf = true ∧ AxiAdapterWChan.qtype.hasNoPadding = true) ∧
    (AxiBChan.qtype.wf = true ∧ AxiBChan.qtype.hasNoPadding = true) ∧
    (AxiRChan.qtype.wf = true ∧ AxiRChan.qtype.hasNoPadding = true) ∧
    (AxiRNoUserChan.qtype.wf = true ∧ AxiRNoUserChan.qtype.hasNoPadding = true) ∧
    (AxiWrSlaveOut.qtype.wf = true ∧ AxiWrSlaveOut.qtype.hasNoPadding = true) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
   ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem axiTypes_lite_and_arrays_wf_noPadding :
    (AxiLiteAddr.qtype.wf = true ∧ AxiLiteAddr.qtype.hasNoPadding = true) ∧
    (AxiLiteW.qtype.wf = true ∧ AxiLiteW.qtype.hasNoPadding = true) ∧
    (AxiLiteB.qtype.wf = true ∧ AxiLiteB.qtype.hasNoPadding = true) ∧
    (AxiLiteR.qtype.wf = true ∧ AxiLiteR.qtype.hasNoPadding = true) ∧
    (AxiLiteReq.qtype.wf = true ∧ AxiLiteReq.qtype.hasNoPadding = true) ∧
    (AxiLiteRsp.qtype.wf = true ∧ AxiLiteRsp.qtype.hasNoPadding = true) ∧
    (AxiThreadSlot.qtype.wf = true ∧ AxiThreadSlot.qtype.hasNoPadding = true) ∧
    (AxiThreadTrack2.qtype.wf = true ∧ AxiThreadTrack2.qtype.hasNoPadding = true) ∧
    (AxiMasterWrIn.qtype.wf = true ∧ AxiMasterWrIn.qtype.hasNoPadding = true) ∧
    (AxiMasterRdIn.qtype.wf = true ∧ AxiMasterRdIn.qtype.hasNoPadding = true) ∧
    (AxiMasterAddrArray3.qtype.wf = true ∧ AxiMasterAddrArray3.qtype.hasNoPadding = true) ∧
    (AxiMasterWArray3.qtype.wf = true ∧ AxiMasterWArray3.qtype.hasNoPadding = true) ∧
    (AxiMasterWrInArray3.qtype.wf = true ∧ AxiMasterWrInArray3.qtype.hasNoPadding = true) ∧
    (AxiMasterRdInArray3.qtype.wf = true ∧ AxiMasterRdInArray3.qtype.hasNoPadding = true) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
   ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem axiTypes_bitwidths :
    AxiAddrPayload.qtype.size = 62 ∧ AxiAddrChan.qtype.size = 64 ∧
    AxiSlaveAddrChan.qtype.size = 60 ∧ AxiAdapterAddrChan.qtype.size = 55 ∧
    AxiMasterAddrOut.qtype.size = 59 ∧ AxiWPayload.qtype.size = 37 ∧
    AxiWChan.qtype.size = 39 ∧ AxiBChan.qtype.size = 5 ∧ AxiRChan.qtype.size = 38 ∧
    AxiLiteReq.qtype.size = 111 ∧ AxiLiteRsp.qtype.size = 41 ∧
    AxiThreadTrack2.qtype.size = 21 ∧ AxiMasterAddrArray3.qtype.size = 192 ∧
    AxiMasterWArray3.qtype.size = 120 ∧ AxiMasterWrInArray3.qtype.size = 21 ∧
    AxiMasterRdInArray3.qtype.size = 117 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes
