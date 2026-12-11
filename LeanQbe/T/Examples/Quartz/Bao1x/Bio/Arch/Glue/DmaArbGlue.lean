/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x BIO DMA Ownership Arbitration & Adapter Mux Glue
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.DmaArbGlue`)

Models the DMA ownership FSM and `picorv32_axi_adapter` input muxing in
`bio_bdma.sv:1076-1138, 1175-1182` under the silicon configuration (`REGISTER_RAM` defined,
`PIPELINE_AXI_WR` undefined), clocked in `aclk` with **synchronous active-low `reset_n`**
(**`3` FF** exact):

- `dma_owner` (`2` FF, sync active-low reset → `2'h0`): currently owning core (`0..3`).
- `dma_active` (`1` FF, sync active-low reset → `1'b0`): whether an external DMA transaction
  is currently in flight.

Arbitration semantics (`bio_bdma.sv:1107-1129`, `REGISTER_RAM` defined):
- On `!reset_n`: `dma_owner <= 0`, `dma_active <= 0`.
- When `dma_active == 0`: fixed priority Core 0 > Core 1 > Core 2 > Core 3 on
  `req[j] = mem_valid[j] && !mem_ready[j] && ext_addr[j]`; if none requests, holds
  `(dma_owner, 0)`.
- When `dma_active == 1`: holds `(dma_owner, 1)` until `dma_ready == 1`, at which point
  `dma_owner <= 0` and `dma_active <= 0`.

Adapter mux outputs (`bio_bdma.sv:1176-1181`, `PIPELINE_AXI_WR` undefined):
- `adapter_mem_valid = mem_valid[dma_owner] && dma_active`
- `adapter_mem_{instr,addr,wdata,wstrb} = mem_{instr,addr,wdata,wstrb}[dma_owner]`.

Provenance: mirrors `github.com/baochip/baochip-1x` @ `86d5293` (`tapeout-a1`, CERN-OHL-W-2.0).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.DmaArbGlue

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch

public section

/-! ## 1. Hardware Struct Schemas (`3` FF, `aclk`, sync active-low `reset_n`) -/

-- State of `DmaArbGlue` (`3` FF exact: `dma_owner` 2b + `dma_active` 1b, sync active-low reset).
quartz_struct! DmaArbState where
  dma_owner  : BitVec 2
  dma_active : BitVec 1

-- Input bundle of `DmaArbGlue` (4 cores' memory requests + `ext_addr` + `dma_ready`).
quartz_struct! DmaArbIn where
  reset_n   : BitVec 1
  mem_valid : BitVec 4
  mem_ready : BitVec 4
  ext_addr  : BitVec 4
  mem_instr : BitVec 4
  mem_addr  : QVec (BitVec 32) 4
  mem_wdata : QVec (BitVec 32) 4
  mem_wstrb : QVec (BitVec 4) 4
  dma_ready : BitVec 1

-- Output bundle of `DmaArbGlue` (`dma_owner`/`dma_active` + `prv_axil` adapter inputs).
quartz_struct! DmaArbOut where
  dma_owner         : BitVec 2
  dma_active        : BitVec 1
  adapter_mem_valid : BitVec 1
  adapter_mem_instr : BitVec 1
  adapter_mem_addr  : BitVec 32
  adapter_mem_wdata : BitVec 32
  adapter_mem_wstrb : BitVec 4

/-! ## 2. `aclk` Step Function & `QSeqModule` -/

/-- `aclk` step for `DmaArbGlue` (`3` FF, synchronous active-low `reset_n`). -/
@[expose] def stepDmaArbGlue {var fn}
    (st : QExpr var fn DmaArbState.qtype) (inp : QExpr var fn DmaArbIn.qtype) :
    QEExpr var fn (.pair DmaArbState.qtype DmaArbOut.qtype) :=
  (quartz|
    let st := $st; let inp := $inp
    let req0 := inp.mem_valid[0] && !inp.mem_ready[0] && inp.ext_addr[0]
    let req1 := inp.mem_valid[1] && !inp.mem_ready[1] && inp.ext_addr[1]
    let req2 := inp.mem_valid[2] && !inp.mem_ready[2] && inp.ext_addr[2]
    let req3 := inp.mem_valid[3] && !inp.mem_ready[3] && inp.ext_addr[3]
    let anyReq := req0 || req1 || req2 || req3
    let winOwner :=
      if req0 then 0#2
      else if req1 then 1#2
      else if req2 then 2#2
      else if req3 then 3#2
      else st.dma_owner
    let ownerNext :=
      if !inp.reset_n then 0#2
      else if !st.dma_active then winOwner
      else if inp.dma_ready then 0#2
      else st.dma_owner
    let activeNext :=
      if !inp.reset_n then 0#1
      else if !st.dma_active then anyReq
      else if inp.dma_ready then 0#1
      else st.dma_active
    let selValid := $(qMux4 (quartz| st.dma_owner)
      (quartz| inp.mem_valid[0]) (quartz| inp.mem_valid[1])
      (quartz| inp.mem_valid[2]) (quartz| inp.mem_valid[3]))
    let selInstr := $(qMux4 (quartz| st.dma_owner)
      (quartz| inp.mem_instr[0]) (quartz| inp.mem_instr[1])
      (quartz| inp.mem_instr[2]) (quartz| inp.mem_instr[3]))
    let selAddr := $(qMux4 (quartz| st.dma_owner)
      (quartz| inp.mem_addr[0]) (quartz| inp.mem_addr[1])
      (quartz| inp.mem_addr[2]) (quartz| inp.mem_addr[3]))
    let selWdata := $(qMux4 (quartz| st.dma_owner)
      (quartz| inp.mem_wdata[0]) (quartz| inp.mem_wdata[1])
      (quartz| inp.mem_wdata[2]) (quartz| inp.mem_wdata[3]))
    let selWstrb := $(qMux4 (quartz| st.dma_owner)
      (quartz| inp.mem_wstrb[0]) (quartz| inp.mem_wstrb[1])
      (quartz| inp.mem_wstrb[2]) (quartz| inp.mem_wstrb[3]))
    let st' : DmaArbState := { dma_owner := ownerNext, dma_active := activeNext }
    let out : DmaArbOut := {
      dma_owner         := st.dma_owner,
      dma_active        := st.dma_active,
      adapter_mem_valid := selValid && st.dma_active,
      adapter_mem_instr := selInstr,
      adapter_mem_addr  := selAddr,
      adapter_mem_wdata := selWdata,
      adapter_mem_wstrb := selWstrb
    }
    (st', out))

/-- Tier-3 `QFns` kernel for `DmaArbGlue` (`3` FF). -/
@[expose] def dmaArbStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair DmaArbState.qtype DmaArbIn.qtype)
      (.pair DmaArbState.qtype DmaArbOut.qtype) :=
  (quartz|
    fn step_dma_arb_glue (arg : .pair DmaArbState.qtype DmaArbIn.qtype) :
        .pair DmaArbState.qtype DmaArbOut.qtype :=
      $(stepDmaArbGlue (quartz| arg.1) (quartz| arg.2)))

/-- `QSeqModule` for `DmaArbGlue` (`3` FF, `aclk`, synchronous active-low `reset_n`). -/
@[expose] def qDmaArbGlue : QSeqModule DmaArbIn.qtype DmaArbState.qtype DmaArbOut.qtype :=
  mkSeq "bio_dma_arb_glue" (dmaArbStepFn _ _)

/-! ## 3. One-Hot Ownership Indicator & State-Size / Well-Formedness (`<= std3`) -/

/-- Whether core `j` currently owns the external DMA path (`dma_active == 1 ∧ dma_owner == j`). -/
@[expose] def ownsDma (st : DmaArbState) (j : BitVec 2) : Bool :=
  st.dma_active == 1#1 && st.dma_owner == j

theorem dmaArbGlue_layout_checks :
    DmaArbState.qtype.size = 3 ∧ DmaArbState.qtype.hasNoPadding = true := by
  decide

theorem qDmaArbGlue_wf : qDmaArbGlue.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.DmaArbGlue
