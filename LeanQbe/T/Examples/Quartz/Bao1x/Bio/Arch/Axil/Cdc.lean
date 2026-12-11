/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcWr
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcRd
meta import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x BIO AXI4-Lite Clock-Domain Crossing Wrapper (`axil_cdc`)

Silicon-configuration Quartz model of `$BIO_EXT/lib/axil_cdc.v`
(`DATA_WIDTH = 32`, `ADDR_WIDTH = 32`, `STRB_WIDTH = 4`), instantiated twice in `bio_bdma`:
- `mem_cdc` (`aclk` → `hclk`, `s_rst = m_rst = ~reset_n`, `clkmode = clocking_mode`): `330` FF.
- `peri_cdc` (`aclk` → `hclk`, `s_rst = m_rst = ~reset_n`, `clkmode = clocking_mode`; RTL port
  `.m_clk(dmaclk)` is tied to `hclk` in the silicon netlist): `330` FF.

### State Accounting (`330` FF = `170` `axil_cdc_wr_inst` + `160` `axil_cdc_rd_inst`)
- `s_clk` domain: `85` (wr) + `80` (rd) = `165` FF (`153` async-clear on `s_rst` + `12` no-reset).
- `m_clk` domain: `85` (wr) + `80` (rd) = `165` FF (`152` async-clear + `1` async-set
  `rd.m_axil_rvalid_reg` on `m_rst` + `12` no-reset).
- Total: `330` FF (`hasNoPadding = true`, `wf = true`), matching `ff_inventory.txt` 1:1.

Write and read channels share `ticks`, `clkmode`, `s_rst`, and `m_rst`, and are otherwise
completely decoupled.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcWr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcRd

public section

/-! ## 1. Per-Domain I/O and Combined State Schemas (`quartz_struct!`) -/

-- Independent two-clock tick enables for `axil_cdc`.
quartz_struct! AxilCdcTicks where
  tick_s_clk : BitVec 1
  tick_m_clk : BitVec 1

-- Slave-domain (`s_clk`) inputs to `axil_cdc`.
quartz_struct! AxilCdcSIn where
  s_rst    : BitVec 1
  s_aw     : AxilAwCh
  s_w      : AxilWCh
  s_bready : BitVec 1
  s_ar     : AxilArCh
  s_rready : BitVec 1

-- Slave-domain (`s_clk`) outputs from `axil_cdc`.
quartz_struct! AxilCdcSOut where
  s_awready : BitVec 1
  s_wready  : BitVec 1
  s_b       : AxilBCh
  s_arready : BitVec 1
  s_r       : AxilRCh

-- Master-domain (`m_clk`) inputs to `axil_cdc`.
quartz_struct! AxilCdcMIn where
  m_rst     : BitVec 1
  m_awready : BitVec 1
  m_wready  : BitVec 1
  m_b       : AxilBCh
  m_arready : BitVec 1
  m_r       : AxilRCh

-- Master-domain (`m_clk`) outputs from `axil_cdc`.
quartz_struct! AxilCdcMOut where
  m_aw     : AxilAwCh
  m_w      : AxilWCh
  m_bready : BitVec 1
  m_ar     : AxilArCh
  m_rready : BitVec 1

-- Combined input bundle for `qAxilCdc`.
quartz_struct! AxilCdcIn where
  ticks   : AxilCdcTicks
  clkmode : BitVec 2
  s       : AxilCdcSIn
  m       : AxilCdcMIn

-- Combined output bundle for `qAxilCdc`.
quartz_struct! AxilCdcOut where
  s : AxilCdcSOut
  m : AxilCdcMOut

-- Combined `axil_cdc` state: `330` FF (`170` wr + `160` rd = `165` `s_clk` + `165` `m_clk`).
quartz_struct! AxilCdcState where
  wr : AxilCdcWrState
  rd : AxilCdcRdState

/-! ## 2. Exact State-Size & Padding-Freedom Lemmas -/

theorem axilCdcState_size : AxilCdcState.qtype.size = 330 := rfl

theorem axilCdc_exact_330_flops :
    AxilCdcWrState.qtype.size = 170 ∧
    AxilCdcRdState.qtype.size = 160 ∧
    AxilCdcWrSDomState.qtype.size + AxilCdcRdSDomState.qtype.size = 165 ∧
    AxilCdcWrMDomState.qtype.size + AxilCdcRdMDomState.qtype.size = 165 ∧
    AxilCdcState.qtype.size = 330 ∧
    AxilCdcState.qtype.wf = true ∧ AxilCdcState.qtype.hasNoPadding = true ∧
    AxilCdcIn.qtype.wf = true ∧ AxilCdcIn.qtype.hasNoPadding = true ∧
    AxilCdcOut.qtype.wf = true ∧ AxilCdcOut.qtype.hasNoPadding = true := by
  decide

/-! ## 3. Pure Moore Outputs, Sequential Module `qAxilCdc` & `.Wf` (`<= std3`) -/

/-- Pure Moore output bundle of `axil_cdc`. -/
@[expose] def axilCdcMooreOut {var fn}
    (st : QExpr var fn AxilCdcState.qtype) : QEExpr var fn AxilCdcOut.qtype :=
  (quartz|
    let st := $st
    let wrOut := $(axilCdcWrMooreOut (quartz| st.wr))
    let rdOut := $(axilCdcRdMooreOut (quartz| st.rd))
    { s := { s_awready := wrOut.s.s_awready,
             s_wready  := wrOut.s.s_wready,
             s_b       := wrOut.s.s_b,
             s_arready := rdOut.s.s_arready,
             s_r       := rdOut.s.s_r },
      m := { m_aw     := wrOut.m.m_aw,
             m_w      := wrOut.m.m_w,
             m_bready := wrOut.m.m_bready,
             m_ar     := rdOut.m.m_ar,
             m_rready := rdOut.m.m_rready } })

/-- Step function for `axil_cdc` composing `qAxilCdcWr` and `qAxilCdcRd` via `use`. -/
@[expose] def axilCdcStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair AxilCdcState.qtype AxilCdcIn.qtype)
                (.pair AxilCdcState.qtype AxilCdcOut.qtype) :=
  (quartz|
    use wrFn := qAxilCdcWr
    use rdFn := qAxilCdcRd
    fn step_axil_cdc (arg : .pair AxilCdcState.qtype AxilCdcIn.qtype) :
        .pair AxilCdcState.qtype AxilCdcOut.qtype :=
      let (st, inp) := arg
      let wrIn : AxilCdcWrIn := {
        ticks   := { tick_s_clk := inp.ticks.tick_s_clk, tick_m_clk := inp.ticks.tick_m_clk },
        clkmode := inp.clkmode,
        s       := { s_rst := inp.s.s_rst, s_aw := inp.s.s_aw, s_w := inp.s.s_w,
                     s_bready := inp.s.s_bready },
        m       := { m_rst := inp.m.m_rst, m_awready := inp.m.m_awready,
                     m_wready := inp.m.m_wready, m_b := inp.m.m_b }
      }
      let rdIn : AxilCdcRdIn := {
        ticks   := { tick_s_clk := inp.ticks.tick_s_clk, tick_m_clk := inp.ticks.tick_m_clk },
        clkmode := inp.clkmode,
        s       := { s_rst := inp.s.s_rst, s_ar := inp.s.s_ar, s_rready := inp.s.s_rready },
        m       := { m_rst := inp.m.m_rst, m_arready := inp.m.m_arready, m_r := inp.m.m_r }
      }
      let (wrNext, wrOut) := wrFn((st.wr, wrIn))
      let (rdNext, rdOut) := rdFn((st.rd, rdIn))
      let out : AxilCdcOut := {
        s := { s_awready := wrOut.s.s_awready,
               s_wready  := wrOut.s.s_wready,
               s_b       := wrOut.s.s_b,
               s_arready := rdOut.s.s_arready,
               s_r       := rdOut.s.s_r },
        m := { m_aw     := wrOut.m.m_aw,
               m_w      := wrOut.m.m_w,
               m_bready := wrOut.m.m_bready,
               m_ar     := rdOut.m.m_ar,
               m_rready := rdOut.m.m_rready }
      }
      ({ wr := wrNext, rd := rdNext : AxilCdcState }, out))

/-- Canonical Quartz sequential module for `axil_cdc` (`330` FF). -/
@[expose] def qAxilCdc :
    QSeqModule AxilCdcIn.qtype AxilCdcState.qtype AxilCdcOut.qtype :=
  mkSeq "axil_cdc" (fun {var fn} => axilCdcStepFn var fn)

/-- Pure Moore output combinational module for `axil_cdc`. -/
@[expose] def qAxilCdcOut : QCombModule AxilCdcState.qtype AxilCdcOut.qtype :=
  mkCombE "axil_cdc_out" fun st => axilCdcMooreOut (.var st)

/-- Modular well-formedness certificate for `axilCdcStepFn` (`<= std3`). -/
theorem axilCdcStepFn_wf : QFns.Wf axilCdcStepFn := by
  intro var1 var2 fn1 fn2
  dsimp only [axilCdcStepFn]
  refine FastWf.QFnsRel.bindClosed qAxilCdcWr_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qAxilCdcRd_wf.1 fun _ _ => ?_
  fast_quartz_wf

/-- Well-formedness certificate for `qAxilCdc` (`<= std3`). -/
theorem qAxilCdc_wf : qAxilCdc.Wf :=
  ⟨axilCdcStepFn_wf, QSeqModule.wf_bads_nil⟩

/-- Well-formedness certificate for `qAxilCdcOut` (`<= std3`). -/
theorem qAxilCdcOut_wf : qAxilCdcOut.Wf := by
  intro var1 var2 fn1 fn2
  dsimp only [qAxilCdcOut, mkCombE]
  fast_quartz_wf

/-- Single-domain `s_clk` step helper (`tick_s_clk = 1`, `tick_m_clk = 0`). -/
@[expose] def stepAxilCdcSClk (st : AxilCdcState.qtype.interp)
    (clkmode : BitVec 2) (sIn : AxilCdcSIn.qtype.interp) (mIn : AxilCdcMIn.qtype.interp) :
    AxilCdcState.qtype.interp × AxilCdcOut.qtype.interp :=
  qAxilCdc.stepFn st ((1#1, 0#1, ()), clkmode, sIn, mIn, ())

/-- Single-domain `m_clk` step helper (`tick_s_clk = 0`, `tick_m_clk = 1`). -/
@[expose] def stepAxilCdcMClk (st : AxilCdcState.qtype.interp)
    (clkmode : BitVec 2) (sIn : AxilCdcSIn.qtype.interp) (mIn : AxilCdcMIn.qtype.interp) :
    AxilCdcState.qtype.interp × AxilCdcOut.qtype.interp :=
  qAxilCdc.stepFn st ((0#1, 1#1, ()), clkmode, sIn, mIn, ())

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
