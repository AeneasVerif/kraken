/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.DbWf
public import LeanQbe.T.Examples.Quartz.Backend.ModularFlatten
public import LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001
public import LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001Icg
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.RvcDecomp
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Periphs
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Wfe
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SpecV3
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.MulUnit
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.CoreV3
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.CoreV3Refinement
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.QspiV3
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# `TV0Bio v3` (`tt_um_leanqbe_tv0bio`) Complete Verified Top-Level SoC
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SocV3`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings, `#assert_std3` on every public theorem) top-level
synthesizable Tiny Tapeout 26-pin SoC composing ALL 7 formally verified Quartz blocks via
`bindQFns` (**`1,301` FFs** total, zero padding, contiguous Always-On + Clock-Gated banks):
1. `qRvcDecomp` (`0` FFs): combinational RV32EC `16 -> 32` expander (pre-expanded in parallel!)
2. `qTv0CoreV3` (`541` FFs): `RV32EMC + Zbb + BIO-Light` core (`x20..x25` single-cycle GPIO/qwait)
3. `qMulUnit` (`106` FFs): 32-cycle constant-time `MUL`/`MULH`/`MULHSU`/`MULHU`
4. `qQspiV3` (`92` FFs): 4-bit Quad-SPI (`0xEB`/`0x38`) + glitch-free split `flashActQ`/`psramActQ`
5. `qUart` (`70` FFs): 8N1 UART TX/RX with 16-bit baud divider & 2-FF RX synchronizer
6. `qTimerWdt` (`77` FFs, **Always-On**): 32-bit cycle counter + sticky-locked windowed WDT + PWM
7. `qWfeCtrl` (`71` FFs, **Always-On**): WFE timer + pin-edge + WDT + fault 1-ICG clock gater
- Plus SoC fetch/execute/MMIO/16B I-loop buffer + 1-entry Pre-Decoded **Loop Target Buffer (LTB)**
  (`290 + 54 = 344` FFs) enabling **exact `1.00` CPI** on tight compressed loops (ZERO `qRvcDecomp`
  on the execute critical path!).

## Contiguous Dual-Bank Partition (`1,301` FFs, Zero Split-Bank Overhead)
- **Always-On Bank (`148` FFs, bits `[1300:1153]`, clocked on `posedge clk`):** `wfe` (`71`) +
  `timer` (`77`).
- **Clock-Gated Bank (`1,153` FFs = `88.6%`, bits `[1152:0]`, clocked on `posedge gclk`):**
  `core` (`541`) + `mul` (`106`) + `qspi` (`92`) + `uart` (`70`) + SoC/IBuf/LTB (`344`).
- Single-clock Quartz stutter (`if wfeOut.clkEn then rawN else st.field`) matches
  `Emit.Verilog2001Icg` (`sg13g2_lgcp_1` / `gf180mcu_fd_sc_mcu7t5v0__icgtp_2`) bit-for-bit!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SocV3

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001
open LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001Icg
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.RvcDecomp
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Periphs
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Wfe
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Soc
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SpecV3
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.MulUnit
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.CoreV3
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.CoreV3Refinement
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.QspiV3

public section

-- Internal 25-bit output bundle: bit `[24]` = internal `clk_en` driving `u_icg_main`,
-- bits `[23:0]` = exact 24 Tiny Tapeout output pins (`uo_out`, `uio_out`, `uio_oe`).
quartz_struct! Tv0V3SocOut where
  clk_en  : BitVec 1
  uo_out  : BitVec 8
  uio_out : BitVec 8
  uio_oe  : BitVec 8

end

@[expose] public section

/-! ## 1. Complete `TV0Bio v3` Dual-Bank Flip-Flop State Schema (`1,301` FFs, Zero Padding) -/

/-- Full sequential state `QType` of `TV0Bio v3` (`1,301` FFs, zero padding):
- High `148` bits `[1300:1153]` = Always-On bank (`wfe` `71` + `timer` `77`, clocked on `clk`)
- Low `1,153` bits `[1152:0]` = Clock-Gated bank (clocked on `gclk` behind 1 ICG `u_icg_main`). -/
def tv0V3SocStateTy : QType :=
  .struct "Tv0V3SocState"
    [ -- Always-On Bank (`148` FFs, bits `[1300:1153]`, clocked on `posedge clk`)
      ("wfe",         WfeState.qtype)       --  71 FFs
    , ("timer",       TimerWdtState.qtype)  --  77 FFs
      -- Clock-Gated Bank (`1,153` FFs, bits `[1152:0]`, clocked on `posedge gclk`)
    , ("core",        tv0CoreStateTy)       -- 541 FFs
    , ("mul",         MulState.qtype)       -- 106 FFs
    , ("qspi",        QspiV3State.qtype)    --  92 FFs
    , ("uart",        UartState.qtype)      --  70 FFs
    , ("fsm",         .bits 3)              --   3 FFs
    , ("irLo",        .bits 16)             --  16 FFs
    , ("irHi",        .bits 16)             --  16 FFs
    , ("irIsComp",    .bool)                --   1 FF
    , ("irValid",     .bool)                --   1 FF
    , ("dataIsLoad",  .bool)                --   1 FF
    , ("dataIsFlash", .bool)                --   1 FF
    , ("dataSize",    .bits 2)              --   2 FFs
    , ("dataAddr",    .bits 24)             --  24 FFs
    , ("dataWdata",   .bits 32)             --  32 FFs
    , ("mmioWe",      .bool)                --   1 FF
    , ("uartBaud",    .bits 16)             --  16 FFs
    , ("pwmEn",       .bool)                --   1 FF
    , ("pwmPeriod",   .bits 8)              --   8 FFs
    , ("pwmDuty",     .bits 8)              --   8 FFs
    , ("pwmDead",     .bits 3)              --   3 FFs
    , ("ibTag",       .bits 20)             --  20 FFs
    , ("ibValid",     .bits 8)              --   8 FFs
    , ("ib0",         .bits 16)             --  16 FFs
    , ("ib1",         .bits 16)             --  16 FFs
    , ("ib2",         .bits 16)             --  16 FFs
    , ("ib3",         .bits 16)             --  16 FFs
    , ("ib4",         .bits 16)             --  16 FFs
    , ("ib5",         .bits 16)             --  16 FFs
    , ("ib6",         .bits 16)             --  16 FFs
    , ("ib7",         .bits 16)             --  16 FFs
    , ("ltbValid",    .bool)                --   1 FF
    , ("ltbPcHi",     .bits 23)             --  23 FFs
    , ("ltbIrHi30",   .bits 30)             --  30 FFs
    ]

/-- Project the 24 physical Tiny Tapeout output pins `{uo_out, uio_out, uio_oe}` from
`Tv0V3SocOut` (dropping the internal bit `[24]` `clk_en`). -/
def Tv0V3SocOut.toPins (o : Tv0V3SocOut) : Tv0SocOut where
  uo_out  := o.uo_out
  uio_out := o.uio_out
  uio_oe  := o.uio_oe

/-- Pack the 24 physical Tiny Tapeout output pins from raw `Tv0V3SocOut.qtype.interp`. -/
def tv0V3PinPack (o : Tv0V3SocOut.qtype.interp) : BitVec Tv0SocOut.qtype.size :=
  Tv0SocOut.qtype.pack (Tv0V3SocOut.ofQ o).toPins.toQ

-- Named tuple projections into `tv0V3SocStateTy.interp` for readable proofs.
abbrev tv0V3WfeSt    (st : tv0V3SocStateTy.interp) : WfeState.qtype.interp      := st.1
abbrev tv0V3TimerSt  (st : tv0V3SocStateTy.interp) : TimerWdtState.qtype.interp := st.2.1
abbrev tv0V3CoreSt   (st : tv0V3SocStateTy.interp) : tv0CoreStateTy.interp      := st.2.2.1
abbrev tv0V3MulSt    (st : tv0V3SocStateTy.interp) : MulState.qtype.interp      := st.2.2.2.1
abbrev tv0V3QspiSt   (st : tv0V3SocStateTy.interp) : QspiV3State.qtype.interp   := st.2.2.2.2.1
abbrev tv0V3CoreHalt (st : tv0V3SocStateTy.interp) : BitVec 1                   := st.2.2.1.2.2.1

/-- Exact `1,301`-FF zero-padding layout & contiguous AON/Gated bank audit (`<= std3`). -/
theorem tv0BioV3_layout :
    tv0V3SocStateTy.size = 1301 ∧
    tv0V3SocStateTy.hasNoPadding = true ∧
    Tv0SocIn.qtype.size = 18 ∧
    Tv0SocIn.qtype.hasNoPadding = true ∧
    Tv0V3SocOut.qtype.size = 25 ∧
    Tv0V3SocOut.qtype.hasNoPadding = true ∧
    structFieldBitRange tv0V3SocStateTy "wfe" = some (1230, 1301) ∧
    structFieldBitRange tv0V3SocStateTy "timer" = some (1153, 1230) ∧
    structFieldBitRange tv0V3SocStateTy "core" = some (612, 1153) ∧
    structFieldBitRange Tv0V3SocOut.qtype "clk_en" = some (24, 25) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. Synthesizable Top-Level `TV0Bio v3` Step Function (`qTv0BioV3SocBody`) -/

/-- Combinational next-state & output step of `TV0Bio v3` (`tt_um_leanqbe_tv0bio`), composing all
7 formally verified child blocks (`rvcFn`, `coreFn`, `mulFn`, `qspiFn`, `uartFn`, `timerFn`,
`wfeFn`) in strictly acyclic order with 1-CPI I-loop overlap, 1-entry pre-decoded LTB, and exact
single-clock Quartz clock-gating stutter on all `1,153` gated FFs. -/
def qTv0BioV3SocBody {var fn}
    (arg : var (.pair tv0V3SocStateTy Tv0SocIn.qtype))
    (rvcFn   : fn (.bits 16) RvcOut.qtype)
    (coreFn  : fn (.pair tv0CoreStateTy Tv0CoreV3In.qtype)
                 (.pair tv0CoreStateTy Tv0CoreV3Out.qtype))
    (mulFn   : fn (.pair MulState.qtype MulIn.qtype) (.pair MulState.qtype MulOut.qtype))
    (qspiFn  : fn (.pair QspiV3State.qtype QspiV3In.qtype)
                 (.pair QspiV3State.qtype QspiV3Out.qtype))
    (uartFn  : fn (.pair UartState.qtype UartIn.qtype) (.pair UartState.qtype UartOut.qtype))
    (timerFn : fn (.pair TimerWdtState.qtype TimerWdtIn.qtype)
                 (.pair TimerWdtState.qtype TimerWdtOut.qtype))
    (wfeFn   : fn (.pair WfeState.qtype WfeIn.qtype) (.pair WfeState.qtype WfeOut.qtype)) :
    QEExpr var fn (.pair tv0V3SocStateTy Tv0V3SocOut.qtype) :=
  (quartz|
    let st  := arg.1
    let inp := arg.2
    let rstN := inp.rst_n
    let run  := rstN && inp.ena
    let corePc : QType.bits 32 := st.core.pcHi ++ 0#1
    let pcPlus2 := corePc + 2#32
    let seqPc := corePc + (if st.irIsComp then 2#32 else 4#32)
    let coreHalted := st.core.halted
    let mainAwake := st.wfe.clkEnQ
    let mulBusy := st.mul.busy
    -- 1. Pure FF instruction word & fast decode (off critical path)
    let instr32 : QType.bits 32 := st.irHi ++ st.irLo
    let instrValid := st.irValid
    let opc := instr32[6:0]
    let f3  := instr32[14:12]
    let f7  := instr32[31:25]
    let isMemOp  := (opc == 3#7) || (opc == 35#7)
    let isMulOpc := (opc == 51#7) && (f7 == 1#7) && (!f3[2])
    -- 2. MMIO decode on state 7 when `!mulBusy` (gated by `mainAwake` so sleep never strobes AON)
    let inMmio := run && mainAwake && (!coreHalted) && (st.fsm == 7#3) && (!mulBusy)
    let mmioOff := st.dataAddr[7:0]
    let doMmioWr := inMmio && st.mmioWe
    let doMmioRd := inMmio && st.dataIsLoad
    let uartTxValid := doMmioWr && (mmioOff == 0x00#8)
    let uartRxRead  := doMmioRd && (mmioOff == 0x04#8)
    let wdtCfgWe    := doMmioWr && (mmioOff == 0x0C#8)
    let wdtPet      := doMmioWr && (mmioOff == 0x10#8)
    let pwmCfgWe    := doMmioWr && (mmioOff == 0x14#8)
    let baudCfgWe   := doMmioWr && (mmioOff == 0x04#8)
    let wfeCtrlWe   := doMmioWr && (mmioOff == 0x1C#8)
    let wfeTargetWe := doMmioWr && (mmioOff == 0x20#8)
    -- 3. Call 8N1 UART peripheral (gated bank)
    let uartIn : UartIn.qtype :=
      { rstN    := rstN
      , baudDiv := st.uartBaud
      , txValid := uartTxValid
      , txData  := st.dataWdata[7:0]
      , rxPin   := inp.ui_in[4]
      , rxRead  := uartRxRead }
    let uartRes  := uartFn(st.uart, uartIn)
    let uartRawN := uartRes.1
    let uartOut  := uartRes.2
    -- 4. Call Always-On 32-bit Cycle Counter / Windowed WDT / Dead-Time Safe PWM peripheral
    let timerIn : TimerWdtIn.qtype :=
      { rstN       := rstN
      , faultIn    := inp.ui_in[5]
      , wdtCfgWe   := wdtCfgWe
      , wdtEnIn    := st.dataWdata[0]
      , wdtLockIn  := st.dataWdata[1]
      , wdtWinLoIn := st.dataWdata[15:8]
      , wdtWinHiIn := st.dataWdata[23:16]
      , wdtPet     := wdtPet
      , pwmEn      := st.pwmEn
      , pwmPeriod  := st.pwmPeriod
      , pwmDuty    := st.pwmDuty
      , pwmDead    := st.pwmDead }
    let timerRes := timerFn(st.timer, timerIn)
    let timerN   := timerRes.1
    let timerOut := timerRes.2
    -- 5. Call Always-On WFE Wake & 1-ICG Clock-Gating Controller (`qWfeCtrl`, 71 FFs)
    --    MMIO 0x0200_001C (WFE_CTRL):
    --      W: [0]=sleepReq, [1]=wakeTimerEn, [2]=clearCause, [15:8]=wakePinMask
    --      R: {27'b0, sleeping, wakeCause[3:0]}
    --    MMIO 0x0200_0020 (WFE_TARGET): W/R 32-bit cycleCnt wake target
    let wfeIn : WfeIn.qtype :=
      { rstN          := rstN
      , ena           := inp.ena
      , coreHalted    := coreHalted
      , faultIn       := inp.ui_in[5]
      , wdtTripped    := timerOut.wdtTripped
      , cycleCnt      := timerOut.cycleCnt
      , uiIn          := inp.ui_in
      , cfgWe         := wfeCtrlWe
      , sleepReq      := wfeCtrlWe && st.dataWdata[0]
      , wakeTimerEnIn := st.dataWdata[1]
      , wakePinMaskIn := st.dataWdata[15:8]
      , wakeTargetIn  := st.dataWdata
      , wakeTargetWe  := wfeTargetWe
      , clearCause    := wfeCtrlWe && st.dataWdata[2] }
    let wfeRes := wfeFn(st.wfe, wfeIn)
    let wfeN   := wfeRes.1
    let wfeOut := wfeRes.2
    let clkEn  := wfeOut.clkEn
    -- 6. BIO-Light `x20` quantum-wait stall predicate
    let qwMsk := st.core.qwaitMsk
    let qwaitHold :=
      st.core.qwaitReq &&
      ((qwMsk[0] && (timerOut.cycleCnt[3:0] != 0#4)) ||
       (qwMsk[1] && (timerOut.cycleCnt[7:0] != 0#8)) ||
       (qwMsk[2] && (!uartOut.txReady)) ||
       (qwMsk[3] && (!uartOut.rxValid)))
    -- 7. 16-Byte (8-halfword) I-loop buffer lookup (parallel sequential lookahead during EXEC!)
    let luAddr : QType.bits 24 :=
      if st.fsm == 2#3 then pcPlus2[23:0]
      else if st.fsm == 4#3 then seqPc[23:0]
      else corePc[23:0]
    let luIdx := luAddr[3:1]
    let ibValidSh := st.ibValid >>> (0#5 ++ luIdx)
    let ibSlotValid := ibValidSh[0]
    let ibHit := (luAddr[23:4] == st.ibTag) && ibSlotValid
    let ibData : QType.bits 16 :=
      if luIdx == 0#3 then st.ib0
      else if luIdx == 1#3 then st.ib1
      else if luIdx == 2#3 then st.ib2
      else if luIdx == 3#3 then st.ib3
      else if luIdx == 4#3 then st.ib4
      else if luIdx == 5#3 then st.ib5
      else if luIdx == 6#3 then st.ib6
      else st.ib7
    let ibHitLo := run && mainAwake && (!coreHalted) && (!qwaitHold) && (st.fsm == 0#3) && ibHit
    let ibHitHi := run && mainAwake && (!coreHalted) && (!qwaitHold) && (st.fsm == 2#3) && ibHit
    -- 8. Call True 4-Bit Quad-SPI (`0xEB`/`0x38`) Flash/PSRAM controller (gated bank)
    let reqFetchLo :=
      run && mainAwake && (!coreHalted) && (!qwaitHold) && (st.fsm == 0#3) && (!ibHit)
    let reqFetchHi :=
      run && mainAwake && (!coreHalted) && (!qwaitHold) && (st.fsm == 2#3) && (!ibHit)
    let reqData := run && mainAwake && (!coreHalted) && (st.fsm == 5#3)
    let qspiReqValid := reqFetchLo || reqFetchHi || reqData
    let qspiReqKind :=
      if reqData then
        (if st.dataIsLoad then
           (if st.dataIsFlash then 0#2 else 1#2)
         else 2#2)
      else 0#2
    let qspiXferSize :=
      if reqData then (if st.dataIsLoad then 2#2 else st.dataSize) else 1#2
    let qspiAddr :=
      if reqFetchLo then corePc[23:0]
      else if reqFetchHi then pcPlus2[23:0]
      else st.dataAddr
    let qspiIn : QspiV3In.qtype :=
      { rstN     := rstN
      , reqValid := qspiReqValid
      , reqKind  := qspiReqKind
      , xferSize := qspiXferSize
      , addr     := qspiAddr
      , wdata    := st.dataWdata
      , uioIn    := inp.uio_in }
    let qspiRes  := qspiFn(st.qspi, qspiIn)
    let qspiRawN := qspiRes.1
    let qspiOut  := qspiRes.2
    let spiHalfLE : QType.bits 16 := qspiOut.rdata[7:0] ++ qspiOut.rdata[15:8]
    let spiWordLE : QType.bits 32 :=
      ((qspiOut.rdata[7:0] ++ qspiOut.rdata[15:8]) ++ qspiOut.rdata[23:16]) ++
      qspiOut.rdata[31:24]
    -- 9. Single shared RV32EC 16->32 pre-expander (runs in fetch OR in parallel with CoreV3!)
    let rvcInHalf : QType.bits 16 := if st.fsm == 1#3 then spiHalfLE else ibData
    let fetchLoHalf : QType.bits 16 := if ibHitLo then ibData else spiHalfLE
    let fetchHiHalf : QType.bits 16 := if ibHitHi then ibData else spiHalfLE
    let rvcOut := rvcFn(rvcInHalf)
    let fetchIsComp := fetchLoHalf[1:0] != 3#2
    -- 10. MMIO readback mux (state 7, including WFE_CTRL 0x1C & WFE_TARGET 0x20)
    let pwmCfgWord : QType.bits 32 :=
      ((((0#5 ++ st.pwmDead) ++ st.pwmDuty) ++ st.pwmPeriod) ++ 0#7) ++ st.pwmEn
    let wfeStatWord : QType.bits 32 := (0#27 ++ wfeOut.sleeping) ++ wfeOut.wakeCause
    let mmioRdata : QType.bits 32 :=
      if mmioOff == 0x00#8 then (0#30 ++ uartOut.rxValid) ++ uartOut.txReady
      else if mmioOff == 0x04#8 then 0#24 ++ uartOut.rxData
      else if mmioOff == 0x08#8 then timerOut.cycleCnt
      else if mmioOff == 0x0C#8 then
        ((0#29 ++ timerOut.safeClamped) ++ timerOut.wdtLock) ++ timerOut.wdtTripped
      else if mmioOff == 0x14#8 then pwmCfgWord
      else if mmioOff == 0x18#8 then (0#16 ++ st.core.bioDir) ++ st.core.bioOut
      else if mmioOff == 0x1C#8 then wfeStatWord
      else if mmioOff == 0x20#8 then st.wfe.wakeTarget
      else 0#32
    let coreRdata := if st.fsm == 6#3 then spiWordLE else mmioRdata
    -- 11. Single call to RV32EMC + Zbb + BIO-Light core (gated bank)
    let coreEn :=
      run && mainAwake && (!coreHalted) &&
      (((st.fsm == 4#3) && (!isMemOp) && (!isMulOpc)) ||
       ((st.fsm == 6#3) && qspiOut.respValid) ||
       ((st.fsm == 7#3) && (!mulBusy)))
    let coreIn : Tv0CoreV3In.qtype :=
      { rstN       := rstN
      , en         := coreEn
      , instr      := instr32
      , instrValid := instrValid
      , isComp     := st.irIsComp
      , rdata      := coreRdata
      , mulResult  := st.dataWdata
      , bioIn      := inp.ui_in
      , cycleCnt   := timerOut.cycleCnt }
    let coreRes  := coreFn(st.core, coreIn)
    let coreRawN := coreRes.1
    let coreOut  := coreRes.2
    -- 12. Call 32-cycle constant-time RV32M multiplier (`qMulUnit`, 106 FFs, gated bank)
    let mulStart := run && mainAwake && (!coreHalted) && (st.fsm == 4#3) && coreOut.mulReq
    let mulIn : MulIn.qtype :=
      { rstN  := rstN
      , start := mulStart
      , f3    := coreOut.mulF3
      , opA   := coreOut.mulOpA
      , opB   := coreOut.mulOpB }
    let mulRes  := mulFn(st.mul, mulIn)
    let mulRawN := mulRes.1
    let mulOut  := mulRes.2
    -- 13. 1-CPI Pipelined I-Loop Overlap (Fast Path A) + Pre-Decoded Loop Target Buffer (Path B)
    let execCommit := run && mainAwake && (!coreHalted) && (st.fsm == 4#3) &&
                      (!isMemOp) && (!isMulOpc)
    let canFast := execCommit && (!coreRawN.halted) && (!coreRawN.qwaitReq)
    let seqHit  := canFast && (coreOut.nextPcFull == seqPc) && (seqPc[31:24] == 0#8) &&
                   ibHit && (ibData[1:0] != 3#2)
    let ltbHit  := canFast && (!seqHit) && st.ltbValid &&
                   (coreOut.nextPcFull[31:24] == 0#8) &&
                   (coreOut.nextPcFull[23:1] == st.ltbPcHi)
    -- 14. Next-state transitions for fetch/execute/data/mul FSM, IR, I-loop cache, & LTB
    let addrHi := coreOut.memAddr[31:24]
    let memValidOp := coreOut.memIsLoad || coreOut.memIsStore
    let memIsMmio  := addrHi == 0x02#8
    let memIsSpiLd := coreOut.memIsLoad && ((addrHi == 0x00#8) || (addrHi == 0x01#8))
    let memIsSpiSt := coreOut.memIsStore && (addrHi == 0x01#8)
    let memNeedSpi := memIsSpiLd || memIsSpiSt
    let fsmExecNext : QType.bits 3 :=
      if isMemOp then
        (if !memValidOp then 7#3 else if memNeedSpi then 5#3 else 7#3)
      else if isMulOpc then 7#3
      else if seqHit || ltbHit then 4#3
      else 0#3
    let fsmRawN : QType.bits 3 :=
      if !rstN then 0#3
      else if (!inp.ena) || coreHalted then st.fsm
      else if st.fsm == 0#3 then
        if qwaitHold then 0#3
        else if ibHit then (if ibData[1:0] == 3#2 then 2#3 else 4#3)
        else if qspiOut.ready then 1#3
        else 0#3
      else if st.fsm == 1#3 then
        (if qspiOut.respValid then
           (if spiHalfLE[1:0] == 3#2 then 2#3 else 4#3)
         else 1#3)
      else if st.fsm == 2#3 then
        if ibHit then 4#3
        else if qspiOut.ready then 3#3
        else 2#3
      else if st.fsm == 3#3 then
        (if qspiOut.respValid then 4#3 else 3#3)
      else if st.fsm == 4#3 then fsmExecNext
      else if st.fsm == 5#3 then
        (if qspiOut.ready then 6#3 else 5#3)
      else if st.fsm == 6#3 then
        (if qspiOut.respValid then 0#3 else 6#3)
      else if mulBusy then 7#3
      else 0#3
    let fillLo := run && mainAwake && (!coreHalted) && (st.fsm == 1#3) && qspiOut.respValid
    let fillHi := run && mainAwake && (!coreHalted) && (st.fsm == 3#3) && qspiOut.respValid
    let capLo  := ibHitLo || fillLo
    let capHi  := ibHitHi || fillHi
    let capMem := run && mainAwake && (!coreHalted) && (st.fsm == 4#3) && isMemOp
    let capMul := run && mainAwake && (!coreHalted) && (st.fsm == 4#3) && isMulOpc
    let mulDoneCap :=
      run && mainAwake && (!coreHalted) && (st.fsm == 7#3) && mulBusy && mulOut.done
    let irLoRawN :=
      if !rstN then 0#16
      else if capLo then (if fetchIsComp then rvcOut.instr32[15:0] else fetchLoHalf)
      else if seqHit then rvcOut.instr32[15:0]
      else if ltbHit then (st.ltbIrHi30[13:0] ++ 3#2)
      else st.irLo
    let irHiRawN :=
      if !rstN then 0#16
      else if capLo then (if fetchIsComp then rvcOut.instr32[31:16] else st.irHi)
      else if capHi then fetchHiHalf
      else if seqHit then rvcOut.instr32[31:16]
      else if ltbHit then st.ltbIrHi30[29:14]
      else st.irHi
    let irIsCompRawN :=
      if !rstN then 0#1
      else if capLo then fetchIsComp
      else if seqHit || ltbHit then 1#1
      else st.irIsComp
    let irValidRawN :=
      if !rstN then 0#1
      else if capLo then (if fetchIsComp then rvcOut.valid else 1#1)
      else if seqHit then rvcOut.valid
      else if ltbHit then 1#1
      else st.irValid
    -- Byte/halfword/word Quad-SPI PSRAM store lane extraction & byte swap
    let stSize : QType.bits 2 :=
      if coreOut.memF3 == 0#3 then 0#2
      else if coreOut.memF3 == 1#3 then 1#2
      else 2#2
    let rawByte : QType.bits 8 :=
      if coreOut.memAddr[1:0] == 0#2 then coreOut.memWdata[7:0]
      else if coreOut.memAddr[1:0] == 1#2 then coreOut.memWdata[15:8]
      else if coreOut.memAddr[1:0] == 2#2 then coreOut.memWdata[23:16]
      else coreOut.memWdata[31:24]
    let rawHalf : QType.bits 16 :=
      if coreOut.memAddr[1] then coreOut.memWdata[31:16] else coreOut.memWdata[15:0]
    let swapHalf : QType.bits 16 := rawHalf[7:0] ++ rawHalf[15:8]
    let swapWord : QType.bits 32 :=
      ((coreOut.memWdata[7:0] ++ coreOut.memWdata[15:8]) ++ coreOut.memWdata[23:16]) ++
      coreOut.memWdata[31:24]
    let spiWdataVal : QType.bits 32 :=
      if stSize == 0#2 then (0#24 ++ rawByte)
      else if stSize == 1#2 then (0#16 ++ swapHalf)
      else swapWord
    let dataIsLoadRawN :=
      if !rstN then 0#1
      else if capMem then coreOut.memIsLoad
      else if capMul then 0#1
      else st.dataIsLoad
    let dataIsFlashRawN :=
      if !rstN then 0#1
      else if capMem then (addrHi == 0x00#8)
      else st.dataIsFlash
    let dataSizeRawN :=
      if !rstN then 0#2
      else if capMem then stSize
      else st.dataSize
    let dataAddrRawN :=
      if !rstN then 0#24
      else if capMem then
        (if memNeedSpi && coreOut.memIsLoad then (coreOut.memAddr[23:2] ++ 0#2)
         else coreOut.memAddr[23:0])
      else st.dataAddr
    let dataWdataRawN :=
      if !rstN then 0#32
      else if capMem then (if memNeedSpi then spiWdataVal else coreOut.memWdata)
      else if mulDoneCap then mulOut.result
      else st.dataWdata
    let mmioWeRawN :=
      if !rstN then 0#1
      else if capMem then (coreOut.memIsStore && memIsMmio)
      else if capMul then 0#1
      else st.mmioWe
    let uartBaudRawN :=
      if !rstN then 0x0008#16
      else if baudCfgWe then st.dataWdata[15:0]
      else st.uartBaud
    let pwmEnRawN :=
      if !rstN then 0#1
      else if pwmCfgWe then st.dataWdata[0]
      else st.pwmEn
    let pwmPeriodRawN :=
      if !rstN then 0xFF#8
      else if pwmCfgWe then st.dataWdata[15:8]
      else st.pwmPeriod
    let pwmDutyRawN :=
      if !rstN then 0#8
      else if pwmCfgWe then st.dataWdata[23:16]
      else st.pwmDuty
    let pwmDeadRawN :=
      if !rstN then 2#3
      else if pwmCfgWe then st.dataWdata[26:24]
      else st.pwmDead
    -- 16-Byte I-loop cache fill + 1-entry Pre-Decoded Loop Target Buffer (LTB) fill
    let fillEn := fillLo || fillHi
    let fillAddr : QType.bits 24 := if fillLo then corePc[23:0] else pcPlus2[23:0]
    let fillIdx := fillAddr[3:1]
    let fillBit := 1#8 <<< (0#5 ++ fillIdx)
    let fillSameTag := fillAddr[23:4] == st.ibTag
    let ibTagRawN := if !rstN then 0#20 else if fillEn then fillAddr[23:4] else st.ibTag
    let ibValidRawN :=
      if !rstN then 0#8
      else if fillEn then (if fillSameTag then (st.ibValid ||| fillBit) else fillBit)
      else st.ibValid
    let ib0RawN := if !rstN then 0#16 else if fillEn && (fillIdx == 0#3) then spiHalfLE else st.ib0
    let ib1RawN := if !rstN then 0#16 else if fillEn && (fillIdx == 1#3) then spiHalfLE else st.ib1
    let ib2RawN := if !rstN then 0#16 else if fillEn && (fillIdx == 2#3) then spiHalfLE else st.ib2
    let ib3RawN := if !rstN then 0#16 else if fillEn && (fillIdx == 3#3) then spiHalfLE else st.ib3
    let ib4RawN := if !rstN then 0#16 else if fillEn && (fillIdx == 4#3) then spiHalfLE else st.ib4
    let ib5RawN := if !rstN then 0#16 else if fillEn && (fillIdx == 5#3) then spiHalfLE else st.ib5
    let ib6RawN := if !rstN then 0#16 else if fillEn && (fillIdx == 6#3) then spiHalfLE else st.ib6
    let ib7RawN := if !rstN then 0#16 else if fillEn && (fillIdx == 7#3) then spiHalfLE else st.ib7
    let ltbLatch :=
      (ibHitLo || (fillLo && (!fillSameTag))) &&
      (corePc[31:24] == 0#8) && fetchIsComp && rvcOut.valid && (rvcOut.instr32[1:0] == 3#2)
    let ltbValidRawN  := if !rstN then 0#1  else if ltbLatch then 1#1 else st.ltbValid
    let ltbPcHiRawN   := if !rstN then 0#23 else if ltbLatch then corePc[23:1] else st.ltbPcHi
    let ltbIrHi30RawN :=
      if !rstN then 0#30 else if ltbLatch then rvcOut.instr32[31:2] else st.ltbIrHi30
    -- 15. Exact Single-Clock Quartz Clock-Gating Stutter on ALL 1,153 gated FFs!
    --     (Matches physical `.posedge` ICG `u_icg_main` + `ElabAigNative` bit-for-bit!)
    let stNext : tv0V3SocStateTy :=
      { wfe         := wfeN
      , timer       := timerN
      , core        := if clkEn then coreRawN        else st.core
      , mul         := if clkEn then mulRawN         else st.mul
      , qspi        := if clkEn then qspiRawN        else st.qspi
      , uart        := if clkEn then uartRawN        else st.uart
      , fsm         := if clkEn then fsmRawN         else st.fsm
      , irLo        := if clkEn then irLoRawN        else st.irLo
      , irHi        := if clkEn then irHiRawN        else st.irHi
      , irIsComp    := if clkEn then irIsCompRawN    else st.irIsComp
      , irValid     := if clkEn then irValidRawN     else st.irValid
      , dataIsLoad  := if clkEn then dataIsLoadRawN  else st.dataIsLoad
      , dataIsFlash := if clkEn then dataIsFlashRawN else st.dataIsFlash
      , dataSize    := if clkEn then dataSizeRawN    else st.dataSize
      , dataAddr    := if clkEn then dataAddrRawN    else st.dataAddr
      , dataWdata   := if clkEn then dataWdataRawN   else st.dataWdata
      , mmioWe      := if clkEn then mmioWeRawN      else st.mmioWe
      , uartBaud    := if clkEn then uartBaudRawN    else st.uartBaud
      , pwmEn       := if clkEn then pwmEnRawN       else st.pwmEn
      , pwmPeriod   := if clkEn then pwmPeriodRawN   else st.pwmPeriod
      , pwmDuty     := if clkEn then pwmDutyRawN     else st.pwmDuty
      , pwmDead     := if clkEn then pwmDeadRawN     else st.pwmDead
      , ibTag       := if clkEn then ibTagRawN       else st.ibTag
      , ibValid     := if clkEn then ibValidRawN     else st.ibValid
      , ib0         := if clkEn then ib0RawN         else st.ib0
      , ib1         := if clkEn then ib1RawN         else st.ib1
      , ib2         := if clkEn then ib2RawN         else st.ib2
      , ib3         := if clkEn then ib3RawN         else st.ib3
      , ib4         := if clkEn then ib4RawN         else st.ib4
      , ib5         := if clkEn then ib5RawN         else st.ib5
      , ib6         := if clkEn then ib6RawN         else st.ib6
      , ib7         := if clkEn then ib7RawN         else st.ib7
      , ltbValid    := if clkEn then ltbValidRawN    else st.ltbValid
      , ltbPcHi     := if clkEn then ltbPcHiRawN     else st.ltbPcHi
      , ltbIrHi30   := if clkEn then ltbIrHi30RawN   else st.ltbIrHi30 }
    -- 16. Exact Tiny Tapeout 26-pin output assembly + internal `clk_en` bit `[24]`
    let bioPins : QType.bits 4 := coreOut.bioOut[3:0] &&& coreOut.bioDir[3:0]
    let uoOut : QType.bits 8 :=
      (((coreOut.halted ++ timerOut.pwmLo) ++ timerOut.pwmHi) ++ uartOut.txPin) ++ bioPins
    let uioOeOut : QType.bits 8 := if !run then 0#8 else qspiOut.uioOe
    let out : Tv0V3SocOut.qtype :=
      { clk_en  := clkEn
      , uo_out  := uoOut
      , uio_out := qspiOut.uioOut
      , uio_oe  := uioOeOut }
    (stNext, out))

/-- Closed modular `QFns` for `TV0Bio v3` (`tt_um_leanqbe_tv0bio`) composing all 7 verified blocks
via `bindQFns`. -/
def qTv0BioV3SocStep {var fn} :
    QFns var fn (.pair tv0V3SocStateTy Tv0SocIn.qtype)
      (.pair tv0V3SocStateTy Tv0V3SocOut.qtype) :=
  bindQFns qRvcDecomp fun rvcFn =>
  bindQFns qTv0CoreV3 fun coreFn =>
  bindQFns qMulUnit fun mulFn =>
  bindQFns qQspiV3 fun qspiFn =>
  bindQFns qUart fun uartFn =>
  bindQFns qTimerWdt fun timerFn =>
  bindQFns qWfeCtrl fun wfeFn =>
  .retFn "tt_um_leanqbe_tv0bio" "arg" fun arg =>
    qTv0BioV3SocBody arg rvcFn coreFn mulFn qspiFn uartFn timerFn wfeFn

/-- Top-level Tiny Tapeout sequential module `qTv0BioV3Soc` (`tt_um_leanqbe_tv0bio`, v3). -/
def qTv0BioV3Soc : QSeqModule Tv0SocIn.qtype tv0V3SocStateTy Tv0V3SocOut.qtype where
  name := "tt_um_leanqbe_tv0bio"
  initState := .undef tv0V3SocStateTy
  step := fun {_var _fn} => qTv0BioV3SocStep

/-! ## 3. Modular `W2AG` v1 Package & PDK-Parameterized 1-ICG Verilog-2001 Emission -/

/-- Callee list binding all 7 verified submodules (`0`=rvc, `1`=coreV3, `2`=mul, `3`=qspiV3,
`4`=uart, `5`=timer, `6`=wfe) into the top-level SoC function (`7`). -/
def tv0BioV3SocCallees : List (Option Nat) :=
  bindCallee (fun var fn => qRvcDecomp (var := var) (fn := fn)) 0 ++
  bindCallee (fun var fn => qTv0CoreV3 (var := var) (fn := fn)) 1 ++
  bindCallee (fun var fn => qMulUnit (var := var) (fn := fn)) 2 ++
  bindCallee (fun var fn => qQspiV3 (var := var) (fn := fn)) 3 ++
  bindCallee (fun var fn => qUart (var := var) (fn := fn)) 4 ++
  bindCallee (fun var fn => qTimerWdt (var := var) (fn := fn)) 5 ++
  bindCallee (fun var fn => qWfeCtrl (var := var) (fn := fn)) 6

def tv0BioV3FnCore : ModWordFn :=
  flattenModQFns [] (fun var fn => qTv0CoreV3 (var := var) (fn := fn))
def tv0BioV3FnMul : ModWordFn :=
  flattenModQFns [] (fun var fn => qMulUnit (var := var) (fn := fn))
def tv0BioV3FnQspi : ModWordFn :=
  flattenModQFns [] (fun var fn => qQspiV3 (var := var) (fn := fn))
def tv0BioV3FnWfe : ModWordFn :=
  flattenModQFns [] (fun var fn => qWfeCtrl (var := var) (fn := fn))
def tv0BioV3FnSoc : ModWordFn := flattenModQSeq tv0BioV3SocCallees qTv0BioV3Soc

/-- Complete 8-function `W2AG` v1 `ModWordPkg` for `TV0Bio v3`. -/
def tv0BioV3ModPkg : ModWordPkg where
  fns :=
    #[ tv0BioFnRvc
     , tv0BioV3FnCore
     , tv0BioV3FnMul
     , tv0BioV3FnQspi
     , tv0BioFnUart
     , tv0BioFnTimer
     , tv0BioV3FnWfe
     , tv0BioV3FnSoc ]

/-- Emit `TV0Bio v3` (`tt_um_leanqbe_tv0bio`) Verilog-2001 with 1 PDK-parameterized ICG cell
(`u_icg_main`) gating all `1,153` low-bank FFs `[1152:0]` while keeping `148` AON FFs `[1300:1153]`
on root `clk`, exposing the exact 26-pin Tiny Tapeout interface. -/
def tv0BioV3Verilog (target : IcgPdkTarget) : String :=
  emitModWordPkgSeqVerilogGated "tt_um_leanqbe_tv0bio" tv0BioV3ModPkg
    Tv0SocIn.qtype.size tv0V3SocStateTy.size Tv0V3SocOut.qtype.size
    tv0BioInSlices tv0BioOutSlices
    { target := target, clkEnOutBit := 24, gatedLo := 0, gatedHi := 1153
    , icgInstName := "u_icg_main" }

def tv0BioV3VerilogBeh   : String := tv0BioV3Verilog .behavioral
def tv0BioV3VerilogIhp   : String := tv0BioV3Verilog .ihpSg13g2
def tv0BioV3VerilogGf180 : String := tv0BioV3Verilog .gf180mcu

/-- Exact 1,301-bit active-low reset mask (`38` set bits) for `TV0Bio v3` (`tt_um_leanqbe_tv0bio`):
- `[1299]` (`wfe.clkEnQ = 1`), `[1171:1164]` (`timer.wdtWinHi = 0xFF`),
- `[624:617]` (`core.bioMask = 0xFF`), `[392:382]` (`uart` idle/sync ones),
- `[233]` (`uartBaud = 0x0008`), `[228:221]` (`pwmPeriod = 0xFF`), `[211]` (`pwmDead = 2`). -/
def tv0BioV3ResetMask : Nat :=
  (1 <<< 1299) ||| (0xFF <<< 1164) ||| (0xFF <<< 617) ||| (0x7FF <<< 382) |||
  (0x0008 <<< 230) ||| (0xFF <<< 221) ||| (2 <<< 210)

/-- Exact post-reset sequential state of `qTv0BioV3Soc` reached on any cycle with `rst_n = 0#1`. -/
def tv0BioV3ResetState : tv0V3SocStateTy.interp :=
  ( ({ sleepQ := 0#1, clkEnQ := 1#1, wakeTimerEn := 0#1, wakeTarget := 0#32
     , wakePinMask := 0#8, uiSync1 := 0#8, uiSync2 := 0#8, uiPrev := 0#8
     , wakeCause := 0#4 } : WfeState).toQ
  , ({ cycleCnt := 0#32, wdtCnt := 0#16, wdtEn := 0#1, wdtLock := 0#1
     , wdtWinLo := 0#8, wdtWinHi := 0xFF#8, wdtTripped := 0#1, pwmCnt := 0#8
     , pwmHiQ := 0#1, pwmLoQ := 0#1 } : TimerWdtState).toQ
  , coreStateReset
  , mulStateReset.toQ
  , ({ state := 0#3, flashActQ := 0#1, psramActQ := 0#1, isWrite := 0#1
     , xferSize := 0#2, sck := 0#1, cnt := 0#3, addrReg := 0#24
     , streamAddr := 0#24, dataReg := 0#32 } : QspiV3State).toQ
  , ({ txBusy := 0#1, txDiv := 0#16, txBit := 0#4, txShift := 0x1FF#9
     , rxSync1 := 1#1, rxSync2 := 1#1, rxBusy := 0#1, rxDiv := 0#16
     , rxBit := 0#4, rxShift := 0#8, rxValid := 0#1, rxData := 0#8 } : UartState).toQ
  , 0#3, 0#16, 0#16, 0#1, 0#1, 0#1, 0#1, 0#2, 0#24, 0#32, 0#1
  , 0x0008#16, 0#1, 0xFF#8, 0#8, 2#3
  , 0#20, 0#8, 0#16, 0#16, 0#16, 0#16, 0#16, 0#16, 0#16, 0#16
  , 0#1, 0#23, 0#30, () )

/-- Emit `TV0Bio v3` (`tt_um_leanqbe_tv0bio`) Verilog-2001 with 1 IHP SG13G2 ICG cell
(`sg13g2_lgcp_1`) and XOR-masked active-low asynchronous reset (`rst_n`) matching
`tv0BioV3ResetMask` and `ZeroGapBuilder`'s `state_*_raw_q` conventions. -/
def tv0BioV3IhpAsyncVerilog2001 : String :=
  emitModWordPkgSeqVerilogGated "tt_um_leanqbe_tv0bio" tv0BioV3ModPkg
    Tv0SocIn.qtype.size tv0V3SocStateTy.size Tv0V3SocOut.qtype.size
    tv0BioInSlices tv0BioOutSlices
    { target := .ihpSg13g2, clkEnOutBit := 24, gatedLo := 0, gatedHi := 1153
    , icgInstName := "u_icg_main", asyncReset? := some ("rst_n", tv0BioV3ResetMask) }

/-! ## 4. Well-Formedness & Modular `W2AG` v1 Soundness Proofs (`<= std3`) -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem qTv0BioV3Soc_wf : qTv0BioV3Soc.Wf :=
  QSeqModule.wf_of_roundtrip qTv0BioV3Soc rfl (fun _ _ => rfl)

set_option maxRecDepth 4096 in
theorem tv0BioV3ModPkg_calleesOk :
    CalleesOk tv0BioV3ModPkg 7 tv0BioV3SocCallees
      (qTv0BioV3Soc.step QType.interp QType.interpFn) := by
  have h0 : ∀ v, tv0BioV3ModPkg.evalFnW 0 (QType.bits 16).size RvcOut.qtype.size
      ((QType.bits 16).pack v) = RvcOut.qtype.pack (qRvcDecomp.interp v) :=
    flattenModQFns_sound tv0BioV3ModPkg 0 [] (fun var fn => qRvcDecomp (var := var) (fn := fn))
      rfl qRvcDecomp_wf (by simp [CalleesOk, qRvcDecomp])
  have h1 : ∀ v, tv0BioV3ModPkg.evalFnW 1 (QType.pair tv0CoreStateTy Tv0CoreV3In.qtype).size
      (QType.pair tv0CoreStateTy Tv0CoreV3Out.qtype).size
      ((QType.pair tv0CoreStateTy Tv0CoreV3In.qtype).pack v) =
      (QType.pair tv0CoreStateTy Tv0CoreV3Out.qtype).pack (qTv0CoreV3.interp v) :=
    flattenModQFns_sound tv0BioV3ModPkg 1 [] (fun var fn => qTv0CoreV3 (var := var) (fn := fn))
      rfl qTv0CoreV3_wf (by simp [CalleesOk, qTv0CoreV3])
  have h2 : ∀ v, tv0BioV3ModPkg.evalFnW 2 (QType.pair MulState.qtype MulIn.qtype).size
      (QType.pair MulState.qtype MulOut.qtype).size
      ((QType.pair MulState.qtype MulIn.qtype).pack v) =
      (QType.pair MulState.qtype MulOut.qtype).pack (qMulUnit.interp v) :=
    flattenModQFns_sound tv0BioV3ModPkg 2 [] (fun var fn => qMulUnit (var := var) (fn := fn))
      rfl qMulUnit_wf (by simp [CalleesOk, qMulUnit])
  have h3 : ∀ v, tv0BioV3ModPkg.evalFnW 3 (QType.pair QspiV3State.qtype QspiV3In.qtype).size
      (QType.pair QspiV3State.qtype QspiV3Out.qtype).size
      ((QType.pair QspiV3State.qtype QspiV3In.qtype).pack v) =
      (QType.pair QspiV3State.qtype QspiV3Out.qtype).pack (qQspiV3.interp v) :=
    flattenModQFns_sound tv0BioV3ModPkg 3 [] (fun var fn => qQspiV3 (var := var) (fn := fn))
      rfl qQspiV3_wf (by simp [CalleesOk, qQspiV3])
  have h4 : ∀ v, tv0BioV3ModPkg.evalFnW 4 (QType.pair UartState.qtype UartIn.qtype).size
      (QType.pair UartState.qtype UartOut.qtype).size
      ((QType.pair UartState.qtype UartIn.qtype).pack v) =
      (QType.pair UartState.qtype UartOut.qtype).pack (qUart.interp v) :=
    flattenModQFns_sound tv0BioV3ModPkg 4 [] (fun var fn => qUart (var := var) (fn := fn))
      rfl qUart_wf (by simp [CalleesOk, qUart])
  have h5 : ∀ v, tv0BioV3ModPkg.evalFnW 5 (QType.pair TimerWdtState.qtype TimerWdtIn.qtype).size
      (QType.pair TimerWdtState.qtype TimerWdtOut.qtype).size
      ((QType.pair TimerWdtState.qtype TimerWdtIn.qtype).pack v) =
      (QType.pair TimerWdtState.qtype TimerWdtOut.qtype).pack (qTimerWdt.interp v) :=
    flattenModQFns_sound tv0BioV3ModPkg 5 [] (fun var fn => qTimerWdt (var := var) (fn := fn))
      rfl qTimerWdt_wf (by simp [CalleesOk, qTimerWdt])
  have h6 : ∀ v, tv0BioV3ModPkg.evalFnW 6 (QType.pair WfeState.qtype WfeIn.qtype).size
      (QType.pair WfeState.qtype WfeOut.qtype).size
      ((QType.pair WfeState.qtype WfeIn.qtype).pack v) =
      (QType.pair WfeState.qtype WfeOut.qtype).pack (qWfeCtrl.interp v) :=
    flattenModQFns_sound tv0BioV3ModPkg 6 [] (fun var fn => qWfeCtrl (var := var) (fn := fn))
      rfl qWfeCtrl_wf (by simp [CalleesOk, qWfeCtrl])
  dsimp only [tv0BioV3SocCallees, qTv0BioV3Soc, qTv0BioV3SocStep]
  simp only [List.append_assoc]
  refine calleesOk_bindQFns qRvcDecomp_wf _ _ (by decide) ⟨tv0BioFnRvc, rfl, rfl, rfl⟩ h0 ?_
  refine calleesOk_bindQFns qTv0CoreV3_wf _ _ (by decide) ⟨tv0BioV3FnCore, rfl, rfl, rfl⟩ h1 ?_
  refine calleesOk_bindQFns qMulUnit_wf _ _ (by decide) ⟨tv0BioV3FnMul, rfl, rfl, rfl⟩ h2 ?_
  refine calleesOk_bindQFns qQspiV3_wf _ _ (by decide) ⟨tv0BioV3FnQspi, rfl, rfl, rfl⟩ h3 ?_
  refine calleesOk_bindQFns qUart_wf _ _ (by decide) ⟨tv0BioFnUart, rfl, rfl, rfl⟩ h4 ?_
  refine calleesOk_bindQFns qTimerWdt_wf _ _ (by decide) ⟨tv0BioFnTimer, rfl, rfl, rfl⟩ h5 ?_
  refine calleesOk_bindQFns qWfeCtrl_wf _ _ (by decide) ⟨tv0BioV3FnWfe, rfl, rfl, rfl⟩ h6 ?_
  simp [CalleesOk]

/-! ## 5. Opaque Submodule Projection & Top-Level Safety Theorems (`<= std3`) -/

private theorem bv1_not_and_zero_v (x : BitVec 1) (v : BitVec 8) :
    (if (BitVec.ofBool ((x &&& 0#1) == 0#1) != 0#1) = true then 0#8 else v) = 0#8 := by
  have h : (x &&& 0#1) = 0#1 := by revert x; decide
  rw [h]; rfl

private theorem bv1_not_zero_and_v (x : BitVec 1) (v : BitVec 8) :
    (if (BitVec.ofBool ((0#1 &&& x) == 0#1) != 0#1) = true then 0#8 else v) = 0#8 := by
  have h : (0#1 &&& x) = 0#1 := by revert x; decide
  rw [h]; rfl

private theorem bv8_msb_append (b7 b6 b5 b4 : BitVec 1) (lo : BitVec 4) :
    (((((b7 ++ b6) ++ b5) ++ b4) ++ lo : BitVec 8).extractLsb' 7 1) = b7 := by
  revert b7 b6 b5 b4 lo; decide

private theorem bv8_bit5_append (b7 b6 b5 b4 : BitVec 1) (lo : BitVec 4) :
    (((((b7 ++ b6) ++ b5) ++ b4) ++ lo : BitVec 8).extractLsb' 5 1) = b5 := by
  revert b7 b6 b5 b4 lo; decide

private theorem bv8_bit6_append (b7 b6 b5 b4 : BitVec 1) (lo : BitVec 4) :
    (((((b7 ++ b6) ++ b5) ++ b4) ++ lo : BitVec 8).extractLsb' 6 1) = b6 := by
  revert b7 b6 b5 b4 lo; decide

private theorem bv8_bit0_qspi (b7 b6 b5 b4 b3 b2 b1 b0 : BitVec 1) :
    ((((((((b7 ++ b6) ++ b5) ++ b4) ++ b3) ++ b2) ++ b1) ++ b0 : BitVec 8).extractLsb' 0 1) =
      b0 := by
  revert b7 b6 b5 b4 b3 b2 b1 b0; decide

private theorem bv8_bit6_qspi (b7 b6 b5 b4 b3 b2 b1 b0 : BitVec 1) :
    ((((((((b7 ++ b6) ++ b5) ++ b4) ++ b3) ++ b2) ++ b1) ++ b0 : BitVec 8).extractLsb' 6 1) =
      b6 := by
  revert b7 b6 b5 b4 b3 b2 b1 b0; decide

private theorem bv_cast_rfl {n : Nat} {h : n = n} (x : BitVec n) : x.cast h = x := rfl

private theorem bv1_eq0_or_eq1 (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by revert x; decide

private theorem bv1_ite_zero_prod {α β : Type} {c : BitVec 1} (h : c = 0#1)
    {a1 b1 : α} {a2 b2 : β} (h2 : a2 = b2) :
    ((if (c != 0#1) = true then a1 else b1), a2) = (b1, b2) := by
  subst h; simp [h2]

/-- Abstracted single-step projection keeping all 7 verified submodules opaque (`<= std3`),
enabling O(1) modular lifting of submodule theorems directly onto `qTv0BioV3Soc.stepFn`. -/
private theorem qTv0BioV3Soc_step_proj (st : tv0V3SocStateTy.interp) (inp : Tv0SocIn) :
    ∃ (coreIn : Tv0CoreV3In) (mulIn : MulIn) (qspiIn : QspiV3In) (timerIn : TimerWdtIn)
      (wfeIn : WfeIn) (uartTxPin : BitVec 1) (bioPins : BitVec 4),
      let res      := qTv0BioV3Soc.stepFn st inp.toQ
      let out      := Tv0V3SocOut.ofQ res.2
      let wfeRes   := qWfeCtrl.interp (st.1, wfeIn.toQ)
      let timerRes := qTimerWdt.interp (st.2.1, timerIn.toQ)
      let coreRes  := qTv0CoreV3.interp (st.2.2.1, coreIn.toQ)
      let mulRes   := qMulUnit.interp (st.2.2.2.1, mulIn.toQ)
      let qspiRes  := qQspiV3.interp (st.2.2.2.2.1, qspiIn.toQ)
      let clkEn    := (WfeOut.ofQ wfeRes.2).clkEn
      coreIn.rstN = inp.rst_n ∧
      coreIn.bioIn = inp.ui_in ∧
      qspiIn.rstN = inp.rst_n ∧
      timerIn.rstN = inp.rst_n ∧
      timerIn.faultIn = inp.ui_in.extractLsb' 5 1 ∧
      wfeIn.rstN = inp.rst_n ∧
      wfeIn.ena = inp.ena ∧
      wfeIn.coreHalted = tv0V3CoreHalt st ∧
      wfeIn.faultIn = inp.ui_in.extractLsb' 5 1 ∧
      wfeIn.cycleCnt = (TimerWdtOut.ofQ timerRes.2).cycleCnt ∧
      wfeIn.uiIn = inp.ui_in ∧
      res.1.1 = wfeRes.1 ∧
      res.1.2.1 = timerRes.1 ∧
      res.1.2.2.1 = (if (clkEn != 0#1) = true then coreRes.1 else st.2.2.1) ∧
      res.1.2.2.2.1 = (if (clkEn != 0#1) = true then mulRes.1 else st.2.2.2.1) ∧
      res.1.2.2.2.2.1 = (if (clkEn != 0#1) = true then qspiRes.1 else st.2.2.2.2.1) ∧
      (clkEn = 0#1 → res.1.2.2 = st.2.2) ∧
      out.clk_en = clkEn ∧
      out.uo_out =
        ((((Tv0CoreV3Out.ofQ coreRes.2).halted ++ (TimerWdtOut.ofQ timerRes.2).pwmLo) ++
          (TimerWdtOut.ofQ timerRes.2).pwmHi) ++ uartTxPin) ++ bioPins ∧
      out.uio_out = (QspiV3Out.ofQ qspiRes.2).uioOut ∧
      out.uio_oe =
        (if (BitVec.ofBool ((inp.rst_n &&& inp.ena) == 0#1) != 0#1) = true then 0#8
         else (QspiV3Out.ofQ qspiRes.2).uioOe) := by
  have hStepEq : qTv0BioV3Soc.stepFn st inp.toQ =
      (qTv0BioV3SocBody (var := QType.interp) (fn := QType.interpFn)
        (st, inp.toQ) qRvcDecomp.interp qTv0CoreV3.interp qMulUnit.interp
        qQspiV3.interp qUart.interp qTimerWdt.interp qWfeCtrl.interp).interp := by
    dsimp only [qTv0BioV3Soc, QSeqModule.stepFn, qTv0BioV3SocStep]
    rw [bindQFns_interp, bindQFns_interp, bindQFns_interp, bindQFns_interp,
        bindQFns_interp, bindQFns_interp, bindQFns_interp]
    rfl
  rw [hStepEq]
  have hBind : ∀ (rF : BitVec 16 → RvcOut.qtype.interp)
      (cF : (tv0CoreStateTy.interp × Tv0CoreV3In.qtype.interp) →
            (tv0CoreStateTy.interp × Tv0CoreV3Out.qtype.interp))
      (mF : (MulState.qtype.interp × MulIn.qtype.interp) →
            (MulState.qtype.interp × MulOut.qtype.interp))
      (qF : (QspiV3State.qtype.interp × QspiV3In.qtype.interp) →
            (QspiV3State.qtype.interp × QspiV3Out.qtype.interp))
      (uF : (UartState.qtype.interp × UartIn.qtype.interp) →
            (UartState.qtype.interp × UartOut.qtype.interp))
      (tF : (TimerWdtState.qtype.interp × TimerWdtIn.qtype.interp) →
            (TimerWdtState.qtype.interp × TimerWdtOut.qtype.interp))
      (wF : (WfeState.qtype.interp × WfeIn.qtype.interp) →
            (WfeState.qtype.interp × WfeOut.qtype.interp)),
      ∃ (coreInQ : Tv0CoreV3In.qtype.interp) (mulInQ : MulIn.qtype.interp)
        (qspiInQ : QspiV3In.qtype.interp) (timerInQ : TimerWdtIn.qtype.interp)
        (wfeInQ : WfeIn.qtype.interp) (uartTxPin : BitVec 1) (bioPins : BitVec 4),
        let res      := (qTv0BioV3SocBody (var := QType.interp) (fn := QType.interpFn)
          (st, inp.toQ) rF cF mF qF uF tF wF).interp
        let out      := Tv0V3SocOut.ofQ res.2
        let wfeRes   := wF (st.1, wfeInQ)
        let timerRes := tF (st.2.1, timerInQ)
        let coreRes  := cF (st.2.2.1, coreInQ)
        let mulRes   := mF (st.2.2.2.1, mulInQ)
        let qspiRes  := qF (st.2.2.2.2.1, qspiInQ)
        let clkEn    := (WfeOut.ofQ wfeRes.2).clkEn
        (Tv0CoreV3In.ofQ coreInQ).rstN = inp.rst_n ∧
        (Tv0CoreV3In.ofQ coreInQ).bioIn = inp.ui_in ∧
        (QspiV3In.ofQ qspiInQ).rstN = inp.rst_n ∧
        (TimerWdtIn.ofQ timerInQ).rstN = inp.rst_n ∧
        (TimerWdtIn.ofQ timerInQ).faultIn = inp.ui_in.extractLsb' 5 1 ∧
        (WfeIn.ofQ wfeInQ).rstN = inp.rst_n ∧
        (WfeIn.ofQ wfeInQ).ena = inp.ena ∧
        (WfeIn.ofQ wfeInQ).coreHalted = tv0V3CoreHalt st ∧
        (WfeIn.ofQ wfeInQ).faultIn = inp.ui_in.extractLsb' 5 1 ∧
        (WfeIn.ofQ wfeInQ).cycleCnt = (TimerWdtOut.ofQ timerRes.2).cycleCnt ∧
        (WfeIn.ofQ wfeInQ).uiIn = inp.ui_in ∧
        res.1.1 = wfeRes.1 ∧
        res.1.2.1 = timerRes.1 ∧
        res.1.2.2.1 = (if (clkEn != 0#1) = true then coreRes.1 else st.2.2.1) ∧
        res.1.2.2.2.1 = (if (clkEn != 0#1) = true then mulRes.1 else st.2.2.2.1) ∧
        res.1.2.2.2.2.1 = (if (clkEn != 0#1) = true then qspiRes.1 else st.2.2.2.2.1) ∧
        (clkEn = 0#1 → res.1.2.2 = st.2.2) ∧
        out.clk_en = clkEn ∧
        out.uo_out =
          ((((Tv0CoreV3Out.ofQ coreRes.2).halted ++ (TimerWdtOut.ofQ timerRes.2).pwmLo) ++
            (TimerWdtOut.ofQ timerRes.2).pwmHi) ++ uartTxPin) ++ bioPins ∧
        out.uio_out = (QspiV3Out.ofQ qspiRes.2).uioOut ∧
        out.uio_oe =
          (if (BitVec.ofBool ((inp.rst_n &&& inp.ena) == 0#1) != 0#1) = true then 0#8
           else (QspiV3Out.ofQ qspiRes.2).uioOe) := by
    intro rF cF mF qF uF tF wF
    rcases st with ⟨wfe, timer, core, mul, qspi, uart, fsm, irLo, irHi, irC, irV,
      dLd, dFl, dSz, dA, dW, mWe, uB, pE, pP, pD, pDd, ibT, ibV,
      b0, b1, b2, b3, b4, b5, b6, b7, lV, lP, lI, ⟨⟩⟩
    rcases inp with ⟨ui, uio, ena, rn⟩
    dsimp only [qTv0BioV3SocBody, Tv0SocIn.toQ, Tv0V3SocOut.ofQ, Tv0V3SocOut.qtype,
      Tv0CoreV3In.ofQ, Tv0CoreV3In.qtype, Tv0CoreV3Out.ofQ,
      MulIn.ofQ, MulIn.qtype, MulOut.ofQ,
      QspiV3In.ofQ, QspiV3In.qtype, QspiV3Out.ofQ,
      UartIn.qtype, UartOut.ofQ,
      TimerWdtIn.ofQ, TimerWdtIn.qtype, TimerWdtOut.ofQ,
      WfeIn.ofQ, WfeIn.qtype, WfeOut.ofQ,
      tv0V3SocStateTy, tv0V3CoreHalt, QType.default, QType.defaultStruct,
      QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QUnop.interp, QBinop.interp]
    simp only [bv_cast_rfl]
    refine ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
    intro h0
    repeat apply bv1_ite_zero_prod h0
    rfl
  obtain ⟨cQ, mQ, qQ, tQ, wQ, utx, bp, h⟩ :=
    hBind qRvcDecomp.interp qTv0CoreV3.interp qMulUnit.interp qQspiV3.interp
      qUart.interp qTimerWdt.interp qWfeCtrl.interp
  refine ⟨Tv0CoreV3In.ofQ cQ, MulIn.ofQ mQ, QspiV3In.ofQ qQ, TimerWdtIn.ofQ tQ,
    WfeIn.ofQ wQ, utx, bp, ?_⟩
  simpa [Tv0CoreV3In.toQ_ofQ, MulIn.toQ_ofQ, QspiV3In.toQ_ofQ,
    TimerWdtIn.toQ_ofQ, WfeIn.toQ_ofQ] using h

/-- **Theorem T2a (`tv0BioV3_rst_releases_uio`):** Active-low reset (`rst_n = 0#1`) unconditionally
releases all 8 bidirectional pads (`uio_oe = 0#8`), deasserts both Quad-SPI chip-selects, and
forces `clk_en = 1#1` so synchronous reset reaches every flip-flop in the gated bank. -/
theorem tv0BioV3_rst_releases_uio (st : tv0V3SocStateTy.interp) (inp : Tv0SocIn)
    (hRst : inp.rst_n = 0#1) :
    let out := Tv0V3SocOut.ofQ (qTv0BioV3Soc.stepFn st inp.toQ).2
    out.uio_oe = 0#8 ∧ out.uio_out.extractLsb' 0 1 = 1#1 ∧
    out.uio_out.extractLsb' 6 1 = 1#1 ∧ out.clk_en = 1#1 := by
  obtain ⟨_, _, qspiIn, _, wfeIn, _, _, _, _, hQRst, _, _, hWRst, _, _, _, _, _,
    _, _, _, _, _, _, hClkEn, _, hUioOut, hUioOe⟩ := qTv0BioV3Soc_step_proj st inp
  have hQRst0 : qspiIn.rstN = 0#1 := hQRst.trans hRst
  have hWRst0 : wfeIn.rstN = 0#1 := hWRst.trans hRst
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hUioOe, hRst]; exact bv1_not_zero_and_v inp.ena _
  · rw [hUioOut]
    rcases st.2.2.2.2.1 with ⟨qs, qfa, qpa, qw, qx, qk, qc, qa, qsa, qd, ⟨⟩⟩
    rcases qspiIn with ⟨rn, rv, rk, ixs, ad, wd, ui⟩
    dsimp only at hQRst0 ⊢; subst hQRst0
    dsimp only [qQspiV3, QFns.interp, QspiV3In.toQ, QspiV3Out.ofQ, QspiV3Out.qtype,
      QType.default, QType.defaultStruct, QEExpr.interp, QExpr.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QUnop.interp, QBinop.interp]
    simp only [bv_cast_rfl]
    rw [bv8_bit0_qspi]
    have h1 : ∀ a b : BitVec 1,
        (if (BitVec.ofBool (0#1 == 0#1) ||| (a ||| b) != 0#1) = true then 1#1 else 0#1) =
          1#1 := by decide
    exact h1 _ _
  · rw [hUioOut]
    rcases st.2.2.2.2.1 with ⟨qs, qfa, qpa, qw, qx, qk, qc, qa, qsa, qd, ⟨⟩⟩
    rcases qspiIn with ⟨rn, rv, rk, ixs, ad, wd, ui⟩
    dsimp only at hQRst0 ⊢; subst hQRst0
    dsimp only [qQspiV3, QFns.interp, QspiV3In.toQ, QspiV3Out.ofQ, QspiV3Out.qtype,
      QType.default, QType.defaultStruct, QEExpr.interp, QExpr.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QUnop.interp, QBinop.interp]
    simp only [bv_cast_rfl]
    rw [bv8_bit6_qspi]
    have h1 : ∀ a b : BitVec 1,
        (if (BitVec.ofBool (0#1 == 0#1) ||| (a ||| b) != 0#1) = true then 1#1 else 0#1) =
          1#1 := by decide
    exact h1 _ _
  · rw [hClkEn]
    have hW := (wfe_rst_forces_clkEn (WfeState.ofQ st.1) wfeIn hWRst0).1
    rwa [WfeState.toQ_ofQ] at hW

/-- **Theorem T2b (`tv0BioV3_dis_releases_uio`):** Deselected tile (`ena = 0#1`) unconditionally
releases all 8 bidirectional pads (`uio_oe = 0#8`). -/
theorem tv0BioV3_dis_releases_uio (st : tv0V3SocStateTy.interp) (inp : Tv0SocIn)
    (hDis : inp.ena = 0#1) :
    (Tv0V3SocOut.ofQ (qTv0BioV3Soc.stepFn st inp.toQ).2).uio_oe = 0#8 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hUioOe⟩ := qTv0BioV3Soc_step_proj st inp
  rw [hUioOe, hDis]
  exact bv1_not_and_zero_v inp.rst_n _

/-- **Theorem T3 (`tv0BioV3_halt_absorbing`):** Sticky fail-closed `HALT` + automatic 1-ICG
clock-gating: once `core.halted = 1#1` (with `rst_n = 1#1`), the core state never changes,
`uo_out[7] = 1#1`, and `wfeN.clkEnQ = 0#1` automatically gates `gclk` on the next cycle. -/
theorem tv0BioV3_halt_absorbing (st : tv0V3SocStateTy.interp) (inp : Tv0SocIn)
    (hRst : inp.rst_n = 1#1) (hHalt : tv0V3CoreHalt st = 1#1) :
    let res := qTv0BioV3Soc.stepFn st inp.toQ
    tv0V3CoreSt res.1 = tv0V3CoreSt st ∧
    (Tv0V3SocOut.ofQ res.2).uo_out.extractLsb' 7 1 = 1#1 ∧
    (WfeState.ofQ (tv0V3WfeSt res.1)).clkEnQ = 0#1 := by
  obtain ⟨coreIn, _, _, _, wfeIn, _, _, hCRst, _, _, _, _, hWRst, _, hWHalt, _, _, _,
    hWfeN, _, hCoreN, _, _, _, _, hUo, _, _⟩ := qTv0BioV3Soc_step_proj st inp
  have hC := qTv0CoreV3_halt_absorbing st.2.2.1 coreIn (hCRst.trans hRst) hHalt
  have hW := wfe_halt_gates_clk (WfeState.ofQ st.1) wfeIn (hWRst.trans hRst) (hWHalt.trans hHalt)
  rw [WfeState.toQ_ofQ] at hW
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [tv0V3CoreSt]
    rw [hCoreN, hC.1]
    split <;> rfl
  · rw [hUo, bv8_msb_append]
    exact hC.2.2.2.2
  · dsimp only [tv0V3WfeSt]
    rw [hWfeN]
    exact hW

/-- **Theorem T1 (`tv0BioV3_core_step_refines_spec`):** On every active cycle (`rst_n = 1#1`),
the SoC's next core state either stutters identically (`clkEn = 0` or `coreEn = 0` or already
halted), halts fail-closed (`instrValid = 0`), or executes an exact single step of
`SpecV3.tv0V3StepWithMul` across ALL RV32EMC + `Zbb` + `RV32M` + `BIO-Light` instructions! -/
theorem tv0BioV3_core_step_refines_spec (st : tv0V3SocStateTy.interp) (inp : Tv0SocIn)
    (hRst : inp.rst_n = 1#1) :
    let nextCore := tv0V3CoreSt (qTv0BioV3Soc.stepFn st inp.toQ).1
    let curCore  := tv0V3CoreSt st
    nextCore = curCore ∨
    nextCore = (curCore.1, curCore.2.1, 1#1, curCore.2.2.2.1, curCore.2.2.2.2.1,
                curCore.2.2.2.2.2.1, 0#1, curCore.2.2.2.2.2.2.2.1, ()) ∨
    ∃ (instr : BitVec 32) (isComp : Bool) (rdata cyc mulRes : BitVec 32),
      coreStateToArch nextCore =
        (SpecV3.tv0V3StepWithMul (coreStateToArch curCore) instr true isComp
          rdata inp.ui_in cyc mulRes).1 := by
  obtain ⟨coreIn, _, _, _, wfeIn, _, _, hCRst, hCBio, _, _, _, _, _, _, _, _, _,
    _, _, hCoreN, _, _, _, _, _, _, _⟩ := qTv0BioV3Soc_step_proj st inp
  dsimp only [tv0V3CoreSt]
  rw [hCoreN]
  rcases bv1_eq0_or_eq1 (WfeOut.ofQ (qWfeCtrl.interp (st.1, wfeIn.toQ)).2).clkEn with hC0 | hC1
  · rw [hC0]; exact Or.inl rfl
  · rw [hC1]
    change (qTv0CoreV3.interp (st.2.2.1, coreIn.toQ)).1 = _ ∨ _ ∨ _
    have hRstC : coreIn.rstN = 1#1 := hCRst.trans hRst
    rcases bv1_eq0_or_eq1 coreIn.en with hEn0 | hEn1
    · exact Or.inl (qTv0CoreV3_stutter_disabled st.2.2.1 coreIn hRstC hEn0)
    · rcases bv1_eq0_or_eq1 st.2.2.1.2.2.1 with hH0 | hH1
      · rcases bv1_eq0_or_eq1 coreIn.instrValid with hIv0 | hIv1
        · exact Or.inr (Or.inl (qTv0CoreV3_invalid_halts st.2.2.1 coreIn hRstC hEn1 hH0 hIv0).1)
        · refine Or.inr (Or.inr
            ⟨coreIn.instr, coreIn.isComp == 1#1, coreIn.rdata, coreIn.cycleCnt,
             coreIn.mulResult, ?_⟩)
          have hRef := (qTv0CoreV3_refines_spec st.2.2.1 coreIn hRstC hEn1 hH0 hIv1).1
          rwa [hCBio] at hRef
      · exact Or.inl (qTv0CoreV3_halt_absorbing st.2.2.1 coreIn hRstC hH1).1

/-- **Theorem T4 (`tv0BioV3_flash_read_only`):** Whenever physical Flash CS# (`uio_out[0]`) is
asserted active-low (`0#1`), the Quad-SPI controller is strictly in read-only mode
(`st.qspi.isWrite = 0#1`), emitting ONLY opcode `0xEB#8` (never `0x38` write or erase). -/
theorem tv0BioV3_flash_read_only (st : tv0V3SocStateTy.interp) (inp : Tv0SocIn)
    (hCs : (Tv0V3SocOut.ofQ (qTv0BioV3Soc.stepFn st inp.toQ).2).uio_out.extractLsb' 0 1 = 0#1) :
    (QspiV3State.ofQ (tv0V3QspiSt st)).isWrite = 0#1 := by
  obtain ⟨_, _, qspiIn, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, hUioOut, _⟩ := qTv0BioV3Soc_step_proj st inp
  rw [hUioOut] at hCs
  rcases hq : st.2.2.2.2.1 with ⟨qs, qfa, qpa, qw, qx, qk, qc, qa, qsa, qd, ⟨⟩⟩
  rw [hq] at hCs
  have hFl :
      (QspiV3Out.ofQ (qQspiV3.interp ((qs, qfa, qpa, qw, qx, qk, qc, qa, qsa, qd, ()),
        qspiIn.toQ)).2).flashCsN = 0#1 := by
    rcases qspiIn with ⟨rn, rv, rk, ixs, ad, wd, ui⟩
    dsimp only [qQspiV3, QFns.interp, QspiV3In.toQ, QspiV3Out.ofQ, QspiV3Out.qtype,
      QType.default, QType.defaultStruct, QEExpr.interp, QExpr.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QUnop.interp, QBinop.interp]
      at hCs ⊢
    simp only [bv_cast_rfl] at hCs
    rwa [bv8_bit0_qspi] at hCs
  have hQst : (QspiV3State.ofQ (qs, qfa, qpa, qw, qx, qk, qc, qa, qsa, qd, ())).toQ =
      (qs, qfa, qpa, qw, qx, qk, qc, qa, qsa, qd, ()) := rfl
  rw [← hQst] at hFl
  dsimp only [tv0V3QspiSt]; rw [hq]
  exact (qspiV3_flash_read_only
    (QspiV3State.ofQ (qs, qfa, qpa, qw, qx, qk, qc, qa, qsa, qd, ())) qspiIn hFl).1

/-- **Theorem T5a (`tv0BioV3_pwm_never_shootThrough`):** Unconditional hardware mutual exclusion
on the physical Tiny Tapeout PWM pins `uo_out[5]` (`pwm_hi`) and `uo_out[6]` (`pwm_lo`). -/
theorem tv0BioV3_pwm_never_shootThrough (st : tv0V3SocStateTy.interp) (inp : Tv0SocIn) :
    let uo := (Tv0V3SocOut.ofQ (qTv0BioV3Soc.stepFn st inp.toQ).2).uo_out
    ¬ (uo.extractLsb' 5 1 = 1#1 ∧ uo.extractLsb' 6 1 = 1#1) := by
  obtain ⟨_, _, _, timerIn, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hUo, _, _⟩ := qTv0BioV3Soc_step_proj st inp
  dsimp only
  rw [hUo, bv8_bit5_append, bv8_bit6_append]
  have hT := timerWdt_never_shootThrough (TimerWdtState.ofQ st.2.1) timerIn
  rwa [TimerWdtState.toQ_ofQ] at hT

/-- **Theorem T5b (`tv0BioV3_fault_clamps_pwm`):** Asserting `ui_in[5] = 1#1` (`fault_in`)
immediately clamps both physical PWM pins `uo_out[5]` and `uo_out[6]` to `0#1` in 0 cycles. -/
theorem tv0BioV3_fault_clamps_pwm (st : tv0V3SocStateTy.interp) (inp : Tv0SocIn)
    (hFlt : inp.ui_in.extractLsb' 5 1 = 1#1) :
    let uo := (Tv0V3SocOut.ofQ (qTv0BioV3Soc.stepFn st inp.toQ).2).uo_out
    uo.extractLsb' 5 1 = 0#1 ∧ uo.extractLsb' 6 1 = 0#1 := by
  obtain ⟨_, _, _, timerIn, _, _, _, _, _, _, _, hTFlt, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hUo, _, _⟩ := qTv0BioV3Soc_step_proj st inp
  dsimp only
  rw [hUo, bv8_bit5_append, bv8_bit6_append]
  have hT := timerWdt_fault_clamps (TimerWdtState.ofQ st.2.1) timerIn (hTFlt.trans hFlt)
  rw [TimerWdtState.toQ_ofQ] at hT
  exact ⟨hT.1, hT.2.1⟩

/-- **Theorem T5c (`tv0BioV3_wdt_lock_sticky`):** Once `timer.wdtLock = 1#1` (with `rst_n = 1#1`),
no MMIO write can ever clear `wdtLock` or alter `wdtEn`/`wdtWinLo`/`wdtWinHi`. -/
theorem tv0BioV3_wdt_lock_sticky (st : tv0V3SocStateTy.interp) (inp : Tv0SocIn)
    (hRst : inp.rst_n = 1#1) (hLock : (TimerWdtState.ofQ (tv0V3TimerSt st)).wdtLock = 1#1) :
    let tN := TimerWdtState.ofQ (tv0V3TimerSt (qTv0BioV3Soc.stepFn st inp.toQ).1)
    let t0 := TimerWdtState.ofQ (tv0V3TimerSt st)
    tN.wdtLock = 1#1 ∧ tN.wdtEn = t0.wdtEn ∧ tN.wdtWinLo = t0.wdtWinLo ∧
    tN.wdtWinHi = t0.wdtWinHi := by
  obtain ⟨_, _, _, timerIn, _, _, _, _, _, _, hTRst, _, _, _, _, _, _, _,
    _, hTimerN, _, _, _, _, _, _, _, _⟩ := qTv0BioV3Soc_step_proj st inp
  dsimp only [tv0V3TimerSt] at hLock ⊢
  rw [hTimerN]
  have hT := timerWdt_lock_sticky (TimerWdtState.ofQ st.2.1) timerIn (hTRst.trans hRst) hLock
  rwa [TimerWdtState.toQ_ofQ] at hT

/-- **Theorem T6 (`tv0BioV3_core_ct_noninterference`):** Direct SoC-level digital constant-time
noninterference covering ALL RV32E ALU + `Zbb` + `RV32M` (`MUL`/`MULH`/`MULHSU`/`MULHU`) +
`LUI`/`AUIPC`/`FENCE` instructions targeting GPRs `x0..x15`. -/
theorem tv0BioV3_core_ct_noninterference
    (s1 s2 : Tv0ArchState) (instr : BitVec 32) (iv ic : Bool)
    (rdata : BitVec 32) (bioIn : BitVec 8) (cyc : BitVec 32)
    (hPub :
      s1.pc = s2.pc ∧ s1.halted = s2.halted ∧ s1.bioOut = s2.bioOut ∧
      s1.bioDir = s2.bioDir ∧ s1.bioMask = s2.bioMask ∧
      s1.qwaitReq = s2.qwaitReq ∧ s1.qwaitMsk = s2.qwaitMsk)
    (hOpc :
      instrOpcode instr = opcLui ∨ instrOpcode instr = opcAuipc ∨
      instrOpcode instr = opcOpImm ∨ instrOpcode instr = opcOp ∨
      instrOpcode instr = opcMiscM)
    (hRdGpr : isGprIdx (instrRd instr) = true) :
    let r1 := SpecV3.tv0V3Step s1 instr iv ic rdata bioIn cyc
    let r2 := SpecV3.tv0V3Step s2 instr iv ic rdata bioIn cyc
    r1.1.pc = r2.1.pc ∧ r1.1.halted = r2.1.halted ∧
    r1.1.bioOut = r2.1.bioOut ∧ r1.1.bioDir = r2.1.bioDir ∧
    r1.1.bioMask = r2.1.bioMask ∧ r1.1.qwaitReq = r2.1.qwaitReq ∧
    r1.1.qwaitMsk = r2.1.qwaitMsk ∧ r1.2.1 = r2.2.1 ∧ r1.2.2 = r2.2.2 :=
  tv0V3Step_ct_noninterference s1 s2 instr iv ic rdata bioIn cyc
    hPub.1 hPub.2.1 hPub.2.2.1 hPub.2.2.2.1 hPub.2.2.2.2.1 hPub.2.2.2.2.2.1 hPub.2.2.2.2.2.2
    hOpc hRdGpr

/-- **WFE Timer Wake (`tv0BioV3_wfe_timer_wakes`):** When `rst_n = 1`, `ena = 1`, `!core.halted`,
`wfe.wakeTimerEn = 1`, and `timer.cycleCnt = wfe.wakeTarget`, the SoC clears `sleepQ`, sets
`clkEnQ = 1`, and latches `wakeCause[0] = 1`. -/
theorem tv0BioV3_wfe_timer_wakes (st : tv0V3SocStateTy.interp) (inp : Tv0SocIn)
    (hRst : inp.rst_n = 1#1) (hEna : inp.ena = 1#1) (hNotHalt : tv0V3CoreHalt st = 0#1)
    (hTmrEn : (WfeState.ofQ (tv0V3WfeSt st)).wakeTimerEn = 1#1)
    (hMatch : (TimerWdtState.ofQ (tv0V3TimerSt st)).cycleCnt =
              (WfeState.ofQ (tv0V3WfeSt st)).wakeTarget) :
    let wN := WfeState.ofQ (tv0V3WfeSt (qTv0BioV3Soc.stepFn st inp.toQ).1)
    wN.sleepQ = 0#1 ∧ wN.clkEnQ = 1#1 ∧ wN.wakeCause.extractLsb' 0 1 = 1#1 := by
  obtain ⟨_, _, _, timerIn, wfeIn, _, _, _, _, _, _, _, hWRst, hWEna, hWHalt, _, hWCyc, _,
    hWfeN, _, _, _, _, _, _, _, _, _⟩ := qTv0BioV3Soc_step_proj st inp
  have hTmrCyc : (TimerWdtOut.ofQ (qTimerWdt.interp (st.2.1, timerIn.toQ)).2).cycleCnt =
      (TimerWdtState.ofQ st.2.1).cycleCnt := by
    rcases st.2.1 with ⟨cc, wc, we, wl, wlo, whi, wt, pc, ph, pl, ⟨⟩⟩
    rcases timerIn with ⟨rn, flt, wwe, wei, wli, wloi, whii, wp, pe, per, dut, dead⟩
    rfl
  have hW := wfe_timer_wakes (WfeState.ofQ st.1) wfeIn
    (hWRst.trans hRst) (hWEna.trans hEna) (hWHalt.trans hNotHalt)
    hTmrEn ((hWCyc.trans hTmrCyc).trans hMatch)
  rw [WfeState.toQ_ofQ] at hW
  dsimp only [tv0V3WfeSt]
  rw [hWfeN]
  exact ⟨hW.2.1, hW.2.2.1, hW.2.2.2⟩

/-- **WFE Pin Wake (`tv0BioV3_wfe_pin_wakes`):** When `rst_n = 1`, `ena = 1`, `!core.halted`,
and any unmasked synchronized `ui_in[7:0]` pin toggles (including `ui_in[4]` UART RX start-bit),
the SoC clears `sleepQ`, sets `clkEnQ = 1`, and latches `wakeCause[1] = 1`. -/
theorem tv0BioV3_wfe_pin_wakes (st : tv0V3SocStateTy.interp) (inp : Tv0SocIn)
    (hRst : inp.rst_n = 1#1) (hEna : inp.ena = 1#1) (hNotHalt : tv0V3CoreHalt st = 0#1)
    (hPin : let w := WfeState.ofQ (tv0V3WfeSt st)
            ((w.uiSync2 ^^^ w.uiPrev) &&& w.wakePinMask) ≠ 0#8) :
    let wN := WfeState.ofQ (tv0V3WfeSt (qTv0BioV3Soc.stepFn st inp.toQ).1)
    wN.sleepQ = 0#1 ∧ wN.clkEnQ = 1#1 ∧ wN.wakeCause.extractLsb' 1 1 = 1#1 := by
  obtain ⟨_, _, _, _, wfeIn, _, _, _, _, _, _, _, hWRst, hWEna, hWHalt, _, _, _,
    hWfeN, _, _, _, _, _, _, _, _, _⟩ := qTv0BioV3Soc_step_proj st inp
  have hW := wfe_pin_wakes (WfeState.ofQ st.1) wfeIn
    (hWRst.trans hRst) (hWEna.trans hEna) (hWHalt.trans hNotHalt) hPin
  rw [WfeState.toQ_ofQ] at hW
  dsimp only [tv0V3WfeSt]
  rw [hWfeN]
  exact ⟨hW.2.1, hW.2.2.1, hW.2.2.2⟩

/-- **WFE Gated-Bank Stutter Equivalence (`tv0BioV3_gated_stutters_when_asleep`):**
Whenever `rst_n = 1#1` and `st.wfe.clkEnQ = 0#1`, `out.clk_en = 0#1` AND all `1,153` clock-gated
FFs (`core`, `mul`, `qspi`, `uart`, `fsm`, `ir*`, `data*`, `ib*`, `ltb*`) stutter identically! -/
theorem tv0BioV3_gated_stutters_when_asleep (st : tv0V3SocStateTy.interp) (inp : Tv0SocIn)
    (hRst : inp.rst_n = 1#1) (hGate : (WfeState.ofQ (tv0V3WfeSt st)).clkEnQ = 0#1) :
    let res := qTv0BioV3Soc.stepFn st inp.toQ
    (Tv0V3SocOut.ofQ res.2).clk_en = 0#1 ∧ res.1.2.2 = st.2.2 := by
  obtain ⟨_, _, _, _, wfeIn, _, _, _, _, _, _, _, hWRst, _, _, _, _, _,
    _, _, _, _, _, hStutter, hClkEn, _, _, _⟩ := qTv0BioV3Soc_step_proj st inp
  have hOut0 : (WfeOut.ofQ (qWfeCtrl.interp (st.1, wfeIn.toQ)).2).clkEn = 0#1 := by
    have hW := (wfe_gated_stutters_when_clkEn_zero (WfeState.ofQ st.1) wfeIn
      (hWRst.trans hRst) hGate false true () ()).1
    rwa [WfeState.toQ_ofQ] at hW
  exact ⟨hClkEn.trans hOut0, hStutter hOut0⟩

private theorem qWfeCtrl_reset_exact (st : WfeState.qtype.interp) (inp : WfeIn)
    (hRst : inp.rstN = 0#1) :
    (qWfeCtrl.interp (st, inp.toQ)).1 = tv0BioV3ResetState.1 := by
  rcases st with ⟨sq, ce, te, wt, wm, s1, s2, pr, wc, ⟨⟩⟩
  rcases inp with ⟨rn, ena, ch, flt, wdt, cyc, ui, we, sr, tei, wmi, wti, wtwe, cc⟩
  dsimp only at hRst ⊢; subst hRst
  rfl

private theorem qTimerWdt_reset_exact (st : TimerWdtState.qtype.interp) (inp : TimerWdtIn)
    (hRst : inp.rstN = 0#1) :
    (qTimerWdt.interp (st, inp.toQ)).1 = tv0BioV3ResetState.2.1 := by
  rcases st with ⟨cc, wc, we, wl, wlo, whi, wt, pc, ph, pl, ⟨⟩⟩
  rcases inp with ⟨rn, flt, wwe, wei, wli, wloi, whii, wp, pe, per, dut, dead⟩
  dsimp only at hRst ⊢; subst hRst
  have hOr1 : ∀ a : BitVec 1, BitVec.ofBool (0#1 == 0#1) ||| a = 1#1 := by decide
  have hNot0 : (BitVec.ofBool (0#1 == 0#1) != 0#1) = true := rfl
  have h1ne0 : (1#1 != 0#1) = true := rfl
  have hAnd0 : ∀ a : BitVec 1, 0#1 &&& a = 0#1 := by decide
  have hAnd0' : ∀ a : BitVec 1, a &&& 0#1 = 0#1 := by decide
  dsimp only [qTimerWdt, QFns.interp, TimerWdtIn.toQ, TimerWdtState.qtype, TimerWdtOut.qtype,
    tv0BioV3ResetState, TimerWdtState.toQ, QType.default, QType.defaultStruct,
    QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QUnop.interp, QBinop.interp]
  simp only [hOr1, hNot0, h1ne0, hAnd0, hAnd0', ↓reduceIte]
  rfl

private theorem qQspiV3_reset_exact (st : QspiV3State.qtype.interp) (inp : QspiV3In)
    (hRst : inp.rstN = 0#1) :
    (qQspiV3.interp (st, inp.toQ)).1 = tv0BioV3ResetState.2.2.2.2.1 := by
  rcases st with ⟨qs, qfa, qpa, qw, qx, qk, qc, qa, qsa, qd, ⟨⟩⟩
  rcases inp with ⟨rn, rv, rk, ixs, ad, wd, ui⟩
  dsimp only at hRst ⊢; subst hRst
  rfl

private theorem qUart_reset_exact (st : UartState.qtype.interp) (inp : UartIn)
    (hRst : inp.rstN = 0#1) :
    (qUart.interp (st, inp.toQ)).1 = tv0BioV3ResetState.2.2.2.2.2.1 := by
  rcases st with ⟨tb, td, tbi, ts, r1, r2, rb, rd, rbi, rs, rv, rda, ⟨⟩⟩
  rcases inp with ⟨rn, bd, tv, td', rp, rr⟩
  dsimp only at hRst ⊢; subst hRst
  rfl

/-- Packed bit-vector value of `tv0BioV3ResetState` equals `tv0BioV3ResetMask` (`<= std3`). -/
theorem tv0BioV3ResetState_pack_eq_mask :
    (tv0V3SocStateTy.pack tv0BioV3ResetState).toNat = tv0BioV3ResetMask := by
  decide

/-- **Universal Synchronous-to-Async Reset Equivalence (`tv0BioV3_reset_state_exact`, `<= std3`):**
From ANY power-on state `st` and ANY input `inp` with `inp.rst_n = 0#1`, one step of `qTv0BioV3Soc`
deterministically lands on `tv0BioV3ResetState`. -/
theorem tv0BioV3_reset_state_exact (st : tv0V3SocStateTy.interp) (inp : Tv0SocIn)
    (hRst : inp.rst_n = 0#1) :
    (qTv0BioV3Soc.stepFn st inp.toQ).1 = tv0BioV3ResetState := by
  have hStepEq : qTv0BioV3Soc.stepFn st inp.toQ =
      (qTv0BioV3SocBody (var := QType.interp) (fn := QType.interpFn)
        (st, inp.toQ) qRvcDecomp.interp qTv0CoreV3.interp qMulUnit.interp
        qQspiV3.interp qUart.interp qTimerWdt.interp qWfeCtrl.interp).interp := by
    dsimp only [qTv0BioV3Soc, QSeqModule.stepFn, qTv0BioV3SocStep]
    rw [bindQFns_interp, bindQFns_interp, bindQFns_interp, bindQFns_interp,
        bindQFns_interp, bindQFns_interp, bindQFns_interp]
    rfl
  rw [hStepEq]
  have hBind : ∀ (rF : BitVec 16 → RvcOut.qtype.interp)
      (cF : (tv0CoreStateTy.interp × Tv0CoreV3In.qtype.interp) →
            (tv0CoreStateTy.interp × Tv0CoreV3Out.qtype.interp))
      (mF : (MulState.qtype.interp × MulIn.qtype.interp) →
            (MulState.qtype.interp × MulOut.qtype.interp))
      (qF : (QspiV3State.qtype.interp × QspiV3In.qtype.interp) →
            (QspiV3State.qtype.interp × QspiV3Out.qtype.interp))
      (uF : (UartState.qtype.interp × UartIn.qtype.interp) →
            (UartState.qtype.interp × UartOut.qtype.interp))
      (tF : (TimerWdtState.qtype.interp × TimerWdtIn.qtype.interp) →
            (TimerWdtState.qtype.interp × TimerWdtOut.qtype.interp))
      (wF : (WfeState.qtype.interp × WfeIn.qtype.interp) →
            (WfeState.qtype.interp × WfeOut.qtype.interp)),
      ∃ (wI : WfeIn.qtype.interp) (tI : TimerWdtIn.qtype.interp)
        (cI : Tv0CoreV3In.qtype.interp) (mI : MulIn.qtype.interp)
        (qI : QspiV3In.qtype.interp) (uI : UartIn.qtype.interp),
        let ce := (WfeOut.ofQ (wF (st.1, wI)).2).clkEn
        ((qTv0BioV3SocBody (var := QType.interp) (fn := QType.interpFn)
          (st, inp.toQ) rF cF mF qF uF tF wF).interp).1 =
          ( (wF (st.1, wI)).1
          , (tF (st.2.1, tI)).1
          , if (ce != 0#1) = true then (cF (st.2.2.1, cI)).1 else st.2.2.1
          , if (ce != 0#1) = true then (mF (st.2.2.2.1, mI)).1 else st.2.2.2.1
          , if (ce != 0#1) = true then (qF (st.2.2.2.2.1, qI)).1 else st.2.2.2.2.1
          , if (ce != 0#1) = true then (uF (st.2.2.2.2.2.1, uI)).1 else st.2.2.2.2.2.1
          , if (ce != 0#1) = true then 0#3 else st.2.2.2.2.2.2.1
          , if (ce != 0#1) = true then 0#16 else st.2.2.2.2.2.2.2.1
          , if (ce != 0#1) = true then 0#16 else st.2.2.2.2.2.2.2.2.1
          , if (ce != 0#1) = true then 0#1 else st.2.2.2.2.2.2.2.2.2.1
          , if (ce != 0#1) = true then 0#1 else st.2.2.2.2.2.2.2.2.2.2.1
          , if (ce != 0#1) = true then 0#1 else st.2.2.2.2.2.2.2.2.2.2.2.1
          , if (ce != 0#1) = true then 0#1 else st.2.2.2.2.2.2.2.2.2.2.2.2.1
          , if (ce != 0#1) = true then 0#2 else st.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          , if (ce != 0#1) = true then 0#24 else st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          , if (ce != 0#1) = true then 0#32 else st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          , if (ce != 0#1) = true then 0#1 else st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          , if (ce != 0#1) = true then 0x0008#16 else st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          , if (ce != 0#1) = true then 0#1 else st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          , if (ce != 0#1) = true then 0xFF#8 else st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          , if (ce != 0#1) = true then 0#8 else st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          , if (ce != 0#1) = true then 2#3 else st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          , if (ce != 0#1) = true then 0#20 else st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          , if (ce != 0#1) = true then 0#8 else st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          , if (ce != 0#1) = true then 0#16
            else st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          , if (ce != 0#1) = true then 0#16
            else st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          , if (ce != 0#1) = true then 0#16
            else st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          , if (ce != 0#1) = true then 0#16
            else st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          , if (ce != 0#1) = true then 0#16
            else st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          , if (ce != 0#1) = true then 0#16
            else st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          , if (ce != 0#1) = true then 0#16
            else st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          , if (ce != 0#1) = true then 0#16
            else st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          , if (ce != 0#1) = true then 0#1
            else st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          , if (ce != 0#1) = true then 0#23
            else st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          , if (ce != 0#1) = true then 0#30
            else st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          , () ) ∧
        (WfeIn.ofQ wI).rstN = 0#1 ∧ (TimerWdtIn.ofQ tI).rstN = 0#1 ∧
        (Tv0CoreV3In.ofQ cI).rstN = 0#1 ∧ (MulIn.ofQ mI).rstN = 0#1 ∧
        (QspiV3In.ofQ qI).rstN = 0#1 ∧ (UartIn.ofQ uI).rstN = 0#1 := by
    intro rF cF mF qF uF tF wF
    rcases st with ⟨wfe, timer, core, mul, qspi, uart, fsm, irLo, irHi, irC, irV,
      dLd, dFl, dSz, dA, dW, mWe, uB, pE, pP, pD, pDd, ibT, ibV,
      b0, b1, b2, b3, b4, b5, b6, b7, lV, lP, lI, ⟨⟩⟩
    rcases inp with ⟨ui, uio, ena, rn⟩
    dsimp only at hRst ⊢
    subst hRst
    have hNot0 : (BitVec.ofBool (0#1 == 0#1) != 0#1) = true := rfl
    dsimp only [qTv0BioV3SocBody, Tv0SocIn.toQ, tv0V3SocStateTy,
      Tv0CoreV3In.ofQ, Tv0CoreV3In.qtype, MulIn.ofQ, MulIn.qtype,
      QspiV3In.ofQ, QspiV3In.qtype, UartIn.ofQ, UartIn.qtype,
      TimerWdtIn.ofQ, TimerWdtIn.qtype, WfeIn.ofQ, WfeIn.qtype, WfeOut.ofQ,
      QType.default, QType.defaultStruct,
      QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QUnop.interp, QBinop.interp]
    simp only [bv_cast_rfl, hNot0, ↓reduceIte]
    exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨wI, tI, cI, mI, qI, uI, hEq, hwR, htR, hcR, hmR, hqR, huR⟩ :=
    hBind qRvcDecomp.interp qTv0CoreV3.interp qMulUnit.interp qQspiV3.interp
      qUart.interp qTimerWdt.interp qWfeCtrl.interp
  have hClk : (WfeOut.ofQ (qWfeCtrl.interp (st.1, wI)).2).clkEn = 1#1 := by
    have h := (wfe_rst_forces_clkEn (WfeState.ofQ st.1) (WfeIn.ofQ wI) hwR).1
    rwa [WfeIn.toQ_ofQ, WfeState.toQ_ofQ] at h
  have hW : (qWfeCtrl.interp (st.1, wI)).1 = tv0BioV3ResetState.1 := by
    have h := qWfeCtrl_reset_exact st.1 (WfeIn.ofQ wI) hwR
    rwa [WfeIn.toQ_ofQ] at h
  have hT : (qTimerWdt.interp (st.2.1, tI)).1 = tv0BioV3ResetState.2.1 := by
    have h := qTimerWdt_reset_exact st.2.1 (TimerWdtIn.ofQ tI) htR
    rwa [TimerWdtIn.toQ_ofQ] at h
  have hC : (qTv0CoreV3.interp (st.2.2.1, cI)).1 = coreStateReset := by
    have h := qTv0CoreV3_reset_clears st.2.2.1 (Tv0CoreV3In.ofQ cI) hcR
    rwa [Tv0CoreV3In.toQ_ofQ] at h
  have hM : (qMulUnit.interp (st.2.2.2.1, mI)).1 = mulStateReset.toQ := by
    have h := (qMulUnit_reset_clears (MulState.ofQ st.2.2.2.1) (MulIn.ofQ mI) hmR).1
    dsimp only [mulStep] at h
    rw [MulState.toQ_ofQ, MulIn.toQ_ofQ] at h
    have h' := congrArg MulState.toQ h
    rwa [MulState.toQ_ofQ] at h'
  have hQ : (qQspiV3.interp (st.2.2.2.2.1, qI)).1 = tv0BioV3ResetState.2.2.2.2.1 := by
    have h := qQspiV3_reset_exact st.2.2.2.2.1 (QspiV3In.ofQ qI) hqR
    rwa [QspiV3In.toQ_ofQ] at h
  have hU : (qUart.interp (st.2.2.2.2.2.1, uI)).1 = tv0BioV3ResetState.2.2.2.2.2.1 := by
    have h := qUart_reset_exact st.2.2.2.2.2.1 (UartIn.ofQ uI) huR
    rwa [UartIn.toQ_ofQ] at h
  rw [hEq, hClk, hW, hT, hC, hM, hQ, hU]
  rfl

/-- **Exact Packed Reset-Mask Theorem (`tv0BioV3ResetMask_eq_packed_reset`, `<= std3`):**
For EVERY state `st` and EVERY input `inp` with `inp.rst_n = 0#1`, the packed `1,301`-bit
next state of `qTv0BioV3Soc` equals `tv0BioV3ResetMask` (matching `Tv0BioV3IhpCert` `invGoldMask`
and justifying the XOR-masked active-low asynchronous reset in `tv0BioV3IhpAsyncVerilog2001`). -/
theorem tv0BioV3ResetMask_eq_packed_reset (st : tv0V3SocStateTy.interp) (inp : Tv0SocIn)
    (hRst : inp.rst_n = 0#1) :
    (tv0V3SocStateTy.pack (qTv0BioV3Soc.stepFn st inp.toQ).1).toNat = tv0BioV3ResetMask := by
  rw [tv0BioV3_reset_state_exact st inp hRst, tv0BioV3ResetState_pack_eq_mask]

#assert_std3 tv0BioV3_layout
#assert_std3 qTv0BioV3Soc_wf
#assert_std3 tv0BioV3ModPkg_calleesOk
#assert_std3 tv0BioV3_rst_releases_uio
#assert_std3 tv0BioV3_dis_releases_uio
#assert_std3 tv0BioV3_halt_absorbing
#assert_std3 tv0BioV3_core_step_refines_spec
#assert_std3 tv0BioV3_flash_read_only
#assert_std3 tv0BioV3_pwm_never_shootThrough
#assert_std3 tv0BioV3_fault_clamps_pwm
#assert_std3 tv0BioV3_wdt_lock_sticky
#assert_std3 tv0BioV3_core_ct_noninterference
#assert_std3 tv0BioV3_wfe_timer_wakes
#assert_std3 tv0BioV3_wfe_pin_wakes
#assert_std3 tv0BioV3_gated_stutters_when_asleep
#assert_std3 tv0BioV3ResetState_pack_eq_mask
#assert_std3 tv0BioV3_reset_state_exact
#assert_std3 tv0BioV3ResetMask_eq_packed_reset

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SocV3
