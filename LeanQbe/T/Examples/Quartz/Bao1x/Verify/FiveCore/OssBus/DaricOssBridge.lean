/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.AmbaBus
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Open-Source Daric AHB→APB & AHB-Sync Bridges (`oss-sim`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.DaricOssBridge`)

Bit-exact Tier-0 (`<= std3`) Quartz RTL models and behavioral refinement theorems for the
Path 2 open-source AMBA replacement bridges from `baochip/baochip-1x` (`oss-sim` @ `40a7b05be`):

1. **`qOssAhbToApb` (`56` FF exact):**
   Models `rtl/modules/amba/rtl/oss_ahb_to_apb.sv` (`ADDRWIDTH=16`, `REGISTER_RDATA=1`,
   `REGISTER_WDATA=0`), matching Yosys-0.65 `oss_ahb_to_apb_gl.v` (`56` `DFF_ARST_N` async
   active-low `HRESETn`, `96` non-clock PI bits, `93` PO bits) bit-for-bit on all reachable
   and unreachable states (`state_q = 3'b111` matching synthesized `IDLE`/`OKAY`/`ERR2`).
2. **`qApbMux16` (`0` FF) & `qOssAhbToApbBioMux` (`56` FF exact):**
   Models `amba_components.sv` `apb_mux #(PAW=16, DECAW=4, DW=32)` (`1→16` decoder on
   `PADDR[15:12]` routing `apbper[4]` = `bio_bdma.apbs`, `apbper[5..8]` = `apbs_imem[0..3]`,
   `apbper[9..12]` = `apbs_fifo[0..3]`) composed with `qOssAhbToApb`, matching
   `oss_ahb_to_apb_bio_mux_gl.v` (`56` FF, `606` non-clock PI bits, `104` PO bits) bit-for-bit.
3. **`qOssAhbToAhbSyncB0` (`83` FF) & `qOssAhbToAhbSync` (`91` FF, `BURST=1`):**
   Models `rtl/modules/amba/rtl/oss_ahb_to_ahb_sync.sv` (+ `oss_ahb_to_ahb_sync_err_canc.sv`),
   matching `oss_ahb_to_ahb_sync_b0_gl.v` (`82` `DFF_ARST_N` + `1` `DFF_ASET_N`) and
   `oss_ahb_to_ahb_sync_b1_gl.v` (`89` `DFF_ARST_N` + `2` `DFF_ASET_N`) bit-for-bit.
4. **Behavioral Refinement Theorems (`<= std3`):**
   - `qOssAhbToApbBioMux_write_exact` and `qOssAhbToApbBioMux_read_exact`: aligned AHB
     `NONSEQ` writes/reads to `IsBioM0Addr addr` (`0x5012_4000..0x5012_CFFF`) drive exact
     1-cycle APB `SETUP` + `ACCESS` solely on `decodeBioPort addr` with exact `PADDR[11:0]`,
     `PWDATA`/`HRDATA`, `PSTRB`, zero activity on all other 15 ports, and `HREADYOUT=1, HRESP=0`.
   - `qOssAhbToAhbSync_single_exact` and `qOssAhbToAhbSyncB0_single_exact`: single `NONSEQ`
     AHB writes and reads pass faithfully with preserved `HADDR`, `HWRITE`, `HWDATA`, `HRDATA`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

public section

/-! ## 1. `oss_ahb_to_apb` (`56` FF) & `apb_mux` (`1→16`) Schemas -/

-- State of `oss_ahb_to_apb` (`ADDRWIDTH=16, REGISTER_RDATA=1, REGISTER_WDATA=0`, `56` FF).
-- All 56 flops use asynchronous active-low `HRESETn` clearing to `0`.
quartz_struct! OssAhbToApbState where
  state_q  : BitVec 3
  addr_q   : BitVec 14
  wr_q     : BitVec 1
  pprot_q  : BitVec 2
  pstrb_q  : BitVec 4
  rwdata_q : BitVec 32

-- Inputs to `oss_ahb_to_apb` (`96` non-clock PI bits).
quartz_struct! OssAhbToApbIn where
  hresetn : BitVec 1
  pclken  : BitVec 1
  hsel    : BitVec 1
  haddr   : BitVec 16
  htrans  : BitVec 2
  hsize   : BitVec 3
  hprot   : BitVec 4
  hwrite  : BitVec 1
  hready  : BitVec 1
  hwdata  : BitVec 32
  prdata  : BitVec 32
  pready  : BitVec 1
  pslverr : BitVec 1

-- Outputs of `oss_ahb_to_apb` (`93` PO bits).
quartz_struct! OssAhbToApbOut where
  hreadyout : BitVec 1
  hrdata    : BitVec 32
  hresp     : BitVec 1
  paddr     : BitVec 16
  penable   : BitVec 1
  pwrite    : BitVec 1
  pstrb     : BitVec 4
  pprot     : BitVec 3
  pwdata    : BitVec 32
  psel      : BitVec 1
  apbactive : BitVec 1

-- Inputs to combinational `apb_mux` (`1→16`, `PAW=16, DECAW=4, DW=32`, `561` bits).
quartz_struct! ApbMux16In where
  raw_paddr   : BitVec 16
  raw_psel    : BitVec 1
  prdata_vec  : QVec (BitVec 32) 16
  pready_vec  : BitVec 16
  pslverr_vec : BitVec 16

-- Outputs of combinational `apb_mux` (`1→16`, `62` bits).
quartz_struct! ApbMux16Out where
  psel_vec    : BitVec 16
  paddr       : BitVec 12
  raw_prdata  : BitVec 32
  raw_pready  : BitVec 1
  raw_pslverr : BitVec 1

-- Inputs to composed `oss_ahb_to_apb_bio_mux` (`606` non-clock PI bits).
quartz_struct! OssAhbToApbBioMuxIn where
  hresetn     : BitVec 1
  pclken      : BitVec 1
  hsel        : BitVec 1
  haddr       : BitVec 16
  htrans      : BitVec 2
  hsize       : BitVec 3
  hprot       : BitVec 4
  hwrite      : BitVec 1
  hready      : BitVec 1
  hwdata      : BitVec 32
  prdata_vec  : QVec (BitVec 32) 16
  pready_vec  : BitVec 16
  pslverr_vec : BitVec 16

-- Outputs of composed `oss_ahb_to_apb_bio_mux` (`104` PO bits).
quartz_struct! OssAhbToApbBioMuxOut where
  hreadyout : BitVec 1
  hrdata    : BitVec 32
  hresp     : BitVec 1
  psel_vec  : BitVec 16
  paddr     : BitVec 12
  penable   : BitVec 1
  pwrite    : BitVec 1
  pstrb     : BitVec 4
  pprot     : BitVec 3
  pwdata    : BitVec 32
  apbactive : BitVec 1

/-! ## 2. `oss_ahb_to_ahb_sync` (`83` FF `BURST=0`, `91` FF `BURST=1`) Schemas -/

-- State of `oss_ahb_to_ahb_sync` (`AW=32, DW=32, MW=4, BURST=0`, `83` FF).
-- Async active-low `HRESETn`: `fsm_q` resets to `IDLE = 4'b0100` (`fsm_q[2]` = `DFF_ASET_N`),
-- all other `82` flops clear to `0` (`DFF_ARST_N`).
quartz_struct! OssAhbToAhbSyncB0State where
  fsm_q              : BitVec 4
  lock_trans_valid_q : BitVec 1
  haddr_q            : BitVec 32
  hwrite_q           : BitVec 1
  hsize_q            : BitVec 2
  hprot_q            : BitVec 4
  hmaster_q          : BitVec 4
  hmastlock_q        : BitVec 1
  hold_htrans_msb_q  : BitVec 1
  hdata_q            : BitVec 32
  htransm_msb_q      : BitVec 1

-- State of `oss_ahb_to_ahb_sync` (`AW=32, DW=32, MW=4, BURST=1`, `91` FF).
-- Async active-low `HRESETn`: `fsm_q` resets to `IDLE = 4'b0100` (`fsm_q[2]` = `DFF_ASET_N`),
-- `ec_gen_q` resets to `IDLE = 2'b01` (`ec_gen_q[0]` = `DFF_ASET_N`), all other `89` flops
-- clear to `0` (`DFF_ARST_N`).
quartz_struct! OssAhbToAhbSyncState where
  fsm_q              : BitVec 4
  lock_trans_valid_q : BitVec 1
  haddr_q            : BitVec 32
  hwrite_q           : BitVec 1
  hsize_q            : BitVec 2
  hprot_q            : BitVec 4
  hmaster_q          : BitVec 4
  hmastlock_q        : BitVec 1
  hold_htrans_q      : BitVec 2
  hdata_q            : BitVec 32
  htransm_q          : BitVec 2
  hburst_q           : BitVec 3
  ec_control_q       : BitVec 1
  ec_gen_q           : BitVec 2

-- Inputs to `oss_ahb_to_ahb_sync` (`119` non-clock PI bits).
quartz_struct! OssAhbToAhbSyncIn where
  hresetn    : BitVec 1
  hsels      : BitVec 1
  haddrs     : BitVec 32
  htranss    : BitVec 2
  hsizes     : BitVec 3
  hwrites    : BitVec 1
  hreadys    : BitVec 1
  hprots     : BitVec 4
  hmasters   : BitVec 4
  hmastlocks : BitVec 1
  hwdatas    : BitVec 32
  hbursts    : BitVec 3
  hreadym    : BitVec 1
  hrespm     : BitVec 1
  hrdatam    : BitVec 32

-- Outputs of `oss_ahb_to_ahb_sync` (`116` PO bits).
quartz_struct! OssAhbToAhbSyncOut where
  hreadyouts : BitVec 1
  hresps     : BitVec 1
  hrdatas    : BitVec 32
  haddrm     : BitVec 32
  htransm    : BitVec 2
  hsizem     : BitVec 3
  hwritem    : BitVec 1
  hprotm     : BitVec 4
  hmasterm   : BitVec 4
  hmastlockm : BitVec 1
  hwdatam    : BitVec 32
  hburstm    : BitVec 3

/-! ## 3. Exact Flop-Count & Padding-Freedom Certificates (`<= std3`) -/

theorem daricOssBridge_dims :
    (OssAhbToApbState.qtype.size = 56 ∧ OssAhbToApbState.qtype.hasNoPadding = true) ∧
    (OssAhbToApbIn.qtype.size = 96 ∧ OssAhbToApbOut.qtype.size = 93) ∧
    (OssAhbToApbBioMuxIn.qtype.size = 606 ∧ OssAhbToApbBioMuxOut.qtype.size = 104) ∧
    (OssAhbToAhbSyncB0State.qtype.size = 83 ∧
      OssAhbToAhbSyncB0State.qtype.hasNoPadding = true) ∧
    (OssAhbToAhbSyncState.qtype.size = 91 ∧
      OssAhbToAhbSyncState.qtype.hasNoPadding = true) ∧
    (OssAhbToAhbSyncIn.qtype.size = 119 ∧ OssAhbToAhbSyncOut.qtype.size = 116) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem ossAhbToApbState_size : OssAhbToApbState.qtype.size = 56 := rfl
theorem ossAhbToAhbSyncB0State_size : OssAhbToAhbSyncB0State.qtype.size = 83 := rfl
theorem ossAhbToAhbSyncState_size : OssAhbToAhbSyncState.qtype.size = 91 := rfl

/-! ## 4. Quartz RTL Models: `qOssAhbToApb`, `qApbMux16`, `qOssAhbToApbBioMux` -/

/-- Single-cycle step for `oss_ahb_to_apb` (`ADDRWIDTH=16, REGISTER_RDATA=1, REGISTER_WDATA=0`,
`56` FF). Matches `oss_ahb_to_apb_gl.v` bit-for-bit across all 8 `state_q` encodings. -/
@[expose] def stepOssAhbToApb {var fn}
    (st : QExpr var fn OssAhbToApbState.qtype)
    (inp : QExpr var fn OssAhbToApbIn.qtype) :
    QEExpr var fn (.pair OssAhbToApbState.qtype OssAhbToApbOut.qtype) :=
  (quartz|
    let s := $st
    let i := $inp
    let sq := s.state_q
    let slaveSel := i.hsel && i.htrans[1] && i.hready
    let isWait   := sq == 1#3
    let isSetup  := sq == 2#3
    let isAccess := sq == 3#3
    let isErr1   := sq == 5#3
    let isErr2   := sq == 6#3
    let apbEnd   := isAccess && i.pready
    let pprotD : .bits 2 := (!i.hprot[0]) ++ i.hprot[1]
    let h0 := i.haddr[0]
    let h1 := i.haddr[1]
    let hs0 := i.hsize[0]
    let hs1 := i.hsize[1]
    let st0 := i.hwrite && (hs1 || (hs0 && !h1) || (!h1 && !h0))
    let st1 := i.hwrite && (hs1 || (hs0 && !h1) || (!h1 && h0))
    let st2 := i.hwrite && (hs1 || (hs0 && h1) || (h1 && !h0))
    let st3 := i.hwrite && (hs1 || (hs0 && h1) || (h1 && h0))
    let pstrbD : .bits 4 := st3 ++ st2 ++ st1 ++ st0
    let startOrWait := i.pclken && slaveSel
    let idleNext : .bits 3 :=
      if startOrWait then 2#3 else if slaveSel then 1#3 else 0#3
    let stateD : .bits 3 :=
      if isWait then (if i.pclken then 2#3 else 1#3)
      else if isSetup then (if i.pclken then 3#3 else 2#3)
      else if isAccess then
        (if i.pready && i.pslverr && i.pclken then 5#3
         else if i.pready && !i.pslverr && i.pclken then 4#3
         else 3#3)
      else if isErr1 then 6#3
      else idleNext
    let nxt : OssAhbToApbState :=
      if !i.hresetn then default
      else
        { state_q  := stateD
        , addr_q   := if slaveSel then i.haddr[15:2] else s.addr_q
        , wr_q     := if slaveSel then i.hwrite else s.wr_q
        , pprot_q  := if slaveSel then pprotD else s.pprot_q
        , pstrb_q  := if slaveSel then pstrbD else s.pstrb_q
        , rwdata_q := if apbEnd && i.pclken then i.prdata else s.rwdata_q }
    let paddrOut : .bits 16 := s.addr_q ++ 0#2
    let pprotOut : .bits 3  := s.pprot_q[1] ++ 0#1 ++ s.pprot_q[0]
    let hreadyOut := if sq[1] then sq[2] else !sq[0]
    let pselOut   := isSetup || isAccess
    let hrespOut  := isErr1 || isErr2
    let apbActOut := (i.hsel && i.htrans[1]) || (sq != 0#3)
    let out : OssAhbToApbOut :=
      { hreadyout := hreadyOut
      , hrdata    := s.rwdata_q
      , hresp     := hrespOut
      , paddr     := paddrOut
      , penable   := isAccess
      , pwrite    := s.wr_q
      , pstrb     := s.pstrb_q
      , pprot     := pprotOut
      , pwdata    := i.hwdata
      , psel      := pselOut
      , apbactive := apbActOut }
    (nxt, out))

/-- Standalone `QSeqModule` for `oss_ahb_to_apb` (`56` FF, async active-low `HRESETn`). -/
@[expose] def qOssAhbToApb :
    QSeqModule OssAhbToApbIn.qtype OssAhbToApbState.qtype OssAhbToApbOut.qtype :=
  mkSeq "oss_ahb_to_apb" fun {_ _} =>
    (quartz|
      fn step (arg) :=
        let (st, inp) := arg
        $stepOssAhbToApb(st, inp))

/-- PHOAS well-formedness certificate for `qOssAhbToApb` (`<= std3`). -/
theorem qOssAhbToApb_wf : qOssAhbToApb.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

/-- Combinational 1→16 one-hot enable decoder (`PSEL_VEC[i] = en & (dec == i)`). -/
@[expose] def qOneHot16 {var fn}
    (en : QExpr var fn .bool) (dec : QExpr var fn (.bits 4)) : QEExpr var fn (.bits 16) :=
  (quartz|
    let e := $en
    let d := $dec
    let s0  := e && (d == 0#4)
    let s1  := e && (d == 1#4)
    let s2  := e && (d == 2#4)
    let s3  := e && (d == 3#4)
    let s4  := e && (d == 4#4)
    let s5  := e && (d == 5#4)
    let s6  := e && (d == 6#4)
    let s7  := e && (d == 7#4)
    let s8  := e && (d == 8#4)
    let s9  := e && (d == 9#4)
    let s10 := e && (d == 10#4)
    let s11 := e && (d == 11#4)
    let s12 := e && (d == 12#4)
    let s13 := e && (d == 13#4)
    let s14 := e && (d == 14#4)
    let s15 := e && (d == 15#4)
    s15 ++ s14 ++ s13 ++ s12 ++ s11 ++ s10 ++ s9 ++ s8 ++
    s7 ++ s6 ++ s5 ++ s4 ++ s3 ++ s2 ++ s1 ++ s0)

/-- Combinational body of `apb_mux #(PAW=16, DECAW=4, DW=32)` (`1→16`). -/
@[expose] def apbMux16Body {var fn}
    (inp : QExpr var fn ApbMux16In.qtype) : QEExpr var fn ApbMux16Out.qtype :=
  (quartz|
    let i := $inp
    let dec := i.raw_paddr[15:12]
    let pselVec := $qOneHot16(i.raw_psel, dec)
    let rawPready  := (i.pready_vec &&& pselVec) != 0#16
    let rawPslverr := (i.pslverr_vec &&& pselVec) != 0#16
    let rawPrdata  := if i.raw_psel then i.prdata_vec[dec] else 0#32
    { psel_vec    := pselVec
    , paddr       := i.raw_paddr[11:0]
    , raw_prdata  := rawPrdata
    , raw_pready  := rawPready
    , raw_pslverr := rawPslverr : ApbMux16Out })

/-- Standalone combinational `QCombModule` for `apb_mux` (`1→16`, `0` FF). -/
@[expose] def qApbMux16 : QCombModule ApbMux16In.qtype ApbMux16Out.qtype :=
  mkCombE "apb_mux_16" fun inp => apbMux16Body (.var inp)

/-- PHOAS well-formedness certificate for `qApbMux16` (`<= std3`). -/
theorem qApbMux16_wf : qApbMux16.Wf :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

/-- Composed `QSeqModule` for `oss_ahb_to_apb_bio_mux` (`56` FF exact).
Reuses `qApbMux16` and `qOssAhbToApb` via `bindQFns`: notice `raw_paddr` and `raw_psel` are
Moore outputs of `st`, so `apb_mux` resolves `raw_prdata`/`raw_pready`/`raw_pslverr` with
zero combinational loop before feeding `qOssAhbToApb`. -/
@[expose] def qOssAhbToApbBioMux :
    QSeqModule OssAhbToApbBioMuxIn.qtype OssAhbToApbState.qtype OssAhbToApbBioMuxOut.qtype :=
  mkSeq "oss_ahb_to_apb_bio_mux" fun {var fn} =>
    bindQFns (qApbMux16.body var fn) fun muxFn =>
    bindQFns (qOssAhbToApb.step var fn) fun bdgStep =>
      (quartz|
        fn step (arg : .pair OssAhbToApbState.qtype OssAhbToApbBioMuxIn.qtype) :
            .pair OssAhbToApbState.qtype OssAhbToApbBioMuxOut.qtype :=
          let (s, i) := arg
          let rawPaddr : .bits 16 := s.addr_q ++ 0#2
          let rawPsel  := (s.state_q == 2#3) || (s.state_q == 3#3)
          let muxIn : ApbMux16In :=
            { raw_paddr   := rawPaddr
            , raw_psel    := rawPsel
            , prdata_vec  := i.prdata_vec
            , pready_vec  := i.pready_vec
            , pslverr_vec := i.pslverr_vec }
          let muxOut := muxFn(muxIn)
          let bdgIn : OssAhbToApbIn :=
            { hresetn := i.hresetn
            , pclken  := i.pclken
            , hsel    := i.hsel
            , haddr   := i.haddr
            , htrans  := i.htrans
            , hsize   := i.hsize
            , hprot   := i.hprot
            , hwrite  := i.hwrite
            , hready  := i.hready
            , hwdata  := i.hwdata
            , prdata  := muxOut.raw_prdata
            , pready  := muxOut.raw_pready
            , pslverr := muxOut.raw_pslverr }
          let bdgRes := bdgStep(s, bdgIn)
          let bOut := bdgRes.2
          let out : OssAhbToApbBioMuxOut :=
            { hreadyout := bOut.hreadyout
            , hrdata    := bOut.hrdata
            , hresp     := bOut.hresp
            , psel_vec  := muxOut.psel_vec
            , paddr     := muxOut.paddr
            , penable   := bOut.penable
            , pwrite    := bOut.pwrite
            , pstrb     := bOut.pstrb
            , pprot     := bOut.pprot
            , pwdata    := bOut.pwdata
            , apbactive := bOut.apbactive }
          (bdgRes.1, out))

/-- O(1) modular PHOAS well-formedness certificate for `qOssAhbToApbBioMux` (`<= std3`). -/
theorem qOssAhbToApbBioMux_wf : qOssAhbToApbBioMux.Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  unfold qOssAhbToApbBioMux mkSeq
  dsimp only
  refine FastWf.QFnsRel.bindClosed qApbMux16_wf fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qOssAhbToApb_wf.1 fun _ _ => ?_
  fast_quartz_wf

/-- Canonical reset state of `qOssAhbToApb` and `qOssAhbToApbBioMux` (`56` FF cleared to `0`). -/
@[expose] def ossAhbToApbResetState : OssAhbToApbState :=
  { state_q := 0#3, addr_q := 0#14, wr_q := 0#1,
    pprot_q := 0#2, pstrb_q := 0#4, rwdata_q := 0#32 }

/-! ## 5. Quartz RTL Models: `qOssAhbToAhbSyncB0` (`83` FF) & `qOssAhbToAhbSync` (`91` FF) -/

/-- Single-cycle step for `oss_ahb_to_ahb_sync` (`AW=32, DW=32, MW=4, BURST=0`, `83` FF).
Matches `oss_ahb_to_ahb_sync_b0_gl.v` bit-for-bit across all 16 `fsm_q` encodings. -/
@[expose] def stepOssAhbToAhbSyncB0 {var fn}
    (st : QExpr var fn OssAhbToAhbSyncB0State.qtype)
    (inp : QExpr var fn OssAhbToAhbSyncIn.qtype) :
    QEExpr var fn (.pair OssAhbToAhbSyncB0State.qtype OssAhbToAhbSyncOut.qtype) :=
  (quartz|
    let s := $st
    let i := $inp
    let fq := s.fsm_q
    let addrDone  := i.hsels && i.htranss[1] && i.hreadys
    let unlockCond := (i.hsels && !i.hmastlocks) || !i.hsels
    let unlockVld := i.hreadys && s.lock_trans_valid_q && unlockCond
    let isUnlock  := fq == 0#4
    let isReq     := fq == 1#4
    let isData    := fq == 2#4
    let isErr1    := fq == 8#4
    let idleNext : .bits 4 :=
      if !addrDone then 4#4 else if unlockVld then 0#4 else 1#4
    let fsmD : .bits 4 :=
      if isUnlock then 1#4
      else if isReq then 2#4
      else if isData then (if i.hrespm then 8#4 else if i.hreadym then 6#4 else 2#4)
      else if isErr1 then 12#4
      else idleNext
    let reqLoad  := fsmD == 1#4
    let rdataUpd := isData && !s.hwrite_q && i.hreadym
    let wdataUpd := isReq && s.hwrite_q
    let lockNext :=
      if addrDone && i.hmastlocks then true
      else if i.hreadys && unlockCond then false
      else s.lock_trans_valid_q
    let htransMsbD :=
      if unlockVld then false
      else if reqLoad then (if isUnlock then s.hold_htrans_msb_q else i.htranss[1])
      else false
    let dataNext :=
      if wdataUpd then i.hwdatas else if rdataUpd then i.hrdatam else s.hdata_q
    let rstSt : OssAhbToAhbSyncB0State :=
      { fsm_q := 4#4, lock_trans_valid_q := false, haddr_q := 0#32, hwrite_q := false
      , hsize_q := 0#2, hprot_q := 0#4, hmaster_q := 0#4, hmastlock_q := false
      , hold_htrans_msb_q := false, hdata_q := 0#32, htransm_msb_q := false }
    let nxt : OssAhbToAhbSyncB0State :=
      if !i.hresetn then rstSt
      else
        { fsm_q              := fsmD
        , lock_trans_valid_q := lockNext
        , haddr_q            := if addrDone then i.haddrs else s.haddr_q
        , hwrite_q           := if addrDone then i.hwrites else s.hwrite_q
        , hsize_q            := if addrDone then i.hsizes[1:0] else s.hsize_q
        , hprot_q            := if addrDone then i.hprots else s.hprot_q
        , hmaster_q          := if addrDone then i.hmasters else s.hmaster_q
        , hmastlock_q        := if addrDone || unlockVld then i.hmastlocks else s.hmastlock_q
        , hold_htrans_msb_q  := if addrDone then i.htranss[1] else s.hold_htrans_msb_q
        , hdata_q            := dataNext
        , htransm_msb_q      := if i.hreadym then htransMsbD else s.htransm_msb_q }
    let htransmOut : .bits 2 := s.htransm_msb_q ++ 0#1
    let hsizemOut  : .bits 3 := 0#1 ++ s.hsize_q
    let out : OssAhbToAhbSyncOut :=
      { hreadyouts := fq[2]
      , hresps     := fq[3]
      , hrdatas    := s.hdata_q
      , haddrm     := s.haddr_q
      , htransm    := htransmOut
      , hsizem     := hsizemOut
      , hwritem    := s.hwrite_q
      , hprotm     := s.hprot_q
      , hmasterm   := s.hmaster_q
      , hmastlockm := s.hmastlock_q
      , hwdatam    := s.hdata_q
      , hburstm    := 0#3 }
    (nxt, out))

/-- Standalone `QSeqModule` for `oss_ahb_to_ahb_sync` (`BURST=0`, `83` FF). -/
@[expose] def qOssAhbToAhbSyncB0 :
    QSeqModule OssAhbToAhbSyncIn.qtype OssAhbToAhbSyncB0State.qtype OssAhbToAhbSyncOut.qtype :=
  mkSeq "oss_ahb_to_ahb_sync_b0" fun {_ _} =>
    (quartz|
      fn step (arg) :=
        let (st, inp) := arg
        $stepOssAhbToAhbSyncB0(st, inp))

theorem qOssAhbToAhbSyncB0_wf : qOssAhbToAhbSyncB0.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

/-- Single-cycle step for `oss_ahb_to_ahb_sync` (`AW=32, DW=32, MW=4, BURST=1`, `91` FF),
including the `oss_ahb_to_ahb_sync_err_canc` burst error-cancel gasket. Matches
`oss_ahb_to_ahb_sync_b1_gl.v` bit-for-bit across all reachable and unreachable states. -/
@[expose] def stepOssAhbToAhbSync {var fn}
    (st : QExpr var fn OssAhbToAhbSyncState.qtype)
    (inp : QExpr var fn OssAhbToAhbSyncIn.qtype) :
    QEExpr var fn (.pair OssAhbToAhbSyncState.qtype OssAhbToAhbSyncOut.qtype) :=
  (quartz|
    let s := $st
    let i := $inp
    let fq := s.fsm_q
    -- Embedded `oss_ahb_to_ahb_sync_err_canc` (`HCLKEN = 1`)
    let beatOn   := (s.htransm_q == 1#2) || (s.htransm_q == 3#2)
    let errReady := (s.ec_gen_q == 1#2) || (s.ec_gen_q == 3#2)
    let errResp  := (s.ec_gen_q == 2#2) || (s.ec_gen_q == 3#2)
    let hreadyEc := if s.ec_control_q then errReady else i.hreadym
    let hrespEc  := if s.ec_control_q then errResp else i.hrespm
    let htransEc : .bits 2 :=
      if !s.ec_control_q || (s.htransm_q == 2#2) then s.htransm_q else 0#2
    let ecCtrlD :=
      if !s.ec_control_q then (i.hrespm && beatOn)
      else !(!beatOn && errReady)
    let ecGenD : .bits 2 :=
      if s.ec_gen_q == 2#2 then 3#2
      else if s.ec_gen_q == 3#2 then (if s.htransm_q == 3#2 then 2#2 else 1#2)
      else (if i.hrespm then 3#2
            else if (s.htransm_q == 3#2) && s.ec_control_q then 2#2
            else 1#2)
    -- Main bridge FSM & datapath
    let addrDone   := i.hsels && i.htranss[1] && i.hreadys
    let unlockCond := (i.hsels && !i.hmastlocks) || !i.hsels
    let unlockVld  := i.hreadys && s.lock_trans_valid_q && unlockCond
    let isUnlock   := fq == 0#4
    let isReq      := fq == 1#4
    let isData     := fq == 2#4
    let isErr1     := fq == 8#4
    let idleNext : .bits 4 :=
      if !addrDone then 4#4 else if unlockVld then 0#4 else 1#4
    let fsmD : .bits 4 :=
      if isUnlock then 1#4
      else if isReq then 2#4
      else if isData then (if hrespEc then 8#4 else if hreadyEc then 6#4 else 2#4)
      else if isErr1 then 12#4
      else idleNext
    let reqLoad   := fsmD == 1#4
    let rdataUpd  := isData && !s.hwrite_q && hreadyEc
    let wdataUpd  := isReq && s.hwrite_q
    let forceBusy := i.htranss[0] && i.hsels
    let addrLoad  := addrDone || (isReq && forceBusy)
    let lockNext :=
      if addrDone && i.hmastlocks then true
      else if i.hreadys && unlockCond then false
      else s.lock_trans_valid_q
    let htransD : .bits 2 :=
      if unlockVld then 0#2
      else if reqLoad then (if isUnlock then s.hold_htrans_q else i.htranss)
      else if forceBusy then 1#2
      else 0#2
    let dataNext :=
      if wdataUpd then i.hwdatas else if rdataUpd then i.hrdatam else s.hdata_q
    let rstSt : OssAhbToAhbSyncState :=
      { fsm_q := 4#4, lock_trans_valid_q := false, haddr_q := 0#32, hwrite_q := false
      , hsize_q := 0#2, hprot_q := 0#4, hmaster_q := 0#4, hmastlock_q := false
      , hold_htrans_q := 0#2, hdata_q := 0#32, htransm_q := 0#2, hburst_q := 0#3
      , ec_control_q := false, ec_gen_q := 1#2 }
    let nxt : OssAhbToAhbSyncState :=
      if !i.hresetn then rstSt
      else
        { fsm_q              := fsmD
        , lock_trans_valid_q := lockNext
        , haddr_q            := if addrLoad then i.haddrs else s.haddr_q
        , hwrite_q           := if addrDone then i.hwrites else s.hwrite_q
        , hsize_q            := if addrDone then i.hsizes[1:0] else s.hsize_q
        , hprot_q            := if addrDone then i.hprots else s.hprot_q
        , hmaster_q          := if addrDone then i.hmasters else s.hmaster_q
        , hmastlock_q        := if addrDone || unlockVld then i.hmastlocks else s.hmastlock_q
        , hold_htrans_q      := if addrDone then i.htranss else s.hold_htrans_q
        , hdata_q            := dataNext
        , htransm_q          := if hreadyEc then htransD else s.htransm_q
        , hburst_q           := if addrDone then i.hbursts else s.hburst_q
        , ec_control_q       := ecCtrlD
        , ec_gen_q           := ecGenD }
    let hsizemOut : .bits 3 := 0#1 ++ s.hsize_q
    let out : OssAhbToAhbSyncOut :=
      { hreadyouts := fq[2]
      , hresps     := fq[3]
      , hrdatas    := s.hdata_q
      , haddrm     := s.haddr_q
      , htransm    := htransEc
      , hsizem     := hsizemOut
      , hwritem    := s.hwrite_q
      , hprotm     := s.hprot_q
      , hmasterm   := s.hmaster_q
      , hmastlockm := s.hmastlock_q
      , hwdatam    := s.hdata_q
      , hburstm    := s.hburst_q }
    (nxt, out))

/-- Standalone `QSeqModule` for `oss_ahb_to_ahb_sync` (`BURST=1`, `91` FF). -/
@[expose] def qOssAhbToAhbSync :
    QSeqModule OssAhbToAhbSyncIn.qtype OssAhbToAhbSyncState.qtype OssAhbToAhbSyncOut.qtype :=
  mkSeq "oss_ahb_to_ahb_sync" fun {_ _} =>
    (quartz|
      fn step (arg) :=
        let (st, inp) := arg
        $stepOssAhbToAhbSync(st, inp))

theorem qOssAhbToAhbSync_wf : qOssAhbToAhbSync.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

/-- Canonical reset state of `qOssAhbToAhbSyncB0` (`83` FF). -/
@[expose] def ossAhbToAhbSyncB0ResetState : OssAhbToAhbSyncB0State :=
  { fsm_q := 4#4, lock_trans_valid_q := 0#1, haddr_q := 0#32, hwrite_q := 0#1
  , hsize_q := 0#2, hprot_q := 0#4, hmaster_q := 0#4, hmastlock_q := 0#1
  , hold_htrans_msb_q := 0#1, hdata_q := 0#32, htransm_msb_q := 0#1 }

/-- Canonical reset state of `qOssAhbToAhbSync` (`BURST=1`, `91` FF). -/
@[expose] def ossAhbToAhbSyncResetState : OssAhbToAhbSyncState :=
  { fsm_q := 4#4, lock_trans_valid_q := 0#1, haddr_q := 0#32, hwrite_q := 0#1
  , hsize_q := 0#2, hprot_q := 0#4, hmaster_q := 0#4, hmastlock_q := 0#1
  , hold_htrans_q := 0#2, hdata_q := 0#32, htransm_q := 0#2, hburst_q := 0#3
  , ec_control_q := 0#1, ec_gen_q := 1#2 }

/-! ## 6. Exact `AmbaBus.decodeBioPort` ↔ `apb_mux` Port Mapping -/

/-- Exact `apbper[0..15]` slot index for each `AmbaBus.BioPort` (`apbper[4..12]`). -/
@[expose] def bioPortApbIdx (p : BioPort) : BitVec 4 :=
  match p with
  | .sfr    => 0x4#4
  | .imem c => BitVec.ofNat 4 (5 + c.val)
  | .fifo f => BitVec.ofNat 4 (9 + f.val)

/-- Every `BioPort` maps to a unique slot in `4..12`. -/
theorem bioPortApbIdx_bounds (p : BioPort) :
    4 ≤ (bioPortApbIdx p).toNat ∧ (bioPortApbIdx p).toNat ≤ 12 := by
  cases p with
  | sfr => decide
  | imem c =>
    rcases c with ⟨n, hn⟩
    simp only [bioPortApbIdx, BitVec.toNat_ofNat]; omega
  | fifo f =>
    rcases f with ⟨n, hn⟩
    simp only [bioPortApbIdx, BitVec.toNat_ofNat]; omega

/-- Exact bit-level alignment between `AmbaBus.decodeBioPort` and `PADDR[15:12]` / `PADDR[11:0]`. -/
theorem decodeBioPort_apbIdx_exact (addr : BitVec 32) (port : BioPort) (off : BitVec 12)
    (hDec : decodeBioPort addr = some (port, off)) :
    addr.extractLsb' 12 4 = bioPortApbIdx port ∧
    addr.extractLsb' 0 12 = off := by
  unfold decodeBioPort at hDec
  by_cases hHi : (addr.extractLsb' 16 16 == 0x5012#16) = true
  · simp only [hHi, ↓reduceIte] at hDec
    generalize hs : addr.extractLsb' 12 4 = sl at hDec
    rcases sl with ⟨⟨n, hn⟩⟩
    match n, hn with
    | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ =>
      injection hDec with hPair
      injection hPair with hP hOff
      subst hP; subst hOff
      exact ⟨rfl, rfl⟩
    | 0, _ | 1, _ | 2, _ | 3, _ | 13, _ | 14, _ | 15, _ => simp at hDec
  · simp [hHi] at hDec

/-- For any `IsBioM0Addr addr`, `decodeBioPort addr` yields a unique `(port, off)` matching
`addr[15:12]` and `addr[11:0]`. -/
theorem isBioM0Addr_decode_apb (addr : BitVec 32) (hBio : IsBioM0Addr addr) :
    ∃ port off, decodeBioPort addr = some (port, off) ∧
      addr.extractLsb' 12 4 = bioPortApbIdx port ∧
      addr.extractLsb' 0 12 = off := by
  have hSome := (decodeBioPort_isSome_iff addr).2 hBio
  cases hD : decodeBioPort addr with
  | none => rw [hD] at hSome; simp at hSome
  | some po =>
    rcases po with ⟨port, off⟩
    have ⟨hIdx, hOff⟩ := decodeBioPort_apbIdx_exact addr port off hD
    exact ⟨port, off, rfl, hIdx, hOff⟩

end

/-! ## 7. Private Helpers for Exact Behavioral Refinement Proofs -/

private theorem bv16_lo12_hi4_of_addr (addr : BitVec 32) (hAl : (addr &&& 3#32) = 0#32) :
    let haddr16 := addr.extractLsb' 0 16
    haddr16.extractLsb' 0 1 = 0#1 ∧
    haddr16.extractLsb' 1 1 = 0#1 ∧
    (haddr16.extractLsb' 2 14 ++ 0#2).extractLsb' 12 4 = addr.extractLsb' 12 4 ∧
    (haddr16.extractLsb' 2 14 ++ 0#2).extractLsb' 0 12 = addr.extractLsb' 0 12 := by
  have hMod4 : addr.toNat % 4 = 0 := by
    have h0 := congrArg BitVec.toNat hAl
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at h0
    have hAnd : addr.toNat &&& 3 = addr.toNat % 4 := by
      rw [show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    rw [show (3 : Nat) % 2 ^ 32 = 3 from rfl, hAnd] at h0
    exact h0
  have h16 : (addr.extractLsb' 0 16).toNat = addr.toNat % 2 ^ 16 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have h14 : ((addr.extractLsb' 0 16).extractLsb' 2 14).toNat = (addr.toNat % 2 ^ 16) / 4 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, h16]
    exact Nat.mod_eq_of_lt (by omega)
  have hCat : ((addr.extractLsb' 0 16).extractLsb' 2 14 ++ 0#2).toNat = addr.toNat % 2 ^ 16 := by
    rw [BitVec.toNat_append, h14]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.shiftLeft_eq, Nat.or_zero]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, h16]; change addr.toNat % 2 ^ 16 % 2 = 0
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, h16]
    change addr.toNat % 2 ^ 16 / 2 % 2 = 0; omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hCat]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
      Nat.shiftRight_zero, Nat.shiftRight_zero, hCat]
    omega

private def oneHot16 (idx : BitVec 4) : BitVec 16 :=
  1#16 <<< idx.toNat

private theorem oneHot16_eq_app (idx : BitVec 4) :
    let b (k : Nat) := BitVec.ofBool (idx == BitVec.ofNat 4 k)
    b 15 ++ b 14 ++ b 13 ++ b 12 ++ b 11 ++ b 10 ++ b 9 ++ b 8 ++
    b 7 ++ b 6 ++ b 5 ++ b 4 ++ b 3 ++ b 2 ++ b 1 ++ b 0 = oneHot16 idx := by
  have hAll : ∀ i : BitVec 4,
      let b (k : Nat) := BitVec.ofBool (i == BitVec.ofNat 4 k)
      b 15 ++ b 14 ++ b 13 ++ b 12 ++ b 11 ++ b 10 ++ b 9 ++ b 8 ++
      b 7 ++ b 6 ++ b 5 ++ b 4 ++ b 3 ++ b 2 ++ b 1 ++ b 0 = oneHot16 i := by
    decide
  exact hAll idx

private theorem oneHot16_getLsbD (idx : BitVec 4) (j : Nat) (hj : j < 16) :
    (oneHot16 idx).getLsbD j = decide (j = idx.toNat) := by
  have hAll : ∀ (i : BitVec 4) (k : Fin 16),
      (oneHot16 i).getLsbD k.val = decide (k.val = i.toNat) := by
    decide
  exact hAll idx ⟨j, hj⟩

private theorem and_oneHot16_ne_zero (v : BitVec 16) (idx : BitVec 4) :
    ((v &&& oneHot16 idx) != 0#16) = v.getLsbD idx.toNat := by
  rcases idx with ⟨⟨n, hn⟩⟩
  have hEq : ∀ k : Nat, k < 16 →
      ((v &&& (1#16 <<< k)) != 0#16) = v.getLsbD k := by
    intro k hk
    by_cases hBit : v.getLsbD k = true
    · rw [hBit]
      have hNe : (v &&& (1#16 <<< k)) ≠ 0#16 := by
        intro hZ
        have hK := congrArg (fun x => x.getLsbD k) hZ
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero,
          hk, decide_true, Nat.sub_self, Bool.true_and, hBit, Nat.lt_irrefl, decide_false] at hK
        have h10 : (1#16).getLsbD 0 = true := rfl
        rw [h10] at hK
        simp at hK
      exact bne_iff_ne.mpr hNe
    · have hF : v.getLsbD k = false := Bool.eq_false_iff.mpr hBit
      rw [hF]
      have hZ : (v &&& (1#16 <<< k)) = 0#16 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero,
          hi, decide_true, Bool.true_and]
        by_cases hik : i = k
        · subst hik; rw [hF]; rfl
        · by_cases hlt : k ≤ i
          · have h1 : (1#16).getLsbD (i - k) = false := by
              have hpos : 0 < i - k := by omega
              simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
              have h2 : 2 ≤ 2 ^ (i - k) := by
                have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ i - k); omega
              have hdiv : 1 / 2 ^ (i - k) = 0 := Nat.div_eq_of_lt (by omega)
              simp [show (1 : Nat) % 2 ^ 16 = 1 from rfl, hdiv]
            have hNotLt : ¬(i < k) := by omega
            simp [hNotLt, h1]
          · have hLt : i < k := by omega
            simp [hLt]
      simp [hZ]
  exact hEq n hn

private theorem bv4_cases (x : BitVec 4) :
    x = 0#4 ∨ x = 1#4 ∨ x = 2#4 ∨ x = 3#4 ∨ x = 4#4 ∨ x = 5#4 ∨ x = 6#4 ∨ x = 7#4 ∨
    x = 8#4 ∨ x = 9#4 ∨ x = 10#4 ∨ x = 11#4 ∨ x = 12#4 ∨ x = 13#4 ∨ x = 14#4 ∨ x = 15#4 := by
  revert x; decide

private theorem qvecMap_id_bv32 {n : Nat} (v : QVec (BitVec 32) n) :
    QVec.qvecMap (fun (x : BitVec 32) => x) v = v := by
  induction v with
  | nil => rfl
  | cons _ _ ih => simp [QVec.qvecMap, ih]

private theorem bvCast_14_2 (h : 14 + 2 = 16) (x : BitVec (14 + 2)) : BitVec.cast h x = x := rfl
private theorem bvCast_1_1 (h : 1 + 1 = 2) (x : BitVec (1 + 1)) : BitVec.cast h x = x := rfl
private theorem bvCast_1_2 (h : 1 + 2 = 3) (x : BitVec (1 + 2)) : BitVec.cast h x = x := rfl
private theorem bvCast_2_1 (h : 2 + 1 = 3) (x : BitVec (2 + 1)) : BitVec.cast h x = x := rfl
private theorem bvCast_3_1 (h : 3 + 1 = 4) (x : BitVec (3 + 1)) : BitVec.cast h x = x := rfl

private theorem bv1_zero_eq_one_eq_false : (0#1 = 1#1) = False := by decide
private theorem bv1_one_eq_one_eq_true : (1#1 = 1#1) = True := by decide
private theorem bv3_beq_dec (a b : BitVec 3) : (a == b) = decide (a = b) := by
  cases h : (a == b) <;> simp_all
private theorem bv4_beq_dec (a b : BitVec 4) : (a == b) = decide (a = b) := by
  cases h : (a == b) <;> simp_all
private theorem bv2_beq_dec (a b : BitVec 2) : (a == b) = decide (a = b) := by
  cases h : (a == b) <;> simp_all

private theorem qfalse_interp : (quartz| false).interp = 0#1 := rfl
private theorem qtrue_interp : (quartz| true).interp = 1#1 := rfl

private theorem qOneHot16_interp (en : BitVec 1) (dec : BitVec 4) :
    (qOneHot16 (.const en) (.const dec)).interp =
      if en == 1#1 then oneHot16 dec else 0#16 := by
  revert en dec; decide

private theorem apbMux16_eval_core (rawPsel : BitVec 1) (rawPaddr : BitVec 16)
    (prdata : QVec (BitVec 32) 16) (pready pslverr : BitVec 16) :
    let dec := rawPaddr.extractLsb' 12 4
    let pv := if rawPsel == 1#1 then oneHot16 dec else 0#16
    ApbMux16Out.ofQ (qApbMux16.eval (ApbMux16In.toQ
      { raw_paddr := rawPaddr, raw_psel := rawPsel, prdata_vec := prdata,
        pready_vec := pready, pslverr_vec := pslverr })) =
    { psel_vec := pv
    , paddr := rawPaddr.extractLsb' 0 12
    , raw_prdata := if rawPsel == 1#1 then prdata.getD 0#32 dec.toNat else 0#32
    , raw_pready := if rawPsel == 1#1 then BitVec.ofBool (pready.getLsbD dec.toNat) else 0#1
    , raw_pslverr :=
        if rawPsel == 1#1 then BitVec.ofBool (pslverr.getLsbD dec.toNat) else 0#1 } := by
  dsimp only [qApbMux16, mkCombE, QCombModule.eval, apbMux16Body, qOneHot16,
    ApbMux16In.toQ, ApbMux16Out.ofQ, QFns.interp, QEExpr.interp, QExpr.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default,
    QType.defaultStruct, QUnop.interp, QBinop.interp,
    ApbMux16In.qtype, ApbMux16Out.qtype]
  have hOH := qOneHot16_interp rawPsel (rawPaddr.extractLsb' 12 4)
  dsimp only [qOneHot16, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp] at hOH
  have hNotEq : ∀ b : Bool, BitVec.ofBool (BitVec.ofBool b == 0#1) = BitVec.ofBool (!b) :=
    fun b => by cases b <;> rfl
  simp only [hOH, hNotEq]
  rcases bv1_cases rawPsel with rfl | rfl
  · simp only [show (0#1 == 1#1) = false from rfl, show (0#1 != 0#1) = false from rfl,
      Bool.false_eq_true, ite_false, BitVec.and_zero]
    rfl
  · simp only [show (1#1 == 1#1) = true from rfl, show (1#1 != 0#1) = true from rfl, ite_true]
    have hR := and_oneHot16_ne_zero pready (rawPaddr.extractLsb' 12 4)
    have hE := and_oneHot16_ne_zero pslverr (rawPaddr.extractLsb' 12 4)
    change _ = _
    simp only [bne] at hR hE
    rw [hR, hE]; rfl

private theorem apbMux16_eval_psel0 (rawPaddr : BitVec 16)
    (prdata : QVec (BitVec 32) 16) (pready pslverr : BitVec 16) :
    ApbMux16Out.ofQ (qApbMux16.eval (ApbMux16In.toQ
      { raw_paddr := rawPaddr, raw_psel := 0#1, prdata_vec := prdata,
        pready_vec := pready, pslverr_vec := pslverr })) =
    { psel_vec := 0#16, paddr := rawPaddr.extractLsb' 0 12,
      raw_prdata := 0#32, raw_pready := 0#1, raw_pslverr := 0#1 } := by
  simpa using apbMux16_eval_core 0#1 rawPaddr prdata pready pslverr

private theorem apbMux16_eval_psel1 (rawPaddr : BitVec 16)
    (prdata : QVec (BitVec 32) 16) (pready pslverr : BitVec 16) :
    let dec := rawPaddr.extractLsb' 12 4
    ApbMux16Out.ofQ (qApbMux16.eval (ApbMux16In.toQ
      { raw_paddr := rawPaddr, raw_psel := 1#1, prdata_vec := prdata,
        pready_vec := pready, pslverr_vec := pslverr })) =
    { psel_vec := oneHot16 dec
    , paddr := rawPaddr.extractLsb' 0 12
    , raw_prdata := prdata.getD 0#32 dec.toNat
    , raw_pready := BitVec.ofBool (pready.getLsbD dec.toNat)
    , raw_pslverr := BitVec.ofBool (pslverr.getLsbD dec.toNat) } := by
  simpa using apbMux16_eval_core 1#1 rawPaddr prdata pready pslverr

private theorem qOssAhbToApbBioMux_step_decompose (st : OssAhbToApbState)
    (inp : OssAhbToApbBioMuxIn) :
    let rawPaddr : BitVec 16 := st.addr_q ++ 0#2
    let rawPsel : BitVec 1 :=
      BitVec.ofBool (st.state_q == 2#3) ||| BitVec.ofBool (st.state_q == 3#3)
    let muxOut := ApbMux16Out.ofQ (qApbMux16.eval (ApbMux16In.toQ
      { raw_paddr := rawPaddr, raw_psel := rawPsel, prdata_vec := inp.prdata_vec,
        pready_vec := inp.pready_vec, pslverr_vec := inp.pslverr_vec }))
    let bdgRes := qOssAhbToApb.stepFn st.toQ (OssAhbToApbIn.toQ
      { hresetn := inp.hresetn, pclken := inp.pclken, hsel := inp.hsel, haddr := inp.haddr
      , htrans := inp.htrans, hsize := inp.hsize, hprot := inp.hprot, hwrite := inp.hwrite
      , hready := inp.hready, hwdata := inp.hwdata, prdata := muxOut.raw_prdata
      , pready := muxOut.raw_pready, pslverr := muxOut.raw_pslverr })
    let res := qOssAhbToApbBioMux.stepFn st.toQ inp.toQ
    OssAhbToApbState.ofQ res.1 = OssAhbToApbState.ofQ bdgRes.1 ∧
    OssAhbToApbBioMuxOut.ofQ res.2 =
      let bOut := OssAhbToApbOut.ofQ bdgRes.2
      { hreadyout := bOut.hreadyout, hrdata := bOut.hrdata, hresp := bOut.hresp
      , psel_vec := muxOut.psel_vec, paddr := muxOut.paddr, penable := bOut.penable
      , pwrite := bOut.pwrite, pstrb := bOut.pstrb, pprot := bOut.pprot
      , pwdata := bOut.pwdata, apbactive := bOut.apbactive } := by
  simp only [qOssAhbToApbBioMux, mkSeq, qseq_stepFn_eq, bindQFns_interp, qfns_interp_retFn,
    QCombModule.eval]
  generalize qApbMux16.body QType.interp QType.interpFn = fMux
  generalize qOssAhbToApb.step QType.interp QType.interpFn = fBdg
  rcases st with ⟨sq, aq, wq, pq, stq, rwq⟩
  rcases inp with ⟨hrn, pce, hs, ha, htr, hsz, hpr, hwr, hrdy, hwd, prdv, pryv, psrv⟩
  dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    OssAhbToApbState.qtype, OssAhbToApbBioMuxIn.qtype, OssAhbToApbBioMuxOut.qtype,
    ApbMux16In.qtype, ApbMux16Out.qtype, OssAhbToApbIn.qtype, OssAhbToApbOut.qtype,
    OssAhbToApbState.toQ, OssAhbToApbState.ofQ, OssAhbToApbBioMuxIn.toQ,
    OssAhbToApbBioMuxOut.ofQ, ApbMux16In.toQ, ApbMux16Out.ofQ,
    OssAhbToApbIn.toQ, OssAhbToApbOut.ofQ]
  simp only [bvCast_14_2]
  exact ⟨rfl, rfl⟩

private theorem qOssAhbToApb_step_idle_nonseq (st : OssAhbToApbState)
    (hIdle : st.state_q = 0#3)
    (haddr : BitVec 16) (hprot : BitVec 4) (hwrite : BitVec 1)
    (hwdata prdata : BitVec 32) (pready pslverr : BitVec 1)
    (hAl0 : haddr.extractLsb' 0 1 = 0#1) (hAl1 : haddr.extractLsb' 1 1 = 0#1) :
    let inp : OssAhbToApbIn :=
      { hresetn := 1#1, pclken := 1#1, hsel := 1#1, haddr := haddr, htrans := 2#2
      , hsize := 2#3, hprot := hprot, hwrite := hwrite, hready := 1#1, hwdata := hwdata
      , prdata := prdata, pready := pready, pslverr := pslverr }
    let res := qOssAhbToApb.stepFn st.toQ inp.toQ
    let st' := OssAhbToApbState.ofQ res.1
    let out := OssAhbToApbOut.ofQ res.2
    st'.state_q = 2#3 ∧ st'.addr_q = haddr.extractLsb' 2 14 ∧ st'.wr_q = hwrite ∧
    st'.pstrb_q = (if hwrite == 1#1 then 0xF#4 else 0#4) ∧
    out.hreadyout = 1#1 ∧ out.hresp = 0#1 ∧ out.psel = 0#1 ∧ out.penable = 0#1 := by
  rcases st with ⟨sq, aq, wq, pq, stq, rwq⟩
  simp only at hIdle; subst hIdle
  rcases bv1_cases hwrite with rfl | rfl <;>
    (dsimp only [qOssAhbToApb, mkSeq, stepOssAhbToApb, QSeqModule.stepFn, QFns.interp,
      QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct, QUnop.interp, QBinop.interp,
      OssAhbToApbState.qtype, OssAhbToApbIn.qtype, OssAhbToApbOut.qtype,
      OssAhbToApbState.toQ, OssAhbToApbState.ofQ, OssAhbToApbIn.toQ, OssAhbToApbOut.ofQ];
     simp only [quartz_simp, hAl0, hAl1, bvCast_1_1, bvCast_2_1, bvCast_3_1,
       bv1_zero_eq_one_eq_false, bv3_beq_dec, ite_true, ite_false];
     refine ⟨by simp, by simp, by simp, by simp, by decide, by decide, by decide, by decide⟩)

private theorem qOssAhbToApb_step_setup (st : OssAhbToApbState)
    (hSetup : st.state_q = 2#3)
    (hsel : BitVec 1) (haddr : BitVec 16) (htrans : BitVec 2) (hsize : BitVec 3)
    (hprot : BitVec 4) (hwrite : BitVec 1) (hwdata prdata : BitVec 32)
    (pready pslverr : BitVec 1) :
    let inp : OssAhbToApbIn :=
      { hresetn := 1#1, pclken := 1#1, hsel := hsel, haddr := haddr, htrans := htrans
      , hsize := hsize, hprot := hprot, hwrite := hwrite, hready := 0#1, hwdata := hwdata
      , prdata := prdata, pready := pready, pslverr := pslverr }
    let res := qOssAhbToApb.stepFn st.toQ inp.toQ
    let st' := OssAhbToApbState.ofQ res.1
    let out := OssAhbToApbOut.ofQ res.2
    st' = { st with state_q := 3#3 } ∧
    out.hreadyout = 0#1 ∧ out.hresp = 0#1 ∧ out.psel = 1#1 ∧ out.penable = 0#1 ∧
    out.pwrite = st.wr_q ∧ out.pstrb = st.pstrb_q ∧ out.pwdata = hwdata ∧
    out.paddr = st.addr_q ++ 0#2 := by
  rcases st with ⟨sq, aq, wq, pq, stq, rwq⟩
  simp only at hSetup; subst hSetup
  dsimp only [qOssAhbToApb, mkSeq, stepOssAhbToApb, QSeqModule.stepFn, QFns.interp,
    QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QUnop.interp, QBinop.interp,
    OssAhbToApbState.qtype, OssAhbToApbIn.qtype, OssAhbToApbOut.qtype,
    OssAhbToApbState.toQ, OssAhbToApbState.ofQ, OssAhbToApbIn.toQ, OssAhbToApbOut.ofQ]
  simp only [quartz_simp, bvCast_14_2, bv1_zero_eq_one_eq_false, bv3_beq_dec, ite_true, ite_false]
  refine ⟨by simp, by decide, by decide, by decide, by decide, trivial, trivial, trivial, trivial⟩

private theorem qOssAhbToApb_step_access_ok (st : OssAhbToApbState)
    (hAcc : st.state_q = 3#3)
    (hsel : BitVec 1) (haddr : BitVec 16) (htrans : BitVec 2) (hsize : BitVec 3)
    (hprot : BitVec 4) (hwrite : BitVec 1) (hwdata prdata : BitVec 32) :
    let inp : OssAhbToApbIn :=
      { hresetn := 1#1, pclken := 1#1, hsel := hsel, haddr := haddr, htrans := htrans
      , hsize := hsize, hprot := hprot, hwrite := hwrite, hready := 0#1, hwdata := hwdata
      , prdata := prdata, pready := 1#1, pslverr := 0#1 }
    let res := qOssAhbToApb.stepFn st.toQ inp.toQ
    let st' := OssAhbToApbState.ofQ res.1
    let out := OssAhbToApbOut.ofQ res.2
    st' = { st with state_q := 4#3, rwdata_q := prdata } ∧
    out.hreadyout = 0#1 ∧ out.hresp = 0#1 ∧ out.psel = 1#1 ∧ out.penable = 1#1 ∧
    out.pwrite = st.wr_q ∧ out.pstrb = st.pstrb_q ∧ out.pwdata = hwdata ∧
    out.paddr = st.addr_q ++ 0#2 := by
  rcases st with ⟨sq, aq, wq, pq, stq, rwq⟩
  simp only at hAcc; subst hAcc
  dsimp only [qOssAhbToApb, mkSeq, stepOssAhbToApb, QSeqModule.stepFn, QFns.interp,
    QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QUnop.interp, QBinop.interp,
    OssAhbToApbState.qtype, OssAhbToApbIn.qtype, OssAhbToApbOut.qtype,
    OssAhbToApbState.toQ, OssAhbToApbState.ofQ, OssAhbToApbIn.toQ, OssAhbToApbOut.ofQ]
  simp only [quartz_simp, bvCast_14_2, bv1_zero_eq_one_eq_false, bv3_beq_dec, ite_true, ite_false]
  refine ⟨by simp, by decide, by decide, by decide, by decide, trivial, trivial, trivial, trivial⟩

private theorem qOssAhbToApb_out_okay (st : OssAhbToApbState) (hOk : st.state_q = 4#3)
    (inp : OssAhbToApbIn) :
    let out := OssAhbToApbOut.ofQ (qOssAhbToApb.stepFn st.toQ inp.toQ).2
    out.hreadyout = 1#1 ∧ out.hresp = 0#1 ∧ out.hrdata = st.rwdata_q ∧
    out.psel = 0#1 ∧ out.penable = 0#1 := by
  rcases st with ⟨sq, aq, wq, pq, stq, rwq⟩
  simp only at hOk; subst hOk
  dsimp only [qOssAhbToApb, mkSeq, stepOssAhbToApb, QSeqModule.stepFn, QFns.interp,
    QEExpr.interp, QExpr.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QUnop.interp, QBinop.interp,
    OssAhbToApbState.qtype, OssAhbToApbIn.qtype, OssAhbToApbOut.qtype,
    OssAhbToApbState.toQ, OssAhbToApbState.ofQ, OssAhbToApbIn.toQ, OssAhbToApbOut.ofQ]
  refine ⟨by decide, by decide, rfl, by decide, by decide⟩

/-! ## 8. Behavioral Refinement Theorems (`<= std3`) -/

public section

/-- **Exact BIO APB Write Refinement (`qOssAhbToApbBioMux_write_exact`, `<= std3`):**
Starting from idle (`state_q = 0`), any aligned 32-bit AHB `NONSEQ` write to
`IsBioM0Addr addr` (`0x5012_4000..0x5012_CFFF`, `decodeBioPort addr = some (port, off)`)
drives an exact 1-cycle APB `SETUP` (`PSEL=1, PENABLE=0`) + 1-cycle APB `ACCESS`
(`PSEL=1, PENABLE=1`) solely on port `bioPortApbIdx port` (`apbper[4..12]`), with zero
select activity on all other 15 ports, exact `PADDR = off`, `PWDATA = wdata`, `PSTRB = 0xF`,
and completes on cycle 3 with `HREADYOUT = 1, HRESP = 0`. -/
theorem qOssAhbToApbBioMux_write_exact
    (st0 : OssAhbToApbState) (hIdle : st0.state_q = 0#3)
    (addr wdata : BitVec 32) (hBio : IsBioM0Addr addr) (hAl : (addr &&& 3#32) = 0#32)
    (port : BioPort) (off : BitVec 12) (hDec : decodeBioPort addr = some (port, off))
    (hprot0 : BitVec 4)
    (prdata0 prdata1 prdata2 : QVec (BitVec 32) 16)
    (pready0 pready1 pready2 : BitVec 16)
    (pslverr0 pslverr1 pslverr2 : BitVec 16)
    (hReady2 : pready2.getLsbD (bioPortApbIdx port).toNat = true)
    (hNoErr2 : pslverr2.getLsbD (bioPortApbIdx port).toNat = false)
    (inp3 : OssAhbToApbBioMuxIn) :
    let i0 : OssAhbToApbBioMuxIn :=
      { hresetn := 1#1, pclken := 1#1, hsel := 1#1, haddr := addr.extractLsb' 0 16
      , htrans := 2#2, hsize := 2#3, hprot := hprot0, hwrite := 1#1, hready := 1#1
      , hwdata := 0#32, prdata_vec := prdata0, pready_vec := pready0, pslverr_vec := pslverr0 }
    let i1 : OssAhbToApbBioMuxIn :=
      { hresetn := 1#1, pclken := 1#1, hsel := 0#1, haddr := 0#16, htrans := 0#2
      , hsize := 2#3, hprot := 0#4, hwrite := 0#1, hready := 0#1, hwdata := wdata
      , prdata_vec := prdata1, pready_vec := pready1, pslverr_vec := pslverr1 }
    let i2 : OssAhbToApbBioMuxIn :=
      { hresetn := 1#1, pclken := 1#1, hsel := 0#1, haddr := 0#16, htrans := 0#2
      , hsize := 2#3, hprot := 0#4, hwrite := 0#1, hready := 0#1, hwdata := wdata
      , prdata_vec := prdata2, pready_vec := pready2, pslverr_vec := pslverr2 }
    let r0 := qOssAhbToApbBioMux.stepFn st0.toQ i0.toQ
    let st1 := OssAhbToApbState.ofQ r0.1
    let out0 := OssAhbToApbBioMuxOut.ofQ r0.2
    let r1 := qOssAhbToApbBioMux.stepFn st1.toQ i1.toQ
    let st2 := OssAhbToApbState.ofQ r1.1
    let out1 := OssAhbToApbBioMuxOut.ofQ r1.2
    let r2 := qOssAhbToApbBioMux.stepFn st2.toQ i2.toQ
    let st3 := OssAhbToApbState.ofQ r2.1
    let out2 := OssAhbToApbBioMuxOut.ofQ r2.2
    let out3 := OssAhbToApbBioMuxOut.ofQ (qOssAhbToApbBioMux.stepFn st3.toQ inp3.toQ).2
    let pIdx := (bioPortApbIdx port).toNat
    -- Cycle 0: AHB address phase accepted
    (out0.hreadyout = 1#1 ∧ out0.hresp = 0#1 ∧ out0.psel_vec = 0#16 ∧ out0.penable = 0#1) ∧
    -- Cycle 1: APB SETUP on exact target port, zero on all other 15 ports
    (out1.psel_vec.getLsbD pIdx = true ∧
      (∀ j, j < 16 → j ≠ pIdx → out1.psel_vec.getLsbD j = false) ∧
      out1.penable = 0#1 ∧ out1.pwrite = 1#1 ∧ out1.paddr = off ∧
      out1.pwdata = wdata ∧ out1.pstrb = 0xF#4 ∧
      out1.hreadyout = 0#1 ∧ out1.hresp = 0#1) ∧
    -- Cycle 2: APB ACCESS on exact target port, zero on all other 15 ports
    (out2.psel_vec.getLsbD pIdx = true ∧
      (∀ j, j < 16 → j ≠ pIdx → out2.psel_vec.getLsbD j = false) ∧
      out2.penable = 1#1 ∧ out2.pwrite = 1#1 ∧ out2.paddr = off ∧
      out2.pwdata = wdata ∧ out2.pstrb = 0xF#4 ∧
      out2.hreadyout = 0#1 ∧ out2.hresp = 0#1) ∧
    -- Cycle 3: AHB OKAY completion
    (out3.hreadyout = 1#1 ∧ out3.hresp = 0#1 ∧ out3.psel_vec = 0#16 ∧ out3.penable = 0#1) := by
  have _ := hBio
  have ⟨hIdx, hOff⟩ := decodeBioPort_apbIdx_exact addr port off hDec
  have ⟨hAl0, hAl1, hHi4, hLo12⟩ := bv16_lo12_hi4_of_addr addr hAl
  dsimp only
  -- Cycle 0
  have hD0 := qOssAhbToApbBioMux_step_decompose st0
    { hresetn := 1#1, pclken := 1#1, hsel := 1#1, haddr := addr.extractLsb' 0 16
    , htrans := 2#2, hsize := 2#3, hprot := hprot0, hwrite := 1#1, hready := 1#1
    , hwdata := 0#32, prdata_vec := prdata0, pready_vec := pready0, pslverr_vec := pslverr0 }
  dsimp only at hD0
  rw [hIdle] at hD0
  have hMux0 := apbMux16_eval_psel0 (st0.addr_q ++ 0#2) prdata0 pready0 pslverr0
  simp only [show (BitVec.ofBool (0#3 == 2#3) ||| BitVec.ofBool (0#3 == 3#3)) = 0#1 from rfl,
    hMux0] at hD0
  have hBdg0 := qOssAhbToApb_step_idle_nonseq st0 hIdle (addr.extractLsb' 0 16)
    hprot0 1#1 0#32 0#32 0#1 0#1 hAl0 hAl1
  dsimp only at hBdg0
  -- Cycle 1
  generalize hr0 : qOssAhbToApbBioMux.stepFn st0.toQ
    (OssAhbToApbBioMuxIn.toQ
      { hresetn := 1#1, pclken := 1#1, hsel := 1#1, haddr := addr.extractLsb' 0 16
      , htrans := 2#2, hsize := 2#3, hprot := hprot0, hwrite := 1#1, hready := 1#1
      , hwdata := 0#32, prdata_vec := prdata0, pready_vec := pready0
      , pslverr_vec := pslverr0 }) = r0
  rw [hr0] at hD0
  generalize hst1 : OssAhbToApbState.ofQ r0.1 = st1
  rw [hst1] at hD0
  have hSt1Eq : st1.state_q = 2#3 ∧ st1.addr_q = (addr.extractLsb' 0 16).extractLsb' 2 14 ∧
      st1.wr_q = 1#1 ∧ st1.pstrb_q = 0xF#4 := by
    rw [hD0.1]; exact ⟨hBdg0.1, hBdg0.2.1, hBdg0.2.2.1, hBdg0.2.2.2.1⟩
  have hD1 := qOssAhbToApbBioMux_step_decompose st1
    { hresetn := 1#1, pclken := 1#1, hsel := 0#1, haddr := 0#16, htrans := 0#2
    , hsize := 2#3, hprot := 0#4, hwrite := 0#1, hready := 0#1, hwdata := wdata
    , prdata_vec := prdata1, pready_vec := pready1, pslverr_vec := pslverr1 }
  dsimp only at hD1
  rw [hSt1Eq.1] at hD1
  have hMux1 := apbMux16_eval_psel1 (st1.addr_q ++ 0#2) prdata1 pready1 pslverr1
  dsimp only at hMux1
  simp only [show (BitVec.ofBool (2#3 == 2#3) ||| BitVec.ofBool (2#3 == 3#3)) = 1#1 from rfl,
    hMux1] at hD1
  have hDec1 : (st1.addr_q ++ 0#2).extractLsb' 12 4 = bioPortApbIdx port := by
    rw [hSt1Eq.2.1, hHi4, hIdx]
  have hOff1 : (st1.addr_q ++ 0#2).extractLsb' 0 12 = off := by
    rw [hSt1Eq.2.1, hLo12, hOff]
  have hBdg1 := qOssAhbToApb_step_setup st1 hSt1Eq.1 0#1 0#16 0#2 2#3 0#4 0#1 wdata
    (prdata1.getD 0#32 ((st1.addr_q ++ 0#2).extractLsb' 12 4).toNat)
    (BitVec.ofBool (pready1.getLsbD ((st1.addr_q ++ 0#2).extractLsb' 12 4).toNat))
    (BitVec.ofBool (pslverr1.getLsbD ((st1.addr_q ++ 0#2).extractLsb' 12 4).toNat))
  dsimp only at hBdg1
  -- Cycle 2
  generalize hr1 : qOssAhbToApbBioMux.stepFn st1.toQ
    (OssAhbToApbBioMuxIn.toQ
      { hresetn := 1#1, pclken := 1#1, hsel := 0#1, haddr := 0#16, htrans := 0#2
      , hsize := 2#3, hprot := 0#4, hwrite := 0#1, hready := 0#1, hwdata := wdata
      , prdata_vec := prdata1, pready_vec := pready1, pslverr_vec := pslverr1 }) = r1
  rw [hr1] at hD1
  generalize hst2 : OssAhbToApbState.ofQ r1.1 = st2
  rw [hst2] at hD1
  have hSt2 : st2 = { st1 with state_q := 3#3 } := hD1.1.trans hBdg1.1
  have hD2 := qOssAhbToApbBioMux_step_decompose st2
    { hresetn := 1#1, pclken := 1#1, hsel := 0#1, haddr := 0#16, htrans := 0#2
    , hsize := 2#3, hprot := 0#4, hwrite := 0#1, hready := 0#1, hwdata := wdata
    , prdata_vec := prdata2, pready_vec := pready2, pslverr_vec := pslverr2 }
  dsimp only at hD2
  have hSt2State : st2.state_q = 3#3 := by rw [hSt2]
  have hSt2Addr : st2.addr_q = st1.addr_q := by rw [hSt2]
  have hSt2Wr : st2.wr_q = 1#1 := by rw [hSt2]; exact hSt1Eq.2.2.1
  have hSt2Strb : st2.pstrb_q = 0xF#4 := by rw [hSt2]; exact hSt1Eq.2.2.2
  rw [hSt2State, hSt2Addr] at hD2
  have hMux2 := apbMux16_eval_psel1 (st1.addr_q ++ 0#2) prdata2 pready2 pslverr2
  dsimp only at hMux2
  rw [hDec1, hOff1, hReady2, hNoErr2] at hMux2
  simp only [show (BitVec.ofBool (3#3 == 2#3) ||| BitVec.ofBool (3#3 == 3#3)) = 1#1 from rfl,
    hMux2, show BitVec.ofBool true = 1#1 from rfl, show BitVec.ofBool false = 0#1 from rfl] at hD2
  have hBdg2 := qOssAhbToApb_step_access_ok st2 hSt2State 0#1 0#16 0#2 2#3 0#4 0#1 wdata
    (prdata2.getD 0#32 (bioPortApbIdx port).toNat)
  dsimp only at hBdg2
  -- Cycle 3
  generalize hr2 : qOssAhbToApbBioMux.stepFn st2.toQ
    (OssAhbToApbBioMuxIn.toQ
      { hresetn := 1#1, pclken := 1#1, hsel := 0#1, haddr := 0#16, htrans := 0#2
      , hsize := 2#3, hprot := 0#4, hwrite := 0#1, hready := 0#1, hwdata := wdata
      , prdata_vec := prdata2, pready_vec := pready2, pslverr_vec := pslverr2 }) = r2
  rw [hr2] at hD2
  generalize hst3 : OssAhbToApbState.ofQ r2.1 = st3
  rw [hst3] at hD2
  have hSt3 : st3 =
      { st2 with state_q := 4#3
                 rwdata_q := prdata2.getD 0#32 (bioPortApbIdx port).toNat } := hD2.1.trans hBdg2.1
  have hSt3State : st3.state_q = 4#3 := by rw [hSt3]
  have hD3 := qOssAhbToApbBioMux_step_decompose st3 inp3
  dsimp only at hD3
  rw [hSt3State] at hD3
  have hMux3 := apbMux16_eval_psel0 (st3.addr_q ++ 0#2) inp3.prdata_vec
    inp3.pready_vec inp3.pslverr_vec
  simp only [show (BitVec.ofBool (4#3 == 2#3) ||| BitVec.ofBool (4#3 == 3#3)) = 0#1 from rfl,
    hMux3] at hD3
  have hBdg3 := qOssAhbToApb_out_okay st3 hSt3State
    { hresetn := inp3.hresetn, pclken := inp3.pclken, hsel := inp3.hsel, haddr := inp3.haddr
    , htrans := inp3.htrans, hsize := inp3.hsize, hprot := inp3.hprot, hwrite := inp3.hwrite
    , hready := inp3.hready, hwdata := inp3.hwdata, prdata := 0#32, pready := 0#1, pslverr := 0#1 }
  dsimp only at hBdg3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hD0.2]
    exact ⟨hBdg0.2.2.2.2.1, hBdg0.2.2.2.2.2.1, rfl, hBdg0.2.2.2.2.2.2.2⟩
  · rw [hD1.2]
    refine ⟨?_, ?_, hBdg1.2.2.2.2.1, ?_, hOff1, hBdg1.2.2.2.2.2.2.2.1, ?_,
      hBdg1.2.1, hBdg1.2.2.1⟩
    · rw [hDec1, oneHot16_getLsbD _ _ (bioPortApbIdx port).isLt]; simp
    · intro j hj hne; rw [hDec1, oneHot16_getLsbD _ j hj]; simp [hne]
    · rw [hBdg1.2.2.2.2.2.1, hSt1Eq.2.2.1]
    · rw [hBdg1.2.2.2.2.2.2.1, hSt1Eq.2.2.2]
  · rw [hD2.2]
    refine ⟨?_, ?_, hBdg2.2.2.2.2.1, ?_, rfl, hBdg2.2.2.2.2.2.2.2.1, ?_,
      hBdg2.2.1, hBdg2.2.2.1⟩
    · rw [oneHot16_getLsbD _ _ (bioPortApbIdx port).isLt]; simp
    · intro j hj hne; rw [oneHot16_getLsbD _ j hj]; simp [hne]
    · rw [hBdg2.2.2.2.2.2.1, hSt2Wr]
    · rw [hBdg2.2.2.2.2.2.2.1, hSt2Strb]
  · rw [hD3.2]
    exact ⟨hBdg3.1, hBdg3.2.1, rfl, hBdg3.2.2.2.2⟩

/-- **Exact BIO APB Read Refinement (`qOssAhbToApbBioMux_read_exact`, `<= std3`):**
Starting from idle (`state_q = 0`), any aligned 32-bit AHB `NONSEQ` read to
`IsBioM0Addr addr` (`0x5012_4000..0x5012_CFFF`, `decodeBioPort addr = some (port, off)`)
drives an exact 1-cycle APB `SETUP` + 1-cycle APB `ACCESS` solely on port
`bioPortApbIdx port` with zero select activity on all other 15 ports, exact `PADDR = off`,
`PSTRB = 0`, captures `HRDATA = PRDATA[port]`, and completes on cycle 3 with
`HREADYOUT = 1, HRESP = 0`. -/
theorem qOssAhbToApbBioMux_read_exact
    (st0 : OssAhbToApbState) (hIdle : st0.state_q = 0#3)
    (addr rdata : BitVec 32) (hBio : IsBioM0Addr addr) (hAl : (addr &&& 3#32) = 0#32)
    (port : BioPort) (off : BitVec 12) (hDec : decodeBioPort addr = some (port, off))
    (hprot0 : BitVec 4)
    (prdata0 prdata1 prdata2 : QVec (BitVec 32) 16)
    (pready0 pready1 pready2 : BitVec 16)
    (pslverr0 pslverr1 pslverr2 : BitVec 16)
    (hRdata2 : prdata2.getD 0#32 (bioPortApbIdx port).toNat = rdata)
    (hReady2 : pready2.getLsbD (bioPortApbIdx port).toNat = true)
    (hNoErr2 : pslverr2.getLsbD (bioPortApbIdx port).toNat = false)
    (inp3 : OssAhbToApbBioMuxIn) :
    let i0 : OssAhbToApbBioMuxIn :=
      { hresetn := 1#1, pclken := 1#1, hsel := 1#1, haddr := addr.extractLsb' 0 16
      , htrans := 2#2, hsize := 2#3, hprot := hprot0, hwrite := 0#1, hready := 1#1
      , hwdata := 0#32, prdata_vec := prdata0, pready_vec := pready0, pslverr_vec := pslverr0 }
    let i1 : OssAhbToApbBioMuxIn :=
      { hresetn := 1#1, pclken := 1#1, hsel := 0#1, haddr := 0#16, htrans := 0#2
      , hsize := 2#3, hprot := 0#4, hwrite := 0#1, hready := 0#1, hwdata := 0#32
      , prdata_vec := prdata1, pready_vec := pready1, pslverr_vec := pslverr1 }
    let i2 : OssAhbToApbBioMuxIn :=
      { hresetn := 1#1, pclken := 1#1, hsel := 0#1, haddr := 0#16, htrans := 0#2
      , hsize := 2#3, hprot := 0#4, hwrite := 0#1, hready := 0#1, hwdata := 0#32
      , prdata_vec := prdata2, pready_vec := pready2, pslverr_vec := pslverr2 }
    let r0 := qOssAhbToApbBioMux.stepFn st0.toQ i0.toQ
    let st1 := OssAhbToApbState.ofQ r0.1
    let out0 := OssAhbToApbBioMuxOut.ofQ r0.2
    let r1 := qOssAhbToApbBioMux.stepFn st1.toQ i1.toQ
    let st2 := OssAhbToApbState.ofQ r1.1
    let out1 := OssAhbToApbBioMuxOut.ofQ r1.2
    let r2 := qOssAhbToApbBioMux.stepFn st2.toQ i2.toQ
    let st3 := OssAhbToApbState.ofQ r2.1
    let out2 := OssAhbToApbBioMuxOut.ofQ r2.2
    let out3 := OssAhbToApbBioMuxOut.ofQ (qOssAhbToApbBioMux.stepFn st3.toQ inp3.toQ).2
    let pIdx := (bioPortApbIdx port).toNat
    -- Cycle 0: AHB address phase accepted
    (out0.hreadyout = 1#1 ∧ out0.hresp = 0#1 ∧ out0.psel_vec = 0#16 ∧ out0.penable = 0#1) ∧
    -- Cycle 1: APB SETUP on exact target port, zero on all other 15 ports
    (out1.psel_vec.getLsbD pIdx = true ∧
      (∀ j, j < 16 → j ≠ pIdx → out1.psel_vec.getLsbD j = false) ∧
      out1.penable = 0#1 ∧ out1.pwrite = 0#1 ∧ out1.paddr = off ∧
      out1.pstrb = 0#4 ∧ out1.hreadyout = 0#1 ∧ out1.hresp = 0#1) ∧
    -- Cycle 2: APB ACCESS on exact target port, zero on all other 15 ports
    (out2.psel_vec.getLsbD pIdx = true ∧
      (∀ j, j < 16 → j ≠ pIdx → out2.psel_vec.getLsbD j = false) ∧
      out2.penable = 1#1 ∧ out2.pwrite = 0#1 ∧ out2.paddr = off ∧
      out2.pstrb = 0#4 ∧ out2.hreadyout = 0#1 ∧ out2.hresp = 0#1) ∧
    -- Cycle 3: AHB OKAY completion with exact captured PRDATA
    (out3.hreadyout = 1#1 ∧ out3.hresp = 0#1 ∧ out3.hrdata = rdata ∧
      out3.psel_vec = 0#16 ∧ out3.penable = 0#1) := by
  have _ := hBio
  have ⟨hIdx, hOff⟩ := decodeBioPort_apbIdx_exact addr port off hDec
  have ⟨hAl0, hAl1, hHi4, hLo12⟩ := bv16_lo12_hi4_of_addr addr hAl
  dsimp only
  -- Cycle 0
  have hD0 := qOssAhbToApbBioMux_step_decompose st0
    { hresetn := 1#1, pclken := 1#1, hsel := 1#1, haddr := addr.extractLsb' 0 16
    , htrans := 2#2, hsize := 2#3, hprot := hprot0, hwrite := 0#1, hready := 1#1
    , hwdata := 0#32, prdata_vec := prdata0, pready_vec := pready0, pslverr_vec := pslverr0 }
  dsimp only at hD0
  rw [hIdle] at hD0
  have hMux0 := apbMux16_eval_psel0 (st0.addr_q ++ 0#2) prdata0 pready0 pslverr0
  simp only [show (BitVec.ofBool (0#3 == 2#3) ||| BitVec.ofBool (0#3 == 3#3)) = 0#1 from rfl,
    hMux0] at hD0
  have hBdg0 := qOssAhbToApb_step_idle_nonseq st0 hIdle (addr.extractLsb' 0 16)
    hprot0 0#1 0#32 0#32 0#1 0#1 hAl0 hAl1
  dsimp only at hBdg0
  -- Cycle 1
  generalize hr0 : qOssAhbToApbBioMux.stepFn st0.toQ
    (OssAhbToApbBioMuxIn.toQ
      { hresetn := 1#1, pclken := 1#1, hsel := 1#1, haddr := addr.extractLsb' 0 16
      , htrans := 2#2, hsize := 2#3, hprot := hprot0, hwrite := 0#1, hready := 1#1
      , hwdata := 0#32, prdata_vec := prdata0, pready_vec := pready0
      , pslverr_vec := pslverr0 }) = r0
  rw [hr0] at hD0
  generalize hst1 : OssAhbToApbState.ofQ r0.1 = st1
  rw [hst1] at hD0
  have hSt1Eq : st1.state_q = 2#3 ∧ st1.addr_q = (addr.extractLsb' 0 16).extractLsb' 2 14 ∧
      st1.wr_q = 0#1 ∧ st1.pstrb_q = 0#4 := by
    rw [hD0.1]; exact ⟨hBdg0.1, hBdg0.2.1, hBdg0.2.2.1, hBdg0.2.2.2.1⟩
  have hD1 := qOssAhbToApbBioMux_step_decompose st1
    { hresetn := 1#1, pclken := 1#1, hsel := 0#1, haddr := 0#16, htrans := 0#2
    , hsize := 2#3, hprot := 0#4, hwrite := 0#1, hready := 0#1, hwdata := 0#32
    , prdata_vec := prdata1, pready_vec := pready1, pslverr_vec := pslverr1 }
  dsimp only at hD1
  rw [hSt1Eq.1] at hD1
  have hMux1 := apbMux16_eval_psel1 (st1.addr_q ++ 0#2) prdata1 pready1 pslverr1
  dsimp only at hMux1
  simp only [show (BitVec.ofBool (2#3 == 2#3) ||| BitVec.ofBool (2#3 == 3#3)) = 1#1 from rfl,
    hMux1] at hD1
  have hDec1 : (st1.addr_q ++ 0#2).extractLsb' 12 4 = bioPortApbIdx port := by
    rw [hSt1Eq.2.1, hHi4, hIdx]
  have hOff1 : (st1.addr_q ++ 0#2).extractLsb' 0 12 = off := by
    rw [hSt1Eq.2.1, hLo12, hOff]
  have hBdg1 := qOssAhbToApb_step_setup st1 hSt1Eq.1 0#1 0#16 0#2 2#3 0#4 0#1 0#32
    (prdata1.getD 0#32 ((st1.addr_q ++ 0#2).extractLsb' 12 4).toNat)
    (BitVec.ofBool (pready1.getLsbD ((st1.addr_q ++ 0#2).extractLsb' 12 4).toNat))
    (BitVec.ofBool (pslverr1.getLsbD ((st1.addr_q ++ 0#2).extractLsb' 12 4).toNat))
  dsimp only at hBdg1
  -- Cycle 2
  generalize hr1 : qOssAhbToApbBioMux.stepFn st1.toQ
    (OssAhbToApbBioMuxIn.toQ
      { hresetn := 1#1, pclken := 1#1, hsel := 0#1, haddr := 0#16, htrans := 0#2
      , hsize := 2#3, hprot := 0#4, hwrite := 0#1, hready := 0#1, hwdata := 0#32
      , prdata_vec := prdata1, pready_vec := pready1, pslverr_vec := pslverr1 }) = r1
  rw [hr1] at hD1
  generalize hst2 : OssAhbToApbState.ofQ r1.1 = st2
  rw [hst2] at hD1
  have hSt2 : st2 = { st1 with state_q := 3#3 } := hD1.1.trans hBdg1.1
  have hD2 := qOssAhbToApbBioMux_step_decompose st2
    { hresetn := 1#1, pclken := 1#1, hsel := 0#1, haddr := 0#16, htrans := 0#2
    , hsize := 2#3, hprot := 0#4, hwrite := 0#1, hready := 0#1, hwdata := 0#32
    , prdata_vec := prdata2, pready_vec := pready2, pslverr_vec := pslverr2 }
  dsimp only at hD2
  have hSt2State : st2.state_q = 3#3 := by rw [hSt2]
  have hSt2Addr : st2.addr_q = st1.addr_q := by rw [hSt2]
  have hSt2Wr : st2.wr_q = 0#1 := by rw [hSt2]; exact hSt1Eq.2.2.1
  have hSt2Strb : st2.pstrb_q = 0#4 := by rw [hSt2]; exact hSt1Eq.2.2.2
  rw [hSt2State, hSt2Addr] at hD2
  have hMux2 := apbMux16_eval_psel1 (st1.addr_q ++ 0#2) prdata2 pready2 pslverr2
  dsimp only at hMux2
  rw [hDec1, hOff1, hRdata2, hReady2, hNoErr2] at hMux2
  simp only [show (BitVec.ofBool (3#3 == 2#3) ||| BitVec.ofBool (3#3 == 3#3)) = 1#1 from rfl,
    hMux2, show BitVec.ofBool true = 1#1 from rfl, show BitVec.ofBool false = 0#1 from rfl] at hD2
  have hBdg2 := qOssAhbToApb_step_access_ok st2 hSt2State 0#1 0#16 0#2 2#3 0#4 0#1 0#32 rdata
  dsimp only at hBdg2
  -- Cycle 3
  generalize hr2 : qOssAhbToApbBioMux.stepFn st2.toQ
    (OssAhbToApbBioMuxIn.toQ
      { hresetn := 1#1, pclken := 1#1, hsel := 0#1, haddr := 0#16, htrans := 0#2
      , hsize := 2#3, hprot := 0#4, hwrite := 0#1, hready := 0#1, hwdata := 0#32
      , prdata_vec := prdata2, pready_vec := pready2, pslverr_vec := pslverr2 }) = r2
  rw [hr2] at hD2
  generalize hst3 : OssAhbToApbState.ofQ r2.1 = st3
  rw [hst3] at hD2
  have hSt3 : st3 = { st2 with state_q := 4#3, rwdata_q := rdata } := hD2.1.trans hBdg2.1
  have hSt3State : st3.state_q = 4#3 := by rw [hSt3]
  have hSt3Data : st3.rwdata_q = rdata := by rw [hSt3]
  have hD3 := qOssAhbToApbBioMux_step_decompose st3 inp3
  dsimp only at hD3
  rw [hSt3State] at hD3
  have hMux3 := apbMux16_eval_psel0 (st3.addr_q ++ 0#2) inp3.prdata_vec
    inp3.pready_vec inp3.pslverr_vec
  simp only [show (BitVec.ofBool (4#3 == 2#3) ||| BitVec.ofBool (4#3 == 3#3)) = 0#1 from rfl,
    hMux3] at hD3
  have hBdg3 := qOssAhbToApb_out_okay st3 hSt3State
    { hresetn := inp3.hresetn, pclken := inp3.pclken, hsel := inp3.hsel, haddr := inp3.haddr
    , htrans := inp3.htrans, hsize := inp3.hsize, hprot := inp3.hprot, hwrite := inp3.hwrite
    , hready := inp3.hready, hwdata := inp3.hwdata, prdata := 0#32, pready := 0#1, pslverr := 0#1 }
  dsimp only at hBdg3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hD0.2]
    exact ⟨hBdg0.2.2.2.2.1, hBdg0.2.2.2.2.2.1, rfl, hBdg0.2.2.2.2.2.2.2⟩
  · rw [hD1.2]
    refine ⟨?_, ?_, hBdg1.2.2.2.2.1, ?_, hOff1, ?_, hBdg1.2.1, hBdg1.2.2.1⟩
    · rw [hDec1, oneHot16_getLsbD _ _ (bioPortApbIdx port).isLt]; simp
    · intro j hj hne; rw [hDec1, oneHot16_getLsbD _ j hj]; simp [hne]
    · rw [hBdg1.2.2.2.2.2.1, hSt1Eq.2.2.1]
    · rw [hBdg1.2.2.2.2.2.2.1, hSt1Eq.2.2.2]
  · rw [hD2.2]
    refine ⟨?_, ?_, hBdg2.2.2.2.2.1, ?_, rfl, ?_, hBdg2.2.1, hBdg2.2.2.1⟩
    · rw [oneHot16_getLsbD _ _ (bioPortApbIdx port).isLt]; simp
    · intro j hj hne; rw [oneHot16_getLsbD _ j hj]; simp [hne]
    · rw [hBdg2.2.2.2.2.2.1, hSt2Wr]
    · rw [hBdg2.2.2.2.2.2.2.1, hSt2Strb]
  · rw [hD3.2]
    exact ⟨hBdg3.1, hBdg3.2.1, hBdg3.2.2.1.trans hSt3Data, rfl, hBdg3.2.2.2.2⟩

private theorem sync_b1_step0 (addr : BitVec 32) (hwrite : BitVec 1) (hsize : BitVec 2)
    (hprot hmaster : BitVec 4) :
    let i0 : OssAhbToAhbSyncIn :=
      { hresetn := 1#1, hsels := 1#1, haddrs := addr, htranss := 2#2
      , hsizes := 0#1 ++ hsize, hwrites := hwrite, hreadys := 1#1, hprots := hprot
      , hmasters := hmaster, hmastlocks := 0#1, hwdatas := 0#32, hbursts := 0#3
      , hreadym := 1#1, hrespm := 0#1, hrdatam := 0#32 }
    let r0 := qOssAhbToAhbSync.stepFn ossAhbToAhbSyncResetState.toQ i0.toQ
    let st1 : OssAhbToAhbSyncState :=
      { fsm_q := 1#4, lock_trans_valid_q := 0#1, haddr_q := addr, hwrite_q := hwrite
      , hsize_q := hsize, hprot_q := hprot, hmaster_q := hmaster, hmastlock_q := 0#1
      , hold_htrans_q := 2#2, hdata_q := 0#32, htransm_q := 2#2, hburst_q := 0#3
      , ec_control_q := 0#1, ec_gen_q := 1#2 }
    r0.1 = st1.toQ ∧
    let out0 := OssAhbToAhbSyncOut.ofQ r0.2
    out0.hreadyouts = 1#1 ∧ out0.hresps = 0#1 ∧ out0.htransm = 0#2 := by
  have hSz : (0#1 ++ hsize).extractLsb' 0 2 = hsize := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_append]
    have := hsize.isLt
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.shiftLeft_eq, Nat.zero_mul, Nat.zero_or]
    exact Nat.mod_eq_of_lt this
  dsimp only [qOssAhbToAhbSync, mkSeq, stepOssAhbToAhbSync, ossAhbToAhbSyncResetState,
    QSeqModule.stepFn, QFns.interp, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QUnop.interp, QBinop.interp,
    OssAhbToAhbSyncState.qtype, OssAhbToAhbSyncIn.qtype, OssAhbToAhbSyncOut.qtype,
    OssAhbToAhbSyncState.toQ, OssAhbToAhbSyncIn.toQ, OssAhbToAhbSyncOut.ofQ]
  simp only [quartz_simp, hSz, bv1_zero_eq_one_eq_false, bv2_beq_dec, bv4_beq_dec,
    ite_true, ite_false]
  refine ⟨by simp; rfl, by decide, by decide, by decide⟩

private theorem sync_b1_step1 (addr wdata : BitVec 32) (hwrite : BitVec 1) (hsize : BitVec 2)
    (hprot hmaster : BitVec 4) :
    let st1 : OssAhbToAhbSyncState :=
      { fsm_q := 1#4, lock_trans_valid_q := 0#1, haddr_q := addr, hwrite_q := hwrite
      , hsize_q := hsize, hprot_q := hprot, hmaster_q := hmaster, hmastlock_q := 0#1
      , hold_htrans_q := 2#2, hdata_q := 0#32, htransm_q := 2#2, hburst_q := 0#3
      , ec_control_q := 0#1, ec_gen_q := 1#2 }
    let i1 : OssAhbToAhbSyncIn :=
      { hresetn := 1#1, hsels := 0#1, haddrs := 0#32, htranss := 0#2
      , hsizes := 0#3, hwrites := 0#1, hreadys := 0#1, hprots := 0#4
      , hmasters := 0#4, hmastlocks := 0#1, hwdatas := wdata, hbursts := 0#3
      , hreadym := 1#1, hrespm := 0#1, hrdatam := 0#32 }
    let r1 := qOssAhbToAhbSync.stepFn st1.toQ i1.toQ
    let st2 : OssAhbToAhbSyncState :=
      { st1 with fsm_q := 2#4, hdata_q := if hwrite == 1#1 then wdata else 0#32, htransm_q := 0#2 }
    r1.1 = st2.toQ ∧
    let out1 := OssAhbToAhbSyncOut.ofQ r1.2
    out1.haddrm = addr ∧ out1.htransm = 2#2 ∧ out1.hwritem = hwrite ∧
    out1.hsizem = 0#1 ++ hsize ∧ out1.hprotm = hprot ∧ out1.hmasterm = hmaster ∧
    out1.hreadyouts = 0#1 ∧ out1.hresps = 0#1 := by
  rcases bv1_cases hwrite with rfl | rfl <;>
    (dsimp only [qOssAhbToAhbSync, mkSeq, stepOssAhbToAhbSync,
      QSeqModule.stepFn, QFns.interp, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
      QUnop.interp, QBinop.interp,
      OssAhbToAhbSyncState.qtype, OssAhbToAhbSyncIn.qtype, OssAhbToAhbSyncOut.qtype,
      OssAhbToAhbSyncState.toQ, OssAhbToAhbSyncIn.toQ, OssAhbToAhbSyncOut.ofQ];
     simp only [quartz_simp, bvCast_1_2, bv1_zero_eq_one_eq_false, bv2_beq_dec, bv4_beq_dec,
       ite_true, ite_false];
     refine ⟨by simp; rfl, trivial, by decide, trivial, trivial, trivial, trivial,
       by decide, by decide⟩)

private theorem sync_b1_step2 (addr wdata rdata : BitVec 32) (hwrite : BitVec 1)
    (hsize : BitVec 2) (hprot hmaster : BitVec 4) :
    let st2 : OssAhbToAhbSyncState :=
      { fsm_q := 2#4, lock_trans_valid_q := 0#1, haddr_q := addr, hwrite_q := hwrite
      , hsize_q := hsize, hprot_q := hprot, hmaster_q := hmaster, hmastlock_q := 0#1
      , hold_htrans_q := 2#2, hdata_q := if hwrite == 1#1 then wdata else 0#32
      , htransm_q := 0#2, hburst_q := 0#3, ec_control_q := 0#1, ec_gen_q := 1#2 }
    let i2 : OssAhbToAhbSyncIn :=
      { hresetn := 1#1, hsels := 0#1, haddrs := 0#32, htranss := 0#2
      , hsizes := 0#3, hwrites := 0#1, hreadys := 0#1, hprots := 0#4
      , hmasters := 0#4, hmastlocks := 0#1, hwdatas := 0#32, hbursts := 0#3
      , hreadym := 1#1, hrespm := 0#1, hrdatam := rdata }
    let r2 := qOssAhbToAhbSync.stepFn st2.toQ i2.toQ
    let st3 : OssAhbToAhbSyncState :=
      { st2 with fsm_q := 6#4, hdata_q := if hwrite == 1#1 then wdata else rdata }
    r2.1 = st3.toQ ∧
    let out2 := OssAhbToAhbSyncOut.ofQ r2.2
    out2.htransm = 0#2 ∧ out2.hreadyouts = 0#1 ∧ out2.hresps = 0#1 ∧
    (hwrite = 1#1 → out2.hwdatam = wdata) := by
  rcases bv1_cases hwrite with rfl | rfl <;>
    (dsimp only [qOssAhbToAhbSync, mkSeq, stepOssAhbToAhbSync,
      QSeqModule.stepFn, QFns.interp, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
      QUnop.interp, QBinop.interp,
      OssAhbToAhbSyncState.qtype, OssAhbToAhbSyncIn.qtype, OssAhbToAhbSyncOut.qtype,
      OssAhbToAhbSyncState.toQ, OssAhbToAhbSyncIn.toQ, OssAhbToAhbSyncOut.ofQ];
     simp only [quartz_simp, bv1_zero_eq_one_eq_false, bv2_beq_dec, bv4_beq_dec,
       ite_true, ite_false];
     refine ⟨by simp; rfl, by decide, by decide, by decide, fun h => by
       first | trivial | exact absurd h (by decide)⟩)

private theorem sync_b1_out3 (st3 : OssAhbToAhbSyncState) (hRet : st3.fsm_q = 6#4)
    (inp3 : OssAhbToAhbSyncIn) :
    let out3 := OssAhbToAhbSyncOut.ofQ (qOssAhbToAhbSync.stepFn st3.toQ inp3.toQ).2
    out3.hreadyouts = 1#1 ∧ out3.hresps = 0#1 ∧ out3.hrdatas = st3.hdata_q := by
  rcases st3 with ⟨fq, ltv, ha, hw, hsz, hp, hm, hml, hht, hd, htm, hb, ecc, ecg⟩
  simp only at hRet; subst hRet
  dsimp only [qOssAhbToAhbSync, mkSeq, stepOssAhbToAhbSync,
    QSeqModule.stepFn, QFns.interp, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QUnop.interp, QBinop.interp,
    OssAhbToAhbSyncState.qtype, OssAhbToAhbSyncIn.qtype, OssAhbToAhbSyncOut.qtype,
    OssAhbToAhbSyncState.toQ, OssAhbToAhbSyncIn.toQ, OssAhbToAhbSyncOut.ofQ]
  exact ⟨rfl, rfl, rfl⟩

/-- **Single `NONSEQ` AHB Transfer Faithfulness for `qOssAhbToAhbSync` (`BURST=1`, `91` FF):**
Starting from `ossAhbToAhbSyncResetState`, any single unlocked `NONSEQ` AHB write or read
passes faithfully through `qOssAhbToAhbSync` with exact `HADDR`, `HWRITE`, `HSIZE`, `HWDATA`,
and `HRDATA`, completing with `HREADYOUTS = 1, HRESPS = 0`. -/
theorem qOssAhbToAhbSync_single_exact
    (addr wdata rdata : BitVec 32) (hwrite : BitVec 1) (hsize : BitVec 2)
    (hprot hmaster : BitVec 4) (inp3 : OssAhbToAhbSyncIn) :
    let i0 : OssAhbToAhbSyncIn :=
      { hresetn := 1#1, hsels := 1#1, haddrs := addr, htranss := 2#2
      , hsizes := 0#1 ++ hsize, hwrites := hwrite, hreadys := 1#1, hprots := hprot
      , hmasters := hmaster, hmastlocks := 0#1, hwdatas := 0#32, hbursts := 0#3
      , hreadym := 1#1, hrespm := 0#1, hrdatam := 0#32 }
    let i1 : OssAhbToAhbSyncIn :=
      { hresetn := 1#1, hsels := 0#1, haddrs := 0#32, htranss := 0#2
      , hsizes := 0#3, hwrites := 0#1, hreadys := 0#1, hprots := 0#4
      , hmasters := 0#4, hmastlocks := 0#1, hwdatas := wdata, hbursts := 0#3
      , hreadym := 1#1, hrespm := 0#1, hrdatam := 0#32 }
    let i2 : OssAhbToAhbSyncIn :=
      { hresetn := 1#1, hsels := 0#1, haddrs := 0#32, htranss := 0#2
      , hsizes := 0#3, hwrites := 0#1, hreadys := 0#1, hprots := 0#4
      , hmasters := 0#4, hmastlocks := 0#1, hwdatas := 0#32, hbursts := 0#3
      , hreadym := 1#1, hrespm := 0#1, hrdatam := rdata }
    let r0 := qOssAhbToAhbSync.stepFn ossAhbToAhbSyncResetState.toQ i0.toQ
    let out0 := OssAhbToAhbSyncOut.ofQ r0.2
    let r1 := qOssAhbToAhbSync.stepFn r0.1 i1.toQ
    let out1 := OssAhbToAhbSyncOut.ofQ r1.2
    let r2 := qOssAhbToAhbSync.stepFn r1.1 i2.toQ
    let out2 := OssAhbToAhbSyncOut.ofQ r2.2
    let out3 := OssAhbToAhbSyncOut.ofQ (qOssAhbToAhbSync.stepFn r2.1 inp3.toQ).2
    -- Cycle 0 (IDLE): slave address phase accepted
    (out0.hreadyouts = 1#1 ∧ out0.hresps = 0#1 ∧ out0.htransm = 0#2) ∧
    -- Cycle 1 (REQ): master address phase driven with exact address/write/size
    (out1.haddrm = addr ∧ out1.htransm = 2#2 ∧ out1.hwritem = hwrite ∧
      out1.hsizem = 0#1 ++ hsize ∧ out1.hprotm = hprot ∧ out1.hmasterm = hmaster ∧
      out1.hreadyouts = 0#1 ∧ out1.hresps = 0#1) ∧
    -- Cycle 2 (DATA): master data phase carries exact HWDATA on writes
    (out2.htransm = 0#2 ∧ out2.hreadyouts = 0#1 ∧ out2.hresps = 0#1 ∧
      (hwrite = 1#1 → out2.hwdatam = wdata)) ∧
    -- Cycle 3 (RET): slave completion returns OKAY and exact HRDATA on reads
    (out3.hreadyouts = 1#1 ∧ out3.hresps = 0#1 ∧
      (hwrite = 0#1 → out3.hrdatas = rdata)) := by
  have h0 := sync_b1_step0 addr hwrite hsize hprot hmaster
  have h1 := sync_b1_step1 addr wdata hwrite hsize hprot hmaster
  have h2 := sync_b1_step2 addr wdata rdata hwrite hsize hprot hmaster
  have h3 := sync_b1_out3
    { fsm_q := 6#4, lock_trans_valid_q := 0#1, haddr_q := addr, hwrite_q := hwrite
    , hsize_q := hsize, hprot_q := hprot, hmaster_q := hmaster, hmastlock_q := 0#1
    , hold_htrans_q := 2#2, hdata_q := if hwrite == 1#1 then wdata else rdata
    , htransm_q := 0#2, hburst_q := 0#3, ec_control_q := 0#1, ec_gen_q := 1#2 } rfl inp3
  dsimp only at h0 h1 h2 h3 ⊢
  rw [h0.1, h1.1, h2.1]
  refine ⟨h0.2, h1.2, h2.2, h3.1, h3.2.1, fun hW => ?_⟩
  rw [h3.2.2, hW]; rfl

private theorem sync_b0_step0 (addr : BitVec 32) (hwrite : BitVec 1) (hsize : BitVec 2)
    (hprot hmaster : BitVec 4) :
    let i0 : OssAhbToAhbSyncIn :=
      { hresetn := 1#1, hsels := 1#1, haddrs := addr, htranss := 2#2
      , hsizes := 0#1 ++ hsize, hwrites := hwrite, hreadys := 1#1, hprots := hprot
      , hmasters := hmaster, hmastlocks := 0#1, hwdatas := 0#32, hbursts := 0#3
      , hreadym := 1#1, hrespm := 0#1, hrdatam := 0#32 }
    let r0 := qOssAhbToAhbSyncB0.stepFn ossAhbToAhbSyncB0ResetState.toQ i0.toQ
    let st1 : OssAhbToAhbSyncB0State :=
      { fsm_q := 1#4, lock_trans_valid_q := 0#1, haddr_q := addr, hwrite_q := hwrite
      , hsize_q := hsize, hprot_q := hprot, hmaster_q := hmaster, hmastlock_q := 0#1
      , hold_htrans_msb_q := 1#1, hdata_q := 0#32, htransm_msb_q := 1#1 }
    r0.1 = st1.toQ ∧
    let out0 := OssAhbToAhbSyncOut.ofQ r0.2
    out0.hreadyouts = 1#1 ∧ out0.hresps = 0#1 ∧ out0.htransm = 0#2 := by
  have hSz : (0#1 ++ hsize).extractLsb' 0 2 = hsize := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_append]
    have := hsize.isLt
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.shiftLeft_eq, Nat.zero_mul, Nat.zero_or]
    exact Nat.mod_eq_of_lt this
  dsimp only [qOssAhbToAhbSyncB0, mkSeq, stepOssAhbToAhbSyncB0, ossAhbToAhbSyncB0ResetState,
    QSeqModule.stepFn, QFns.interp, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QUnop.interp, QBinop.interp,
    OssAhbToAhbSyncB0State.qtype, OssAhbToAhbSyncIn.qtype, OssAhbToAhbSyncOut.qtype,
    OssAhbToAhbSyncB0State.toQ, OssAhbToAhbSyncIn.toQ, OssAhbToAhbSyncOut.ofQ]
  simp only [quartz_simp, hSz, bv1_zero_eq_one_eq_false, bv4_beq_dec,
    ite_true, ite_false]
  refine ⟨by simp; rfl, by decide, by decide, by decide⟩

private theorem sync_b0_step1 (addr wdata : BitVec 32) (hwrite : BitVec 1) (hsize : BitVec 2)
    (hprot hmaster : BitVec 4) :
    let st1 : OssAhbToAhbSyncB0State :=
      { fsm_q := 1#4, lock_trans_valid_q := 0#1, haddr_q := addr, hwrite_q := hwrite
      , hsize_q := hsize, hprot_q := hprot, hmaster_q := hmaster, hmastlock_q := 0#1
      , hold_htrans_msb_q := 1#1, hdata_q := 0#32, htransm_msb_q := 1#1 }
    let i1 : OssAhbToAhbSyncIn :=
      { hresetn := 1#1, hsels := 0#1, haddrs := 0#32, htranss := 0#2
      , hsizes := 0#3, hwrites := 0#1, hreadys := 0#1, hprots := 0#4
      , hmasters := 0#4, hmastlocks := 0#1, hwdatas := wdata, hbursts := 0#3
      , hreadym := 1#1, hrespm := 0#1, hrdatam := 0#32 }
    let r1 := qOssAhbToAhbSyncB0.stepFn st1.toQ i1.toQ
    let st2 : OssAhbToAhbSyncB0State :=
      { st1 with fsm_q := 2#4, hdata_q := if hwrite == 1#1 then wdata else 0#32,
                 htransm_msb_q := 0#1 }
    r1.1 = st2.toQ ∧
    let out1 := OssAhbToAhbSyncOut.ofQ r1.2
    out1.haddrm = addr ∧ out1.htransm = 2#2 ∧ out1.hwritem = hwrite ∧
    out1.hsizem = 0#1 ++ hsize ∧ out1.hprotm = hprot ∧ out1.hmasterm = hmaster ∧
    out1.hreadyouts = 0#1 ∧ out1.hresps = 0#1 := by
  rcases bv1_cases hwrite with rfl | rfl <;>
    (dsimp only [qOssAhbToAhbSyncB0, mkSeq, stepOssAhbToAhbSyncB0,
      QSeqModule.stepFn, QFns.interp, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
      QUnop.interp, QBinop.interp,
      OssAhbToAhbSyncB0State.qtype, OssAhbToAhbSyncIn.qtype, OssAhbToAhbSyncOut.qtype,
      OssAhbToAhbSyncB0State.toQ, OssAhbToAhbSyncIn.toQ, OssAhbToAhbSyncOut.ofQ];
     simp only [quartz_simp, bvCast_1_2, bv1_zero_eq_one_eq_false, bv4_beq_dec,
       ite_true, ite_false];
     refine ⟨by simp; rfl, trivial, by decide, trivial, trivial, trivial, trivial,
       by decide, by decide⟩)

private theorem sync_b0_step2 (addr wdata rdata : BitVec 32) (hwrite : BitVec 1)
    (hsize : BitVec 2) (hprot hmaster : BitVec 4) :
    let st2 : OssAhbToAhbSyncB0State :=
      { fsm_q := 2#4, lock_trans_valid_q := 0#1, haddr_q := addr, hwrite_q := hwrite
      , hsize_q := hsize, hprot_q := hprot, hmaster_q := hmaster, hmastlock_q := 0#1
      , hold_htrans_msb_q := 1#1, hdata_q := if hwrite == 1#1 then wdata else 0#32
      , htransm_msb_q := 0#1 }
    let i2 : OssAhbToAhbSyncIn :=
      { hresetn := 1#1, hsels := 0#1, haddrs := 0#32, htranss := 0#2
      , hsizes := 0#3, hwrites := 0#1, hreadys := 0#1, hprots := 0#4
      , hmasters := 0#4, hmastlocks := 0#1, hwdatas := 0#32, hbursts := 0#3
      , hreadym := 1#1, hrespm := 0#1, hrdatam := rdata }
    let r2 := qOssAhbToAhbSyncB0.stepFn st2.toQ i2.toQ
    let st3 : OssAhbToAhbSyncB0State :=
      { st2 with fsm_q := 6#4, hdata_q := if hwrite == 1#1 then wdata else rdata }
    r2.1 = st3.toQ ∧
    let out2 := OssAhbToAhbSyncOut.ofQ r2.2
    out2.htransm = 0#2 ∧ out2.hreadyouts = 0#1 ∧ out2.hresps = 0#1 ∧
    (hwrite = 1#1 → out2.hwdatam = wdata) := by
  rcases bv1_cases hwrite with rfl | rfl <;>
    (dsimp only [qOssAhbToAhbSyncB0, mkSeq, stepOssAhbToAhbSyncB0,
      QSeqModule.stepFn, QFns.interp, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
      QUnop.interp, QBinop.interp,
      OssAhbToAhbSyncB0State.qtype, OssAhbToAhbSyncIn.qtype, OssAhbToAhbSyncOut.qtype,
      OssAhbToAhbSyncB0State.toQ, OssAhbToAhbSyncIn.toQ, OssAhbToAhbSyncOut.ofQ];
     simp only [quartz_simp, bv1_zero_eq_one_eq_false, bv4_beq_dec,
       ite_true, ite_false];
     refine ⟨by simp; rfl, by decide, by decide, by decide, fun h => by
       first | trivial | exact absurd h (by decide)⟩)

private theorem sync_b0_out3 (st3 : OssAhbToAhbSyncB0State) (hRet : st3.fsm_q = 6#4)
    (inp3 : OssAhbToAhbSyncIn) :
    let out3 := OssAhbToAhbSyncOut.ofQ (qOssAhbToAhbSyncB0.stepFn st3.toQ inp3.toQ).2
    out3.hreadyouts = 1#1 ∧ out3.hresps = 0#1 ∧ out3.hrdatas = st3.hdata_q := by
  rcases st3 with ⟨fq, ltv, ha, hw, hsz, hp, hm, hml, hht, hd, htm⟩
  simp only at hRet; subst hRet
  dsimp only [qOssAhbToAhbSyncB0, mkSeq, stepOssAhbToAhbSyncB0,
    QSeqModule.stepFn, QFns.interp, QEExpr.interp, QExpr.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QUnop.interp, QBinop.interp,
    OssAhbToAhbSyncB0State.qtype, OssAhbToAhbSyncIn.qtype, OssAhbToAhbSyncOut.qtype,
    OssAhbToAhbSyncB0State.toQ, OssAhbToAhbSyncIn.toQ, OssAhbToAhbSyncOut.ofQ]
  exact ⟨rfl, rfl, rfl⟩

/-- **Single `NONSEQ` AHB Transfer Faithfulness for `qOssAhbToAhbSyncB0` (`BURST=0`, `83` FF).** -/
theorem qOssAhbToAhbSyncB0_single_exact
    (addr wdata rdata : BitVec 32) (hwrite : BitVec 1) (hsize : BitVec 2)
    (hprot hmaster : BitVec 4) (inp3 : OssAhbToAhbSyncIn) :
    let i0 : OssAhbToAhbSyncIn :=
      { hresetn := 1#1, hsels := 1#1, haddrs := addr, htranss := 2#2
      , hsizes := 0#1 ++ hsize, hwrites := hwrite, hreadys := 1#1, hprots := hprot
      , hmasters := hmaster, hmastlocks := 0#1, hwdatas := 0#32, hbursts := 0#3
      , hreadym := 1#1, hrespm := 0#1, hrdatam := 0#32 }
    let i1 : OssAhbToAhbSyncIn :=
      { hresetn := 1#1, hsels := 0#1, haddrs := 0#32, htranss := 0#2
      , hsizes := 0#3, hwrites := 0#1, hreadys := 0#1, hprots := 0#4
      , hmasters := 0#4, hmastlocks := 0#1, hwdatas := wdata, hbursts := 0#3
      , hreadym := 1#1, hrespm := 0#1, hrdatam := 0#32 }
    let i2 : OssAhbToAhbSyncIn :=
      { hresetn := 1#1, hsels := 0#1, haddrs := 0#32, htranss := 0#2
      , hsizes := 0#3, hwrites := 0#1, hreadys := 0#1, hprots := 0#4
      , hmasters := 0#4, hmastlocks := 0#1, hwdatas := 0#32, hbursts := 0#3
      , hreadym := 1#1, hrespm := 0#1, hrdatam := rdata }
    let r0 := qOssAhbToAhbSyncB0.stepFn ossAhbToAhbSyncB0ResetState.toQ i0.toQ
    let out0 := OssAhbToAhbSyncOut.ofQ r0.2
    let r1 := qOssAhbToAhbSyncB0.stepFn r0.1 i1.toQ
    let out1 := OssAhbToAhbSyncOut.ofQ r1.2
    let r2 := qOssAhbToAhbSyncB0.stepFn r1.1 i2.toQ
    let out2 := OssAhbToAhbSyncOut.ofQ r2.2
    let out3 := OssAhbToAhbSyncOut.ofQ (qOssAhbToAhbSyncB0.stepFn r2.1 inp3.toQ).2
    (out0.hreadyouts = 1#1 ∧ out0.hresps = 0#1 ∧ out0.htransm = 0#2) ∧
    (out1.haddrm = addr ∧ out1.htransm = 2#2 ∧ out1.hwritem = hwrite ∧
      out1.hsizem = 0#1 ++ hsize ∧ out1.hprotm = hprot ∧ out1.hmasterm = hmaster ∧
      out1.hreadyouts = 0#1 ∧ out1.hresps = 0#1) ∧
    (out2.htransm = 0#2 ∧ out2.hreadyouts = 0#1 ∧ out2.hresps = 0#1 ∧
      (hwrite = 1#1 → out2.hwdatam = wdata)) ∧
    (out3.hreadyouts = 1#1 ∧ out3.hresps = 0#1 ∧
      (hwrite = 0#1 → out3.hrdatas = rdata)) := by
  have h0 := sync_b0_step0 addr hwrite hsize hprot hmaster
  have h1 := sync_b0_step1 addr wdata hwrite hsize hprot hmaster
  have h2 := sync_b0_step2 addr wdata rdata hwrite hsize hprot hmaster
  have h3 := sync_b0_out3
    { fsm_q := 6#4, lock_trans_valid_q := 0#1, haddr_q := addr, hwrite_q := hwrite
    , hsize_q := hsize, hprot_q := hprot, hmaster_q := hmaster, hmastlock_q := 0#1
    , hold_htrans_msb_q := 1#1, hdata_q := if hwrite == 1#1 then wdata else rdata
    , htransm_msb_q := 0#1 } rfl inp3
  dsimp only at h0 h1 h2 h3 ⊢
  rw [h0.1, h1.1, h2.1]
  refine ⟨h0.2, h1.2, h2.2, h3.1, h3.2.1, fun hW => ?_⟩
  rw [h3.2.2, hW]; rfl

end

/-! ## 9. Tier-0 Axiom Hygiene Certificates (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.qOssAhbToApbBioMux_wf'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qOssAhbToApbBioMux_wf

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.qOssAhbToApbBioMux_write_exact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qOssAhbToApbBioMux_write_exact

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.qOssAhbToApbBioMux_read_exact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qOssAhbToApbBioMux_read_exact

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.qOssAhbToAhbSync_single_exact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qOssAhbToAhbSync_single_exact

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus
