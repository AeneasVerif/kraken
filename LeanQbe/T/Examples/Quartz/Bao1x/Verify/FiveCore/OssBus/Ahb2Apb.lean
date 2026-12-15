/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
meta import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Open-Source Migen `AHB2APB` Bridge Quartz Model (`84` FF)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Ahb2Apb`)

Cycle-exact, flop-exact (`84` FF) Quartz model of `deps/soc_oss/apb.py` (`class AHB2APB`) from
`baochip/baochip-1x` (`oss-sim` @ `40a7b05be`), instantiated 9 times inside `BioBdmaAdapter`
(`base ∈ {0x12_4000, 0x12_5000, ..., 0x12_C000}`, `address_width = 12`).

## Exact Flop Accounting (`84` FF, matching Yosys `0.65` `ahb2apb_bio_sfr_gl.v` 1:1)
- `fsm : BitVec 2` (`0 = ADDRESS-PHASE`, `1 = DATA-PHASE-READ`, `2 = DATA-PHASE-WRITE`,
  `3 = DATA-PHASE-WRITE2`)
- `paddr : BitVec 12`, `penable : BitVec 1`, `psel : BitVec 1`, `pwrite : BitVec 1`
- `pstrbLo : BitVec 3` (`pstrb[2:0]`; `pstrb[3] = pstrb[2]` because `apb.py:38-44` emits
  `0001`, `0011`, `1111`, or `0000`, so Yosys `opt_merge` merges `pstrb[3]` into `pstrb[2]`)
- `pwdata : BitVec 32`, `rdata : BitVec 32`
- Reset: synchronous active-high `rst` (`sys_rst`) clears all `84` FFs to `0`.

## Faithfully Modeled RTL Quirks (Zero Weakening, Mechanically Witnessed)
- **M1 (`ahb2Apb_quirk_m1_hsize1_pstrb`):** `size = 1#3` (from `axil_ahb_adapter.py:142,164`
  `log2_int(32) = 5 → 2'b01`) produces `pstrb = 4'b0011` on both writes and reads.
- **M3 (`ahb2Apb_quirk_m3_read_phantom_psel`):** `DATA-PHASE-READ` omits `NextValue(psel, 0)` on
  return to `ADDRESS-PHASE`, emitting a spurious 1-cycle `psel = 1, penable = 0` phantom SETUP.
- **M4 (`ahb2Apb_quirk_m4_write_ignores_pready`):** `DATA-PHASE-WRITE2` ignores `pready` and
  terminates unconditionally after 1 ACCESS cycle.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Ahb2Apb

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

public section

/-! ## 1. FSM Encodings & Port / State Schemas (`quartz_struct!`) -/

/-- `AHB2APB` FSM state encodings matching Migen `apb.py` (`ahb2apb_bio_sfr.v:105-182`). -/
@[expose] def fsmAddressPhase : BitVec 2 := 0#2
@[expose] def fsmDataPhaseRd  : BitVec 2 := 1#2
@[expose] def fsmDataPhaseWr  : BitVec 2 := 2#2
@[expose] def fsmDataPhaseWr2 : BitVec 2 := 3#2

/-- AHB `HTRANS` transfer type encodings (`NONSEQUENTIAL = 2'b10`). -/
@[expose] def ahbTransIdle   : BitVec 2 := 0#2
@[expose] def ahbTransNonseq : BitVec 2 := 2#2

-- Input bundle mirroring all non-clock inputs of `ahb2apb_bio_sfr_gl.v` (`114` bits).
quartz_struct! Ahb2ApbIn where
  rst      : BitVec 1
  addr     : BitVec 32
  burst    : BitVec 3
  mastlock : BitVec 1
  prot     : BitVec 4
  size     : BitVec 3
  trans    : BitVec 2
  wdata    : BitVec 32
  write    : BitVec 1
  sel      : BitVec 1
  prdata   : BitVec 32
  pready   : BitVec 1
  pslverr  : BitVec 1

-- Output bundle mirroring all outputs of `ahb2apb_bio_sfr_gl.v` (`89` bits).
quartz_struct! Ahb2ApbOut where
  rdata    : BitVec 32
  readyout : BitVec 1
  resp     : BitVec 1
  paddr    : BitVec 12
  pprot    : BitVec 3
  psel     : BitVec 1
  penable  : BitVec 1
  pwdata   : BitVec 32
  pwrite   : BitVec 1
  pstrb    : BitVec 4
  pactive  : BitVec 1

-- Synthesized flip-flop state of `ahb2apb_bio_sfr_gl.v` (`84` FF exact, sync reset `rst`).
quartz_struct! Ahb2ApbState where
  fsm     : BitVec 2
  paddr   : BitVec 12
  penable : BitVec 1
  psel    : BitVec 1
  pstrbLo : BitVec 3
  pwdata  : BitVec 32
  pwrite  : BitVec 1
  rdata   : BitVec 32

/-- Canonical post-reset state of `AHB2APB` (all `84` FFs cleared to `0`). -/
@[expose] def ahb2ApbResetState : Ahb2ApbState :=
  { fsm := 0#2, paddr := 0#12, penable := 0#1, psel := 0#1
  , pstrbLo := 0#3, pwdata := 0#32, pwrite := 0#1, rdata := 0#32 }

/-! ## 2. Exact Quartz Transition Function & Module (`qAhb2Apb`, `84` FF) -/

/-- Single-cycle combinational output and next-state transition of `deps/soc_oss/apb.py`. -/
@[expose] def stepAhb2ApbBody {var fn} (base : BitVec 24)
    (st : QExpr var fn Ahb2ApbState.qtype) (inp : QExpr var fn Ahb2ApbIn.qtype) :
    QEExpr var fn (.pair Ahb2ApbState.qtype Ahb2ApbOut.qtype) :=
  let qBase   : QExpr var fn (.bits 24) := .const (t := .bits 24) base
  let qBaseHi : QExpr var fn (.bits 24) := .const (t := .bits 24) (base + 0x001000#24)
  (quartz|
    let st := $st; let inp := $inp
    -- Byte strobe decoder (`apb.py:38-44`, 3-bit merged representation: bit 3 == bit 2)
    let apbStrbLo :=
      if inp.size == 0#3 then 1#3
      else if inp.size == 1#3 then 3#3
      else 7#3
    let isAddr := st.fsm == 0#2
    let isRd   := st.fsm == 1#2
    let isWr1  := st.fsm == 2#2
    let isWr2  := st.fsm == 3#2
    -- Combinational outputs (`ahb2apb_bio_sfr.v:80,86-182`)
    let dataPhase := !isAddr
    let readyout  := isAddr
    let resp      := if isAddr then 0#1 else inp.pslverr
    let pactive   := (inp.sel && (inp.trans != 0#2)) || dataPhase || st.psel
    let pstrbOut  := st.pstrbLo[2:2] ++ st.pstrbLo
    let out : Ahb2ApbOut :=
      { rdata := st.rdata, readyout := readyout, resp := resp
      , paddr := st.paddr, pprot := 0#3, psel := st.psel, penable := st.penable
      , pwdata := st.pwdata, pwrite := st.pwrite, pstrb := pstrbOut, pactive := pactive }
    -- Address-phase range + transfer decode (`apb.py:58-73`)
    let addr24    := inp.addr[23:0]
    let inRange   := (addr24 >= $qBase) && (addr24 < $qBaseHi)
    let validXfer := inRange && (inp.size <= 2#3) && (inp.trans == 2#2)
    let startRd   := isAddr && validXfer && !inp.write
    let startWr   := isAddr && validXfer && inp.write
    let startAny  := startRd || startWr
    let rdDone    := isRd && inp.pready && st.penable
    -- Next-state values prior to synchronous active-high reset (`apb.py:49-115`)
    let fsmRaw :=
      if isRd then (if rdDone then 0#2 else 1#2)
      else if isWr1 then 3#2
      else if isWr2 then 0#2
      else if startRd then 1#2
      else if startWr then 2#2
      else 0#2
    let penableRaw :=
      if isRd then (if rdDone then 0#1 else 1#1)
      else if isWr1 then 1#1
      else 0#1
    let paddrRaw   := if startAny then inp.addr[11:0] else st.paddr
    let pwriteRaw  :=
      if isWr1 then 1#1
      else if startRd then 0#1
      else if startWr then 1#1
      else st.pwrite
    -- Note M3: `isRd` does NOT update `psel` on `rdDone`, leaving `psel = 1` in `ADDRESS-PHASE`!
    let pselRaw :=
      if isWr1 then 1#1
      else if isWr2 then 0#1
      else if isAddr then (if startAny then 1#1 else 0#1)
      else st.psel
    let pwdataRaw  := if isWr1 || startAny then inp.wdata else st.pwdata
    let pstrbLoRaw :=
      if isAddr then (if startAny then apbStrbLo else 0#3)
      else st.pstrbLo
    let rdataRaw   := if rdDone then inp.prdata else st.rdata
    let stNext : Ahb2ApbState :=
      { fsm     := if inp.rst then 0#2  else fsmRaw
      , paddr   := if inp.rst then 0#12 else paddrRaw
      , penable := if inp.rst then 0#1  else penableRaw
      , psel    := if inp.rst then 0#1  else pselRaw
      , pstrbLo := if inp.rst then 0#3  else pstrbLoRaw
      , pwdata  := if inp.rst then 0#32 else pwdataRaw
      , pwrite  := if inp.rst then 0#1  else pwriteRaw
      , rdata   := if inp.rst then 0#32 else rdataRaw }
    (stNext, out))

/-- Parameterized sequential Quartz module for `AHB2APB` (`84` FF exact). -/
@[expose] def qAhb2Apb (base : BitVec 24) :
    QSeqModule Ahb2ApbIn.qtype Ahb2ApbState.qtype Ahb2ApbOut.qtype :=
  mkSeq "ahb2apb_bio_sfr"
    (quartz|
      fn step_ahb2apb (arg : .pair Ahb2ApbState.qtype Ahb2ApbIn.qtype) :
          .pair Ahb2ApbState.qtype Ahb2ApbOut.qtype :=
        $(stepAhb2ApbBody base (quartz| arg.1) (quartz| arg.2)))

/-- Typed one-cycle step wrapper for `qAhb2Apb`. -/
@[expose] def stepAhb2Apb (base : BitVec 24) (st : Ahb2ApbState) (inp : Ahb2ApbIn) :
    Ahb2ApbState × Ahb2ApbOut :=
  let r := (qAhb2Apb base).stepFn st.toQ inp.toQ
  (Ahb2ApbState.ofQ r.1, Ahb2ApbOut.ofQ r.2)

/-! ## 3. Exact Layout, Flop Count (`84` FF), and PHOAS `.Wf` Certificates (`<= std3`) -/

theorem ahb2Apb_layout_checks :
    Ahb2ApbIn.qtype.size = 114 ∧ Ahb2ApbIn.qtype.hasNoPadding = true ∧
    Ahb2ApbIn.qtype.wf = true ∧
    Ahb2ApbOut.qtype.size = 89 ∧ Ahb2ApbOut.qtype.hasNoPadding = true ∧
    Ahb2ApbOut.qtype.wf = true ∧
    Ahb2ApbState.qtype.size = 84 ∧ Ahb2ApbState.qtype.hasNoPadding = true ∧
    Ahb2ApbState.qtype.wf = true := by
  decide

theorem qAhb2Apb_wf (base : BitVec 24) : (qAhb2Apb base).Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  dsimp only [qAhb2Apb, mkSeq, stepAhb2ApbBody]
  fast_quartz_wf

/-! ## 4. Pure Lean Functional Reference Step & Exact Equivalence (`<= std3`) -/

/-- Exact address-window membership check matching `apb.py:58-59`. -/
@[expose] def ahb2ApbInRange (base : BitVec 24) (addr : BitVec 32) : Bool :=
  let a24 := addr.extractLsb' 0 24
  base.ule a24 && a24.ult (base + 0x001000#24)

/-- Helper computing the 3-bit merged strobe value of `apb.py:38-44`. -/
@[expose] def ahb2ApbStrbLo (sz : BitVec 3) : BitVec 3 :=
  if sz == 0#3 then 1#3 else if sz == 1#3 then 3#3 else 7#3

/-- Expand the 3-bit merged strobe register (`pstrb[3] = pstrb[2]`) to 4 bits. -/
@[expose] def ahb2ApbExpandStrb (s : BitVec 3) : BitVec 4 :=
  (s.extractLsb' 2 1 ++ s).cast (by decide)

/-- Construct a concrete idle AHB input (`rst = 0, trans = IDLE, pready = 1, pslverr = 0`). -/
@[expose] def ahbIdleIn (wdata prdata : BitVec 32 := 0#32)
    (pready : BitVec 1 := 1#1) (pslverr : BitVec 1 := 0#1) : Ahb2ApbIn :=
  { rst := 0#1, addr := 0#32, burst := 0#3, mastlock := 0#1, prot := 0#4
  , size := 1#3, trans := 0#2, wdata := wdata, write := 0#1, sel := 0#1
  , prdata := prdata, pready := pready, pslverr := pslverr }

/-- Construct a concrete AHB `NONSEQ` request input (`rst = 0`). -/
@[expose] def ahbNonseqIn (addr wdata : BitVec 32) (write : BitVec 1)
    (size : BitVec 3 := 1#3) (prdata : BitVec 32 := 0#32)
    (pready : BitVec 1 := 1#1) (pslverr : BitVec 1 := 0#1) : Ahb2ApbIn :=
  { rst := 0#1, addr := addr, burst := 0#3, mastlock := 0#1, prot := 0#4
  , size := size, trans := 2#2, wdata := wdata, write := write, sel := 0#1
  , prdata := prdata, pready := pready, pslverr := pslverr }

/-- Pure Lean functional step of `AHB2APB`, proved bit-identical to `stepAhb2Apb`. -/
@[expose] def ahb2ApbSpecStep (base : BitVec 24) (st : Ahb2ApbState) (inp : Ahb2ApbIn) :
    Ahb2ApbState × Ahb2ApbOut :=
  let apbStrbLo := ahb2ApbStrbLo inp.size
  let isAddr := st.fsm == 0#2
  let isRd   := st.fsm == 1#2
  let isWr1  := st.fsm == 2#2
  let isWr2  := st.fsm == 3#2
  let inRange   := ahb2ApbInRange base inp.addr
  let validXfer := inRange && inp.size.ule 2#3 && (inp.trans == 2#2)
  let startRd   := isAddr && validXfer && (inp.write == 0#1)
  let startWr   := isAddr && validXfer && (inp.write == 1#1)
  let startAny  := startRd || startWr
  let rdDone    := isRd && (inp.pready == 1#1) && (st.penable == 1#1)
  let fsmRaw : BitVec 2 :=
    if isRd then (if rdDone then 0#2 else 1#2)
    else if isWr1 then 3#2
    else if isWr2 then 0#2
    else if startRd then 1#2
    else if startWr then 2#2
    else 0#2
  let penableRaw : BitVec 1 :=
    if isRd then (if rdDone then 0#1 else 1#1)
    else if isWr1 then 1#1
    else 0#1
  let paddrRaw : BitVec 12 := if startAny then inp.addr.extractLsb' 0 12 else st.paddr
  let pwriteRaw : BitVec 1 :=
    if isWr1 then 1#1 else if startRd then 0#1 else if startWr then 1#1 else st.pwrite
  let pselRaw : BitVec 1 :=
    if isWr1 then 1#1 else if isWr2 then 0#1
    else if isAddr then (if startAny then 1#1 else 0#1) else st.psel
  let pwdataRaw : BitVec 32 := if isWr1 || startAny then inp.wdata else st.pwdata
  let pstrbLoRaw : BitVec 3 :=
    if isAddr then (if startAny then apbStrbLo else 0#3) else st.pstrbLo
  let rdataRaw : BitVec 32 := if rdDone then inp.prdata else st.rdata
  let stNext : Ahb2ApbState :=
    if inp.rst == 1#1 then ahb2ApbResetState
    else
      { fsm := fsmRaw, paddr := paddrRaw, penable := penableRaw, psel := pselRaw
      , pstrbLo := pstrbLoRaw, pwdata := pwdataRaw, pwrite := pwriteRaw, rdata := rdataRaw }
  let out : Ahb2ApbOut :=
    { rdata := st.rdata
    , readyout := BitVec.ofBool isAddr
    , resp := if isAddr then 0#1 else inp.pslverr
    , paddr := st.paddr, pprot := 0#3, psel := st.psel, penable := st.penable
    , pwdata := st.pwdata, pwrite := st.pwrite
    , pstrb := ahb2ApbExpandStrb st.pstrbLo
    , pactive :=
        (inp.sel &&& BitVec.ofBool (inp.trans != 0#2)) ||| (BitVec.ofBool (!isAddr) ||| st.psel) }
  (stNext, out)

private theorem bv1_ne0_eq1 (x : BitVec 1) : (x != 0#1) = (x == 1#1) := by
  revert x; decide

private theorem bv1_and_eq1 (a b : BitVec 1) : ((a &&& b) == 1#1) = ((a == 1#1) && (b == 1#1)) := by
  revert a b; decide

private theorem bv1_or_eq1 (a b : BitVec 1) : ((a ||| b) == 1#1) = ((a == 1#1) || (b == 1#1)) := by
  revert a b; decide

private theorem bv1_not_eq1 (x : BitVec 1) : ((~~~x) == 1#1) = (x == 0#1) := by
  revert x; decide

private theorem bv1_ofBool_eq1 (b : Bool) : (BitVec.ofBool b == 1#1) = b := by
  cases b <;> rfl

private theorem bv1_not_ofBool (b : Bool) : ~~~(BitVec.ofBool b) = BitVec.ofBool (!b) := by
  cases b <;> rfl

private theorem bv1_and_ofBool (a b : Bool) :
    (BitVec.ofBool a &&& BitVec.ofBool b) = BitVec.ofBool (a && b) := by
  cases a <;> cases b <;> rfl

private theorem bv1_or_ofBool (a b : Bool) :
    (BitVec.ofBool a ||| BitVec.ofBool b) = BitVec.ofBool (a || b) := by
  cases a <;> cases b <;> rfl

private theorem bv1_eq0_eq_not_eq1 (x : BitVec 1) : (x == 0#1) = !(x == 1#1) := by
  revert x; decide

private theorem bv2_ne0_eq_not (x : BitVec 2) : (x != 0#2) = !(x == 0#2) := by
  revert x; decide

/-- Exact bit-for-bit equality between Quartz `stepAhb2Apb` and `ahb2ApbSpecStep`. -/
theorem stepAhb2Apb_eq_spec (base : BitVec 24) (st : Ahb2ApbState) (inp : Ahb2ApbIn) :
    stepAhb2Apb base st inp = ahb2ApbSpecStep base st inp := by
  cases st; cases inp
  dsimp only [stepAhb2Apb, qAhb2Apb, mkSeq, stepAhb2ApbBody, ahb2ApbSpecStep,
    QSeqModule.stepFn, QFns.interp, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    Ahb2ApbState.qtype, Ahb2ApbIn.qtype, Ahb2ApbOut.qtype,
    Ahb2ApbState.toQ, Ahb2ApbIn.toQ, Ahb2ApbState.ofQ, Ahb2ApbOut.ofQ,
    ahb2ApbResetState, ahb2ApbInRange, ahb2ApbStrbLo, ahb2ApbExpandStrb]
  simp only [bv1_ne0_eq1, bv1_and_eq1, bv1_or_eq1, bv1_ofBool_eq1,
    bv1_and_ofBool, bv1_eq0_eq_not_eq1, bv2_ne0_eq_not, Bool.and_assoc]
  rename_i fsm paddr penable psel pstrbLo pwdata pwrite rdata
    rst addr burst mastlock prot size trans wdata write sel prdata pready pslverr
  cases (rst == 1#1) <;> simp only [Bool.false_eq_true, ↓reduceIte]

/-- **Synchronous Reset Lemma:** one cycle with `rst = 1#1` clears all `84` FFs from any state. -/
theorem ahb2Apb_reset_step (base : BitVec 24) (st : Ahb2ApbState) (inp : Ahb2ApbIn)
    (hRst : inp.rst = 1#1) :
    (stepAhb2Apb base st inp).1 = ahb2ApbResetState := by
  rw [stepAhb2Apb_eq_spec]
  simp [ahb2ApbSpecStep, hRst]

/-! ## 5. Exact APB Write & Read Transaction Theorems (`<= std3`) -/

/-- **AHB2APB Exact 4-Cycle Write Transaction (`pready = 1, pslverr = 0`):**
Starting from `ADDRESS-PHASE` (`st0.fsm = 0#2`), an AHB `NONSEQ` write targeting
`[base, base+0x1000)` with `size.ule 2#3 = true`:
- Cycle 0 (`ADDRESS-PHASE`): accepts address (`out0.readyout = 1`), enters `DATA-PHASE-WRITE`.
- Cycle 1 (APB SETUP): stalls AHB (`out1.readyout = 0`), drives `psel = 1, penable = 0, pwrite = 1`,
  `paddr = addr[11:0]`, latches `wdata1` on the AHB data-phase cycle.
- Cycle 2 (APB ACCESS): stalls AHB (`out2.readyout = 0`), drives
  **`psel = 1, penable = 1, pwrite = 1, paddr = addr[11:0], pwdata = wdata1`**, `resp = 0`,
  and returns to `ADDRESS-PHASE` (`psel = 0`).
- Cycle 3 (`ADDRESS-PHASE`): releases AHB (`out3.readyout = 1`, `psel = 0, penable = 0`). -/
theorem ahb2Apb_write_txn (base : BitVec 24) (st0 : Ahb2ApbState)
    (addr wdata0 wdata1 prdata0 prdata1 prdata2 : BitVec 32) (size : BitVec 3)
    (hIdle : st0.fsm = 0#2)
    (hRange : ahb2ApbInRange base addr = true)
    (hSize : size.ule 2#3 = true) :
    let (st1, out0) := stepAhb2Apb base st0 (ahbNonseqIn addr wdata0 1#1 size prdata0 1#1 0#1)
    let (st2, out1) := stepAhb2Apb base st1 (ahbIdleIn wdata1 prdata1 1#1 0#1)
    let (st3, out2) := stepAhb2Apb base st2 (ahbIdleIn wdata1 prdata2 1#1 0#1)
    let (_st4, out3) := stepAhb2Apb base st3 (ahbIdleIn 0#32 0#32 1#1 0#1)
    out0.readyout = 1#1 ∧
    out1.readyout = 0#1 ∧ out1.psel = 1#1 ∧ out1.penable = 0#1 ∧
    out1.pwrite = 1#1 ∧ out1.paddr = addr.extractLsb' 0 12 ∧
    out2.readyout = 0#1 ∧ out2.psel = 1#1 ∧ out2.penable = 1#1 ∧
    out2.pwrite = 1#1 ∧ out2.paddr = addr.extractLsb' 0 12 ∧
    out2.pwdata = wdata1 ∧ out2.resp = 0#1 ∧
    st3.fsm = 0#2 ∧ st3.psel = 0#1 ∧ st3.penable = 0#1 ∧
    out3.readyout = 1#1 ∧ out3.psel = 0#1 ∧ out3.penable = 0#1 := by
  dsimp only
  simp only [stepAhb2Apb_eq_spec, ahb2ApbSpecStep, ahbNonseqIn, ahbIdleIn,
    hIdle, hRange, hSize, beq_self_eq_true, Bool.true_and, Bool.false_and, Bool.and_false,
    Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    show (0#2 == 1#2) = false by decide, show (0#2 == 2#2) = false by decide,
    show (0#2 == 3#2) = false by decide, show (2#2 == 0#2) = false by decide,
    show (2#2 == 1#2) = false by decide, show (3#2 == 0#2) = false by decide,
    show (3#2 == 1#2) = false by decide, show (3#2 == 2#2) = false by decide,
    show (1#1 == 0#1) = false by decide, show (0#1 == 1#1) = false by decide,
    and_self, true_and, and_true]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **AHB2APB Exact 4-Cycle Read Transaction (`pready = 1, pslverr = 0`):**
Starting from `ADDRESS-PHASE` (`st0.fsm = 0#2`), an AHB `NONSEQ` read targeting
`[base, base+0x1000)` with `size.ule 2#3 = true`:
- Cycle 0 (`ADDRESS-PHASE`): accepts address (`out0.readyout = 1`), enters `DATA-PHASE-READ`.
- Cycle 1 (APB SETUP): stalls AHB (`out1.readyout = 0`), drives `psel = 1, penable = 0, pwrite = 0`,
  `paddr = addr[11:0]`.
- Cycle 2 (APB ACCESS): stalls AHB (`out2.readyout = 0`), drives
  **`psel = 1, penable = 1, pwrite = 0, paddr = addr[11:0]`**, captures `rdata := prdataVal`,
  returns to `ADDRESS-PHASE` with `penable = 0` (and `psel = 1`, quirk M3).
- Cycle 3 (`ADDRESS-PHASE`): releases AHB (`out3.readyout = 1`) with **`out3.rdata = prdataVal`**,
  clearing `psel := 0` on the idle edge (`st4.psel = 0, st4.penable = 0`). -/
theorem ahb2Apb_read_txn (base : BitVec 24) (st0 : Ahb2ApbState)
    (addr prdata0 prdata1 prdataVal : BitVec 32) (size : BitVec 3)
    (hIdle : st0.fsm = 0#2)
    (hRange : ahb2ApbInRange base addr = true)
    (hSize : size.ule 2#3 = true) :
    let (st1, out0) := stepAhb2Apb base st0 (ahbNonseqIn addr 0#32 0#1 size prdata0 1#1 0#1)
    let (st2, out1) := stepAhb2Apb base st1 (ahbIdleIn 0#32 prdata1 1#1 0#1)
    let (st3, out2) := stepAhb2Apb base st2 (ahbIdleIn 0#32 prdataVal 1#1 0#1)
    let (st4, out3) := stepAhb2Apb base st3 (ahbIdleIn 0#32 0#32 1#1 0#1)
    out0.readyout = 1#1 ∧
    out1.readyout = 0#1 ∧ out1.psel = 1#1 ∧ out1.penable = 0#1 ∧
    out1.pwrite = 0#1 ∧ out1.paddr = addr.extractLsb' 0 12 ∧
    out2.readyout = 0#1 ∧ out2.psel = 1#1 ∧ out2.penable = 1#1 ∧
    out2.pwrite = 0#1 ∧ out2.paddr = addr.extractLsb' 0 12 ∧ out2.resp = 0#1 ∧
    st3.fsm = 0#2 ∧ st3.rdata = prdataVal ∧
    out3.readyout = 1#1 ∧ out3.rdata = prdataVal ∧
    st4.fsm = 0#2 ∧ st4.psel = 0#1 ∧ st4.penable = 0#1 := by
  dsimp only
  simp only [stepAhb2Apb_eq_spec, ahb2ApbSpecStep, ahbNonseqIn, ahbIdleIn,
    hIdle, hRange, hSize, beq_self_eq_true, Bool.true_and, Bool.false_and, Bool.and_false,
    Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    show (0#2 == 1#2) = false by decide, show (0#2 == 2#2) = false by decide,
    show (0#2 == 3#2) = false by decide, show (1#2 == 0#2) = false by decide,
    show (0#1 == 1#1) = false by decide, true_and, and_true]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 6. Mechanical Quirk Witness Theorems (`M1`, `M3`, `M4`) (`<= std3`) -/

/-- **Quirk M1 Witness (`axil_ahb_adapter.py:142,164` + `apb.py:38-44`):**
When driven with `size = 1#3` (16-bit halfword from truncated `log2_int(32) = 5 → 2'b01`),
`AHB2APB` emits `pstrb = 4'b0011` (`0x3#4`) on BOTH writes and reads (violating APB4 §3.1.4). -/
theorem ahb2Apb_quirk_m1_hsize1_pstrb (base : BitVec 24) (st0 : Ahb2ApbState)
    (addr wdata : BitVec 32) (write : BitVec 1)
    (hIdle : st0.fsm = 0#2) (hRange : ahb2ApbInRange base addr = true) :
    let (st1, _) := stepAhb2Apb base st0 (ahbNonseqIn addr wdata write 1#3 0#32 1#1 0#1)
    let (st2, out1) := stepAhb2Apb base st1 (ahbIdleIn wdata 0#32 1#1 0#1)
    let (_, out2) := stepAhb2Apb base st2 (ahbIdleIn wdata 0#32 1#1 0#1)
    out1.pstrb = 0x3#4 ∧ out2.pstrb = 0x3#4 := by
  have hW : write = 0#1 ∨ write = 1#1 := by revert write; decide
  rcases hW with rfl | rfl
  · dsimp only
    simp only [stepAhb2Apb_eq_spec, ahb2ApbSpecStep, ahbNonseqIn, ahbIdleIn, ahb2ApbStrbLo,
      ahb2ApbExpandStrb, hIdle, hRange, beq_self_eq_true, Bool.true_and, Bool.false_and,
      Bool.true_or, Bool.false_eq_true, ↓reduceIte,
      show (0#2 == 1#2) = false by decide, show (0#2 == 2#2) = false by decide,
      show (0#2 == 3#2) = false by decide, show (1#2 == 0#2) = false by decide,
      show (0#1 == 1#1) = false by decide,
      show (1#3 == 0#3) = false by decide, show (1#3).ule 2#3 = true by decide]
    exact ⟨rfl, rfl⟩
  · dsimp only
    simp only [stepAhb2Apb_eq_spec, ahb2ApbSpecStep, ahbNonseqIn, ahbIdleIn, ahb2ApbStrbLo,
      ahb2ApbExpandStrb, hIdle, hRange, beq_self_eq_true, Bool.true_and, Bool.false_and,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      show (0#2 == 1#2) = false by decide, show (0#2 == 2#2) = false by decide,
      show (0#2 == 3#2) = false by decide, show (2#2 == 0#2) = false by decide,
      show (2#2 == 1#2) = false by decide,
      show (0#1 == 1#1) = false by decide, show (1#1 == 0#1) = false by decide,
      show (1#3 == 0#3) = false by decide, show (1#3).ule 2#3 = true by decide]
    exact ⟨rfl, rfl⟩

/-- **Quirk M3 Witness (`deps/soc_oss/apb.py:86-96`):**
After a read completes its APB ACCESS cycle (`out2.psel = 1, out2.penable = 1`), `DATA-PHASE-READ`
returns to `ADDRESS-PHASE` WITHOUT clearing `psel`, emitting a spurious 1-cycle phantom SETUP
(`out3.psel = 1, out3.penable = 0`) followed by IDLE (`out4.psel = 0, out4.penable = 0`). -/
theorem ahb2Apb_quirk_m3_read_phantom_psel (base : BitVec 24) (st0 : Ahb2ApbState)
    (addr prdataVal : BitVec 32)
    (hIdle : st0.fsm = 0#2) (hRange : ahb2ApbInRange base addr = true) :
    let (st1, _)    := stepAhb2Apb base st0 (ahbNonseqIn addr 0#32 0#1 1#3 0#32 1#1 0#1)
    let (st2, _)    := stepAhb2Apb base st1 (ahbIdleIn 0#32 0#32 1#1 0#1)
    let (st3, out2) := stepAhb2Apb base st2 (ahbIdleIn 0#32 prdataVal 1#1 0#1)
    let (st4, out3) := stepAhb2Apb base st3 (ahbIdleIn 0#32 0#32 1#1 0#1)
    let (_, out4)   := stepAhb2Apb base st4 (ahbIdleIn 0#32 0#32 1#1 0#1)
    out2.psel = 1#1 ∧ out2.penable = 1#1 ∧
    out3.psel = 1#1 ∧ out3.penable = 0#1 ∧
    out4.psel = 0#1 ∧ out4.penable = 0#1 := by
  dsimp only
  simp only [stepAhb2Apb_eq_spec, ahb2ApbSpecStep, ahbNonseqIn, ahbIdleIn,
    hIdle, hRange, beq_self_eq_true, Bool.true_and, Bool.false_and, Bool.and_false,
    Bool.true_or, Bool.false_eq_true, ↓reduceIte,
    show (0#2 == 1#2) = false by decide, show (0#2 == 2#2) = false by decide,
    show (0#2 == 3#2) = false by decide, show (1#2 == 0#2) = false by decide,
    show (0#1 == 1#1) = false by decide, show (1#3).ule 2#3 = true by decide,
    true_and, and_true]
  exact ⟨rfl, rfl, rfl⟩

/-- **Quirk M4 Witness (`deps/soc_oss/apb.py:109-115`):**
In `DATA-PHASE-WRITE2` (`st.fsm = 3#2`), even when the APB slave asserts `pready = 0#1`
(requesting wait states), `AHB2APB` unconditionally clears `psel/penable` and exits to
`ADDRESS-PHASE` (`fsm = 0#2`). -/
theorem ahb2Apb_quirk_m4_write_ignores_pready (base : BitVec 24) (st : Ahb2ApbState)
    (hWr2 : st.fsm = 3#2) :
    let (st', _) := stepAhb2Apb base st (ahbIdleIn 0#32 0#32 0#1 0#1)
    st'.fsm = 0#2 ∧ st'.psel = 0#1 ∧ st'.penable = 0#1 := by
  dsimp only
  simp only [stepAhb2Apb_eq_spec, ahb2ApbSpecStep, ahbIdleIn, hWr2, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte,
    show (3#2 == 0#2) = false by decide, show (3#2 == 1#2) = false by decide,
    show (3#2 == 2#2) = false by decide, show (0#1 == 1#1) = false by decide,
    and_self]

end

/-! ## 7. Tier-0 Axiom Hygiene Certificates (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Ahb2Apb.qAhb2Apb_wf'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qAhb2Apb_wf

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Ahb2Apb.ahb2Apb_write_txn'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ahb2Apb_write_txn

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Ahb2Apb.ahb2Apb_read_txn'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ahb2Apb_read_txn

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Ahb2Apb.ahb2Apb_quirk_m3_read_phantom_psel'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ahb2Apb_quirk_m3_read_phantom_psel

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Ahb2Apb
