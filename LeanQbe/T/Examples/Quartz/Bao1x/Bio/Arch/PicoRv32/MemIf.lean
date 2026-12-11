/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x BIO PicoRV32 Memory-Interface State Machine
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.MemIf`)

Cycle-exact and register-exact Quartz specification of the PicoRV32 native + look-ahead memory
interface (`picorv32.v` lines 402-697 and 1347-1356) in the BIO silicon configuration
(`COMPRESSED_ISA = 1`, `LATCHED_MEM_RDATA = 0`, `ENABLE_IRQ = 0`).

Provides:
- `memComb` / `memCombFn`: combinational look-ahead interface (`mem_la_*`, `mem_xfer`, `mem_done`,
  `mem_rdata_latched`, `mem_rdata_word`, `clear_prefetched_high_word`).
- `stepMemIf` / `stepMemIfFn`: sequential update of all 18 memory-interface registers (`129` FF),
  composing `Decode.expandRvcMemFn` for `mem_rdata_q`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.MemIf

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32

public section

/-! ## 1. Memory-Interface Combinational & Sequential Port Records -/

-- Inputs to `memComb`.
quartz_struct! MemCombIn where
  resetn         : BitVec 1
  mem            : PicoMemState
  next_pc_hi     : BitVec 31  -- next_pc[31:1]; bit 0 = 0
  reg_op1        : BitVec 32
  reg_op2        : BitVec 32
  latched_branch : BitVec 1
  mem_ready      : BitVec 1
  mem_rdata      : BitVec 32

-- Combinational outputs of `memComb`.
quartz_struct! MemCombOut where
  clear_prefetched_high_word     : BitVec 1
  mem_la_firstword               : BitVec 1
  mem_la_use_prefetched_high_word : BitVec 1
  mem_xfer                       : BitVec 1
  mem_done                       : BitVec 1
  mem_la_read                    : BitVec 1
  mem_la_write                   : BitVec 1
  mem_la_addr                    : BitVec 32
  mem_la_wdata                   : BitVec 32
  mem_la_wstrb                   : BitVec 4
  mem_rdata_latched              : BitVec 32
  mem_rdata_word                 : BitVec 32

-- Inputs to `stepMemIf`.
quartz_struct! StepMemIfIn where
  resetn               : BitVec 1
  trap                 : BitVec 1
  mem_ready            : BitVec 1
  mem_rdata            : BitVec 32
  mem                  : PicoMemState
  mc                   : MemCombOut
  next_mem_wordsize    : BitVec 2
  next_mem_do_prefetch : BitVec 1
  next_mem_do_rinst    : BitVec 1
  next_mem_do_rdata    : BitVec 1
  next_mem_do_wdata    : BitVec 1

/-! ## 2. Combinational Memory & Look-Ahead Logic (`picorv32.v` L413-484, L1350-1356) -/

/-- Combinational memory-interface logic matching `picorv32.v` lines 413-484 and 1350-1356
(`COMPRESSED_ISA = 1`, `LATCHED_MEM_RDATA = 0`, `ENABLE_IRQ = 0`). -/
@[expose] def memComb {var fn}
    (inp : QExpr var fn MemCombIn.qtype) : QEExpr var fn MemCombOut.qtype :=
  (quartz|
    let inp := $inp
    let rstn := inp.resetn; let m := inp.mem
    let op1 := inp.reg_op1; let op2 := inp.reg_op2
    let rdata := inp.mem_rdata; let npHi := inp.next_pc_hi
    -- clear_prefetched_high_word (L1350-1356, irq_state = 0, COMPRESSED_ISA = 1)
    let clrPhw :=
      if inp.latched_branch || !rstn then true
      else if !m.prefetched_high_word then false
      else m.clear_prefetched_high_word_q
    let doInst := m.mem_do_prefetch || m.mem_do_rinst
    let laFirst := doInst && npHi[0] && !m.mem_la_secondword
    let usePhw := laFirst && m.prefetched_high_word && !clrPhw
    let xfer := (m.mem_valid && inp.mem_ready) || (usePhw && m.mem_do_rinst)
    let effFirst := if !m.last_mem_valid then laFirst else m.mem_la_firstword_reg
    let laFirstXfer := xfer && effFirst
    let rdataNoShuf := if xfer then rdata else m.mem_rdata_q
    let rdataLatched :=
      if usePhw then 0#16 ++ m.mem_16bit_buffer
      else if m.mem_la_secondword then rdataNoShuf[15:0] ++ m.mem_16bit_buffer
      else if laFirst then 0#16 ++ rdataNoShuf[31:16]
      else rdataNoShuf
    let is32Bit := rdataLatched[1:0] == 3#2
    let mDone :=
      rstn &&
      ((xfer && (m.mem_state != 0#2) &&
          (m.mem_do_rinst || m.mem_do_rdata || m.mem_do_wdata)) ||
        ((m.mem_state == 3#2) && m.mem_do_rinst)) &&
      (!laFirst || (!is32Bit && xfer))
    let laWrite := rstn && (m.mem_state == 0#2) && m.mem_do_wdata
    let laRead :=
      rstn &&
      ((!usePhw && (m.mem_state == 0#2) && (doInst || m.mem_do_rdata)) ||
        (xfer && effFirst && !m.mem_la_secondword && is32Bit))
    let laAddr :=
      if doInst then (npHi[30:1] + zext(30, laFirstXfer)) ++ 0#2
      else op1[31:2] ++ 0#2
    -- mem_la_wdata / mem_la_wstrb / mem_rdata_word (L452-484)
    let ws := m.mem_wordsize
    let laWdata :=
      if ws == 1#2 then op2[15:0] ++ op2[15:0]
      else if ws == 2#2 then op2[7:0] ++ op2[7:0] ++ op2[7:0] ++ op2[7:0]
      else op2
    let bStrb := 1#4 <<< zext(4, op1[1:0])
    let laWstrb :=
      if ws == 0#2 then 0xf#4
      else if ws == 1#2 then (if op1[1] then 0xc#4 else 0x3#4)
      else if ws == 2#2 then bStrb
      else 0#4
    let rHalf := if op1[1] then rdata[31:16] else rdata[15:0]
    let rByte := $qMux4(op1[1:0], rdata[7:0], rdata[15:8], rdata[23:16], rdata[31:24])
    let rWord :=
      if ws == 1#2 then 0#16 ++ rHalf
      else if ws == 2#2 then 0#24 ++ rByte
      else rdata
    { clear_prefetched_high_word := clrPhw
    , mem_la_firstword := laFirst
    , mem_la_use_prefetched_high_word := usePhw
    , mem_xfer := xfer
    , mem_done := mDone
    , mem_la_read := laRead
    , mem_la_write := laWrite
    , mem_la_addr := laAddr
    , mem_la_wdata := laWdata
    , mem_la_wstrb := laWstrb
    , mem_rdata_latched := rdataLatched
    , mem_rdata_word := rWord : MemCombOut })

/-- Closed `QFns` wrapper for `memComb`. -/
@[expose] def memCombFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn MemCombIn.qtype MemCombOut.qtype :=
  (quartz|
    fn mem_comb (arg : MemCombIn.qtype) : MemCombOut.qtype :=
      $(memComb (quartz| arg)))

theorem memCombFn_wf : QFns.Wf memCombFn :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

/-! ## 3. Sequential Memory-Interface FSM (`picorv32.v` L441-450, L486-600, L621-697, L1348) -/

/-- Full single-cycle sequential update of `PicoMemState` (`129` FF). Composes
`Decode.expandRvcMemFn` for `mem_rdata_q`. Mirrors `picorv32.v` L441-450, L486-600, L621-697. -/
@[expose] def stepMemIfFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn StepMemIfIn.qtype PicoMemState.qtype :=
  (quartz|
    use expandFn := Decode.expandRvcMemFn
    fn step_mem_if (inp : StepMemIfIn.qtype) : PicoMemState.qtype :=
      let rstn := inp.resetn; let m := inp.mem; let mc := inp.mc
      let rdata := inp.mem_rdata
      -- Block 1 (L441-450)
      let firstRegNext :=
        if !rstn then false
        else if !m.last_mem_valid then mc.mem_la_firstword
        else m.mem_la_firstword_reg
      let lastValidNext := if !rstn then false else m.mem_valid && !inp.mem_ready
      -- Block 2 (L486-600): mem_rdata_q with RV32C expansion
      let doInst := m.mem_do_prefetch || m.mem_do_rinst
      let rdataQNext := expandFn({
        cur_rdata_q := m.mem_rdata_q,
        mem_rdata_latched := mc.mem_rdata_latched,
        mem_xfer := mc.mem_xfer,
        mem_done := mc.mem_done,
        mem_do_inst := doInst : Decode.ExpandRvcMemIn })
      -- Block 3 (L621-697)
      let rstOrTrap := !rstn || inp.trap
      let laAny := mc.mem_la_read || mc.mem_la_write
      let addrNormal := if laAny then mc.mem_la_addr[31:2] else m.mem_addr_hi
      let wstrbPre :=
        if laAny then (if mc.mem_la_write then mc.mem_la_wstrb else 0#4) else m.mem_wstrb
      let wdataNormal := if mc.mem_la_write then mc.mem_la_wdata else m.mem_wdata
      -- State 0 updates
      let s0Rd := doInst || m.mem_do_rdata
      let s0Valid0 := if s0Rd then !mc.mem_la_use_prefetched_high_word else m.mem_valid
      let s0Instr0 := if s0Rd then doInst else m.mem_instr
      let s0Wstrb  := if s0Rd then 0#4 else wstrbPre
      let s0State0 := if s0Rd then 1#2 else m.mem_state
      let s0Valid  := if m.mem_do_wdata then true else s0Valid0
      let s0Instr  := if m.mem_do_wdata then false else s0Instr0
      let s0State  := if m.mem_do_wdata then 2#2 else s0State0
      -- State 1 updates
      let s1Cont := mc.mem_xfer && mc.mem_la_read
      let s1End  := mc.mem_xfer && !mc.mem_la_read
      let s1SaveHi := !m.mem_do_rdata && ((rdata[1:0] != 3#2) || m.mem_la_secondword)
      let s1Valid := if s1Cont then true else if s1End then false else m.mem_valid
      let s1SecW  := if s1Cont then true else if s1End then false else m.mem_la_secondword
      let s1Buf16 :=
        if s1Cont && !mc.mem_la_use_prefetched_high_word then rdata[31:16]
        else if s1End && s1SaveHi then rdata[31:16]
        else m.mem_16bit_buffer
      let s1Phw :=
        if s1End && !m.mem_do_rdata then s1SaveHi
        else m.prefetched_high_word
      let s1State :=
        if s1End then (if m.mem_do_rinst || m.mem_do_rdata then 0#2 else 3#2)
        else m.mem_state
      -- State 2 & State 3 updates
      let s2Valid := if mc.mem_xfer then false else m.mem_valid
      let s2State := if mc.mem_xfer then 0#2 else m.mem_state
      let s3State := if m.mem_do_rinst then 0#2 else m.mem_state
      -- Mux across mem_state (normal branch)
      let validNorm :=
        if m.mem_state == 0#2 then s0Valid
        else if m.mem_state == 1#2 then s1Valid
        else if m.mem_state == 2#2 then s2Valid
        else m.mem_valid
      let instrNorm := if m.mem_state == 0#2 then s0Instr else m.mem_instr
      let wstrbNorm := if m.mem_state == 0#2 then s0Wstrb else wstrbPre
      let stateNorm :=
        if m.mem_state == 0#2 then s0State
        else if m.mem_state == 1#2 then s1State
        else if m.mem_state == 2#2 then s2State
        else s3State
      let secWNorm  := if m.mem_state == 1#2 then s1SecW  else m.mem_la_secondword
      let buf16Norm := if m.mem_state == 1#2 then s1Buf16 else m.mem_16bit_buffer
      let phwNorm   := if m.mem_state == 1#2 then s1Phw   else m.prefetched_high_word
      -- Reset / trap override + clear_prefetched_high_word final override (L622-629, L695-696)
      let validNext :=
        if rstOrTrap then (if !rstn || inp.mem_ready then false else m.mem_valid) else validNorm
      let stateNext :=
        if rstOrTrap then (if !rstn then 0#2 else m.mem_state) else stateNorm
      let phwPre := if rstOrTrap then false else phwNorm
      let phwNext := if mc.clear_prefetched_high_word then false else phwPre
      { mem_valid                    := validNext
      , mem_instr                    := if rstOrTrap then m.mem_instr else instrNorm
      , mem_addr_hi                  := if rstOrTrap then m.mem_addr_hi else addrNormal
      , mem_wdata                    := if rstOrTrap then m.mem_wdata else wdataNormal
      , mem_wstrb                    := if rstOrTrap then m.mem_wstrb else wstrbNorm
      , mem_state                    := stateNext
      , mem_wordsize                 := inp.next_mem_wordsize
      , mem_rdata_q                  := rdataQNext
      , mem_do_prefetch              := inp.next_mem_do_prefetch
      , mem_do_rinst                 := inp.next_mem_do_rinst
      , mem_do_rdata                 := inp.next_mem_do_rdata
      , mem_do_wdata                 := inp.next_mem_do_wdata
      , mem_la_secondword            := if rstOrTrap then false else secWNorm
      , mem_la_firstword_reg         := firstRegNext
      , last_mem_valid               := lastValidNext
      , prefetched_high_word         := phwNext
      , clear_prefetched_high_word_q := mc.clear_prefetched_high_word
      , mem_16bit_buffer             := if rstOrTrap then m.mem_16bit_buffer else buf16Norm
        : PicoMemState })

/-- Modular PHOAS well-formedness of `stepMemIfFn`. -/
theorem stepMemIfFn_wf : QFns.Wf stepMemIfFn := by
  intro var1 var2 fn1 fn2
  unfold stepMemIfFn
  refine QFnsRel.bindClosed Decode.expandRvcMemFn_wf fun _ _ => ?_
  fast_quartz_wf

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.MemIf
