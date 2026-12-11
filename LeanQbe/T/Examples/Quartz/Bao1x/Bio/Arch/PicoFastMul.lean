/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x BIO PicoRV32 Fast Multiplier (`picorv32_pcpi_fast_mul`)

Quartz architectural model of `picorv32_pcpi_fast_mul` from `baochip-1x` (`picorv32.v`, lines
2723-2818, instantiated with default silicon parameters `EXTRA_MUL_FFS = 0`,
`EXTRA_INSN_FFS = 0`, `MUL_CLKGATE = 0`).

## State & Reset Style (`133` FF exact, `hasNoPadding = true`)
- `rd : BitVec 64` (`64` FF): signed 33×33 → 64 product register (`rd <= $signed(rs1) *
  $signed(rs2)` unconditionally every clock edge; **no reset**).
- `rs1 : BitVec 33` (`33` FF): sign- or zero-extended `pcpi_rs1` latched on launch (**no reset**).
- `rs2 : BitVec 33` (`33` FF): sign- or zero-extended `pcpi_rs2` latched on launch (**no reset**).
- `active : BitVec 2` (`2` FF): `active[1:0]` pipeline shift register (**synchronous active-low
  `resetn`** to `2'b00`).
- `shift_out : BitVec 1` (`1` FF): high-word output selector updated every cycle with
  `instr_any_mulh` (no async reset pin; loads `0` synchronously whenever `!resetn`).

Registers eliminated by synthesis (unused under `EXTRA_MUL_FFS = 0`, `EXTRA_INSN_FFS = 0`):
- `pcpi_insn_valid_q` (1 bit), `rs1_q` (33 bits), `rs2_q` (33 bits), `rd_q` (64 bits), and
  `active[3:2]` (2 bits).

## Pipeline Latency & Handshake
With `EXTRA_MUL_FFS = 0`, `EXTRA_INSN_FFS = 0`, and `MUL_CLKGATE = 0`:
- Cycle 0 (`active = 2'b00`, `resetn = 1`, valid MUL/MULH/MULHSU/MULHU): latches extended
  `rs1`/`rs2`, sets `active' = 2'b01`, sets `shift_out' = instr_any_mulh`.
- Cycle 1 (`active = 2'b01`, `resetn = 1`): computes `rd' = sext64(rs1) * sext64(rs2)`,
  shifts `active' = 2'b10`, refreshes `shift_out' = instr_any_mulh` (caller must hold
  `pcpi_valid`/`pcpi_insn` steady on cycle 1 so `shift_out` keeps the high/low selection).
- Cycle 2 (`active = 2'b10`): asserts `pcpi_wr = 1`, `pcpi_ready = 1`, `pcpi_wait = 0`, and
  presents `pcpi_rd = shift_out ? rd[63:32] : rd[31:0]`; next cycle returns `active' = 2'b00`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoFastMul

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch

public section

/-! ## 1. Hardware State & Port Record Types (`quartz_struct!`) -/

-- Fabricated flip-flop state of `picorv32_pcpi_fast_mul` (`64+33+33+2+1 = 133` FF exact).
quartz_struct! PicoFastMulState where
  rd        : BitVec 64
  rs1       : BitVec 33
  rs2       : BitVec 33
  active    : BitVec 2
  shift_out : BitVec 1

-- Non-clock RTL input ports of `picorv32_pcpi_fast_mul`.
quartz_struct! PicoFastMulIn where
  resetn     : BitVec 1
  pcpi_valid : BitVec 1
  pcpi_insn  : BitVec 32
  pcpi_rs1   : BitVec 32
  pcpi_rs2   : BitVec 32

-- RTL output ports of `picorv32_pcpi_fast_mul`.
quartz_struct! PicoFastMulOut where
  pcpi_wr    : BitVec 1
  pcpi_rd    : BitVec 32
  pcpi_wait  : BitVec 1
  pcpi_ready : BitVec 1

/-! ## 2. Quartz Tier-2 Kernels (`QEExpr`) -/

/-- Combinational output block of `picorv32_pcpi_fast_mul`. -/
@[expose] def picoFastMulOut {var fn}
    (st : QExpr var fn PicoFastMulState.qtype) : QEExpr var fn PicoFastMulOut.qtype :=
  (quartz|
    let st := $st
    let rdy := (st.active)[1]
    let rdOut := if st.shift_out then (st.rd)[63:32] else (st.rd)[31:0]
    { pcpi_wr    := rdy
    , pcpi_rd    := rdOut
    , pcpi_wait  := false
    , pcpi_ready := rdy : PicoFastMulOut })

/-- Pure sequential next-state transition of `picorv32_pcpi_fast_mul` (`133` FF).
Uses a single 64-bit word-level product `mul(64, sext(64, st.rs1), sext(64, st.rs2))`. -/
@[expose] def picoFastMulNext {var fn}
    (st : QExpr var fn PicoFastMulState.qtype)
    (inp : QExpr var fn PicoFastMulIn.qtype) : QEExpr var fn PicoFastMulState.qtype :=
  (quartz|
    let st := $st; let inp := $inp
    let insn := inp.pcpi_insn
    let insnValid := inp.pcpi_valid && (insn[6:0] == 0x33#7) && (insn[31:25] == 0x01#7)
    let decEn := inp.resetn && insnValid
    let f3 := insn[14:12]
    let instrMul    := decEn && (f3 == 0#3)
    let instrMulh   := decEn && (f3 == 1#3)
    let instrMulhsu := decEn && (f3 == 2#3)
    let instrMulhu  := decEn && (f3 == 3#3)
    let instrAnyMul    := instrMul || instrMulh || instrMulhsu || instrMulhu
    let instrAnyMulh   := instrMulh || instrMulhsu || instrMulhu
    let instrRs1Signed := instrMulh || instrMulhsu
    let instrRs2Signed := instrMulh
    let launch := instrAnyMul && (st.active == 0#2)
    let rs1Ext := if instrRs1Signed then sext(33, inp.pcpi_rs1) else zext(33, inp.pcpi_rs1)
    let rs2Ext := if instrRs2Signed then sext(33, inp.pcpi_rs2) else zext(33, inp.pcpi_rs2)
    let rs1Next := if launch then rs1Ext else st.rs1
    let rs2Next := if launch then rs2Ext else st.rs2
    let rdNext  := mul(64, sext(64, st.rs1), sext(64, st.rs2))
    let activeNext := if !inp.resetn then 0#2 else ((st.active)[0]) ++ launch
    { rd := rdNext, rs1 := rs1Next, rs2 := rs2Next, active := activeNext, shift_out := instrAnyMulh
      : PicoFastMulState })

/-- Combined single-cycle `(state', out)` step for `picorv32_pcpi_fast_mul`. -/
@[expose] def stepPicoFastMul {var fn}
    (st : QExpr var fn PicoFastMulState.qtype)
    (inp : QExpr var fn PicoFastMulIn.qtype) :
    QEExpr var fn (.pair PicoFastMulState.qtype PicoFastMulOut.qtype) :=
  (quartz|
    let st := $st; let inp := $inp
    let stNext := $picoFastMulNext(st, inp)
    let out := $picoFastMulOut(st)
    (stNext, out))

/-! ## 3. Quartz Tier-3 Module Exports (`QFns` / `QSeqModule`) -/

/-- Closed `QFns` step function for `picorv32_pcpi_fast_mul` (for `bindQFns` in `Core`). -/
@[expose] def picoFastMulStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair PicoFastMulState.qtype PicoFastMulIn.qtype)
                (.pair PicoFastMulState.qtype PicoFastMulOut.qtype) :=
  (quartz|
    fn step_picorv32_pcpi_fast_mul (arg : .pair PicoFastMulState.qtype PicoFastMulIn.qtype) :
        .pair PicoFastMulState.qtype PicoFastMulOut.qtype :=
      $(stepPicoFastMul (quartz| arg.1) (quartz| arg.2)))

/-- Standalone sequential Quartz module for `picorv32_pcpi_fast_mul` (`133` FF). -/
@[expose] def qPicoFastMul :
    QSeqModule PicoFastMulIn.qtype PicoFastMulState.qtype PicoFastMulOut.qtype :=
  mkSeq "picorv32_pcpi_fast_mul" (picoFastMulStepFn _ _)

/-! ## 4. Pure Lean Decode, Step & Word-Level Multiplication Specs -/

/-- RV32M multiply instruction kind decoded by `picorv32_pcpi_fast_mul`. -/
inductive MulKind where
  | mul
  | mulh
  | mulhsu
  | mulhu
  deriving DecidableEq, Repr, BEq

/-- True iff `insn` has opcode `0x33` (`OP`) and funct7 `0x01` (`MULDIV`). -/
@[expose] def isPcpiMulOpcode (insn : BitVec 32) : Bool :=
  (insn.extractLsb' 0 7 == 0x33#7) && (insn.extractLsb' 25 7 == 0x01#7)

/-- Decode `pcpi_insn` into its `MulKind` if it is one of `MUL`/`MULH`/`MULHSU`/`MULHU`. -/
@[expose] def decodeMulKind (insn : BitVec 32) : Option MulKind :=
  if !isPcpiMulOpcode insn then none
  else match insn.extractLsb' 12 3 with
    | 0#3 => some .mul
    | 1#3 => some .mulh
    | 2#3 => some .mulhsu
    | 3#3 => some .mulhu
    | _   => none

/-- Word-level `BitVec` specification of the 32-bit result for each RV32M multiply instruction. -/
@[expose] def mulKindSpec (k : MulKind) (a b : BitVec 32) : BitVec 32 :=
  match k with
  | .mul    => (a.zeroExtend 64 * b.zeroExtend 64).extractLsb' 0 32
  | .mulh   => (a.signExtend 64 * b.signExtend 64).extractLsb' 32 32
  | .mulhsu => (a.signExtend 64 * b.zeroExtend 64).extractLsb' 32 32
  | .mulhu  => (a.zeroExtend 64 * b.zeroExtend 64).extractLsb' 32 32

/-- Pure combinational output evaluation matching `picoFastMulOut`. -/
@[expose] def picoFastMulEvalOut (st : PicoFastMulState) : PicoFastMulOut :=
  let rdy := st.active.extractLsb' 1 1
  { pcpi_wr    := rdy
    pcpi_rd    := if st.shift_out != 0#1 then st.rd.extractLsb' 32 32 else st.rd.extractLsb' 0 32
    pcpi_wait  := 0#1
    pcpi_ready := rdy }

/-- Pure sequential next-state evaluation matching `picoFastMulNext`. -/
@[expose] def picoFastMulEvalNext (st : PicoFastMulState) (inp : PicoFastMulIn) :
    PicoFastMulState :=
  let rstn := inp.resetn != 0#1
  let valid := inp.pcpi_valid != 0#1
  let decEn := rstn && valid && isPcpiMulOpcode inp.pcpi_insn
  let f3 := inp.pcpi_insn.extractLsb' 12 3
  let instrMul    := decEn && (f3 == 0#3)
  let instrMulh   := decEn && (f3 == 1#3)
  let instrMulhsu := decEn && (f3 == 2#3)
  let instrMulhu  := decEn && (f3 == 3#3)
  let instrAnyMul    := instrMul || instrMulh || instrMulhsu || instrMulhu
  let instrAnyMulh   := instrMulh || instrMulhsu || instrMulhu
  let instrRs1Signed := instrMulh || instrMulhsu
  let instrRs2Signed := instrMulh
  let launch := instrAnyMul && (st.active == 0#2)
  let rs1Ext := if instrRs1Signed then inp.pcpi_rs1.signExtend 33 else inp.pcpi_rs1.zeroExtend 33
  let rs2Ext := if instrRs2Signed then inp.pcpi_rs2.signExtend 33 else inp.pcpi_rs2.zeroExtend 33
  { rd        := st.rs1.signExtend 64 * st.rs2.signExtend 64
    rs1       := if launch then rs1Ext else st.rs1
    rs2       := if launch then rs2Ext else st.rs2
    active    := if !rstn then 0#2 else st.active.extractLsb' 0 1 ++ BitVec.ofBool launch
    shift_out := BitVec.ofBool instrAnyMulh }

/-- Pure combined `(state', out)` evaluation matching `qPicoFastMul.stepFn`. -/
@[expose] def picoFastMulEvalStep (st : PicoFastMulState) (inp : PicoFastMulIn) :
    PicoFastMulState × PicoFastMulOut :=
  (picoFastMulEvalNext st inp, picoFastMulEvalOut st)

/-! ## 5. Exact Flop-Count, Zero-Padding & Well-Formedness Theorems (`<= std3`) -/

/-- Exact flip-flop count of `PicoFastMulState`: `64 + 33 + 33 + 2 + 1 = 133` FF. -/
theorem picoFastMulState_size : PicoFastMulState.qtype.size = 133 := by decide

/-- Zero-padding guarantee for `PicoFastMulState`. -/
theorem picoFastMulState_noPadding : PicoFastMulState.qtype.hasNoPadding = true := by decide

/-- Combined layout check for `picorv32_pcpi_fast_mul` state (`133` FF, no padding). -/
theorem picoFastMul_layout_checks :
    PicoFastMulState.qtype.size = 133 ∧
    PicoFastMulState.qtype.hasNoPadding = true := by decide

/-- PHOAS well-formedness of `picoFastMulStepFn`. -/
theorem picoFastMulStepFn_wf : QFns.Wf picoFastMulStepFn :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

/-- Sequential module well-formedness of `qPicoFastMul`. -/
theorem qPicoFastMul_wf : qPicoFastMul.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoFastMul
