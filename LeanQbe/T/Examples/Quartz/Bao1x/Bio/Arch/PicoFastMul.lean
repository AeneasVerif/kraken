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

/-! ## 6. Denotational Step Equivalence Bridge (`qPicoFastMul.stepFn` ↔ Pure Eval) -/

private theorem bv1_and_eq_ofBool (a b : BitVec 1) :
    (a &&& b) = BitVec.ofBool ((a != 0#1) && (b != 0#1)) := by
  revert a b; decide

private theorem bv1_or_eq_ofBool (a b : BitVec 1) :
    (a ||| b) = BitVec.ofBool ((a != 0#1) || (b != 0#1)) := by
  revert a b; decide

private theorem bv1_eq_zero_eq_not_ne (a : BitVec 1) :
    (a == 0#1) = !(a != 0#1) := by
  revert a; decide

private theorem bv1_ofBool_ne_zero (b : Bool) :
    (BitVec.ofBool b != 0#1) = b := by
  cases b <;> decide

private theorem bv_mul64_eq (a b : BitVec 64) :
    BitVec.ofNat 64 (a.toNat * b.toNat) = a * b := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul]

/-- Exact bridge between the Quartz sequential step `qPicoFastMul.stepFn` and the pure Lean
record step `(picoFastMulEvalNext, picoFastMulEvalOut)`. -/
theorem qPicoFastMul_stepFn_eq (st : PicoFastMulState) (inp : PicoFastMulIn) :
    qPicoFastMul.stepFn st.toQ inp.toQ =
      ((picoFastMulEvalNext st inp).toQ, (picoFastMulEvalOut st).toQ) := by
  rcases st with ⟨rd, rs1, rs2, act, sh⟩
  rcases inp with ⟨rstn, valid, insn, irs1, irs2⟩
  dsimp only [QSeqModule.stepFn, qPicoFastMul, mkSeq, picoFastMulStepFn, stepPicoFastMul,
    picoFastMulNext, picoFastMulOut, picoFastMulEvalNext, picoFastMulEvalOut, isPcpiMulOpcode,
    PicoFastMulState.toQ, PicoFastMulIn.toQ, PicoFastMulOut.toQ,
    PicoFastMulState.qtype, PicoFastMulIn.qtype, PicoFastMulOut.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp, QExpr.bfalse, QExpr.btrue]
  simp only [bv1_and_eq_ofBool, bv1_or_eq_ofBool, bv1_ofBool_ne_zero, bv1_eq_zero_eq_not_ne,
    BitVec.cast_eq, bv_mul64_eq, Bool.and_assoc, Bool.or_assoc]
  rfl

/-- Next-state projection of `qPicoFastMul.stepFn` in structured record form. -/
theorem qPicoFastMul_stepFn_next (st : PicoFastMulState) (inp : PicoFastMulIn) :
    PicoFastMulState.ofQ (qPicoFastMul.stepFn st.toQ inp.toQ).1 = picoFastMulEvalNext st inp := by
  rw [qPicoFastMul_stepFn_eq]
  exact PicoFastMulState.ofQ_toQ _

/-- Output projection of `qPicoFastMul.stepFn` in structured record form. -/
theorem qPicoFastMul_stepFn_out (st : PicoFastMulState) (inp : PicoFastMulIn) :
    PicoFastMulOut.ofQ (qPicoFastMul.stepFn st.toQ inp.toQ).2 = picoFastMulEvalOut st := by
  rw [qPicoFastMul_stepFn_eq]
  exact PicoFastMulOut.ofQ_toQ _

/-! ## 7. Handshake, Reset & BitVec / Int Word-Level Multiplication Lemmas -/

/-- `pcpi_wait` is identically `0` on every cycle of `picorv32_pcpi_fast_mul`. -/
theorem picoFastMul_pcpi_wait_zero (st : PicoFastMulState) (inp : PicoFastMulIn) :
    (PicoFastMulOut.ofQ (qPicoFastMul.stepFn st.toQ inp.toQ).2).pcpi_wait = 0#1 := by
  rw [qPicoFastMul_stepFn_out]; rfl

/-- `pcpi_wr` and `pcpi_ready` are both driven directly by `active[1]`. -/
theorem picoFastMul_pcpi_wr_eq_ready (st : PicoFastMulState) (inp : PicoFastMulIn) :
    let out := PicoFastMulOut.ofQ (qPicoFastMul.stepFn st.toQ inp.toQ).2
    out.pcpi_wr = out.pcpi_ready ∧ out.pcpi_ready = st.active.extractLsb' 1 1 := by
  rw [qPicoFastMul_stepFn_out]; exact ⟨rfl, rfl⟩

/-- Synchronous active-low reset (`resetn = 0#1`) clears `active` and `shift_out` while holding
`rs1` and `rs2`. -/
theorem picoFastMul_reset (st : PicoFastMulState) (inp : PicoFastMulIn)
    (hrst : inp.resetn = 0#1) :
    let st' := PicoFastMulState.ofQ (qPicoFastMul.stepFn st.toQ inp.toQ).1
    st'.active = 0#2 ∧ st'.shift_out = 0#1 ∧ st'.rs1 = st.rs1 ∧ st'.rs2 = st.rs2 := by
  rw [qPicoFastMul_stepFn_next]
  simp [picoFastMulEvalNext, hrst]

/-- When idle (`active = 0#2`) and no valid RV32M multiply instruction is presented, the
multiplier stays idle and leaves `pcpi_wr = pcpi_ready = pcpi_wait = 0`. -/
theorem picoFastMul_idle_non_mul (st : PicoFastMulState) (inp : PicoFastMulIn)
    (hact : st.active = 0#2)
    (hnone : inp.pcpi_valid = 0#1 ∨ decodeMulKind inp.pcpi_insn = none) :
    let step := qPicoFastMul.stepFn st.toQ inp.toQ
    let st' := PicoFastMulState.ofQ step.1
    let out := PicoFastMulOut.ofQ step.2
    out.pcpi_wr = 0#1 ∧ out.pcpi_ready = 0#1 ∧ out.pcpi_wait = 0#1 ∧ st'.active = 0#2 := by
  simp only [qPicoFastMul_stepFn_next, qPicoFastMul_stepFn_out, picoFastMulEvalNext,
    picoFastMulEvalOut, hact]
  refine ⟨rfl, rfl, trivial, ?_⟩
  rcases hnone with hv | hd
  · simp [hv]
  · unfold decodeMulKind at hd
    by_cases hop : isPcpiMulOpcode inp.pcpi_insn = true
    · simp only [hop, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hd
      have hf3 : inp.pcpi_insn.extractLsb' 12 3 ≠ 0#3 ∧
                 inp.pcpi_insn.extractLsb' 12 3 ≠ 1#3 ∧
                 inp.pcpi_insn.extractLsb' 12 3 ≠ 2#3 ∧
                 inp.pcpi_insn.extractLsb' 12 3 ≠ 3#3 := by
        generalize inp.pcpi_insn.extractLsb' 12 3 = f3 at hd ⊢
        revert f3 hd; decide
      rcases hf3 with ⟨h0, h1, h2, h3⟩
      simp [beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3]
    · have hopf : isPcpiMulOpcode inp.pcpi_insn = false := Bool.eq_false_iff.mpr hop
      simp [hopf]

private theorem signExtend_signExtend_33_64 (x : BitVec 32) :
    (x.signExtend 33).signExtend 64 = x.signExtend 64 := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide),
      BitVec.toInt_signExtend_of_le (by decide),
      BitVec.toInt_signExtend_of_le (by decide)]

private theorem signExtend_zeroExtend_33_64 (x : BitVec 32) :
    (x.zeroExtend 33).signExtend 64 = x.zeroExtend 64 := by
  apply BitVec.eq_of_toInt_eq
  have hlt : x.toNat < 2 ^ 32 := x.isLt
  rw [BitVec.toInt_signExtend_of_le (by decide),
      BitVec.zeroExtend, BitVec.toInt_setWidth, BitVec.toInt_setWidth]
  have h33 : ((x.toNat : Int)).bmod (2 ^ 33) = (x.toNat : Int) := by
    rw [Int.bmod_eq_of_le] <;> omega
  have h64 : ((x.toNat : Int)).bmod (2 ^ 64) = (x.toNat : Int) := by
    rw [Int.bmod_eq_of_le] <;> omega
  rw [h33, h64]

private theorem extractLsb'_32_ofInt64 (z : Int) :
    (BitVec.ofInt 64 z).extractLsb' 32 32 = BitVec.ofInt 32 (z / (2 ^ 32 : Int)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow]
  have h64 : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := by decide
  have h32 : ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) := by decide
  rw [h64, h32]
  have h1 : (z % (2 ^ 64 : Int)).toNat / 2 ^ 32 =
      ((z % (2 ^ 64 : Int)) / (2 ^ 32 : Int)).toNat := by
    have hnn : 0 ≤ z % (2 ^ 64 : Int) := Int.emod_nonneg z (by decide)
    omega
  have h2 : ((z % (2 ^ 64 : Int)) / (2 ^ 32 : Int)) % (2 ^ 32 : Int) =
      (z / (2 ^ 32 : Int)) % (2 ^ 32 : Int) := by
    have hdecomp := Int.mul_ediv_add_emod z (2 ^ 64 : Int)
    have hq : (2 ^ 64 : Int) = (2 ^ 32 : Int) * (2 ^ 32 : Int) := by decide
    omega
  have h3 : (((z % (2 ^ 64 : Int)) / (2 ^ 32 : Int)).toNat) % 2 ^ 32 =
      (((z % (2 ^ 64 : Int)) / (2 ^ 32 : Int)) % (2 ^ 32 : Int)).toNat := by
    have hnn : 0 ≤ (z % (2 ^ 64 : Int)) / (2 ^ 32 : Int) := by
      have := Int.emod_nonneg z (show (2 ^ 64 : Int) ≠ 0 by decide)
      omega
    omega
  rw [h1, h3, h2]

private theorem mul64_signExtend_eq_ofInt (a b : BitVec 32) :
    a.signExtend 64 * b.signExtend 64 = BitVec.ofInt 64 (a.toInt * b.toInt) := by
  apply BitVec.eq_of_toInt_eq
  have ha : (a.signExtend 64).toInt = a.toInt := BitVec.toInt_signExtend_of_le (by decide)
  have hb : (b.signExtend 64).toInt = b.toInt := BitVec.toInt_signExtend_of_le (by decide)
  rw [BitVec.toInt_mul, ha, hb, BitVec.toInt_ofInt]

private theorem mul64_sign_zero_eq_ofInt (a b : BitVec 32) :
    a.signExtend 64 * b.zeroExtend 64 = BitVec.ofInt 64 (a.toInt * (b.toNat : Int)) := by
  apply BitVec.eq_of_toInt_eq
  have ha : (a.signExtend 64).toInt = a.toInt := BitVec.toInt_signExtend_of_le (by decide)
  have hb : (b.zeroExtend 64).toInt = (b.toNat : Int) := by
    have hlt : b.toNat < 2 ^ 32 := b.isLt
    rw [BitVec.zeroExtend, BitVec.toInt_setWidth]
    have hb2 : ((b.toNat : Int)).bmod (2 ^ 64) = (b.toNat : Int) := by
      rw [Int.bmod_eq_of_le] <;> omega
    exact hb2
  rw [BitVec.toInt_mul, ha, hb, BitVec.toInt_ofInt]

/-- `MUL` word-level spec equals `a * b` in `BitVec 32`. -/
theorem mulKindSpec_mul_eq_bitvec (a b : BitVec 32) :
    mulKindSpec .mul a b = a * b := by
  apply BitVec.eq_of_toNat_eq
  have ha : a.toNat < 2 ^ 64 := Nat.lt_trans a.isLt (by decide)
  have hb : b.toNat < 2 ^ 64 := Nat.lt_trans b.isLt (by decide)
  simp only [mulKindSpec, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_mul,
    BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact Nat.mod_mod_of_dvd _ (by decide)

/-- `MUL` word-level spec equals `BitVec.ofInt 32 (a.toInt * b.toInt)`. -/
theorem mulKindSpec_mul_eq_int (a b : BitVec 32) :
    mulKindSpec .mul a b = BitVec.ofInt 32 (a.toInt * b.toInt) := by
  rw [mulKindSpec_mul_eq_bitvec]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_mul, BitVec.toInt_ofInt]

/-- `MULH` word-level spec equals the high 32 bits of signed `Int` multiplication
`BitVec.ofInt 32 ((a.toInt * b.toInt) / (2 ^ 32 : Int))`. -/
theorem mulKindSpec_mulh_eq_int (a b : BitVec 32) :
    mulKindSpec .mulh a b = BitVec.ofInt 32 ((a.toInt * b.toInt) / (2 ^ 32 : Int)) := by
  unfold mulKindSpec
  rw [mul64_signExtend_eq_ofInt, extractLsb'_32_ofInt64]

/-- `MULHSU` word-level spec equals the high 32 bits of signed×unsigned `Int` multiplication
`BitVec.ofInt 32 ((a.toInt * (b.toNat : Int)) / (2 ^ 32 : Int))`. -/
theorem mulKindSpec_mulhsu_eq_int (a b : BitVec 32) :
    mulKindSpec .mulhsu a b = BitVec.ofInt 32 ((a.toInt * (b.toNat : Int)) / (2 ^ 32 : Int)) := by
  unfold mulKindSpec
  rw [mul64_sign_zero_eq_ofInt, extractLsb'_32_ofInt64]

/-- `MULHU` word-level spec equals the high 32 bits of unsigned `Nat` multiplication
`BitVec.ofNat 32 ((a.toNat * b.toNat) / 2 ^ 32)`. -/
theorem mulKindSpec_mulhu_eq_nat (a b : BitVec 32) :
    mulKindSpec .mulhu a b = BitVec.ofNat 32 ((a.toNat * b.toNat) / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  have ha : a.toNat < 2 ^ 32 := a.isLt
  have hb : b.toNat < 2 ^ 32 := b.isLt
  have ha64 : a.toNat < 2 ^ 64 := Nat.lt_trans ha (by decide)
  have hb64 : b.toNat < 2 ^ 64 := Nat.lt_trans hb (by decide)
  have hprod : a.toNat * b.toNat < 2 ^ 64 := by
    calc a.toNat * b.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt ha hb
      _ = 2 ^ 64 := by decide
  simp only [mulKindSpec, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_mul, BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hb64, Nat.mod_eq_of_lt hprod, BitVec.toNat_ofNat]

/-- `MULHU` word-level spec in `Int` form. -/
theorem mulKindSpec_mulhu_eq_int (a b : BitVec 32) :
    mulKindSpec .mulhu a b =
      BitVec.ofInt 32 (((a.toNat : Int) * (b.toNat : Int)) / (2 ^ 32 : Int)) := by
  rw [mulKindSpec_mulhu_eq_nat]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have hcast : ((a.toNat : Int) * (b.toNat : Int)) = ((a.toNat * b.toNat : Nat) : Int) := by
    omega
  rw [hcast]
  omega

/-! ## 8. Pipeline Latency, Handshake & Result Specification on `qPicoFastMul.stepFn` -/

private def MulKind.funct3 : MulKind → BitVec 3
  | .mul    => 0#3
  | .mulh   => 1#3
  | .mulhsu => 2#3
  | .mulhu  => 3#3

private theorem decodeMulKind_fields {insn : BitVec 32} {k : MulKind}
    (h : decodeMulKind insn = some k) :
    isPcpiMulOpcode insn = true ∧ insn.extractLsb' 12 3 = k.funct3 := by
  unfold decodeMulKind at h
  by_cases hop : isPcpiMulOpcode insn = true
  · simp only [hop, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨hop, ?_⟩
    have aux : ∀ (f3 : BitVec 3) (k : MulKind),
        (match f3 with
          | 0#3 => some MulKind.mul | 1#3 => some .mulh
          | 2#3 => some .mulhsu | 3#3 => some .mulhu | _ => none) = some k →
        f3 = k.funct3 := by
      intro f3 k; cases k <;> revert f3 <;> decide
    exact aux (insn.extractLsb' 12 3) k h
  · have hopf : isPcpiMulOpcode insn = false := Bool.eq_false_iff.mpr hop
    simp [hopf] at h

/-- Non-vacuity witness: concrete RV32M `MUL`/`MULH`/`MULHSU`/`MULHU` encodings (`rd=x3, rs1=x1,
rs2=x2`) decode to each `MulKind`. -/
theorem decodeMulKind_nonvacuous :
    decodeMulKind 0x022081b3#32 = some .mul ∧
    decodeMulKind 0x022091b3#32 = some .mulh ∧
    decodeMulKind 0x0220a1b3#32 = some .mulhsu ∧
    decodeMulKind 0x0220b1b3#32 = some .mulhu := by decide

/-- **Master 2-cycle pipeline specification on `qPicoFastMul.stepFn`:**
Starting from any idle state (`st0.active = 0#2`), presenting a valid RV32M multiply instruction
`k ∈ {mul, mulh, mulhsu, mulhu}` on cycle 0 (`inp0`) and holding `resetn = pcpi_valid = 1` with
the same multiply kind `k` on cycle 1 (`inp1`):
- Cycle 0 (`out0`): `pcpi_wr = 0`, `pcpi_ready = 0`, `pcpi_wait = 0`, `st1.active = 2'b01`.
- Cycle 1 (`out1`): `pcpi_wr = 0`, `pcpi_ready = 0`, `pcpi_wait = 0`, `st2.active = 2'b10`.
- Cycle 2 (`out2`): `pcpi_wr = 1`, `pcpi_ready = 1`, `pcpi_wait = 0`,
  `pcpi_rd = mulKindSpec k inp0.pcpi_rs1 inp0.pcpi_rs2`, and `st3.active = 2'b00` (returns idle).
-/
theorem picoFastMul_pipeline_spec
    (st0 : PicoFastMulState) (inp0 inp1 inp2 : PicoFastMulIn) (k : MulKind)
    (hidle : st0.active = 0#2)
    (hrst0 : inp0.resetn = 1#1) (hval0 : inp0.pcpi_valid = 1#1)
    (hdec0 : decodeMulKind inp0.pcpi_insn = some k)
    (hrst1 : inp1.resetn = 1#1) (hval1 : inp1.pcpi_valid = 1#1)
    (hdec1 : decodeMulKind inp1.pcpi_insn = some k) :
    let step0 := qPicoFastMul.stepFn st0.toQ inp0.toQ
    let st1 := PicoFastMulState.ofQ step0.1
    let out0 := PicoFastMulOut.ofQ step0.2
    let step1 := qPicoFastMul.stepFn st1.toQ inp1.toQ
    let st2 := PicoFastMulState.ofQ step1.1
    let out1 := PicoFastMulOut.ofQ step1.2
    let step2 := qPicoFastMul.stepFn st2.toQ inp2.toQ
    let st3 := PicoFastMulState.ofQ step2.1
    let out2 := PicoFastMulOut.ofQ step2.2
    (out0.pcpi_wr = 0#1 ∧ out0.pcpi_ready = 0#1 ∧ out0.pcpi_wait = 0#1 ∧ st1.active = 1#2) ∧
    (out1.pcpi_wr = 0#1 ∧ out1.pcpi_ready = 0#1 ∧ out1.pcpi_wait = 0#1 ∧ st2.active = 2#2) ∧
    (out2.pcpi_wr = 1#1 ∧ out2.pcpi_ready = 1#1 ∧ out2.pcpi_wait = 0#1 ∧
      out2.pcpi_rd = mulKindSpec k inp0.pcpi_rs1 inp0.pcpi_rs2 ∧ st3.active = 0#2) := by
  obtain ⟨hop0, hf0⟩ := decodeMulKind_fields hdec0
  obtain ⟨hop1, hf1⟩ := decodeMulKind_fields hdec1
  intro step0 st1 out0 step1 st2 out1 step2 st3 out2
  have hst1 : st1 = picoFastMulEvalNext st0 inp0 := qPicoFastMul_stepFn_next st0 inp0
  have hout0 : out0 = picoFastMulEvalOut st0 := qPicoFastMul_stepFn_out st0 inp0
  have hst2 : st2 = picoFastMulEvalNext st1 inp1 := qPicoFastMul_stepFn_next st1 inp1
  have hout1 : out1 = picoFastMulEvalOut st1 := qPicoFastMul_stepFn_out st1 inp1
  have hst3 : st3 = picoFastMulEvalNext st2 inp2 := qPicoFastMul_stepFn_next st2 inp2
  have hout2 : out2 = picoFastMulEvalOut st2 := qPicoFastMul_stepFn_out st2 inp2
  rw [hout0, hout1, hout2, hst3, hst2, hst1]
  have hstep :
      (picoFastMulEvalOut st0).pcpi_wr = 0#1 ∧
      (picoFastMulEvalOut st0).pcpi_ready = 0#1 ∧
      (picoFastMulEvalOut st0).pcpi_wait = 0#1 ∧
      (picoFastMulEvalNext st0 inp0).active = 1#2 := by
    cases k <;> simp [picoFastMulEvalNext, picoFastMulEvalOut, MulKind.funct3,
      hidle, hrst0, hval0, hop0, hf0]
  have hstep1 :
      (picoFastMulEvalOut (picoFastMulEvalNext st0 inp0)).pcpi_wr = 0#1 ∧
      (picoFastMulEvalOut (picoFastMulEvalNext st0 inp0)).pcpi_ready = 0#1 ∧
      (picoFastMulEvalOut (picoFastMulEvalNext st0 inp0)).pcpi_wait = 0#1 ∧
      (picoFastMulEvalNext (picoFastMulEvalNext st0 inp0) inp1).active = 2#2 := by
    cases k <;> simp [picoFastMulEvalNext, picoFastMulEvalOut, MulKind.funct3,
      hidle, hrst0, hval0, hop0, hf0, hrst1, hval1, hop1, hf1]
  have hact3 :
      (picoFastMulEvalNext (picoFastMulEvalNext (picoFastMulEvalNext st0 inp0) inp1) inp2).active =
        0#2 := by
    have hact2 : (picoFastMulEvalNext (picoFastMulEvalNext st0 inp0) inp1).active = 2#2 :=
      hstep1.2.2.2
    generalize picoFastMulEvalNext (picoFastMulEvalNext st0 inp0) inp1 = s2 at hact2 ⊢
    simp only [picoFastMulEvalNext, hact2]
    by_cases hr2 : inp2.resetn = 0#1
    · simp [hr2]
    · have hr2' : inp2.resetn = 1#1 := by
        generalize inp2.resetn = r at hr2 ⊢; revert r hr2; decide
      simp [hr2']
  refine ⟨hstep, hstep1, ?_, ?_, rfl, ?_, hact3⟩
  · simp [picoFastMulEvalOut, hstep1.2.2.2]
  · simp [picoFastMulEvalOut, hstep1.2.2.2]
  · cases k <;>
      simp [picoFastMulEvalNext, picoFastMulEvalOut, mulKindSpec, MulKind.funct3,
        hidle, hrst0, hval0, hop0, hf0, hrst1, hval1, hop1, hf1,
        signExtend_signExtend_33_64, signExtend_zeroExtend_33_64]

/-- Word-level `MUL` specification on `qPicoFastMul.stepFn` against `BitVec 32` and `Int`
multiplication, including 2-cycle latency and handshake. -/
theorem picoFastMul_mul_spec
    (st0 : PicoFastMulState) (inp0 inp1 inp2 : PicoFastMulIn)
    (hidle : st0.active = 0#2)
    (hrst0 : inp0.resetn = 1#1) (hval0 : inp0.pcpi_valid = 1#1)
    (hdec0 : decodeMulKind inp0.pcpi_insn = some .mul)
    (hrst1 : inp1.resetn = 1#1) (hval1 : inp1.pcpi_valid = 1#1)
    (hdec1 : decodeMulKind inp1.pcpi_insn = some .mul) :
    let st1 := PicoFastMulState.ofQ (qPicoFastMul.stepFn st0.toQ inp0.toQ).1
    let st2 := PicoFastMulState.ofQ (qPicoFastMul.stepFn st1.toQ inp1.toQ).1
    let out2 := PicoFastMulOut.ofQ (qPicoFastMul.stepFn st2.toQ inp2.toQ).2
    out2.pcpi_wr = 1#1 ∧ out2.pcpi_ready = 1#1 ∧ out2.pcpi_wait = 0#1 ∧
    out2.pcpi_rd = inp0.pcpi_rs1 * inp0.pcpi_rs2 ∧
    out2.pcpi_rd = BitVec.ofInt 32 (inp0.pcpi_rs1.toInt * inp0.pcpi_rs2.toInt) := by
  have h := picoFastMul_pipeline_spec st0 inp0 inp1 inp2 .mul hidle hrst0 hval0 hdec0
    hrst1 hval1 hdec1
  rcases h with ⟨_, _, hwr, hrdy, hwait, hrd, _⟩
  exact ⟨hwr, hrdy, hwait, hrd.trans (mulKindSpec_mul_eq_bitvec _ _),
    hrd.trans (mulKindSpec_mul_eq_int _ _)⟩

/-- Word-level `MULH` specification on `qPicoFastMul.stepFn` against sign-extended `BitVec 64`
and `Int` multiplication. -/
theorem picoFastMul_mulh_spec
    (st0 : PicoFastMulState) (inp0 inp1 inp2 : PicoFastMulIn)
    (hidle : st0.active = 0#2)
    (hrst0 : inp0.resetn = 1#1) (hval0 : inp0.pcpi_valid = 1#1)
    (hdec0 : decodeMulKind inp0.pcpi_insn = some .mulh)
    (hrst1 : inp1.resetn = 1#1) (hval1 : inp1.pcpi_valid = 1#1)
    (hdec1 : decodeMulKind inp1.pcpi_insn = some .mulh) :
    let st1 := PicoFastMulState.ofQ (qPicoFastMul.stepFn st0.toQ inp0.toQ).1
    let st2 := PicoFastMulState.ofQ (qPicoFastMul.stepFn st1.toQ inp1.toQ).1
    let out2 := PicoFastMulOut.ofQ (qPicoFastMul.stepFn st2.toQ inp2.toQ).2
    out2.pcpi_wr = 1#1 ∧ out2.pcpi_ready = 1#1 ∧ out2.pcpi_wait = 0#1 ∧
    out2.pcpi_rd = (inp0.pcpi_rs1.signExtend 64 * inp0.pcpi_rs2.signExtend 64).extractLsb' 32 32 ∧
    out2.pcpi_rd =
      BitVec.ofInt 32 ((inp0.pcpi_rs1.toInt * inp0.pcpi_rs2.toInt) / (2 ^ 32 : Int)) := by
  have h := picoFastMul_pipeline_spec st0 inp0 inp1 inp2 .mulh hidle hrst0 hval0 hdec0
    hrst1 hval1 hdec1
  rcases h with ⟨_, _, hwr, hrdy, hwait, hrd, _⟩
  exact ⟨hwr, hrdy, hwait, hrd, hrd.trans (mulKindSpec_mulh_eq_int _ _)⟩

/-- Word-level `MULHSU` specification on `qPicoFastMul.stepFn` against sign×zero-extended
`BitVec 64` and `Int` multiplication. -/
theorem picoFastMul_mulhsu_spec
    (st0 : PicoFastMulState) (inp0 inp1 inp2 : PicoFastMulIn)
    (hidle : st0.active = 0#2)
    (hrst0 : inp0.resetn = 1#1) (hval0 : inp0.pcpi_valid = 1#1)
    (hdec0 : decodeMulKind inp0.pcpi_insn = some .mulhsu)
    (hrst1 : inp1.resetn = 1#1) (hval1 : inp1.pcpi_valid = 1#1)
    (hdec1 : decodeMulKind inp1.pcpi_insn = some .mulhsu) :
    let st1 := PicoFastMulState.ofQ (qPicoFastMul.stepFn st0.toQ inp0.toQ).1
    let st2 := PicoFastMulState.ofQ (qPicoFastMul.stepFn st1.toQ inp1.toQ).1
    let out2 := PicoFastMulOut.ofQ (qPicoFastMul.stepFn st2.toQ inp2.toQ).2
    out2.pcpi_wr = 1#1 ∧ out2.pcpi_ready = 1#1 ∧ out2.pcpi_wait = 0#1 ∧
    out2.pcpi_rd = (inp0.pcpi_rs1.signExtend 64 * inp0.pcpi_rs2.zeroExtend 64).extractLsb' 32 32 ∧
    out2.pcpi_rd =
      BitVec.ofInt 32 ((inp0.pcpi_rs1.toInt * (inp0.pcpi_rs2.toNat : Int)) / (2 ^ 32 : Int)) := by
  have h := picoFastMul_pipeline_spec st0 inp0 inp1 inp2 .mulhsu hidle hrst0 hval0 hdec0
    hrst1 hval1 hdec1
  rcases h with ⟨_, _, hwr, hrdy, hwait, hrd, _⟩
  exact ⟨hwr, hrdy, hwait, hrd, hrd.trans (mulKindSpec_mulhsu_eq_int _ _)⟩

/-- Word-level `MULHU` specification on `qPicoFastMul.stepFn` against zero-extended `BitVec 64`,
`Nat`, and `Int` multiplication. -/
theorem picoFastMul_mulhu_spec
    (st0 : PicoFastMulState) (inp0 inp1 inp2 : PicoFastMulIn)
    (hidle : st0.active = 0#2)
    (hrst0 : inp0.resetn = 1#1) (hval0 : inp0.pcpi_valid = 1#1)
    (hdec0 : decodeMulKind inp0.pcpi_insn = some .mulhu)
    (hrst1 : inp1.resetn = 1#1) (hval1 : inp1.pcpi_valid = 1#1)
    (hdec1 : decodeMulKind inp1.pcpi_insn = some .mulhu) :
    let st1 := PicoFastMulState.ofQ (qPicoFastMul.stepFn st0.toQ inp0.toQ).1
    let st2 := PicoFastMulState.ofQ (qPicoFastMul.stepFn st1.toQ inp1.toQ).1
    let out2 := PicoFastMulOut.ofQ (qPicoFastMul.stepFn st2.toQ inp2.toQ).2
    out2.pcpi_wr = 1#1 ∧ out2.pcpi_ready = 1#1 ∧ out2.pcpi_wait = 0#1 ∧
    out2.pcpi_rd = (inp0.pcpi_rs1.zeroExtend 64 * inp0.pcpi_rs2.zeroExtend 64).extractLsb' 32 32 ∧
    out2.pcpi_rd = BitVec.ofNat 32 ((inp0.pcpi_rs1.toNat * inp0.pcpi_rs2.toNat) / 2 ^ 32) ∧
    out2.pcpi_rd =
      BitVec.ofInt 32 (((inp0.pcpi_rs1.toNat : Int) * (inp0.pcpi_rs2.toNat : Int)) /
        (2 ^ 32 : Int)) := by
  have h := picoFastMul_pipeline_spec st0 inp0 inp1 inp2 .mulhu hidle hrst0 hval0 hdec0
    hrst1 hval1 hdec1
  rcases h with ⟨_, _, hwr, hrdy, hwait, hrd, _⟩
  exact ⟨hwr, hrdy, hwait, hrd, hrd.trans (mulKindSpec_mulhu_eq_nat _ _),
    hrd.trans (mulKindSpec_mulhu_eq_int _ _)⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoFastMul
