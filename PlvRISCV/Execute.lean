module

public import PlvRISCV.Machine

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# MIT PLV `riscv-coq` Execution (`ExecuteI`, `ExecuteI64`, `ExecuteM`, `ExecuteM64`)

Faithful Lean 4 translation of `Spec/ExecuteI.v`, `Spec/ExecuteI64.v`, `Spec/ExecuteM.v`,
`Spec/ExecuteM64.v`, and `Spec/Execute.v` from `github.com/mit-plv/riscv-coq`.

Note: We faithfully preserve `ExecuteM64.v`'s exact definitions of `Divw`, `Divuw`, `Remw`,
`Remuw` (which perform 64-bit `div`/`divu`/`rem`/`remu` on the full 64-bit registers before
calling `s32`), rather than silently fixing them — see `PlvRISCV/KrakenBridge.lean` for
explicit discrepancy theorems.
-/

@[expose] public section

namespace PlvRISCV

open PlvM

/-- Execute RV32I/RV64I base instruction (`ExecuteI.execute`). -/
def executeI {w : Nat} (i : InstructionI) : PlvM w Unit :=
  match i with
  | .Lui rd imm20 =>
    setRegister rd (zToReg w imm20)
  | .Auipc rd oimm20 =>
    bindM getPC fun pc =>
      setRegister rd (zToReg w oimm20 + pc)
  | .Jal rd jimm20 =>
    bindM getPC fun pc =>
      let newPC := pc + zToReg w jimm20
      if plvUmod newPC (zToReg w 4) != 0#w then
        raiseExceptionWithInfo 0#w 0#w newPC
      else
        bindM (setRegister rd (pc + zToReg w 4)) fun _ =>
          setPC newPC
  | .Jalr rd rs1 oimm12 =>
    bindM (getRegister rs1) fun x =>
      bindM getPC fun pc =>
        let newPC := (x + zToReg w oimm12) &&& plvLnot (zToReg w 1)
        if plvUmod newPC (zToReg w 4) != 0#w then
          raiseExceptionWithInfo 0#w 0#w newPC
        else
          bindM (setRegister rd (pc + zToReg w 4)) fun _ =>
            setPC newPC
  | .Beq rs1 rs2 sbimm12 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        bindM getPC fun pc =>
          whenM (x == y)
            (let newPC := pc + zToReg w sbimm12
             if plvUmod newPC (zToReg w 4) != 0#w then
               raiseExceptionWithInfo 0#w 0#w newPC
             else setPC newPC)
  | .Bne rs1 rs2 sbimm12 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        bindM getPC fun pc =>
          whenM (x != y)
            (let addr := pc + zToReg w sbimm12
             if plvUmod addr (zToReg w 4) != 0#w then
               raiseExceptionWithInfo 0#w 0#w addr
             else setPC addr)
  | .Blt rs1 rs2 sbimm12 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        bindM getPC fun pc =>
          whenM (x.slt y)
            (let addr := pc + zToReg w sbimm12
             if plvUmod addr (zToReg w 4) != 0#w then
               raiseExceptionWithInfo 0#w 0#w addr
             else setPC addr)
  | .Bge rs1 rs2 sbimm12 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        bindM getPC fun pc =>
          whenM (!x.slt y)
            (let addr := pc + zToReg w sbimm12
             if plvUmod addr (zToReg w 4) != 0#w then
               raiseExceptionWithInfo 0#w 0#w addr
             else setPC addr)
  | .Bltu rs1 rs2 sbimm12 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        bindM getPC fun pc =>
          whenM (x.ult y)
            (let addr := pc + zToReg w sbimm12
             if plvUmod addr (zToReg w 4) != 0#w then
               raiseExceptionWithInfo 0#w 0#w addr
             else setPC addr)
  | .Bgeu rs1 rs2 sbimm12 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        bindM getPC fun pc =>
          whenM (!x.ult y)
            (let addr := pc + zToReg w sbimm12
             if plvUmod addr (zToReg w 4) != 0#w then
               raiseExceptionWithInfo 0#w 0#w addr
             else setPC addr)
  | .Lb rd rs1 oimm12 =>
    bindM (getRegister rs1) fun a =>
      bindM (translate .Load (zToReg w 1) (a + zToReg w oimm12)) fun addr =>
        bindM (loadBytes 1 addr) fun x =>
          setRegister rd (x.signExtend w)
  | .Lh rd rs1 oimm12 =>
    bindM (getRegister rs1) fun a =>
      bindM (translate .Load (zToReg w 2) (a + zToReg w oimm12)) fun addr =>
        bindM (loadBytes 2 addr) fun x =>
          setRegister rd (x.signExtend w)
  | .Lw rd rs1 oimm12 =>
    bindM (getRegister rs1) fun a =>
      bindM (translate .Load (zToReg w 4) (a + zToReg w oimm12)) fun addr =>
        bindM (loadBytes 4 addr) fun x =>
          setRegister rd (x.signExtend w)
  | .Lbu rd rs1 oimm12 =>
    bindM (getRegister rs1) fun a =>
      bindM (translate .Load (zToReg w 1) (a + zToReg w oimm12)) fun addr =>
        bindM (loadBytes 1 addr) fun x =>
          setRegister rd (x.zeroExtend w)
  | .Lhu rd rs1 oimm12 =>
    bindM (getRegister rs1) fun a =>
      bindM (translate .Load (zToReg w 2) (a + zToReg w oimm12)) fun addr =>
        bindM (loadBytes 2 addr) fun x =>
          setRegister rd (x.zeroExtend w)
  | .Sb rs1 rs2 simm12 =>
    bindM (getRegister rs1) fun a =>
      bindM (translate .Store (zToReg w 1) (a + zToReg w simm12)) fun addr =>
        bindM (getRegister rs2) fun x =>
          storeBytes 1 addr (x.setWidth 8)
  | .Sh rs1 rs2 simm12 =>
    bindM (getRegister rs1) fun a =>
      bindM (translate .Store (zToReg w 2) (a + zToReg w simm12)) fun addr =>
        bindM (getRegister rs2) fun x =>
          storeBytes 2 addr (x.setWidth 16)
  | .Sw rs1 rs2 simm12 =>
    bindM (getRegister rs1) fun a =>
      bindM (translate .Store (zToReg w 4) (a + zToReg w simm12)) fun addr =>
        bindM (getRegister rs2) fun x =>
          storeBytes 4 addr (x.setWidth 32)
  | .Addi rd rs1 imm12 =>
    bindM (getRegister rs1) fun x =>
      setRegister rd (x + zToReg w imm12)
  | .Slti rd rs1 imm12 =>
    bindM (getRegister rs1) fun x =>
      let val := if x.slt (zToReg w imm12) then zToReg w 1 else 0#w
      setRegister rd val
  | .Sltiu rd rs1 imm12 =>
    bindM (getRegister rs1) fun x =>
      let val := if x.ult (zToReg w imm12) then zToReg w 1 else 0#w
      setRegister rd val
  | .Xori rd rs1 imm12 =>
    bindM (getRegister rs1) fun x =>
      setRegister rd (x ^^^ zToReg w imm12)
  | .Ori rd rs1 imm12 =>
    bindM (getRegister rs1) fun x =>
      setRegister rd (x ||| zToReg w imm12)
  | .Andi rd rs1 imm12 =>
    bindM (getRegister rs1) fun x =>
      setRegister rd (x &&& zToReg w imm12)
  | .Slli rd rs1 shamt6 =>
    bindM (getRegister rs1) fun x =>
      setRegister rd (plvSll x shamt6)
  | .Srli rd rs1 shamt6 =>
    bindM (getRegister rs1) fun x =>
      setRegister rd (plvSrl x shamt6)
  | .Srai rd rs1 shamt6 =>
    bindM (getRegister rs1) fun x =>
      setRegister rd (plvSra x shamt6)
  | .Add rd rs1 rs2 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        setRegister rd (x + y)
  | .Sub rd rs1 rs2 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        setRegister rd (x - y)
  | .Sll rd rs1 rs2 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        setRegister rd (plvSll x (regToShamt y))
  | .Slt rd rs1 rs2 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        let val := if x.slt y then zToReg w 1 else 0#w
        setRegister rd val
  | .Sltu rd rs1 rs2 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        let val := if x.ult y then zToReg w 1 else 0#w
        setRegister rd val
  | .Xor rd rs1 rs2 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        setRegister rd (x ^^^ y)
  | .Or rd rs1 rs2 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        setRegister rd (x ||| y)
  | .Srl rd rs1 rs2 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        setRegister rd (plvSrl x (regToShamt y))
  | .Sra rd rs1 rs2 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        setRegister rd (plvSra x (regToShamt y))
  | .And rd rs1 rs2 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        setRegister rd (x &&& y)
  | .Fence _ _ => ret ()
  | .Fence_i => ret ()
  | .InvalidI => ret ()

/-- Execute RV64I 64-bit / 32-bit word instruction (`ExecuteI64.execute`). -/
def executeI64 {w : Nat} (i : InstructionI64) : PlvM w Unit :=
  match i with
  | .Lwu rd rs1 oimm12 =>
    bindM (getRegister rs1) fun a =>
      bindM (translate .Load (zToReg w 4) (a + zToReg w oimm12)) fun addr =>
        bindM (loadBytes 4 addr) fun x =>
          setRegister rd (x.zeroExtend w)
  | .Ld rd rs1 oimm12 =>
    bindM (getRegister rs1) fun a =>
      bindM (translate .Load (zToReg w 8) (a + zToReg w oimm12)) fun addr =>
        bindM (loadBytes 8 addr) fun x =>
          setRegister rd (x.signExtend w)
  | .Sd rs1 rs2 simm12 =>
    bindM (getRegister rs1) fun a =>
      bindM (translate .Store (zToReg w 8) (a + zToReg w simm12)) fun addr =>
        bindM (getRegister rs2) fun x =>
          storeBytes 8 addr (x.setWidth 64)
  | .Addiw rd rs1 imm12 =>
    bindM (getRegister rs1) fun x =>
      setRegister rd (plvS32 (x + zToReg w imm12))
  | .Slliw rd rs1 shamt5 =>
    bindM (getRegister rs1) fun x =>
      setRegister rd (plvS32 (plvSll x shamt5))
  | .Srliw rd rs1 shamt5 =>
    bindM (getRegister rs1) fun x =>
      setRegister rd (plvS32 (plvSrl (plvU32 x) shamt5))
  | .Sraiw rd rs1 shamt5 =>
    bindM (getRegister rs1) fun x =>
      setRegister rd (plvS32 (plvSra (plvS32 x) shamt5))
  | .Addw rd rs1 rs2 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        setRegister rd (plvS32 (x + y))
  | .Subw rd rs1 rs2 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        setRegister rd (plvS32 (x - y))
  | .Sllw rd rs1 rs2 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        setRegister rd (plvS32 (plvSll x (regToShamt5 y)))
  | .Srlw rd rs1 rs2 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        setRegister rd (plvS32 (plvSrl (plvU32 x) (regToShamt5 y)))
  | .Sraw rd rs1 rs2 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        setRegister rd (plvS32 (plvSra (plvS32 x) (regToShamt5 y)))
  | .InvalidI64 => ret ()

/-- Execute M-extension instruction (`ExecuteM.execute`). -/
def executeM {w : Nat} (i : InstructionM) : PlvM w Unit :=
  match i with
  | .Mul rd rs1 rs2 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        setRegister rd (x * y)
  | .Mulh rd rs1 rs2 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        setRegister rd (plvHighBits w (regToZSigned x * regToZSigned y))
  | .Mulhsu rd rs1 rs2 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        setRegister rd (plvHighBits w (regToZSigned x * regToZUnsigned y))
  | .Mulhu rd rs1 rs2 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        setRegister rd (plvHighBits w (regToZUnsigned x * regToZUnsigned y))
  | .Div rd rs1 rs2 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        let q :=
          if (x == BitVec.intMin w) && (y == -zToReg w 1) then x
          else if y == 0#w then -zToReg w 1
          else plvSquot x y
        setRegister rd q
  | .Divu rd rs1 rs2 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        let q :=
          if y == 0#w then BitVec.allOnes w
          else plvUdiv x y
        setRegister rd q
  | .Rem rd rs1 rs2 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        let r :=
          if (x == BitVec.intMin w) && (y == -zToReg w 1) then 0#w
          else if y == 0#w then x
          else plvSrem x y
        setRegister rd r
  | .Remu rd rs1 rs2 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        let r := if y == 0#w then x else plvUmod x y
        setRegister rd r
  | .InvalidM => ret ()

/-- Execute RV64M 32-bit word instruction (`ExecuteM64.execute`).
Faithfully preserves `ExecuteM64.v`'s exact behavior (64-bit `div`/`divu`/`rem`/`remu` followed
by `s32`, rather than 32-bit truncation before division). -/
def executeM64 {w : Nat} (i : InstructionM64) : PlvM w Unit :=
  match i with
  | .Mulw rd rs1 rs2 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        setRegister rd (plvS32 (x * y))
  | .Divw rd rs1 rs2 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        let q :=
          if (x == BitVec.intMin w) && (y == -zToReg w 1) then x
          else if y == 0#w then -zToReg w 1
          else plvSquot x y
        setRegister rd (plvS32 q)
  | .Divuw rd rs1 rs2 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        let q :=
          if y == 0#w then BitVec.allOnes w
          else plvUdiv x y
        setRegister rd (plvS32 q)
  | .Remw rd rs1 rs2 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        let r :=
          if (x == BitVec.intMin w) && (y == -zToReg w 1) then 0#w
          else if y == 0#w then x
          else plvSrem x y
        setRegister rd (plvS32 r)
  | .Remuw rd rs1 rs2 =>
    bindM (getRegister rs1) fun x =>
      bindM (getRegister rs2) fun y =>
        let r := if y == 0#w then x else plvUmod x y
        setRegister rd (plvS32 r)
  | .InvalidM64 => ret ()

/-- Top-level instruction execution (`Execute.execute`). -/
def execute {w : Nat} (inst : Instruction) : PlvM w Unit :=
  match inst with
  | .IInstruction i => executeI i
  | .MInstruction i => executeM i
  | .I64Instruction i => executeI64 i
  | .M64Instruction i => executeM64 i
  | .InvalidInstruction raw => raiseExceptionWithInfo 0#w (zToReg w 2) (zToReg w raw)

/-- Single cycle: execute instruction then commit `nextPc` (`endCycleNormal`). -/
def stepCycle {w : Nat} (inst : Instruction) : PlvM w Unit :=
  bindM (execute inst) fun _ => endCycleNormal

end PlvRISCV
