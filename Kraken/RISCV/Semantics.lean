module

public import Kraken.RISCV.Syntax
public meta import Kraken.RISCV.Syntax
public import Kraken.Effects
public import Kraken.Layout

public import Kraken.Mem

public section

structure Regs (w : Nat) where
  X0 : BitVec w := 0
  X1 : BitVec w := 0
  X2 : BitVec w := 0
  X3 : BitVec w := 0
  X4 : BitVec w := 0
  X5 : BitVec w := 0
  X6 : BitVec w := 0
  X7 : BitVec w := 0
  X8 : BitVec w := 0
  X9 : BitVec w := 0
  X10 : BitVec w := 0
  X11 : BitVec w := 0
  X12 : BitVec w := 0
  X13 : BitVec w := 0
  X14 : BitVec w := 0
  X15 : BitVec w := 0
  X16 : BitVec w := 0
  X17 : BitVec w := 0
  X18 : BitVec w := 0
  X19 : BitVec w := 0
  X20 : BitVec w := 0
  X21 : BitVec w := 0
  X22 : BitVec w := 0
  X23 : BitVec w := 0
  X24 : BitVec w := 0
  X25 : BitVec w := 0
  X26 : BitVec w := 0
  X27 : BitVec w := 0
  X28 : BitVec w := 0
  X29 : BitVec w := 0
  X30 : BitVec w := 0
  X31 : BitVec w := 0

def Regs.readReg {w} (regs : Regs w) (reg : RISCV.XReg) : BitVec w := match reg with
  | .X0 => 0
  | .X1 => regs.X1
  | .X2 => regs.X2
  | .X3 => regs.X3
  | .X4 => regs.X4
  | .X5 => regs.X5
  | .X6 => regs.X6
  | .X7 => regs.X7
  | .X8 => regs.X8
  | .X9 => regs.X9
  | .X10 => regs.X10
  | .X11 => regs.X11
  | .X12 => regs.X12
  | .X13 => regs.X13
  | .X14 => regs.X14
  | .X15 => regs.X15
  | .X16 => regs.X16
  | .X17 => regs.X17
  | .X18 => regs.X18
  | .X19 => regs.X19
  | .X20 => regs.X20
  | .X21 => regs.X21
  | .X22 => regs.X22
  | .X23 => regs.X23
  | .X24 => regs.X24
  | .X25 => regs.X25
  | .X26 => regs.X26
  | .X27 => regs.X27
  | .X28 => regs.X28
  | .X29 => regs.X29
  | .X30 => regs.X30
  | .X31 => regs.X31

def Regs.writeReg {w} (regs : Regs w) (dst : RISCV.XReg) (val : BitVec w) : Regs w := match dst with
  | .X0 => regs
  | .X1 => { regs with X1 := val }
  | .X2 => { regs with X2 := val }
  | .X3 => { regs with X3 := val }
  | .X4 => { regs with X4 := val }
  | .X5 => { regs with X5 := val }
  | .X6 => { regs with X6 := val }
  | .X7 => { regs with X7 := val }
  | .X8 => { regs with X8 := val }
  | .X9 => { regs with X9 := val }
  | .X10 => { regs with X10 := val }
  | .X11 => { regs with X11 := val }
  | .X12 => { regs with X12 := val }
  | .X13 => { regs with X13 := val }
  | .X14 => { regs with X14 := val }
  | .X15 => { regs with X15 := val }
  | .X16 => { regs with X16 := val }
  | .X17 => { regs with X17 := val }
  | .X18 => { regs with X18 := val }
  | .X19 => { regs with X19 := val }
  | .X20 => { regs with X20 := val }
  | .X21 => { regs with X21 := val }
  | .X22 => { regs with X22 := val }
  | .X23 => { regs with X23 := val }
  | .X24 => { regs with X24 := val }
  | .X25 => { regs with X25 := val }
  | .X26 => { regs with X26 := val }
  | .X27 => { regs with X27 := val }
  | .X28 => { regs with X28 := val }
  | .X29 => { regs with X29 := val }
  | .X30 => { regs with X30 := val }
  | .X31 => { regs with X31 := val }

-- Will need to parameterize this when we add RV32 capabilities
structure MachineData (w : Nat) where
  regs : Regs w := {}
  dmem : Mem w := ∅

#check BitVec.ofInt
#check Kraken.Effects
#check Kraken.Effects.done
#check Kraken.MachineState


def Kraken.MachineState.setReg {w} (state : Kraken.MachineState (MachineData w)) (dst : RISCV.XReg) (v : BitVec w) (next : Kraken.MachineState (MachineData w) -> Effects (MachineData w)): Effects (MachineData w) :=
  next { state with data.regs := Regs.writeReg (state.data.regs) dst v }

#check Kraken.Effects

def interp {w} (op : RISCV.Operation) (state : Kraken.MachineState (MachineData w)) (next : Kraken.MachineState (MachineData w) -> Kraken.Effects (MachineData w)) (jump : Int64 -> Kraken.MachineState (MachineData w) -> Kraken.Effects (MachineData w)) : Kraken.Effects (MachineData w) :=
  match op with
  -- Arithmetic
    | .ADD dst src1 src2 =>
      let result := state.data.regs.readReg src1 + state.data.regs.readReg src2
      state.setReg dst result next
    | .ADDI dst src imm =>
      let result := state.data.regs.readReg src + imm
      state.setReg dst result next
  -- Branching
    | .BEQ rs1 rs2 off =>
      if state.data.regs.readReg rs1 = state.data.regs.readReg rs2 then
        let addr := state.pc + Int64.ofNat off
        jump addr state
      else
        next state
    | .BNE rs1 rs2 off =>
      if state.data.regs.readReg rs1 != state.data.regs.readReg rs2 then
        let addr := state.pc + Int64.ofNat off
        jump addr state
      else
        next state
  -- Memory
    | .LW dst off base =>
      let start_addr := state.data.regs.readReg base + BitVec.ofInt w off
      match Mem.loadInt state.data.dmem start_addr 4 with
        | some v => sorry
        | none => sorry


#check BitVec.signExtend
#eval Int.ofBytes ([0, 0, 0, 128] : List UInt8)
  --| TODO: model the rest of the instructions...


def step {w} (op : RISCV.Operation) (state : Kraken.MachineState (MachineData w)) : Kraken.Effects (MachineData w) :=
  interp op state (fun state => .done { state with pc := state.pc + 4 } ) (fun offset state => .done { state with pc := offset })


-- TESTING
def demoMem : Mem 32 := ([42, 0, 0, 0] : List UInt8).At 0x1008
def demoMem2 : Mem 64 := ([0, 0, 0, 128] : List UInt8).At 0x1008

-- TODO:
-- Update the rest of the returns to be Effects in Option
-- Figure out what to return
-- Update the messages to be a some wrapper
--
/-- info: (42, 4100)-/
#guard_msgs in
#eval
  let initialState : Kraken.MachineState (MachineData 32) :=
    { pc := 0x1000, data := { regs := { X1 := 0x1000 }, dmem := demoMem } }
  let afterLoad := step (.LW .X3 8 .X1) initialState
  -- TODO: Add in nonmem_load case?
  match afterLoad with
  | .done s => some (s.data.regs.X3, s.pc)
  | _ => none

/-- info: (12, 4100) -/
#guard_msgs in
#eval
  let initialState : Kraken.MachineState (MachineData 32) :=
    { pc := 0x1000, data := { regs := { X1 := 7, X2 := 5 }, dmem := demoMem } }

  let afterAdd := step (.ADD .X3 .X2 .X1) initialState
  match afterAdd with
  | .done s => some (s.data.regs.X3, s.pc)
  | _ => none

/-- info: (0, 4100) -/
#guard_msgs in
#eval
  let initialState : Kraken.MachineState (MachineData 32) :=
  { pc := 0x1000, data :=  { regs := { X1 := 7, X2 := 5 }, dmem := demoMem } }
  let afterAdd := step (.ADD .X0 .X2 .X1) initialState
  match afterAdd with
  | .done s => some (s.data.regs.X0, s.pc)
  | _ => none

/-- info: (7, 5, 4100) -/
#guard_msgs in
#eval
  let initialState : Kraken.MachineState (MachineData 32) :=

  { pc := 0x1000, data :=  { regs := { X1 := 7, X2 := 5 }, dmem := demoMem } }
  let afterBranch := step (.BEQ .X0 .X2 8) initialState
  (afterBranch.regs.X1.toNat, afterBranch.regs.X2.toNat, afterBranch.pc.toNat)

/-- info: (7, 7, 4104) -/
#guard_msgs in
#eval
  let initialState : MachineState 32 :=
    { regs := { X1 := 7, X2 := 7 }, pc := 0x1000 }
  let afterBranch := step (.BEQ .X1 .X2 8) initialState
  (afterBranch.regs.X1.toNat, afterBranch.regs.X2.toNat, afterBranch.pc.toNat)

/-- info: (5, 7, 4104) -/
#guard_msgs in
#eval
  let initialState : MachineState 32 :=
    { regs := { X1 := 5, X2 := 7 }, pc := 0x1000 }
  let afterBranch := step (.BNE .X1 .X2 8) initialState
  (afterBranch.regs.X1.toNat, afterBranch.regs.X2.toNat, afterBranch.pc.toNat)

/ -- info: .. -/
#guard_msgs in
#eval
  let initialState : MachineState 64 :=
    { regs := { X1 := 0x1000 }, pc := 0x1000, mem := demoMem2 }
  let afterLoad := step (.LW .X3 8 .X1) initialState
  match afterLoad with
    | .done state => (state.regs.X3.toNat, state.pc.toNat)
    | .needValue =>
