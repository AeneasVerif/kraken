module

public import Kraken.RISCV.Syntax
public meta import Kraken.RISCV.Syntax
public import Kraken.Effects
public import Kraken.Layout
public meta import Kraken.ToBytes
public meta import Kraken.Mem
public meta import Kraken.Layout

public import Kraken.Mem
public section

open Kraken.Effects
open RISCV
open Kraken (NondetSupportingType require_access)

structure Regs where
  X0 : BitVec 64 := 0
  X1 : BitVec 64 := 0
  X2 : BitVec 64 := 0
  X3 : BitVec 64 := 0
  X4 : BitVec 64 := 0
  X5 : BitVec 64 := 0
  X6 : BitVec 64 := 0
  X7 : BitVec 64 := 0
  X8 : BitVec 64 := 0
  X9 : BitVec 64 := 0
  X10 : BitVec 64 := 0
  X11 : BitVec 64 := 0
  X12 : BitVec 64 := 0
  X13 : BitVec 64 := 0
  X14 : BitVec 64 := 0
  X15 : BitVec 64 := 0
  X16 : BitVec 64 := 0
  X17 : BitVec 64 := 0
  X18 : BitVec 64 := 0
  X19 : BitVec 64 := 0
  X20 : BitVec 64 := 0
  X21 : BitVec 64 := 0
  X22 : BitVec 64 := 0
  X23 : BitVec 64 := 0
  X24 : BitVec 64 := 0
  X25 : BitVec 64 := 0
  X26 : BitVec 64 := 0
  X27 : BitVec 64 := 0
  X28 : BitVec 64 := 0
  X29 : BitVec 64 := 0
  X30 : BitVec 64 := 0
  X31 : BitVec 64 := 0

def Regs.readReg (regs : Regs) (reg : RISCV.XReg) : BitVec 64 := match reg with
  | .X0 => 0 -- TODO: comment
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

def Regs.writeReg (regs : Regs) (dst : RISCV.XReg) (val : BitVec 64) : Regs := match dst with
  | .X0 => regs -- TODO: figure out what happens when you try to write to the zero register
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
structure MachineData where
  regs : Regs := {}
  dmem : Mem 64 := ∅

#check BitVec.ofInt
#check Kraken.Effects
#check Kraken.Effects.done
#check Kraken.MachineState


abbrev RiscVState := Kraken.MachineState MachineData

def Kraken.MachineState.setReg (state : RiscVState)
  (dst : RISCV.XReg) (v : BitVec 64): RiscVState :=
  { state with data.regs := Regs.writeReg (state.data.regs) dst v }

abbrev Effects := Kraken.Effects MachineData

-- TOOD: the range calculation wraps around at 64 bits -- figure out what to do
-- for rv32 at some point
def MachineData.load
  (s : MachineData) (w: RISCV.Width) (addr : BitVec 64)
  (ret : w.type → MachineData → Effects): Effects :=
  require_access require_read_access addr (UInt64.ofNat w.bytes) (fun _unit =>
    match Mem.loadInt s.dmem addr w.bytes with
    | .some i => ret (.ofInt _ i) s
    | .none => nonmem_load s.dmem addr w.bits (fun v dmem => ret v { s with dmem }))

#check Kraken.Effects
#print Kraken.AddressBound
#print Fin

def interp (op : RISCV.Operation) (state : Kraken.MachineState MachineData)
  (next : Kraken.MachineState MachineData -> Kraken.Effects MachineData)
  (jump : Int64 -> Kraken.MachineState MachineData -> Kraken.Effects MachineData) : Effects :=
  match op with
  -- Arithmetic
    | .ADD dst src1 src2 =>
      let result := state.data.regs.readReg src1 + state.data.regs.readReg src2
      let newState := state.setReg dst result
      next newState
    | .ADDI dst src imm =>
      let result := state.data.regs.readReg src + imm
      next (state.setReg dst result)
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
      let start_addr := state.data.regs.readReg base + BitVec.signExtend 64 off
      state.data.load .W32 start_addr (fun (v: RISCV.Width.W32.type) data =>
      let state := { state with data }
      let state := state.setReg dst (v.setWidth 64)
      next state)

#eval Int.ofBytes ([0, 0, 0, 128] : List UInt8)
  --| TODO: model the rest of the instructions...


def step (op : RISCV.Operation) (state : Kraken.MachineState (MachineData)) : Kraken.Effects (MachineData) :=
  interp op state (fun state => .done { state with pc := state.pc + 4 } ) (fun offset state => .done { state with pc := offset })


-- TESTING
def demoMem : Mem 64 := ([42, 0, 0, 0] : List UInt8).At 0x1000
def demoMem2 : Mem 64 := ([0, 0, 0, 128] : List UInt8).At 0x1008

/-- info: some (12, 4100) -/
#guard_msgs in
#eval
  let initialState : Kraken.MachineState (MachineData) :=
    { pc := 0x1000, data := { regs := { X1 := 7, X2 := 5 }, dmem := demoMem } }

  let afterAdd := step (.ADD .X3 .X2 .X1) initialState
  match afterAdd with
  | .done s => some (s.data.regs.X3.toNat, s.pc)
  | _ => none

/-- info: some (0, 4100) -/
#guard_msgs in
#eval
  let initialState : Kraken.MachineState (MachineData) :=
  { pc := 0x1000, data :=  { regs := { X1 := 7, X2 := 5 }, dmem := demoMem } }
  let afterAdd := step (.ADD .X0 .X2 .X1) initialState
  match afterAdd with
  | .done s => some (s.data.regs.X0.toNat, s.pc)
  | _ => none

#print Std.Rco
#print Kraken.AddressBound
/-- info: some (7, 5, 4100) -/
#guard_msgs in
#eval
  let initialState : Kraken.MachineState (MachineData) :=

  { pc := 0x1000, data :=  { regs := { X1 := 7, X2 := 5 }, dmem := demoMem } }
  let afterBranch := step (.BEQ .X0 .X2 8) initialState
  match afterBranch with
  | .done s => some (s.data.regs.X1.toNat, s.data.regs.X2.toNat, s.pc)
  | _ => none

/-- info: some (7, 7, 4104) -/
#guard_msgs in
#eval
  let initialState : Kraken.MachineState (MachineData) :=
   { pc := 0x1000, data :=  {  regs := { X1 := 7, X2 := 7 }, dmem := demoMem } }
  let afterBranch := step (.BEQ .X1 .X2 8) initialState
  match afterBranch with
  | .done s => some (s.data.regs.X1.toNat, s.data.regs.X2.toNat, s.pc)
  | _ => none


/-- info: some (5, 7, 4104) -/
#guard_msgs in
#eval
  let initialState : Kraken.MachineState MachineData :=
  { pc := 0x1000, data :=  {  regs := { X1 := 5, X2 := 7 }, dmem := demoMem } }
  let afterBranch := step (.BNE .X1 .X2 8) initialState
  match afterBranch with
  | .done s => some (s.data.regs.X1.toNat, s.data.regs.X2.toNat, s.pc)
  | _ => none


/-- info: some (2147483648, 4100)-/
#guard_msgs in
#eval
  let initialState : Kraken.MachineState (MachineData) :=
    { pc := 0x1000, data := { regs := { X1 := 0x1000 }, dmem := demoMem2 } }
  let afterLoad := step (.LW .X3 8 .X1) initialState
  match afterLoad with
  | .done s => some (s.data.regs.X3.toNat, s.pc)
  | .require_read_access span ok =>
    if span.lower.val == 0x1008 && span.upper.val == 0x100C then
      let result := ok ()
      match result with
        | .done s => some (s.data.regs.X3.toNat, s.pc)
        | _ => none
    else
      none
  | _ => none


/-- info: some (42, 4100)-/
#guard_msgs in
#eval
  let initialState : Kraken.MachineState MachineData :=
  { pc := 0x1000, data :=  {  regs := { X1 := 0x1000}, dmem := demoMem } }
  let afterLoad := step (.LW .X3 0 .X1) initialState
  match afterLoad with
  | .done s => some (s.data.regs.X3.toNat, s.pc)
  | .require_read_access span ok =>
    if span.lower.val == 0x1000 && span.upper.val == 0x1004 then
      let result := ok ()
      match result with
        | .done s => some (s.data.regs.X3.toNat, s.pc)
        | _ => none
    else
      none
  | _ => none


-- TODO: Test nonmemload with missing datamem
