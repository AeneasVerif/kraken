module

import Kraken.RISCV.Semantics
meta import Kraken.RISCV.Semantics

open Kraken
open Kraken.RISCV


#check Kraken.RISCV.MachineData
#check Kraken.RISCV.Regs
#check Kraken.RISCV.step

section Arithmetic
/-- info: some (12, 4100) -/
#guard_msgs in
#eval
  let initialState : Kraken.MachineState (MachineData) :=
    { pc := 0x1000, data := { regs := { X1 := 7, X2 := 5 } } }

  let afterAdd := step (.ADD .X3 .X2 .X1) initialState
  match afterAdd with
  | .done s => some (s.data.regs.X3.toNat, s.pc)
  | _ => none

/-- info: some (0, 4100) -/
#guard_msgs in
#eval
  let initialState : Kraken.MachineState (MachineData) :=
  { pc := 0x1000, data :=  { regs := { X1 := 7, X2 := 5 } } }
  let afterAdd := step (.ADD .X0 .X2 .X1) initialState
  match afterAdd with
  | .done s => some (s.data.regs.X0.toNat, s.pc)
  | _ => none

end Arithmetic

section Branching
/-- info: some (7, 5, 4100) -/
#guard_msgs in
#eval
  let initialState : Kraken.MachineState (MachineData) :=

  { pc := 0x1000, data :=  { regs := { X1 := 7, X2 := 5 } } }
  let afterBranch := step (.BEQ .X0 .X2 8) initialState
  match afterBranch with
  | .done s => some (s.data.regs.X1.toNat, s.data.regs.X2.toNat, s.pc)
  | _ => none

/-- info: some (7, 7, 4104) -/
#guard_msgs in
#eval
  let initialState : Kraken.MachineState (MachineData) :=
   { pc := 0x1000, data :=  {  regs := { X1 := 7, X2 := 7 } } }
  let afterBranch := step (.BEQ .X1 .X2 8) initialState
  match afterBranch with
  | .done s => some (s.data.regs.X1.toNat, s.data.regs.X2.toNat, s.pc)
  | _ => none


/-- info: some (5, 7, 4104) -/
#guard_msgs in
#eval
  let initialState : Kraken.MachineState MachineData :=
  { pc := 0x1000, data :=  {  regs := { X1 := 5, X2 := 7 } } }
  let afterBranch := step (.BNE .X1 .X2 8) initialState
  match afterBranch with
  | .done s => some (s.data.regs.X1.toNat, s.data.regs.X2.toNat, s.pc)
  | _ => none

end Branching

section Memory
/-- info: some (2147483648, 4100)-/
#guard_msgs in
#eval
  let initialState : Kraken.MachineState (MachineData) :=
    { pc := 0x1000, data := { regs := { X1 := 0x1000 }, dmem := ([0, 0, 0, 128] : List UInt8).At 0x1008 } }
  let afterLoad := step (.LW .X3 8 .X1) initialState
  match afterLoad with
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
  { pc := 0x1000, data :=  {  regs := { X1 := 0x1000}, dmem := ([0x00, 0x01, 0xFF, 0xFF] : List UInt8).At 0x1000 } }
  let afterLoad := step (.LW .X3 0 .X1) initialState
  match afterLoad with
  | .require_read_access span ok =>
    if span.lower.val == 0x1000 && span.upper.val == 0x1004 then
      let result := ok ()
      match result with
        | .done s => some (s.data.regs.X3.toNat, s.pc)
        | _ => none
    else
      none
  | _ => none

-- Test for sign extension of the value
/-- info: some (0xffffffffffff0100#64, 4100)-/
#guard_msgs in
#eval
  let initialState : Kraken.MachineState MachineData :=
  { pc := 0x1000, data :=  {  regs := { X1 := 0x1000}, dmem := ([0x00, 0x01, 0xFF, 0xFF] : List UInt8).At 0x1000 } }
  let afterLoad := step (.LW .X3 0 .X1) initialState
  match afterLoad with
  | .require_read_access span ok =>
    if span.lower.val == 0x1000 && span.upper.val == 0x1004 then
      let result := ok ()
      match result with
        | .done s => some (s.data.regs.X3, s.pc)
        | _ => none
    else
      none
  | _ => none

-- Test for sign extension of the offset
/-- info: some (0xffffffffffff0100#64, 4100)-/
#guard_msgs in
#eval
  let initialState : Kraken.MachineState MachineData :=
  { pc := 0x1000, data :=  {  regs := { X1 := 0x1000}, dmem := ([0x00, 0x01, 0xFF, 0xFF] : List UInt8).At 0x1000 } }
  let afterLoad := step (.LW .X3 0 .X1) initialState
  match afterLoad with
  | .require_read_access span ok =>
    if span.lower.val == 0x1000 && span.upper.val == 0x1004 then
      let result := ok ()
      match result with
        | .done s => some (s.data.regs.X3, s.pc)
        | _ => none
    else
      none
  | _ => none

-- TODO: Test nonmemload with missing datamem


end Memory
