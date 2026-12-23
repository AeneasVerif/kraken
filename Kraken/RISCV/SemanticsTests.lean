module

import Kraken.RISCV.Semantics
meta import Kraken.RISCV.Semantics

open Kraken
open Kraken.RISCV


#check Kraken.RISCV.MachineData
#check Kraken.RISCV.Regs
#check Kraken.RISCV.step


section RegisterTests
-- Reading X0 always returns 0 (TODO: initalize it with a nonzero value)
-- Writing to X0 has no effect on the register
-- Writing to a register other than X0 has no effect on the other registers

end RegisterTests

section ADDTests
-- Ordinary addition
/-- info: some (12, 4100) -/
#guard_msgs in
#eval
let initialState : Kraken.MachineState (MachineData) :=
  { pc := 0x1000, data := { regs := { X1 := 5, X2 := 7 } } }
let afterAdd := step (.ADD .X3 .X2 .X1) initialState
match afterAdd with
  | .done s => some (s.data.regs.X3.toInt, s.pc)
  | _ => none

-- Arithmetic wraparound
/-- info: some (0, 4100)-/
#guard_msgs in
#eval
let initialState : Kraken.MachineState (MachineData) :=
  {pc := 0x1000, data := { regs := { X1 := 0xFFFFFFFFFFFFFFFF, X2 := 1 } } }
let afterAdd := step (.ADD .X3 .X2 .X1) initialState
match afterAdd with
  | .done s => some (s.data.regs.X3.toInt, s.pc)
  | _ => none

-- Destination aliases a source register
/-- info: some (12, 4100) -/
#guard_msgs in
#eval
let initialState : Kraken.MachineState (MachineData) :=
  { pc := 0x1000, data := { regs := { X1 := 5, X2 := 7 } } }
let afterAdd := step (.ADD .X1 .X2 .X1) initialState
match afterAdd with
  | .done s => some (s.data.regs.X1.toInt, s.pc)
  | _ => none

-- Writing to X0 (write is thrown away)
/-- info: some (0, 4100) -/
#guard_msgs in
#eval
let initialState : Kraken.MachineState (MachineData) :=
  { pc := 0x1000, data := { regs := { X1 := 5, X2 := 7 } } }
let afterAdd := step (.ADD .X0 .X2 .X1) initialState
match afterAdd with
  | .done s => some (s.data.regs.X0.toInt, s.pc)
  | _ => none
-- ADD keeps source registers unchanged
/-- info: some (5, 7) -/
#guard_msgs in
#eval
let initialState : Kraken.MachineState (MachineData) :=
  { pc := 0x1000, data := { regs := { X1 := 5, X2 := 7 } } }
let afterAdd := step (.ADD .X3 .X2 .X1) initialState
match afterAdd with
  | .done s => some (s.data.regs.X1.toInt, s.data.regs.X2.toInt)
  | _ => none
end ADDTests

section ADDITests

-- Positive immediate
/-- info: some (10, 4100) -/
#guard_msgs in
#eval
let initialState : Kraken.MachineState (MachineData) :=
  { pc := 0x1000, data := { regs := { X1 := 5 } } }
let afterAddI := step (.ADDI .X3 .X1 5) initialState
match afterAddI with
  | .done s => some (s.data.regs.X3.toInt, s.pc)
  | _ => none

-- Negative immediate
/-- info: some (5, 4100) -/
#guard_msgs in
#eval
let initialState : Kraken.MachineState (MachineData) :=
  { pc := 0x1000, data := { regs := { X1 := 10} } }
let afterAddI := step (.ADDI .X3 .X1 (-5)) initialState
match afterAddI with
  | .done s => some (s.data.regs.X3.toInt, s.pc)
  | _ => none

-- Negative immediate (result is zero)
/-- info: some (0, 4100) -/
#guard_msgs in
#eval
let initialState : Kraken.MachineState (MachineData) :=
  { pc := 0x1000, data := { regs := { X1 := 5} } }
let afterAddI := step (.ADDI .X3 .X1 (-5)) initialState
match afterAddI with
  | .done s => some (s.data.regs.X3.toInt, s.pc)
  | _ => none

-- Zero immediate
/-- info: some (5, 4100) -/
#guard_msgs in
#eval
let initialState : Kraken.MachineState (MachineData) :=
  { pc := 0x1000, data := { regs := { X1 := 5} } }
let afterAddI := step (.ADDI .X3 .X1 0) initialState
match afterAddI with
  | .done s => some (s.data.regs.X3.toInt, s.pc)
  | _ => none

-- Arithmetic wraparound
/-- info: some (0, 4100) -/
#guard_msgs in
#eval
let initialState : Kraken.MachineState (MachineData) :=
  { pc := 0x1000, data := { regs := { X1 := 0xFFFFFFFFFFFFFFFF } } }
let afterAddI := step (.ADDI .X3 .X1 1) initialState
match afterAddI with
  | .done s => some (s.data.regs.X3.toInt, s.pc)
  | _ => none

-- Negative Arithmetic wraparound
/-- info: some (-1, 4100) -/
#guard_msgs in
#eval
let initialState : Kraken.MachineState (MachineData) :=
  { pc := 0x1000, data := { regs := { X1 := 0 } } }
let afterAddI := step (.ADDI .X3 .X1 (-1)) initialState
match afterAddI with
  | .done s => some (s.data.regs.X3.toInt, s.pc)
  | _ => none

-- Minimum immediate (-2048)
/-- info: some (-2043, 4100) -/
#guard_msgs in
#eval
let initialState : Kraken.MachineState (MachineData) :=
  { pc := 0x1000, data := { regs := { X1 := 5 } } }
let afterAddI := step (.ADDI .X3 .X1 (-2048)) initialState
match afterAddI with
  | .done s => some (s.data.regs.X3.toInt, s.pc)
  | _ => none

-- Maximum immediate (2047)
/-- info: some (2052, 4100) -/
#guard_msgs in
#eval
let initialState : Kraken.MachineState (MachineData) :=
  { pc := 0x1000, data := { regs := { X1 := 5 } } }
let afterAddI := step (.ADDI .X3 .X1 2047) initialState
match afterAddI with
  | .done s => some (s.data.regs.X3.toInt, s.pc)
  | _ => none

-- Writing to X0 (write is discarded)
/-- info: some (0, 4100) -/
#guard_msgs in
#eval
let initialState : Kraken.MachineState (MachineData) :=
  { pc := 0x1000, data := { regs := { X1 := 5 } } }
let afterAddI := step (.ADDI .X0 .X1 5) initialState
match afterAddI with
  | .done s => some (s.data.regs.X0.toInt, s.pc)
  | _ => none

end ADDITests

section Branches
-- BEQ taken
-- BEQ not taken
-- BNE taken
-- BNE not taken
-- Backward branch (jump PC < current PC)
-- Src registers are the same, (BNE: never take, BEQ: always take)
-- All registers remain unchanged for both
end Branches

section LW
section State
-- Positive offset
-- Negative offset (sign-extension works correctly)
-- Zero offset
-- Little-endian byte ordering
-- Correct sign-extension of loaded value
-- If destination is X0, write is discarded
-- Loaded value is 0
-- Base register is unchanged
-- If destination alias the source, handled correctly
end State

section Effects
-- Initial effect returned is .require_read_access
-- The span returned by the read access effect is exactly a word (4 bytes)
-- If memory is mapped, done is produced after permission is granted
-- Unmapped memory produces a nonmem_load
-- nonmem_load requests the correct address
-- nonmem_load requests 32 bits
-- The nonmem_load coninuation supplies the 32 bit value and advances the PC correctly
-- The continuation actually correctly updates the memory

end Effects
end LW
-- section Arithmetic
-- /-- info: some (12, 4100) -/
-- #guard_msgs in
-- #eval
--   let initialState : Kraken.MachineState (MachineData) :=
--     { pc := 0x1000, data := { regs := { X1 := 7, X2 := 5 } } }

--   let afterAdd := step (.ADD .X3 .X2 .X1) initialState
--   match afterAdd with
--   | .done s => some (s.data.regs.X3.toNat, s.pc)
--   | _ => none

-- /-- info: some (0, 4100) -/
-- #guard_msgs in
-- #eval
--   let initialState : Kraken.MachineState (MachineData) :=
--   { pc := 0x1000, data :=  { regs := { X1 := 7, X2 := 5 } } }
--   let afterAdd := step (.ADD .X0 .X2 .X1) initialState
--   match afterAdd with
--   | .done s => some (s.data.regs.X0.toNat, s.pc)
--   | _ => none

-- end Arithmetic

-- section Branching
-- /-- info: some (7, 5, 4100) -/
-- #guard_msgs in
-- #eval
--   let initialState : Kraken.MachineState (MachineData) :=

--   { pc := 0x1000, data :=  { regs := { X1 := 7, X2 := 5 } } }
--   let afterBranch := step (.BEQ .X0 .X2 8) initialState
--   match afterBranch with
--   | .done s => some (s.data.regs.X1.toNat, s.data.regs.X2.toNat, s.pc)
--   | _ => none

-- /-- info: some (7, 7, 4104) -/
-- #guard_msgs in
-- #eval
--   let initialState : Kraken.MachineState (MachineData) :=
--    { pc := 0x1000, data :=  {  regs := { X1 := 7, X2 := 7 } } }
--   let afterBranch := step (.BEQ .X1 .X2 8) initialState
--   match afterBranch with
--   | .done s => some (s.data.regs.X1.toNat, s.data.regs.X2.toNat, s.pc)
--   | _ => none


-- /-- info: some (5, 7, 4104) -/
-- #guard_msgs in
-- #eval
--   let initialState : Kraken.MachineState MachineData :=
--   { pc := 0x1000, data :=  {  regs := { X1 := 5, X2 := 7 } } }
--   let afterBranch := step (.BNE .X1 .X2 8) initialState
--   match afterBranch with
--   | .done s => some (s.data.regs.X1.toNat, s.data.regs.X2.toNat, s.pc)
--   | _ => none

-- end Branching

-- section Memory
-- section StateTests

-- -- Zero Offset
-- /-- info: some (42, 4100)-/
-- #guard_msgs in
-- #eval
--   let initialState : Kraken.MachineState MachineData :=
--   { pc := 0x1000, data :=  {  regs := { X1 := 0x1000}, dmem := ([0, 0, 0, 128] : List UInt8).At 0x1008 } }
--   let afterLoad := step (.LW .X3 0 .X1) initialState
--   match afterLoad with
--   | .require_read_access span ok =>
--     if span.lower.val == 0x1000 && span.upper.val == 0x1004 then
--       let result := ok ()
--       match result with
--         | .done s => some (s.data.regs.X3.toNat, s.pc)
--         | _ => none
--     else
--       none
--   | _ => none


-- -- Positive Offset

-- -- Negative Offset

-- -- Sign Extension of Loaded Value

-- end StateTests

-- section EffectTests
-- end EffectTests
-- /-- info: some (2147483648, 4100)-/
-- #guard_msgs in
-- #eval
--   let initialState : Kraken.MachineState (MachineData) :=
--     { pc := 0x1000, data := { regs := { X1 := 0x1000 }, dmem := ([0, 0, 0, 128] : List UInt8).At 0x1008 } }
--   let afterLoad := step (.LW .X3 8 .X1) initialState
--   match afterLoad with
--   | .require_read_access span ok =>
--     if span.lower.val == 0x1008 && span.upper.val == 0x100C then
--       let result := ok ()
--       match result with
--         | .done s => some (s.data.regs.X3.toNat, s.pc)
--         | _ => none
--     else
--       none
--   | _ => none




-- -- Test for sign extension of the value
-- /-- info: some (0xffffffffffff0100#64, 4100)-/
-- #guard_msgs in
-- #eval
--   let initialState : Kraken.MachineState MachineData :=
--   { pc := 0x1000, data :=  {  regs := { X1 := 0x1000}, dmem := ([0x00, 0x01, 0xFF, 0xFF] : List UInt8).At 0x1000 } }
--   let afterLoad := step (.LW .X3 0 .X1) initialState
--   match afterLoad with
--   | .require_read_access span ok =>
--     if span.lower.val == 0x1000 && span.upper.val == 0x1004 then
--       let result := ok ()
--       match result with
--         | .done s => some (s.data.regs.X3, s.pc)
--         | _ => none
--     else
--       none
--   | _ => none

-- -- Test for sign extension of the offset
-- /-- info: some (0xffffffffffff0100#64, 4100)-/
-- #guard_msgs in
-- #eval
--   let initialState : Kraken.MachineState MachineData :=
--   { pc := 0x1000, data :=  {  regs := { X1 := 0x1000}, dmem := ([0x00, 0x01, 0xFF, 0xFF] : List UInt8).At 0x1000 } }
--   let afterLoad := step (.LW .X3 0 .X1) initialState
--   match afterLoad with
--   | .require_read_access span ok =>
--     if span.lower.val == 0x1000 && span.upper.val == 0x1004 then
--       let result := ok ()
--       match result with
--         | .done s => some (s.data.regs.X3, s.pc)
--         | _ => none
--     else
--       none
--   | _ => none

-- -- TODO: Test nonmemload with missing datamem


-- end Memory
