import Kraken.X64.Sail.Run

/-!
# Where Kraken and the Sail model differ

Each test runs one instruction in both semantics from the same registers and memory, with every
flag clear, and pins a difference between them. These are the cases that the hypotheses of the
theorems in this directory leave out.
-/

open SailX86 (Register)
open SailX86.Functions

namespace Kraken.X64.Sail.Counterexamples

/-- The registers and memory an instruction starts from; anything not listed is zero or unmapped. -/
structure Init where
  regs : List (Reg64 × BitVec 64) := []
  mem : List (BitVec 64 × UInt8) := []

/-- What a test observes of a final state. -/
structure Outcome where
  reg : Reg64 → BitVec 64
  cf : Bool
  af : Bool
  byte : Nat → Option (BitVec 8)

private def finish : Nat → Effects → Option MachineState
  | 0, _ => none
  | _, .done m => some m
  | n + 1, .require_read_access _ ok | n + 1, .require_write_access _ ok => finish n (ok ())
  | n + 1, @Effects.undefined _ _ ret => finish n (ret (NondetSupportingType.from_hash 0))
  | _, _ => none

/-- Kraken's outcome for `op`, or `none` when it fails. -/
def kraken {w : Width} (op : Operation w) (i : Init) : Option Outcome :=
  letI : AddressSize := ⟨.W64⟩
  letI : Labels := ⟨fun _ => none⟩
  let s : MachineData :=
    { regs := i.regs.foldl (fun rs (r, v) => rs.set64 r v) {}, dmem := .ofList i.mem }
  (finish 100 (step op ⟨0, 4⟩ s)).map fun m =>
    { reg := m.data.regs.get64, cf := m.data.status.cf, af := m.data.status.af
      byte := fun a => (m.data.dmem.get? (BitVec.ofNat 64 a)).map (·.toBitVec) }

/-- The model's outcome for `m`, or `none` when it fails. -/
def model (m : SailX86.SailM Unit) (i : Init) : Option Outcome :=
  let regs : Std.ExtDHashMap Register SailX86.RegisterType :=
    ((∅ : Std.ExtDHashMap Register SailX86.RegisterType).insert Register.rflags (0 : BitVec 64)).insert
      Register.rip (4 : BitVec 64)
  let σ : State :=
    [Reg64.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
      .r15].foldl (fun σ r => setGpr σ r ((i.regs.lookup r).getD 0))
      { regs, mem := .ofList (i.mem.map fun (a, b) => (a.toNat, b.toBitVec)), tags := (),
        cycleCount := 0, sailOutput := #[] }
  match run m σ with
  | .ok _ σ' =>
    let fl : BitVec 64 := (σ'.regs.get? Register.rflags).getD 0
    some { reg := fun r => (gpr? σ' r).getD 0, cf := fl[0], af := fl[4], byte := σ'.mem.get? }
  | .error _ _ => none

private def at_ (a : Int64) : AddrExpr := { base := none, idx := none, disp := .int64 a }

private def rax : SailX86.reg := .REG_NORMAL 0
private def rbx : SailX86.reg := .REG_NORMAL 3
private def rsp : SailX86.reg := .REG_NORMAL 4

/-! ## CF and AF of `add`, `sub` and `cmp`

x86 sets AF to the carry out of bit 3, or the borrow into it, and CF to the carry or borrow of the
whole result. The model writes the bit-3 carry or borrow to CF and never writes AF. -/

private def nibbleCarry : Init := { regs := [(.rax, 0x0f), (.rbx, 0x01)] }

-- `add al, bl` with `0x0f + 0x01`: Kraken clears CF and sets AF.
#guard (kraken (.add (.reg Reg.al) (.reg Reg.bl)) nibbleCarry).map (fun o => (o.cf, o.af)) ==
  some (false, true)
-- The model sets CF and leaves AF clear.
#guard (model (execute_ADD false 8 (.rm_REG rax) (.rmi_REG rbx)) nibbleCarry).map
  (fun o => (o.cf, o.af)) == some (true, false)

private def byteBorrow : Init := { regs := [(.rax, 0x00), (.rbx, 0x10)] }

-- `sub al, bl` with `0x00 - 0x10`: Kraken sets CF.
#guard (kraken (.sub (.reg Reg.al) (.reg Reg.bl)) byteBorrow).map (·.cf) == some true
-- The model leaves CF clear.
#guard (model (execute_SUB false 8 (.rm_REG rax) (.rmi_REG rbx)) byteBorrow).map (·.cf) ==
  some false

-- `cmp al, bl` with `0x00 - 0x10`: Kraken sets CF.
#guard (kraken (.cmp (.reg Reg.al) (.reg Reg.bl)) byteBorrow).map (·.cf) == some true
-- The model leaves CF clear.
#guard (model (execute_CMP 8 (.rm_REG rax) (.rmi_REG rbx)) byteBorrow).map (·.cf) == some false

/-! ## Operands that x86 cannot encode

Kraken's syntax allows them and the model rejects them. -/

private def twoWords : Init :=
  { mem := (List.range 16).map fun i => (0x1000 + BitVec.ofNat 64 i, UInt8.ofNat i) }

-- Two memory operands: Kraken runs `add [0x1000], [0x1008]`.
#guard (kraken (w := .W64) (.add (.mem (at_ 0x1000)) (.mem (at_ 0x1008))) twoWords).isSome
-- The model rejects it.
#guard (model (execute_ADD false 64 (.rm_MEM 0x1000) (.rmi_MEM 0x1008)) twoWords).isNone

-- A 64-bit immediate: Kraken runs `add rax, 5` whatever the encoding of `5`.
#guard (kraken (.add (.reg Reg.rax) (.imm (.int64 5))) {}).isSome
-- The model rejects `ADD` with a 64-bit immediate.
#guard (model (execute_ADD false 64 (.rm_REG rax) (.rmi_IMM (.IMM64 5))) {}).isNone

-- A 64-bit immediate moved to memory: Kraken runs `mov qword [0x1000], 5`.
#guard (kraken (w := .W64) (.mov (.mem (at_ 0x1000)) (.imm (.int64 5))) twoWords).isSome
-- The model rejects it.
#guard (model (execute_MOV 64 (.rm_MEM 0x1000) (.rmi_IMM (.IMM64 5))) twoWords).isNone

-- An 8-bit two-operand `imul`: Kraken runs `imul al, bl`.
#guard (kraken (.imul none (.reg Reg.al) (.reg Reg.bl)) {}).isSome
-- The model rejects it.
#guard (model (execute_IMUL 8 0 (.rm_REG rbx)) {}).isNone

private def stack : Init :=
  { regs := [(.rsp, 0x8000), (.rbx, 0x1122334455667788)]
    mem := (List.range 32).map fun i => (0x7ff0 + BitVec.ofNat 64 i, UInt8.ofNat i) }

-- A 32-bit `push`: Kraken runs `push ebx`.
#guard (kraken (.push (.reg Reg.ebx)) stack).isSome
-- The model rejects it.
#guard (model (execute_PUSH 32 (.rmi_REG rbx)) stack).isNone

/-! ## Memory accesses -/

private def topOfMemory : Init :=
  { regs := [(.rbx, 0xbbaa)], mem := [(0xffffffffffffffff, 0), (0, 0)] }

-- A 16-bit store at `2^64 - 1`: Kraken wraps around and writes the high byte at address 0.
#guard (kraken (.mov (.mem (at_ (-1))) (.reg Reg.bx)) topOfMemory).bind (·.byte 0) == some 0xbb
-- The model writes it at address `2^64`.
#guard (model (execute_MOV 16 (.rm_MEM 0xffffffffffffffff) (.rmi_REG rbx)) topOfMemory).bind
  (·.byte (2 ^ 64)) == some 0xbb

-- A store to unmapped memory: Kraken's `mov [0x2000], bl` fails.
#guard (kraken (.mov (.mem (at_ 0x2000)) (.reg Reg.bl)) {}).isNone
-- The model's succeeds and maps the byte.
#guard (model (execute_MOV 8 (.rm_MEM 0x2000) (.rmi_REG rbx)) {}).bind (·.byte 0x2000) == some 0

private def noStack : Init := { regs := [(.rsp, 0x8000)] }

-- A `push` onto an unmapped stack: Kraken's fails.
#guard (kraken (.push (.reg Reg.rbx)) noStack).isNone
-- The model's succeeds.
#guard (model (execute_PUSH 64 (.rmi_REG rbx)) noStack).isSome

-- A `call` with an unmapped stack: Kraken's fails.
#guard (kraken (w := .W64) (.call (.rel (.int64 0x10))) noStack).isNone
-- The model's succeeds.
#guard (model (execute_CALL 0x10) noStack).isSome

-- A `pop` into unmapped memory: Kraken's `pop qword [0x2000]` fails.
#guard (kraken (w := .W64) (.pop (.mem (at_ 0x2000))) stack).isNone
-- The model's succeeds.
#guard (model (execute_POP 64 (.rm_MEM 0x2000)) stack).isSome

/-! ## `push` and `pop` -/

-- A 16-bit `push`: Kraken's `push bx` moves the stack pointer by 2.
#guard (kraken (.push (.reg Reg.bx)) stack).map (·.reg .rsp) == some 0x7ffe
-- The model moves it by 8.
#guard (model (execute_PUSH 16 (.rmi_REG rbx)) stack).map (·.reg .rsp) == some 0x7ff8

-- A 16-bit `pop`: Kraken runs `pop bx`.
#guard (kraken (.pop (.reg Reg.bx)) stack).isSome
-- The model has no 16-bit `pop`.
#guard (model (execute_POP 16 (.rm_REG rbx)) stack).isNone

private def stackTop : Init :=
  { regs := [(.rsp, 0x7ff8)], mem := (bytes 0x0000000000001000).mapIdx fun i b => (0x7ff8 + BitVec.ofNat 64 i, b) }
where bytes (v : UInt64) : List UInt8 := v.toBytes

-- `pop rsp`: Kraken leaves the popped value in `rsp`.
#guard (kraken (.pop (.reg Reg.rsp)) stackTop).map (·.reg .rsp) == some 0x1000
-- The model leaves the popped value plus 8.
#guard (model (execute_POP 64 (.rm_REG rsp)) stackTop).map (·.reg .rsp) == some 0x1008

end Kraken.X64.Sail.Counterexamples
