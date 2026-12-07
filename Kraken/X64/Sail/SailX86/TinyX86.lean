import Kraken.X64.Sail.SailX86.Prelude
import Kraken.X64.Sail.SailX86.Registers
import Kraken.X64.Sail.SailX86.Operands
import Kraken.X64.Sail.SailX86.Decode

set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option maxHeartbeats 1_000_000_000
set_option maxRecDepth 1_000_000
set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true

open Sail
open Sail.ArchSem

namespace SailX86

open ArchSem

namespace Functions

open rmi_operand
open rm_operand
open reg
open option
open imm
open ast
open addressingMethod
open Register
open Barrier
open AccessType

def fail_if_two_mem_operands (dest : rm_operand) (src : rmi_operand) (operation : String) : SailM Unit := do
  let error_message :=
    (HAppend.hAppend operation " operation cannot occur between 2 memory locations")
  match (dest, src) with
  | (.rm_MEM _, .rmi_MEM _) => (fail error_message)
  | (_, _) => (pure ())

/-- Type quantifiers: operand_size : Nat, k_ex10133_ : Bool, List.elem operand_size [8, 16, 32, 64] -/
def execute_ADD (lock : Bool) (operand_size : Nat) (dest : rm_operand) (src : rmi_operand) : SailM Unit := do
  (fail_if_two_mem_operands dest src "ADD")
  match src with
  | .rmi_IMM (.IMM64 _) => (fail "For operation ADD, src = imm64 is not a valid operand")
  | _ => (pure ())
  match dest with
  | .rm_REG g__5 =>
    (do
      if (lock : Bool)
      then
        (fail
          "Exception #UD — Invalid Opcode (Undefined Opcode): LOCK prefix cannot be applied to dest = reg")
      else (pure ()))
  | _ => (pure ())
  let dest_val ← do (read_rm_operand_with_lock lock operand_size dest)
  let src_val ← do (read_rmi_operand_with_lock false operand_size src)
  let result := (dest_val + src_val)
  (write_rm_operand_with_lock lock operand_size dest result)
  (update_rflags_add dest_val src_val result)

def execute_CALL (rel32 : (BitVec 32)) : SailM Unit := do
  let displacement := (Sail.BitVec.signExtend rel32 64)
  writeReg rsp ((← readReg rsp) - (Sail.BitVec.zeroExtend 0x8#4 64))
  (write_rm_operand_without_lock 64 (rm_MEM (← readReg rsp)) (← readReg rip))
  writeReg rip ((← readReg rip) + displacement)

/-- Type quantifiers: operand_size : Nat, List.elem operand_size [8, 16, 32, 64] -/
def execute_CMP (operand_size : Nat) (first : rm_operand) (second : rmi_operand) : SailM Unit := do
  (fail_if_two_mem_operands first second "CMP")
  match second with
  | .rmi_IMM (.IMM64 _) => (fail "For operation CMP, second = imm64 is not a valid operand")
  | _ => (pure ())
  let first_val ← do (read_rm_operand_without_lock operand_size first)
  let second_val ← do (read_rmi_operand_without_lock operand_size second)
  let result := (first_val - second_val)
  (update_rflags_sub first_val second_val result)

/-- Type quantifiers: operand_size : Nat, k_ex10136_ : Bool, List.elem operand_size [8, 16, 32, 64] -/
def execute_CMPXCHG (lock : Bool) (operand_size : Nat) (dest : rm_operand) (src : reg) : SailM Unit := do
  match dest with
  | .rm_REG g__1 =>
    (do
      if (lock : Bool)
      then
        (fail
          "Exception #UD — Invalid Opcode (Undefined Opcode): 
            LOCK prefix cannot be applied to dest = reg")
      else (pure ()))
  | _ => (pure ())
  let rax_portion ← do (pure (Sail.BitVec.extractLsb (← readReg rax) (operand_size -i 1) 0))
  let dest_contents ← do (read_rm_operand_with_lock lock operand_size dest)
  if (((BitVec.toNatInt rax_portion) == (BitVec.toNatInt dest_contents)) : Bool)
  then
    (do
      writeReg rflags (Sail.BitVec.updateSubrange (← readReg rflags) 6 6 1#1)
      let src_contents ← do (read_GPR operand_size src)
      (write_rm_operand_with_lock lock operand_size dest src_contents))
  else
    (do
      writeReg rflags (Sail.BitVec.updateSubrange (← readReg rflags) 6 6 0#1)
      (write_GPR operand_size (REG_NORMAL 0) dest_contents))

/-- Type quantifiers: dest : Nat, operand_size : Nat, List.elem operand_size [8, 16, 32, 64], 0 ≤
  dest ∧ dest ≤ 15 -/
def execute_IMUL (operand_size : Nat) (dest : Nat) (src : rm_operand) : SailM Unit := do
  if ((operand_size == 8) : Bool)
  then (fail "8 bit operands are not valid for operation IMUL")
  else (pure ())
  let wrapped_dest := (REG_NORMAL dest)
  let dest_val ← do (read_GPR operand_size wrapped_dest)
  let src_val ← do (read_rm_operand_without_lock operand_size src)
  let result_int := ((BitVec.toInt dest_val) *i (BitVec.toInt src_val))
  let result_128 := (get_slice_int (operand_size *i 2) result_int 0)
  let result := (Sail.BitVec.extractLsb result_128 (operand_size -i 1) 0)
  (write_GPR operand_size wrapped_dest result)
  if (((Sail.BitVec.signExtend result (operand_size *i 2)) == result_128) : Bool)
  then
    (do
      writeReg rflags (Sail.BitVec.updateSubrange (← readReg rflags) 0 0 0#1)
      writeReg rflags (Sail.BitVec.updateSubrange (← readReg rflags) 11 11 0#1))
  else
    (do
      writeReg rflags (Sail.BitVec.updateSubrange (← readReg rflags) 0 0 1#1)
      writeReg rflags (Sail.BitVec.updateSubrange (← readReg rflags) 11 11 1#1))

def execute_JMP (rel8 : (BitVec 8)) : SailM Unit := do
  let displacement := (Sail.BitVec.signExtend rel8 64)
  writeReg rip ((← readReg rip) + displacement)

def execute_JNE (rel8 : (BitVec 8)) : SailM Unit := do
  if (((_get_rflags_type_ZF (← readReg rflags)) == 0#1) : Bool)
  then (execute_JMP rel8)
  else (pure ())

def execute_JNS (rel8 : (BitVec 8)) : SailM Unit := do
  if (((_get_rflags_type_SF (← readReg rflags)) == 0#1) : Bool)
  then (execute_JMP rel8)
  else (pure ())

/-- Type quantifiers: operand_size : Nat, List.elem operand_size [16, 64] -/
def execute_LEAVE (operand_size : Nat) : SailM Unit := do
  writeReg rsp (← readReg rbp)
  let popped_value ← do (read_rm_operand_without_lock operand_size (rm_MEM (← readReg rsp)))
  (write_GPR operand_size (REG_NORMAL 5) popped_value)
  writeReg rsp (BitVec.addInt (← readReg rsp) (Int.tdiv operand_size 8))

def execute_LFENCE (_ : Unit) : SailM Unit := do
  (sail_barrier Barrier_LFENCE)

def execute_MFENCE (_ : Unit) : SailM Unit := do
  (sail_barrier Barrier_MFENCE)

/-- Type quantifiers: operand_size : Nat, List.elem operand_size [8, 16, 32, 64] -/
def execute_MOV (operand_size : Nat) (dest : rm_operand) (src : rmi_operand) : SailM Unit := do
  (fail_if_two_mem_operands dest src "MOV")
  match (dest, src) with
  | (.rm_MEM _, .rmi_IMM (.IMM64 _)) =>
    (fail "MOV operation cannot be executed on dest = mem64 and src = imm64")
  | (_, _) => (pure ())
  let val_to_write ← do (read_rmi_operand_without_lock operand_size src)
  (write_rm_operand_without_lock operand_size dest val_to_write)

/-- Type quantifiers: operand_size : Nat, List.elem operand_size [8, 16, 32, 64] -/
def execute_POP (operand_size : Nat) (dest : rm_operand) : SailM Unit := do
  if (((operand_size == 8) || (operand_size == 32)) : Bool)
  then (fail "dest size for POP operation not supported")
  else (pure ())
  if ((operand_size == 16) : Bool)
  then (fail "dest size for POP operation not implemented in this model")
  else (pure ())
  let popped_val ← do (read_rm_operand_without_lock 64 (rm_MEM (← readReg rsp)))
  (write_rm_operand_without_lock 64 dest popped_val)
  writeReg rsp (BitVec.addInt (← readReg rsp) 8)

/-- Type quantifiers: operand_size : Nat, List.elem operand_size [8, 16, 32, 64] -/
def execute_PUSH (operand_size : Nat) (src : rmi_operand) : SailM Unit := do
  match src with
  | .rmi_IMM g__2 =>
    (do
      if ((operand_size == 64) : Bool)
      then (fail "Operand for PUSH operation not allowed")
      else (pure ()))
  | .rmi_REG g__3 =>
    (do
      if (((operand_size == 8) || (operand_size == 32)) : Bool)
      then (fail "Operand for PUSH operation not allowed")
      else (pure ()))
  | .rmi_MEM g__4 =>
    (do
      if (((operand_size == 8) || (operand_size == 32)) : Bool)
      then (fail "Operand for PUSH operation not allowed")
      else (pure ()))
  let src_val ← do
    (pure (Sail.BitVec.signExtend (← (read_rmi_operand_without_lock operand_size src)) 64))
  writeReg rsp ((← readReg rsp) - (Sail.BitVec.zeroExtend 0x8#4 64))
  let dest_address ← do (pure (rm_MEM (← readReg rsp)))
  (write_rm_operand_without_lock 64 dest_address src_val)

def execute_RET (_ : Unit) : SailM Unit := do
  writeReg rip (← (read_rm_operand_without_lock 64 (rm_MEM (← readReg rsp))))
  writeReg rsp (BitVec.addInt (← readReg rsp) 8)

def execute_SFENCE (_ : Unit) : SailM Unit := do
  (sail_barrier Barrier_SFENCE)

/-- Type quantifiers: operand_size : Nat, k_ex10143_ : Bool, List.elem operand_size [8, 16, 32, 64] -/
def execute_SUB (lock : Bool) (operand_size : Nat) (dest : rm_operand) (src : rmi_operand) : SailM Unit := do
  (fail_if_two_mem_operands dest src "SUB")
  match src with
  | .rmi_IMM (.IMM64 _) => (fail "For operation SUB, src = imm64 is not a valid operand")
  | _ => (pure ())
  match dest with
  | .rm_REG g__6 =>
    (do
      if (lock : Bool)
      then
        (fail
          "Exception #UD — Invalid Opcode (Undefined Opcode): LOCK prefix cannot be applied to dest = reg")
      else (pure ()))
  | _ => (pure ())
  let dest_val ← do (read_rm_operand_with_lock lock operand_size dest)
  let src_val ← do (read_rmi_operand_with_lock false operand_size src)
  let result := (dest_val - src_val)
  (write_rm_operand_with_lock lock operand_size dest result)
  (update_rflags_sub dest_val src_val result)

/-- Type quantifiers: operand_size : Nat, List.elem operand_size [8, 16, 32, 64] -/
def execute_XCHG (operand_size : Nat) (first : rm_operand) (second : reg) : SailM Unit := do
  let lock : Bool :=
    match first with
    | .rm_MEM _ => true
    | _ => false
  let first_contents ← do (read_rm_operand_with_lock lock operand_size first)
  let second_contents ← do (read_GPR operand_size second)
  (write_rm_operand_with_lock lock operand_size first second_contents)
  (write_GPR operand_size second first_contents)

/-- Type quantifiers: operand_size : Nat, k_ex10146_ : Bool, List.elem operand_size [8, 16, 32, 64] -/
def execute_XOR (lock : Bool) (operand_size : Nat) (dest : rm_operand) (src : rmi_operand) : SailM Unit := do
  (fail_if_two_mem_operands dest src "XOR")
  match src with
  | .rmi_IMM (.IMM64 _) => (fail "For operation XOR, src = imm64 is not a valid operand")
  | _ => (pure ())
  match dest with
  | .rm_REG g__0 =>
    (do
      if (lock : Bool)
      then
        (fail
          "Exception #UD — Invalid Opcode (Undefined Opcode): LOCK prefix cannot be applied to dest = reg")
      else (pure ()))
  | _ => (pure ())
  let dest_val ← do (read_rm_operand_with_lock lock operand_size dest)
  let src_val ← do (read_rmi_operand_with_lock false operand_size src)
  let result := (dest_val ^^^ src_val)
  (write_rm_operand_with_lock lock operand_size dest result)
  writeReg rflags (Sail.BitVec.updateSubrange (← readReg rflags) 11 11 0#1)
  writeReg rflags (Sail.BitVec.updateSubrange (← readReg rflags) 0 0 0#1)
  (update_sign_flag (operand_size := (Sail.BitVec.length src_val)) result)
  (update_zero_flag (operand_size := (Sail.BitVec.length src_val)) result)
  (update_parity_flag result)

def execute (merge_var : ast) : SailM Unit := do
  match merge_var with
  | .MOV (operand_size, dest, src) => (execute_MOV operand_size dest src)
  | .XOR (lock, operand_size, dest, src) => (execute_XOR lock operand_size dest src)
  | .SFENCE arg0 => (execute_SFENCE arg0)
  | .LFENCE arg0 => (execute_LFENCE arg0)
  | .MFENCE arg0 => (execute_MFENCE arg0)
  | .CMP (operand_size, first, second) => (execute_CMP operand_size first second)
  | .CMPXCHG (lock, operand_size, dest, src) => (execute_CMPXCHG lock operand_size dest src)
  | .XCHG (operand_size, first, second) => (execute_XCHG operand_size first second)
  | .PUSH (operand_size, src) => (execute_PUSH operand_size src)
  | .POP (operand_size, dest) => (execute_POP operand_size dest)
  | .ADD (lock, operand_size, dest, src) => (execute_ADD lock operand_size dest src)
  | .SUB (lock, operand_size, dest, src) => (execute_SUB lock operand_size dest src)
  | .IMUL (operand_size, dest, src) => (execute_IMUL operand_size dest src)
  | .CALL rel32 => (execute_CALL rel32)
  | .LEAVE operand_size => (execute_LEAVE operand_size)
  | .RET arg0 => (execute_RET arg0)
  | .JMP rel8 => (execute_JMP rel8)
  | .JNS rel8 => (execute_JNS rel8)
  | .JNE rel8 => (execute_JNE rel8)

def fetch_execute (_ : Unit) : SailM Unit := do
  let decoded ← do (decode (← readReg rip))
  match decoded with
  | .some (new_rip, instr) =>
    (do
      writeReg rip new_rip
      (execute instr))
  | none => (fail "Instruction is either not implemented in this model, reserved, or malformed.")

