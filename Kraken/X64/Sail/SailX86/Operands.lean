import Kraken.X64.Sail.SailX86.Registers
import Kraken.X64.Sail.SailX86.Interface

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

/-- Type quantifiers: operand_size : Nat, List.elem operand_size [8, 16, 32, 64] -/
def read_imm (operand_size : Nat) (imm : imm) : SailM (BitVec operand_size) := do
  match imm with
  | .IMM8 value => (pure (Sail.BitVec.signExtend value operand_size))
  | .IMM16 value =>
    (do
      (assert (operand_size == 16) "Immediate value size is 16 bits, but operand size is not.")
      (pure value))
  | .IMM32 value =>
    (do
      (assert (operand_size ≥b 32) "Immediate value size is 32 bits, but operand size is not 32 or 64 bits.")
      (pure (Sail.BitVec.signExtend value operand_size)))
  | .IMM64 value =>
    (do
      (assert (operand_size == 64) "Immediate value size is 64 bits, but operand size is not.")
      (pure value))

/-- Type quantifiers: k_ex10101_ : Bool, operand_size : Nat, List.elem operand_size [8, 16, 32, 64] -/
def read_rm_operand_with_lock (lock : Bool) (operand_size : Nat) (operand : rm_operand) : SailM (BitVec operand_size) := do
  match operand with
  | .rm_REG reg => (read_GPR operand_size reg)
  | .rm_MEM mem_addr =>
    (do
      let acc_desc :=
        if (lock : Bool)
        then (create_atomicReadAccessDescriptor ())
        else (create_readAccessDescriptor ())
      let operand_size_bytes := (Int.tdiv operand_size 8)
      (assert (operand_size == (operand_size_bytes *i 8)) "operands.sail:63.57-63.58")
      (read_memory operand_size_bytes mem_addr acc_desc))

/-- Type quantifiers: operand_size : Nat, List.elem operand_size [8, 16, 32, 64] -/
def read_rm_operand_without_lock (operand_size : Nat) (operand : rm_operand) : SailM (BitVec operand_size) := do
  (read_rm_operand_with_lock false operand_size operand)

/-- Type quantifiers: k_ex10102_ : Bool, operand_size : Nat, List.elem operand_size [8, 16, 32, 64] -/
def read_rmi_operand_with_lock (lock : Bool) (operand_size : Nat) (operand : rmi_operand) : SailM (BitVec operand_size) := do
  match operand with
  | .rmi_IMM imm => (read_imm operand_size imm)
  | .rmi_REG reg => (read_GPR operand_size reg)
  | .rmi_MEM mem_addr =>
    (do
      let acc_desc :=
        if (lock : Bool)
        then (create_atomicReadAccessDescriptor ())
        else (create_readAccessDescriptor ())
      let operand_size_bytes := (Int.tdiv operand_size 8)
      (assert (operand_size == (operand_size_bytes *i 8)) "operands.sail:83.57-83.58")
      (read_memory operand_size_bytes mem_addr acc_desc))

/-- Type quantifiers: operand_size : Nat, List.elem operand_size [8, 16, 32, 64] -/
def read_rmi_operand_without_lock (operand_size : Nat) (operand : rmi_operand) : SailM (BitVec operand_size) := do
  (read_rmi_operand_with_lock false operand_size operand)

/-- Type quantifiers: k_ex10103_ : Bool, operand_size : Nat, List.elem operand_size [8, 16, 32, 64] -/
def write_rm_operand_with_lock (lock : Bool) (operand_size : Nat) (operand : rm_operand) (value : (BitVec operand_size)) : SailM Unit := do
  match operand with
  | .rm_REG reg => (write_GPR operand_size reg value)
  | .rm_MEM mem_addr =>
    (do
      let acc_desc :=
        if (lock : Bool)
        then (create_atomicWriteAccessDescriptor ())
        else (create_writeAccessDescriptor ())
      let operand_size_bytes := (Int.tdiv operand_size 8)
      (assert (operand_size == (operand_size_bytes *i 8)) "operands.sail:110.57-110.58")
      (write_memory operand_size_bytes mem_addr value acc_desc))

/-- Type quantifiers: operand_size : Nat, List.elem operand_size [8, 16, 32, 64] -/
def write_rm_operand_without_lock (operand_size : Nat) (operand : rm_operand) (value : (BitVec operand_size)) : SailM Unit := do
  (write_rm_operand_with_lock false operand_size operand value)

