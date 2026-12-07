import Sail

set_option autoImplicit true
set_option relaxedAutoImplicit true
open PreSail

set_option maxHeartbeats 1_000_000_000
set_option maxRecDepth 1_000_000
set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true

open Sail
open Sail.ArchSem

namespace SailX86

abbrev bit := (BitVec 1)

abbrev bits k_n := (BitVec k_n)

/-- Type quantifiers: k_a : Type -/
inductive option (k_a : Type) where
  | Some (_ : k_a)
  | None (_ : Unit)
  deriving Inhabited, BEq, Repr
  open option

abbrev reg_index := Nat

inductive reg where
  | REG_HIGH_BYTE (_ : Nat)
  | REG_NORMAL (_ : reg_index)
  deriving Inhabited, BEq, Repr
  open reg

abbrev rflags_type := (BitVec 64)

inductive AccessType where | AccessType_IFETCH | AccessType_RW
  deriving BEq, Inhabited, Repr
  open AccessType

structure AccessDescriptor where
  acctype : AccessType
  atomicop : Bool
  read : Bool
  write : Bool
  deriving BEq, Inhabited, Repr

inductive Barrier where | Barrier_SFENCE | Barrier_LFENCE | Barrier_MFENCE
  deriving BEq, Inhabited, Repr
  open Barrier

abbrev mem_addr := (BitVec 64)

abbrev imm8 := (BitVec 8)

abbrev imm16 := (BitVec 16)

abbrev imm32 := (BitVec 32)

abbrev imm64 := (BitVec 64)

inductive imm where
  | IMM8 (_ : imm8)
  | IMM16 (_ : imm16)
  | IMM32 (_ : imm32)
  | IMM64 (_ : imm64)
  deriving Inhabited, BEq, Repr
  open imm

inductive rm_operand where
  | rm_REG (_ : reg)
  | rm_MEM (_ : mem_addr)
  deriving Inhabited, BEq, Repr
  open rm_operand

inductive rmi_operand where
  | rmi_IMM (_ : imm)
  | rmi_REG (_ : reg)
  | rmi_MEM (_ : mem_addr)
  deriving Inhabited, BEq, Repr
  open rmi_operand

abbrev operand_size := Int

inductive ast where
  | MOV (_ : (operand_size × rm_operand × rmi_operand))
  | XOR (_ : (Bool × operand_size × rm_operand × rmi_operand))
  | SFENCE (_ : Unit)
  | LFENCE (_ : Unit)
  | MFENCE (_ : Unit)
  | CMP (_ : (operand_size × rm_operand × rmi_operand))
  | CMPXCHG (_ : (Bool × operand_size × rm_operand × reg))
  | XCHG (_ : (operand_size × rm_operand × reg))
  | PUSH (_ : (operand_size × rmi_operand))
  | POP (_ : (operand_size × rm_operand))
  | ADD (_ : (Bool × operand_size × rm_operand × rmi_operand))
  | SUB (_ : (Bool × operand_size × rm_operand × rmi_operand))
  | IMUL (_ : (operand_size × reg_index × rm_operand))
  | CALL (_ : imm32)
  | LEAVE (_ : Int)
  | RET (_ : Unit)
  | JMP (_ : imm8)
  | JNS (_ : imm8)
  | JNE (_ : imm8)
  deriving Inhabited, BEq, Repr
  open ast

abbrev REX := (BitVec 8)

abbrev modRMByte := (BitVec 8)

abbrev SIBByte := (BitVec 8)

structure decodedPrefixes where
  lock : Bool
  op_size_override : Bool
  mandatory_prefix_66H : Bool
  REX : REX
  deriving BEq, Inhabited, Repr

inductive addressingMethod where | addressingMethod_E | addressingMethod_G
  deriving BEq, Inhabited, Repr
  open addressingMethod

inductive Register : Type where
  | rflags
  | r15
  | r14
  | r13
  | r12
  | r11
  | r10
  | r9
  | r8
  | rdi
  | rsi
  | rbp
  | rsp
  | rbx
  | rdx
  | rcx
  | rax
  | rip
  deriving DecidableEq, Hashable, Repr
open Register

abbrev RegisterType : Register → Type
  | .rflags => (BitVec 64)
  | .r15 => (BitVec 64)
  | .r14 => (BitVec 64)
  | .r13 => (BitVec 64)
  | .r12 => (BitVec 64)
  | .r11 => (BitVec 64)
  | .r10 => (BitVec 64)
  | .r9 => (BitVec 64)
  | .r8 => (BitVec 64)
  | .rdi => (BitVec 64)
  | .rsi => (BitVec 64)
  | .rbp => (BitVec 64)
  | .rsp => (BitVec 64)
  | .rbx => (BitVec 64)
  | .rdx => (BitVec 64)
  | .rcx => (BitVec 64)
  | .rax => (BitVec 64)
  | .rip => (BitVec 64)

def mem_acc_is_explicit (acc : AccessDescriptor) : Bool :=
  (BEq.beq acc.acctype AccessType_RW)

def mem_acc_is_ifetch (acc : AccessDescriptor) : Bool :=
  (BEq.beq acc.acctype AccessType_IFETCH)

def mem_acc_is_ttw (acc : AccessDescriptor) : Bool :=
  false

def mem_acc_is_relaxed (acc : AccessDescriptor) : Bool :=
  true

def mem_acc_is_rel_acq_rcpc (acc : AccessDescriptor) : Bool :=
  false

def mem_acc_is_rel_acq_rcsc (acc : AccessDescriptor) : Bool :=
  false

def mem_acc_is_standalone (acc : AccessDescriptor) : Bool :=
  ((BEq.beq acc.acctype AccessType_RW) && (! acc.atomicop))

def mem_acc_is_exclusive (acc : AccessDescriptor) : Bool :=
  false

def mem_acc_is_atomic_rmw (acc : AccessDescriptor) : Bool :=
  ((BEq.beq acc.acctype AccessType_RW) && acc.atomicop)

@[reducible]
instance : Arch where
  addr_size := 64
  addr_space := Unit
  CHERI := false
  cap_size_log := 0
  register := Register
  register_type := RegisterType
  mem_acc := AccessDescriptor
  mem_acc_is_explicit := mem_acc_is_explicit
  mem_acc_is_ifetch := mem_acc_is_ifetch
  mem_acc_is_ttw := mem_acc_is_ttw
  mem_acc_is_relaxed := mem_acc_is_relaxed
  mem_acc_is_rel_acq_rcpc := mem_acc_is_rel_acq_rcpc
  mem_acc_is_rel_acq_rcsc := mem_acc_is_rel_acq_rcsc
  mem_acc_is_standalone := mem_acc_is_standalone
  mem_acc_is_exclusive := mem_acc_is_exclusive
  mem_acc_is_atomic_rmw := mem_acc_is_atomic_rmw
  trans_start := Unit
  trans_end := Unit
  abort := Unit
  barrier := Barrier
  cache_op := Unit
  tlbi := Unit
  exn := Unit
  sys_reg_id := Unit

abbrev exception := Unit

abbrev SailM := PreSailM exception
abbrev SailME := PreSailME exception



instance : Inhabited (RegisterRef (BitVec 64)) where
  default := .Reg rip