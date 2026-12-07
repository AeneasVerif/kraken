import Kraken.X64.Sail.SailX86.SailX86
import Kraken.X64.Sail.SailX86.Vector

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

def undefined_AccessType (_ : Unit) : SailM AccessType := do
  (internal_pick [AccessType_IFETCH, AccessType_RW])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 1 -/
def AccessType_of_num (arg_ : Nat) : AccessType :=
  match arg_ with
  | 0 => AccessType_IFETCH
  | _ => AccessType_RW

def num_of_AccessType (arg_ : AccessType) : Int :=
  match arg_ with
  | .AccessType_IFETCH => 0
  | .AccessType_RW => 1

def undefined_AccessDescriptor (_ : Unit) : SailM AccessDescriptor := do
  (pure { acctype := ← (undefined_AccessType ())
          atomicop := ← (undefined_bool ())
          read := ← (undefined_bool ())
          write := ← (undefined_bool ()) })

def base_AccessDescriptor (acctype : AccessType) : AccessDescriptor :=
  { acctype := acctype
    atomicop := false
    read := false
    write := false }

def create_iFetchAccessDescriptor (_ : Unit) : AccessDescriptor :=
  let accdesc := (base_AccessDescriptor AccessType_IFETCH)
  { accdesc with read := true }

def create_readAccessDescriptor (_ : Unit) : AccessDescriptor :=
  let accdesc := (base_AccessDescriptor AccessType_RW)
  { accdesc with read := true }

def create_writeAccessDescriptor (_ : Unit) : AccessDescriptor :=
  let accdesc := (base_AccessDescriptor AccessType_RW)
  { accdesc with write := true }

def create_atomicReadAccessDescriptor (_ : Unit) : AccessDescriptor :=
  let accdesc := (create_readAccessDescriptor ())
  { accdesc with atomicop := true }

def create_atomicWriteAccessDescriptor (_ : Unit) : AccessDescriptor :=
  let accdesc := (create_writeAccessDescriptor ())
  { accdesc with atomicop := true }

/-- Type quantifiers: N : Nat, N > 0 -/
def read_memory (N : Nat) (addr : (BitVec 64)) (accdesc : AccessDescriptor) : SailM (BitVec (8 * N)) := do
  let req : (Mem_request N 0 64 Unit AccessDescriptor) :=
    { access_kind := accdesc
      address := (Sail.BitVec.truncate addr 64)
      address_space := ()
      size := N
      num_tag := 0 }
  match (← (sail_mem_read req)) with
  | .Ok (bytes, _) => (pure (from_bytes_le (n := N) bytes))
  | .Err _e => throw Error.Exit

/-- Type quantifiers: N : Nat, N > 0 -/
def write_memory (N : Nat) (addr : (BitVec 64)) (value : (BitVec (8 * N))) (accdesc : AccessDescriptor) : SailM Unit := do
  let req : (Mem_request N 0 64 Unit AccessDescriptor) :=
    { access_kind := accdesc
      address := (Sail.BitVec.truncate addr 64)
      address_space := ()
      size := N
      num_tag := 0 }
  match (← (sail_mem_write req (to_bytes_le (n := N) value) #v[])) with
  | .Ok _ => (pure ())
  | .Err _ => throw Error.Exit

def undefined_Barrier (_ : Unit) : SailM Barrier := do
  (internal_pick [Barrier_SFENCE, Barrier_LFENCE, Barrier_MFENCE])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 2 -/
def Barrier_of_num (arg_ : Nat) : Barrier :=
  match arg_ with
  | 0 => Barrier_SFENCE
  | 1 => Barrier_LFENCE
  | _ => Barrier_MFENCE

def num_of_Barrier (arg_ : Barrier) : Int :=
  match arg_ with
  | .Barrier_SFENCE => 0
  | .Barrier_LFENCE => 1
  | .Barrier_MFENCE => 2

