import Kraken.X64.Sail.SailX86.SailX86
import Kraken.X64.Sail.SailX86.Prelude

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

def GPRs : (Vector (RegisterRef (BitVec 64)) 16) :=
  #v[(.Reg rax), (.Reg rcx), (.Reg rdx), (.Reg rbx), (.Reg rsp), (.Reg rbp), (.Reg rsi), (.Reg rdi), (.Reg r8), (.Reg r9), (.Reg r10), (.Reg r11), (.Reg r12), (.Reg r13), (.Reg r14), (.Reg r15)]

def undefined_rflags_type (_ : Unit) : SailM (BitVec 64) := do
  (undefined_bitvector 64)

def Mk_rflags_type (v : (BitVec 64)) : (BitVec 64) :=
  v

def _get_rflags_type_bits (v : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.extractLsb v (64 -i 1) 0)

def _update_rflags_type_bits (v : (BitVec 64)) (x : (BitVec 64)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v (64 -i 1) 0 x)

def _update_REX_bits (v : (BitVec 8)) (x : (BitVec 8)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v (8 -i 1) 0 x)

def _update_SIBByte_bits (v : (BitVec 8)) (x : (BitVec 8)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v (8 -i 1) 0 x)

def _update_modRMByte_bits (v : (BitVec 8)) (x : (BitVec 8)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v (8 -i 1) 0 x)

def _set_rflags_type_bits (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 64)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflags_type_bits r v)

def _get_REX_bits (v : (BitVec 8)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v (8 -i 1) 0)

def _get_SIBByte_bits (v : (BitVec 8)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v (8 -i 1) 0)

def _get_modRMByte_bits (v : (BitVec 8)) : (BitVec 8) :=
  (Sail.BitVec.extractLsb v (8 -i 1) 0)

def _set_REX_bits (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_REX_bits r v)

def _set_SIBByte_bits (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_SIBByte_bits r v)

def _set_modRMByte_bits (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 8)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_modRMByte_bits r v)

def _get_rflags_type_AF (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 4 4)

def _update_rflags_type_AF (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 4 4 x)

def _set_rflags_type_AF (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflags_type_AF r v)

def _get_rflags_type_CF (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _update_rflags_type_CF (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 0 0 x)

def _set_rflags_type_CF (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflags_type_CF r v)

def _get_rflags_type_OF (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 11 11)

def _update_rflags_type_OF (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 11 11 x)

def _set_rflags_type_OF (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflags_type_OF r v)

def _get_rflags_type_PF (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)

def _update_rflags_type_PF (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 2 2 x)

def _set_rflags_type_PF (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflags_type_PF r v)

def _get_rflags_type_SF (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 7 7)

def _update_rflags_type_SF (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 7 7 x)

def _set_rflags_type_SF (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflags_type_SF r v)

def _get_rflags_type_ZF (v : (BitVec 64)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 6 6)

def _update_rflags_type_ZF (v : (BitVec 64)) (x : (BitVec 1)) : (BitVec 64) :=
  (Sail.BitVec.updateSubrange v 6 6 x)

def _set_rflags_type_ZF (r_ref : (RegisterRef (BitVec 64))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_rflags_type_ZF r v)

/-- Type quantifiers: operand_size : Nat, List.elem operand_size [8, 16, 32, 64] -/
def read_GPR (operand_size : Nat) (reg : reg) : SailM (BitVec operand_size) := do
  match reg with
  | .REG_NORMAL i =>
    (do
      let reg ← do (reg_deref (GetElem?.getElem! GPRs i))
      (pure (Sail.BitVec.extractLsb reg (operand_size -i 1) 0)))
  | .REG_HIGH_BYTE i =>
    (do
      (assert (operand_size == 8) "Register is high byte enabled but operand size is not 8 bits")
      let reg ← do (reg_deref (GetElem?.getElem! GPRs i))
      (pure (Sail.BitVec.extractLsb reg 15 8)))

/-- Type quantifiers: operand_size : Nat, List.elem operand_size [8, 16, 32, 64] -/
def write_GPR (operand_size : Nat) (reg : reg) (value : (BitVec operand_size)) : SailM Unit := do
  match reg with
  | .REG_NORMAL i =>
    (do
      if ((operand_size == 32) : Bool)
      then
        (do
          writeRegRef (GetElem?.getElem! GPRs i) (Sail.BitVec.updateSubrange
            (← (reg_deref (GetElem?.getElem! GPRs i))) 63 32 0x00000000#32)
          writeRegRef (GetElem?.getElem! GPRs i) (Sail.BitVec.updateSubrange
            (← (reg_deref (GetElem?.getElem! GPRs i))) 31 0 value))
      else
        writeRegRef (GetElem?.getElem! GPRs i) (Sail.BitVec.updateSubrange
          (← (reg_deref (GetElem?.getElem! GPRs i))) (operand_size -i 1) 0 value))
  | .REG_HIGH_BYTE i =>
    (do
      (assert (operand_size == 8) "Register is high byte enabled but operand size is not 8 bits")
      writeRegRef (GetElem?.getElem! GPRs i) (Sail.BitVec.updateSubrange
        (← (reg_deref (GetElem?.getElem! GPRs i))) 15 8 value))

/-- Type quantifiers: operand_size : Nat, operand_size > 0 -/
def update_sign_flag {operand_size : _} (result : (BitVec operand_size)) : SailM Unit := do
  writeReg rflags (Sail.BitVec.updateSubrange (← readReg rflags) 7 7
    (BitVec.join1 [(BitVec.access result (operand_size -i 1))]))

def update_overflow_flag_add_inner (first_msb : (BitVec 1)) (second_msb : (BitVec 1)) (result_msb : (BitVec 1)) : SailM Unit := do
  writeReg rflags (Sail.BitVec.updateSubrange (← readReg rflags) 11 11
    (if (((first_msb == second_msb) && (! (result_msb == first_msb))) : Bool)
    then 1#1
    else 0#1))

/-- Type quantifiers: size : Nat, size > 0 -/
def update_overflow_flag_sub {size : _} (first : (BitVec size)) (second : (BitVec size)) (result : (BitVec size)) : SailM Unit := do
  (update_overflow_flag_add_inner (BitVec.access first (size -i 1))
    (flip_bit (BitVec.access second (size -i 1))) (BitVec.access result (size -i 1)))

/-- Type quantifiers: size : Nat, size > 0 -/
def update_overflow_flag_add {size : _} (first : (BitVec size)) (second : (BitVec size)) (result : (BitVec size)) : SailM Unit := do
  (update_overflow_flag_add_inner (BitVec.access first (size -i 1))
    (BitVec.access second (size -i 1)) (BitVec.access result (size -i 1)))

/-- Type quantifiers: k_m : Nat, k_m > 0 -/
def update_carry_flag_sub (first : (BitVec k_m)) (second : (BitVec k_m)) : SailM Unit := do
  writeReg rflags (Sail.BitVec.updateSubrange (← readReg rflags) 0 0
    (if (((BitVec.toNatInt first) <b (BitVec.toNatInt second)) : Bool)
    then 1#1
    else 0#1))

/-- Type quantifiers: size : Nat, size > 0 -/
def update_carry_flag_add {size : _} (first : (BitVec size)) (second : (BitVec size)) : SailM Unit := do
  writeReg rflags (Sail.BitVec.updateSubrange (← readReg rflags) 0 0
    (if ((((BitVec.toNatInt first) +i (BitVec.toNatInt second)) >b ((2 ^i size) -i 1)) : Bool)
    then 1#1
    else 0#1))

/-- Type quantifiers: k_m : Nat, k_m ≥ 4 -/
def update_aux_carry_flag_sub (first : (BitVec k_m)) (second : (BitVec k_m)) : SailM Unit := do
  (update_carry_flag_sub (Sail.BitVec.extractLsb first 3 0) (Sail.BitVec.extractLsb second 3 0))

/-- Type quantifiers: k_m : Nat, k_m ≥ 4 -/
def update_aux_carry_flag_add (first : (BitVec k_m)) (second : (BitVec k_m)) : SailM Unit := do
  (update_carry_flag_add (size := ((3 -i 0) +i 1)) (Sail.BitVec.extractLsb first 3 0)
    (Sail.BitVec.extractLsb second 3 0))

/-- Type quantifiers: operand_size : Nat, operand_size ≥ 8 -/
def update_zero_flag {operand_size : _} (result : (BitVec operand_size)) : SailM Unit := do
  writeReg rflags (Sail.BitVec.updateSubrange (← readReg rflags) 6 6
    (if ((result == (Sail.BitVec.zeroExtend 0x0#4 operand_size)) : Bool)
    then 1#1
    else 0#1))

/-- Type quantifiers: k_m : Nat, k_m ≥ 8 -/
def update_parity_flag (result : (BitVec k_m)) : SailM Unit := do
  let even_parity := 1#1
  let even_parity ← (( do
    let loop_i_lower := 0
    let loop_i_upper := 7
    let mut loop_vars := even_parity
    for i in [loop_i_lower:loop_i_upper:1]i do
      let even_parity := loop_vars
      loop_vars :=
        if (((BitVec.access result i) == 1#1) : Bool)
        then (flip_bit even_parity)
        else even_parity
    (pure loop_vars) ) : SailM (BitVec 1) )
  writeReg rflags (Sail.BitVec.updateSubrange (← readReg rflags) 2 2 (BitVec.join1 [even_parity]))

/-- Type quantifiers: k_m : Nat, k_m ≥ 8 -/
def update_rflags_sub (first : (BitVec k_m)) (second : (BitVec k_m)) (result : (BitVec k_m)) : SailM Unit := do
  (update_sign_flag (operand_size := (Sail.BitVec.length second)) result)
  (update_overflow_flag_sub (size := (Sail.BitVec.length second)) first second result)
  (update_carry_flag_sub first second)
  (update_zero_flag (operand_size := (Sail.BitVec.length second)) result)
  (update_aux_carry_flag_sub first second)
  (update_parity_flag result)

/-- Type quantifiers: k_m : Nat, k_m ≥ 8 -/
def update_rflags_add (first : (BitVec k_m)) (second : (BitVec k_m)) (result : (BitVec k_m)) : SailM Unit := do
  (update_sign_flag (operand_size := (Sail.BitVec.length second)) result)
  (update_overflow_flag_add (size := (Sail.BitVec.length second)) first second result)
  (update_carry_flag_add (size := (Sail.BitVec.length second)) first second)
  (update_zero_flag (operand_size := (Sail.BitVec.length second)) result)
  (update_aux_carry_flag_add first second)
  (update_parity_flag result)

