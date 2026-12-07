import Kraken.X64.Sail.SailX86.Flow
import Kraken.X64.Sail.SailX86.Prelude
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

def undefined_REX (_ : Unit) : SailM (BitVec 8) := do
  (undefined_bitvector 8)

def Mk_REX (v : (BitVec 8)) : (BitVec 8) :=
  v

def _get_REX_B (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 0 0)

def _update_REX_B (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 0 0 x)

def _set_REX_B (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_REX_B r v)

def _get_REX_R (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 2 2)

def _update_REX_R (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 2 2 x)

def _set_REX_R (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_REX_R r v)

def _get_REX_W (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 3 3)

def _update_REX_W (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 3 3 x)

def _set_REX_W (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_REX_W r v)

def _get_REX_X (v : (BitVec 8)) : (BitVec 1) :=
  (Sail.BitVec.extractLsb v 1 1)

def _update_REX_X (v : (BitVec 8)) (x : (BitVec 1)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 1 1 x)

def _set_REX_X (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 1)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_REX_X r v)

def undefined_modRMByte (_ : Unit) : SailM (BitVec 8) := do
  (undefined_bitvector 8)

def Mk_modRMByte (v : (BitVec 8)) : (BitVec 8) :=
  v

def _get_modRMByte_Mod (v : (BitVec 8)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 7 6)

def _update_modRMByte_Mod (v : (BitVec 8)) (x : (BitVec 2)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 7 6 x)

def _set_modRMByte_Mod (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_modRMByte_Mod r v)

def _get_modRMByte_REG (v : (BitVec 8)) : (BitVec 3) :=
  (Sail.BitVec.extractLsb v 5 3)

def _update_modRMByte_REG (v : (BitVec 8)) (x : (BitVec 3)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 5 3 x)

def _set_modRMByte_REG (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 3)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_modRMByte_REG r v)

def _get_modRMByte_RM (v : (BitVec 8)) : (BitVec 3) :=
  (Sail.BitVec.extractLsb v 2 0)

def _update_modRMByte_RM (v : (BitVec 8)) (x : (BitVec 3)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 2 0 x)

def _set_modRMByte_RM (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 3)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_modRMByte_RM r v)

def undefined_SIBByte (_ : Unit) : SailM (BitVec 8) := do
  (undefined_bitvector 8)

def Mk_SIBByte (v : (BitVec 8)) : (BitVec 8) :=
  v

def _get_SIBByte_Base (v : (BitVec 8)) : (BitVec 3) :=
  (Sail.BitVec.extractLsb v 2 0)

def _update_SIBByte_Base (v : (BitVec 8)) (x : (BitVec 3)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 2 0 x)

def _set_SIBByte_Base (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 3)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_SIBByte_Base r v)

def _get_SIBByte_Index (v : (BitVec 8)) : (BitVec 3) :=
  (Sail.BitVec.extractLsb v 5 3)

def _update_SIBByte_Index (v : (BitVec 8)) (x : (BitVec 3)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 5 3 x)

def _set_SIBByte_Index (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 3)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_SIBByte_Index r v)

def _get_SIBByte_Scale (v : (BitVec 8)) : (BitVec 2) :=
  (Sail.BitVec.extractLsb v 7 6)

def _update_SIBByte_Scale (v : (BitVec 8)) (x : (BitVec 2)) : (BitVec 8) :=
  (Sail.BitVec.updateSubrange v 7 6 x)

def _set_SIBByte_Scale (r_ref : (RegisterRef (BitVec 8))) (v : (BitVec 2)) : SailM Unit := do
  let r ← do (reg_deref r_ref)
  writeRegRef r_ref (_update_SIBByte_Scale r v)

def undefined_decodedPrefixes (_ : Unit) : SailM decodedPrefixes := do
  (pure { lock := ← (undefined_bool ())
          op_size_override := ← (undefined_bool ())
          mandatory_prefix_66H := ← (undefined_bool ())
          REX := ← (undefined_REX ()) })

def undefined_addressingMethod (_ : Unit) : SailM addressingMethod := do
  (internal_pick [addressingMethod_E, addressingMethod_G])

/-- Type quantifiers: arg_ : Nat, 0 ≤ arg_ ∧ arg_ ≤ 1 -/
def addressingMethod_of_num (arg_ : Nat) : addressingMethod :=
  match arg_ with
  | 0 => addressingMethod_E
  | _ => addressingMethod_G

def num_of_addressingMethod (arg_ : addressingMethod) : Int :=
  match arg_ with
  | .addressingMethod_E => 0
  | .addressingMethod_G => 1

def reset_prefixes_not_at_end (decoded_prefixes : decodedPrefixes) : decodedPrefixes :=
  { decoded_prefixes with mandatory_prefix_66H := false, REX := 0x00#8 }

/-- Type quantifiers: max_iters : Int, read_offset : Int -/
partial def decode_prefix_inner (instruction_ptr : (BitVec 64)) (read_offset : Int) (decoded_prefixes : decodedPrefixes) (prev_prefix : (BitVec 8)) (max_iters : Int) : SailM (Int × decodedPrefixes) := do
  if ((max_iters == 0) : Bool)
  then (pure (read_offset, decoded_prefixes))
  else
    (do
      let next_prefix ← (( do
        (read_memory 1 (BitVec.addInt instruction_ptr read_offset)
          (create_iFetchAccessDescriptor ())) ) : SailM (BitVec 8) )
      if ((next_prefix == 0xF0#8) : Bool)
      then
        (do
          let reset_decoded_prefixes := (reset_prefixes_not_at_end decoded_prefixes)
          let new_decoded_prefixes := { reset_decoded_prefixes with lock := true }
          (decode_prefix_inner instruction_ptr (read_offset +i 1) new_decoded_prefixes next_prefix
            (max_iters -i 1)))
      else
        (do
          if ((next_prefix == 0x66#8) : Bool)
          then
            (do
              let reset_decoded_prefixes := (reset_prefixes_not_at_end decoded_prefixes)
              let new_decoded_prefixes :=
                { reset_decoded_prefixes with op_size_override := true, mandatory_prefix_66H := true }
              (decode_prefix_inner instruction_ptr (read_offset +i 1) new_decoded_prefixes
                next_prefix (max_iters -i 1)))
          else
            (do
              if (((Sail.BitVec.extractLsb next_prefix 7 4) == 0x4#4) : Bool)
              then
                (do
                  let reset_decoded_prefixes :=
                    if ((prev_prefix == 0x66#8) : Bool)
                    then decoded_prefixes
                    else (reset_prefixes_not_at_end decoded_prefixes)
                  let rex_contents : REX := next_prefix
                  let new_decoded_prefixes := { reset_decoded_prefixes with REX := rex_contents }
                  (decode_prefix_inner instruction_ptr (read_offset +i 1) new_decoded_prefixes
                    next_prefix (max_iters -i 1)))
              else (decode_prefix_inner instruction_ptr read_offset decoded_prefixes prev_prefix 0))))

def decode_prefix (instruction_ptr : (BitVec 64)) (decoded_prefixes : decodedPrefixes) : SailM (Int × decodedPrefixes) := do
  let (read_offset, decoded_prefixes) ← do
    (decode_prefix_inner instruction_ptr 0 decoded_prefixes 0x00#8 15)
  (pure (read_offset, decoded_prefixes))

def get_mod_rm_byte_REG (mod_rm_byte : (BitVec 8)) (REX : (BitVec 8)) : Nat :=
  let base_reg_loc := (BitVec.toNatInt (_get_modRMByte_REG mod_rm_byte))
  if (((_get_REX_R REX) == 1#1) : Bool)
  then (8 +i base_reg_loc)
  else base_reg_loc

def get_mod_rm_byte_RM (mod_rm_byte : (BitVec 8)) (REX : (BitVec 8)) : Nat :=
  let base_reg_loc := (BitVec.toNatInt (_get_modRMByte_RM mod_rm_byte))
  if (((_get_REX_B REX) == 1#1) : Bool)
  then (8 +i base_reg_loc)
  else base_reg_loc

def get_sib_byte_BASE (sib_byte : (BitVec 8)) (REX : (BitVec 8)) : Nat :=
  let base_reg_loc := (BitVec.toNatInt (_get_SIBByte_Base sib_byte))
  if (((_get_REX_B REX) == 1#1) : Bool)
  then (8 +i base_reg_loc)
  else base_reg_loc

def get_sib_byte_INDEX (sib_byte : (BitVec 8)) (REX : (BitVec 8)) : Nat :=
  let base_reg_loc := (BitVec.toNatInt (_get_SIBByte_Index sib_byte))
  if (((_get_REX_X REX) == 1#1) : Bool)
  then (8 +i base_reg_loc)
  else base_reg_loc

def get_reg_value_in_opcode_byte (reg_field : (BitVec 3)) (REX : (BitVec 8)) : Nat :=
  let base_reg_loc := (BitVec.toNatInt reg_field)
  if (((_get_REX_B REX) == 1#1) : Bool)
  then (8 +i base_reg_loc)
  else base_reg_loc

/-- Type quantifiers: read_offset : Int -/
def read_sib_byte (instruction_ptr : (BitVec 64)) (read_offset : Int) : SailM (Int × (BitVec 8)) := do
  let sib_byte ← (( do
    (read_memory 1 (BitVec.addInt instruction_ptr read_offset) (create_iFetchAccessDescriptor ())) )
    : SailM SIBByte )
  (pure ((read_offset +i 1), sib_byte))

/-- Type quantifiers: read_offset : Int -/
def decode_sib_byte (instruction_ptr : (BitVec 64)) (read_offset : Int) (REX : (BitVec 8)) (mod_rm_byte : (BitVec 8)) : SailM (Int × (BitVec 64)) := do
  let (new_read_offset, sib_byte) ← do (read_sib_byte instruction_ptr read_offset)
  let sib_byte_BASE := (get_sib_byte_BASE sib_byte REX)
  let sib_byte_INDEX := (get_sib_byte_INDEX sib_byte REX)
  let index ← do
    if ((sib_byte_INDEX == 4) : Bool)
    then (pure (Sail.BitVec.zeroExtend 0x0#4 64))
    else (read_GPR 64 (REG_NORMAL sib_byte_INDEX))
  let scaled_index := (index <<< (BitVec.toNatInt (_get_SIBByte_Scale sib_byte)))
  let three_bit_base_reg := (mod sib_byte_BASE 8)
  if (((three_bit_base_reg == 5) && ((_get_modRMByte_Mod mod_rm_byte) == 0b00#2)) : Bool)
  then
    (do
      let displacement ← do
        (read_memory 4 (BitVec.addInt instruction_ptr new_read_offset)
          (create_iFetchAccessDescriptor ()))
      let decoded_sib := (scaled_index + (Sail.BitVec.signExtend displacement 64))
      (pure ((new_read_offset +i 4), decoded_sib)))
  else
    (do
      let base ← do (read_GPR 64 (REG_NORMAL sib_byte_BASE))
      (pure (new_read_offset, (base + scaled_index))))

/-- Type quantifiers: read_offset : Int -/
def read_mod_rm_byte (instruction_ptr : (BitVec 64)) (read_offset : Int) : SailM (Int × (BitVec 8)) := do
  let mod_rm_byte_contents ← do
    (read_memory 1 (BitVec.addInt instruction_ptr read_offset) (create_iFetchAccessDescriptor ()))
  (pure ((read_offset +i 1), mod_rm_byte_contents))

/-- Type quantifiers: default_operand_size : Nat, List.elem default_operand_size [32, 64] -/
def get_operand_size_using_REX (decoded_prefixes : decodedPrefixes) (default_operand_size : Nat) : Int :=
  if (((_get_REX_W decoded_prefixes.REX) == 1#1) : Bool)
  then 64
  else
    (if (decoded_prefixes.op_size_override : Bool)
    then 16
    else default_operand_size)

/-- Type quantifiers: default_operand_size : Nat, List.elem default_operand_size [32, 64] -/
def get_operand_size_ignoring_REX (decoded_prefixes : decodedPrefixes) (default_operand_size : Nat) : Int :=
  if (decoded_prefixes.op_size_override : Bool)
  then 16
  else default_operand_size

/-- Type quantifiers: operand_size : Nat, read_offset : Int, List.elem operand_size [8, 16, 32, 64] -/
def read_imm_operand (instruction_ptr : (BitVec 64)) (read_offset : Int) (operand_size : Nat) : SailM (Int × imm) := do
  let operand_size_bytes := (Int.tdiv operand_size 8)
  (assert (operand_size == (8 *i operand_size_bytes)) "decode.sail:244.49-244.50")
  let imm_value ← do
    (read_memory operand_size_bytes (BitVec.addInt instruction_ptr read_offset)
      (create_iFetchAccessDescriptor ()))
  let wrapped_imm : imm :=
    match operand_size with
    | 8 => (IMM8 imm_value)
    | 16 => (IMM16 imm_value)
    | 32 => (IMM32 imm_value)
    | _ => (IMM64 imm_value)
  (pure ((read_offset +i operand_size_bytes), wrapped_imm))

/-- Type quantifiers: operand_size : Nat, reg_index : Nat, 0 ≤ reg_index ∧ reg_index ≤ 15, List.elem
  operand_size [8, 16, 32, 64] -/
def wrap_reg (reg_index : Nat) (operand_size : Nat) (REX : (BitVec 8)) : reg :=
  if (((operand_size == 8) && ((REX == 0x00#8) && ((reg_index ≥b 4) && (reg_index ≤b 7)))) : Bool)
  then (REG_HIGH_BYTE (reg_index -i 4))
  else (REG_NORMAL reg_index)

/-- Type quantifiers: arg4 : Nat, arg2 : Int, List.elem arg4 [8, 16, 32, 64] -/
def decode_rm_operand_inner (arg0 : addressingMethod) (arg1 : (BitVec 64)) (arg2 : Int) (arg3 : (BitVec 8)) (arg4 : Nat) (arg5 : (BitVec 8)) : SailM (Int × rm_operand) := do
  let merge_var := (arg0, arg1, arg2, arg3, arg4, arg5)
  match merge_var with
  | (.addressingMethod_E, instruction_ptr, read_offset, mod_rm_byte, operand_size, REX) =>
    (do
      let reg_used : reg_index := (get_mod_rm_byte_RM mod_rm_byte REX)
      if (((_get_modRMByte_Mod mod_rm_byte) == 0b11#2) : Bool)
      then
        (let wrapped_reg := (wrap_reg reg_used operand_size REX)
        (pure (read_offset, (rm_REG wrapped_reg))))
      else
        (do
          let new_read_offset : Int := read_offset
          let three_bit_rm_reg := (mod reg_used 8)
          let (mem_loc, new_read_offset) ← (( do
            if ((three_bit_rm_reg == 4) : Bool)
            then
              (do
                let (sib_read_offset, sib_value) ← do
                  (decode_sib_byte instruction_ptr new_read_offset REX mod_rm_byte)
                let new_read_offset : Int := sib_read_offset
                (pure (sib_value, new_read_offset)))
            else (pure ((← (read_GPR 64 (REG_NORMAL reg_used))), new_read_offset)) ) : SailM
            ((BitVec 64) × Int) )
          let (mem_loc, new_read_offset) ← (( do
            match (_get_modRMByte_Mod mod_rm_byte) with
            | 0b00 =>
              (do
                let (mem_loc, new_read_offset) ← (( do
                  if ((three_bit_rm_reg == 5) : Bool)
                  then
                    (do
                      let displacement ← do
                        (read_memory 4 (BitVec.addInt instruction_ptr new_read_offset)
                          (create_iFetchAccessDescriptor ()))
                      let mem_loc ←
                        (pure ((← readReg rip) + (Sail.BitVec.signExtend displacement 64)))
                      let new_read_offset : Int := (new_read_offset +i 4)
                      (pure (mem_loc, new_read_offset)))
                  else (pure (mem_loc, new_read_offset)) ) : SailM ((BitVec 64) × Int) )
                (pure (mem_loc, new_read_offset)))
            | 0b01 =>
              (do
                let displacement ← do
                  (read_memory 1 (BitVec.addInt instruction_ptr new_read_offset)
                    (create_iFetchAccessDescriptor ()))
                let mem_loc : (BitVec 64) := (mem_loc + (Sail.BitVec.signExtend displacement 64))
                let new_read_offset : Int := (new_read_offset +i 1)
                (pure (mem_loc, new_read_offset)))
            | 0b10 =>
              (do
                let displacement ← do
                  (read_memory 4 (BitVec.addInt instruction_ptr new_read_offset)
                    (create_iFetchAccessDescriptor ()))
                let mem_loc : (BitVec 64) := (mem_loc + (Sail.BitVec.signExtend displacement 64))
                let new_read_offset : Int := (new_read_offset +i 4)
                (pure (mem_loc, new_read_offset)))
            | _ => (pure (mem_loc, new_read_offset)) ) : SailM ((BitVec 64) × Int) )
          (pure (new_read_offset, (rm_MEM mem_loc)))))
  | (.addressingMethod_G, instruction_ptr, read_offset, mod_rm_byte, operand_size, REX) =>
    (let reg_index := (get_mod_rm_byte_REG mod_rm_byte REX)
    let wrapped_reg := (wrap_reg reg_index operand_size REX)
    (pure (read_offset, (rm_REG wrapped_reg))))

/-- Type quantifiers: operand_size : Nat, read_offset : Int, List.elem operand_size [8, 16, 32, 64] -/
def decode_2_rm_operands (instruction_ptr : (BitVec 64)) (read_offset : Int) (operand1_addr_method : addressingMethod) (operand2_addr_method : addressingMethod) (operand_size : Nat) (REX : (BitVec 8)) : SailM (Int × rm_operand × rmi_operand) := do
  let (new_offset, mod_rm_byte) ← do (read_mod_rm_byte instruction_ptr read_offset)
  let (new_offset2, operand1) ← do
    (decode_rm_operand_inner operand1_addr_method instruction_ptr new_offset mod_rm_byte
      operand_size REX)
  let (new_offset3, working_operand2) ← do
    (decode_rm_operand_inner operand2_addr_method instruction_ptr new_offset2 mod_rm_byte
      operand_size REX)
  let operand2 : rmi_operand :=
    match working_operand2 with
    | .rm_REG value => (rmi_REG value)
    | .rm_MEM value => (rmi_MEM value)
  (pure (new_offset3, operand1, operand2))

/-- Type quantifiers: read_offset : Int -/
def get_Ev_Gv_operands (instruction_ptr : (BitVec 64)) (read_offset : Int) (decoded_prefixes : decodedPrefixes) : SailM (Int × Int × rm_operand × rmi_operand) := do
  let operand_size := (get_operand_size_using_REX decoded_prefixes 32)
  let (new_read_offset, operand1, operand2) ← do
    (decode_2_rm_operands instruction_ptr read_offset addressingMethod_E addressingMethod_G
      operand_size decoded_prefixes.REX)
  (pure (new_read_offset, operand_size, operand1, operand2))

/-- Type quantifiers: read_offset : Int -/
def get_Gv_Ev_operands (instruction_ptr : (BitVec 64)) (read_offset : Int) (decoded_prefixes : decodedPrefixes) : SailM (Int × Int × rm_operand × rmi_operand) := do
  let operand_size := (get_operand_size_using_REX decoded_prefixes 32)
  let (new_read_offset, operand1, operand2) ← do
    (decode_2_rm_operands instruction_ptr read_offset addressingMethod_G addressingMethod_E
      operand_size decoded_prefixes.REX)
  (pure (new_read_offset, operand_size, operand1, operand2))

/-- Type quantifiers: read_offset : Int -/
def get_Eb_Gb_operands (instruction_ptr : (BitVec 64)) (read_offset : Int) (REX : (BitVec 8)) : SailM (Int × rm_operand × rmi_operand) := do
  (decode_2_rm_operands instruction_ptr read_offset addressingMethod_E addressingMethod_G 8 REX)

/-- Type quantifiers: read_offset : Int -/
def get_Gb_Eb_operands (instruction_ptr : (BitVec 64)) (read_offset : Int) (REX : (BitVec 8)) : SailM (Int × rm_operand × rmi_operand) := do
  (decode_2_rm_operands instruction_ptr read_offset addressingMethod_G addressingMethod_E 8 REX)

/-- Type quantifiers: read_offset : Int -/
def decode_push_or_pop_rm_operand (instruction_ptr : (BitVec 64)) (read_offset : Int) (decoded_prefixes : decodedPrefixes) (mod_rm_byte : (BitVec 8)) : SailM (Int × Int × rm_operand) := do
  let operand_size := (get_operand_size_ignoring_REX decoded_prefixes 64)
  let (final_offset, operand) ← do
    (decode_rm_operand_inner addressingMethod_E instruction_ptr read_offset mod_rm_byte operand_size
      decoded_prefixes.REX)
  (pure (final_offset, operand_size, operand))

/-- Type quantifiers: read_offset : Int -/
def get_Ev_Iz_operands (instruction_ptr : (BitVec 64)) (read_offset : Int) (decoded_prefixes : decodedPrefixes) (mod_rm_byte : (BitVec 8)) : SailM (Int × Int × rm_operand × imm) := do
  let operand_size := (get_operand_size_using_REX decoded_prefixes 32)
  let (read_offset, operand1) ← do
    (decode_rm_operand_inner addressingMethod_E instruction_ptr read_offset mod_rm_byte operand_size
      decoded_prefixes.REX)
  let imm_size :=
    if ((operand_size == 64) : Bool)
    then 32
    else operand_size
  let (read_offset, imm) ← do (read_imm_operand instruction_ptr read_offset imm_size)
  (pure (read_offset, operand_size, operand1, imm))

/-- Type quantifiers: read_offset : Int -/
def get_Eb_Ib_operands (instruction_ptr : (BitVec 64)) (read_offset : Int) (REX : (BitVec 8)) (mod_rm_byte : (BitVec 8)) : SailM (Int × rm_operand × imm) := do
  let (read_offset, operand1) ← do
    (decode_rm_operand_inner addressingMethod_E instruction_ptr read_offset mod_rm_byte 8 REX)
  let (read_offset, imm) ← do (read_imm_operand instruction_ptr read_offset 8)
  (pure (read_offset, operand1, imm))

/-- Type quantifiers: read_offset : Int -/
def get_Ev_Ib_operands (instruction_ptr : (BitVec 64)) (read_offset : Int) (decoded_prefixes : decodedPrefixes) (mod_rm_byte : (BitVec 8)) : SailM (Int × Int × rm_operand × imm) := do
  let operand_size := (get_operand_size_using_REX decoded_prefixes 32)
  let (read_offset, operand1) ← do
    (decode_rm_operand_inner addressingMethod_E instruction_ptr read_offset mod_rm_byte operand_size
      decoded_prefixes.REX)
  let (read_offset, imm) ← do (read_imm_operand instruction_ptr read_offset 8)
  (pure (read_offset, operand_size, operand1, imm))

/-- Type quantifiers: k_ex10129_ : Bool -/
def fail_if_lock (lock : Bool) (operation : String) : SailM Unit := do
  let error_message :=
    (HAppend.hAppend "Exception #UD — Invalid Opcode (Undefined Opcode): "
      (HAppend.hAppend operation " instruction does not support the LOCK prefix"))
  if (lock : Bool)
  then (fail error_message)
  else (pure ())

/-- Type quantifiers: arg2 : Int -/
def decode_one_byte_instruction (arg0 : (BitVec 8)) (arg1 : (BitVec 64)) (arg2 : Int) (arg3 : decodedPrefixes) : SailM (Option (Int × ast)) := do
  let merge_var := (arg0, arg1, arg2, arg3)
  match merge_var with
  | (0x88, instruction_ptr, read_offset, decoded_prefixes) =>
    (do
      (fail_if_lock decoded_prefixes.lock "MOV")
      let (new_read_offset, operand1, operand2) ← do
        (get_Eb_Gb_operands instruction_ptr read_offset decoded_prefixes.REX)
      (pure (some (new_read_offset, (MOV (8, operand1, operand2))))))
  | (0x89, instruction_ptr, read_offset, decoded_prefixes) =>
    (do
      (fail_if_lock decoded_prefixes.lock "MOV")
      let (new_read_offset, operand_size, operand1, operand2) ← do
        (get_Ev_Gv_operands instruction_ptr read_offset decoded_prefixes)
      (pure (some (new_read_offset, (MOV (operand_size, operand1, operand2))))))
  | (0x8A, instruction_ptr, read_offset, decoded_prefixes) =>
    (do
      (fail_if_lock decoded_prefixes.lock "MOV")
      let (new_read_offset, operand1, operand2) ← do
        (get_Gb_Eb_operands instruction_ptr read_offset decoded_prefixes.REX)
      (pure (some (new_read_offset, (MOV (8, operand1, operand2))))))
  | (0x8B, instruction_ptr, read_offset, decoded_prefixes) =>
    (do
      (fail_if_lock decoded_prefixes.lock "MOV")
      let (new_read_offset, operand_size, operand1, operand2) ← do
        (get_Gv_Ev_operands instruction_ptr read_offset decoded_prefixes)
      (pure (some (new_read_offset, (MOV (operand_size, operand1, operand2))))))
  | (v__0, instruction_ptr, read_offset, decoded_prefixes) =>
    (do
      if (((Sail.BitVec.extractLsb v__0 7 4) == (0xB#4 : (BitVec 4))) : Bool)
      then
        (do
          let reg_field := (Sail.BitVec.extractLsb v__0 2 0)
          let not_8_bit : (BitVec 1) := (Sail.BitVec.extractLsb v__0 3 3)
          (fail_if_lock decoded_prefixes.lock "MOV")
          let reg_index := (get_reg_value_in_opcode_byte reg_field decoded_prefixes.REX)
          let reg :=
            if ((not_8_bit == 1#1) : Bool)
            then (REG_NORMAL reg_index)
            else (wrap_reg reg_index 8 decoded_prefixes.REX)
          let operand_size :=
            if ((not_8_bit == 1#1) : Bool)
            then (get_operand_size_using_REX decoded_prefixes 32)
            else 8
          let (new_read_offset, imm) ← do
            (read_imm_operand instruction_ptr read_offset operand_size)
          (pure (some (new_read_offset, (MOV (operand_size, (rm_REG reg), (rmi_IMM imm)))))))
      else
        (do
          if (((Sail.BitVec.extractLsb v__0 7 1) == (0b1100011#7 : (BitVec 7))) : Bool)
          then
            (do
              let not_8_bit := (Sail.BitVec.extractLsb v__0 0 0)
              let (read_offset, mod_rm_byte) ← do (read_mod_rm_byte instruction_ptr read_offset)
              if (((BitVec.toNatInt (_get_modRMByte_REG mod_rm_byte)) != 0) : Bool)
              then
                (fail
                  "The instruction to be decoded is either reserved or not implemented in this model")
              else (pure ())
              (fail_if_lock decoded_prefixes.lock "MOV")
              let (new_read_offset, operand_size, operand1, imm) ← do
                if ((not_8_bit == 1#1) : Bool)
                then (get_Ev_Iz_operands instruction_ptr read_offset decoded_prefixes mod_rm_byte)
                else
                  (do
                    let (new_read_offset, operand1, imm) ← do
                      (get_Eb_Ib_operands instruction_ptr read_offset decoded_prefixes.REX
                        mod_rm_byte)
                    (pure (new_read_offset, 8, operand1, imm)))
              (pure (some (new_read_offset, (MOV (operand_size, operand1, (rmi_IMM imm)))))))
          else
            (do
              match (v__0, instruction_ptr, read_offset, decoded_prefixes) with
              | (0x30, instruction_ptr, read_offset, decoded_prefixes) =>
                (do
                  let (new_read_offset, operand1, operand2) ← do
                    (get_Eb_Gb_operands instruction_ptr read_offset decoded_prefixes.REX)
                  (pure (some
                      (new_read_offset, (XOR (decoded_prefixes.lock, 8, operand1, operand2))))))
              | (0x31, instruction_ptr, read_offset, decoded_prefixes) =>
                (do
                  let (new_read_offset, operand_size, operand1, operand2) ← do
                    (get_Ev_Gv_operands instruction_ptr read_offset decoded_prefixes)
                  (pure (some
                      (new_read_offset, (XOR
                        (decoded_prefixes.lock, operand_size, operand1, operand2))))))
              | (0x32, instruction_ptr, read_offset, decoded_prefixes) =>
                (do
                  let (new_read_offset, operand1, operand2) ← do
                    (get_Gb_Eb_operands instruction_ptr read_offset decoded_prefixes.REX)
                  (pure (some
                      (new_read_offset, (XOR (decoded_prefixes.lock, 8, operand1, operand2))))))
              | (0x33, instruction_ptr, read_offset, decoded_prefixes) =>
                (do
                  let (new_read_offset, operand_size, operand1, operand2) ← do
                    (get_Gv_Ev_operands instruction_ptr read_offset decoded_prefixes)
                  (pure (some
                      (new_read_offset, (XOR
                        (decoded_prefixes.lock, operand_size, operand1, operand2))))))
              | (v__0, instruction_ptr, read_offset, decoded_prefixes) =>
                (do
                  if (((Sail.BitVec.extractLsb v__0 7 2) == (0b100000#6 : (BitVec 6))) : Bool)
                  then
                    (do
                      let suffix := (Sail.BitVec.extractLsb v__0 1 0)
                      let (read_offset, mod_rm_byte) ← do
                        (read_mod_rm_byte instruction_ptr read_offset)
                      let (new_read_offset, operand_size, operand1, imm) ← do
                        if ((suffix == 0b11#2) : Bool)
                        then
                          (get_Ev_Ib_operands instruction_ptr read_offset decoded_prefixes
                            mod_rm_byte)
                        else
                          (do
                            if ((suffix == 0b10#2) : Bool)
                            then
                              (fail
                                "Exception #UD — Invalid Opcode (Undefined Opcode): Opcode 0x82 is invalid or not encodable in 64-bit mode")
                            else
                              (do
                                if ((suffix == 0b01#2) : Bool)
                                then
                                  (get_Ev_Iz_operands instruction_ptr read_offset decoded_prefixes
                                    mod_rm_byte)
                                else
                                  (do
                                    let (new_read_offset, operand1, imm) ← do
                                      (get_Eb_Ib_operands instruction_ptr read_offset
                                        decoded_prefixes.REX mod_rm_byte)
                                    (pure (new_read_offset, 8, operand1, imm)))))
                      match (BitVec.toNatInt (_get_modRMByte_REG mod_rm_byte)) with
                      | 0 =>
                        (pure (some
                            (new_read_offset, (ADD
                              (decoded_prefixes.lock, operand_size, operand1, (rmi_IMM imm))))))
                      | 5 =>
                        (pure (some
                            (new_read_offset, (SUB
                              (decoded_prefixes.lock, operand_size, operand1, (rmi_IMM imm))))))
                      | 6 =>
                        (pure (some
                            (new_read_offset, (XOR
                              (decoded_prefixes.lock, operand_size, operand1, (rmi_IMM imm))))))
                      | 7 =>
                        (do
                          (fail_if_lock decoded_prefixes.lock "CMP")
                          (pure (some
                              (new_read_offset, (CMP (operand_size, operand1, (rmi_IMM imm)))))))
                      | _ => (fail "The instruction to be decoded is not implemented in this model"))
                  else
                    (do
                      match (v__0, instruction_ptr, read_offset, decoded_prefixes) with
                      | (0x38, instruction_ptr, read_offset, decoded_prefixes) =>
                        (do
                          (fail_if_lock decoded_prefixes.lock "CMP")
                          let (new_read_offset, operand1, operand2) ← do
                            (get_Eb_Gb_operands instruction_ptr read_offset decoded_prefixes.REX)
                          (pure (some (new_read_offset, (CMP (8, operand1, operand2))))))
                      | (0x39, instruction_ptr, read_offset, decoded_prefixes) =>
                        (do
                          (fail_if_lock decoded_prefixes.lock "CMP")
                          let (new_read_offset, operand_size, operand1, operand2) ← do
                            (get_Ev_Gv_operands instruction_ptr read_offset decoded_prefixes)
                          (pure (some (new_read_offset, (CMP (operand_size, operand1, operand2))))))
                      | (0x3A, instruction_ptr, read_offset, decoded_prefixes) =>
                        (do
                          (fail_if_lock decoded_prefixes.lock "CMP")
                          let (new_read_offset, operand1, operand2) ← do
                            (get_Gb_Eb_operands instruction_ptr read_offset decoded_prefixes.REX)
                          (pure (some (new_read_offset, (CMP (8, operand1, operand2))))))
                      | (0x3B, instruction_ptr, read_offset, decoded_prefixes) =>
                        (do
                          (fail_if_lock decoded_prefixes.lock "CMP")
                          let (new_read_offset, operand_size, operand1, operand2) ← do
                            (get_Gv_Ev_operands instruction_ptr read_offset decoded_prefixes)
                          (pure (some (new_read_offset, (CMP (operand_size, operand1, operand2))))))
                      | (0x86, instruction_ptr, read_offset, decoded_prefixes) =>
                        (do
                          let (new_read_offset, operand1, operand2) ← do
                            (get_Eb_Gb_operands instruction_ptr read_offset decoded_prefixes.REX)
                          match operand2 with
                          | .rmi_REG reg_content =>
                            (pure (some (new_read_offset, (XCHG (8, operand1, reg_content)))))
                          | _ => (fail "Operand for XCHG not allowed"))
                      | (0x87, instruction_ptr, read_offset, decoded_prefixes) =>
                        (do
                          let (new_read_offset, operand_size, operand1, operand2) ← do
                            (get_Ev_Gv_operands instruction_ptr read_offset decoded_prefixes)
                          match operand2 with
                          | .rmi_REG reg_content =>
                            (pure (some
                                (new_read_offset, (XCHG (operand_size, operand1, reg_content)))))
                          | _ => (fail "Operand for XCHG not allowed"))
                      | (0x6A, instruction_ptr, read_offset, decoded_prefixes) =>
                        (do
                          (fail_if_lock decoded_prefixes.lock "PUSH")
                          let (new_read_offset, imm) ← do
                            (read_imm_operand instruction_ptr read_offset 8)
                          (pure (some (new_read_offset, (PUSH (8, (rmi_IMM imm)))))))
                      | (0x68, instruction_ptr, read_offset, decoded_prefixes) =>
                        (do
                          (fail_if_lock decoded_prefixes.lock "PUSH")
                          let operand_size := (get_operand_size_ignoring_REX decoded_prefixes 32)
                          let (new_read_offset, imm) ← do
                            (read_imm_operand instruction_ptr read_offset operand_size)
                          (pure (some (new_read_offset, (PUSH (operand_size, (rmi_IMM imm)))))))
                      | (0xFF, instruction_ptr, read_offset, decoded_prefixes) =>
                        (do
                          let (new_read_offset, mod_rm_byte) ← do
                            (read_mod_rm_byte instruction_ptr read_offset)
                          if (((BitVec.toNatInt (_get_modRMByte_REG mod_rm_byte)) != 6) : Bool)
                          then
                            (fail
                              "The instruction to be decoded is either reserved or not implemented in this model")
                          else (pure ())
                          (fail_if_lock decoded_prefixes.lock "PUSH")
                          let (final_read_offset, operand_size, working_operand) ← do
                            (decode_push_or_pop_rm_operand instruction_ptr new_read_offset
                              decoded_prefixes mod_rm_byte)
                          let operand : rmi_operand :=
                            match working_operand with
                            | .rm_REG contents => (rmi_REG contents)
                            | .rm_MEM contents => (rmi_MEM contents)
                          (pure (some (final_read_offset, (PUSH (operand_size, operand))))))
                      | (v__0, instruction_ptr, read_offset, decoded_prefixes) =>
                        (do
                          if (((Sail.BitVec.extractLsb v__0 7 4) == (0x5#4 : (BitVec 4))) : Bool)
                          then
                            (do
                              let reg_field : (BitVec 3) := (Sail.BitVec.extractLsb v__0 2 0)
                              let is_pop : (BitVec 1) := (Sail.BitVec.extractLsb v__0 3 3)
                              let reg_index :=
                                (get_reg_value_in_opcode_byte reg_field decoded_prefixes.REX)
                              let reg := (REG_NORMAL reg_index)
                              let operand_size :=
                                (get_operand_size_ignoring_REX decoded_prefixes 64)
                              if ((is_pop == 0#1) : Bool)
                              then
                                (do
                                  (fail_if_lock decoded_prefixes.lock "PUSH")
                                  (pure (some (read_offset, (PUSH (operand_size, (rmi_REG reg)))))))
                              else
                                (do
                                  (fail_if_lock decoded_prefixes.lock "POP")
                                  (pure (some (read_offset, (POP (operand_size, (rm_REG reg))))))))
                          else
                            (do
                              match (v__0, instruction_ptr, read_offset, decoded_prefixes) with
                              | (0x8F, instruction_ptr, read_offset, decoded_prefixes) =>
                                (do
                                  (fail_if_lock decoded_prefixes.lock "POP")
                                  let (new_read_offset, mod_rm_byte) ← do
                                    (read_mod_rm_byte instruction_ptr read_offset)
                                  if (((BitVec.toNatInt (_get_modRMByte_REG mod_rm_byte)) != 0) : Bool)
                                  then (fail "The instruction to be decoded is reserved")
                                  else (pure ())
                                  let (final_read_offset, operand_size, operand) ← do
                                    (decode_push_or_pop_rm_operand instruction_ptr new_read_offset
                                      decoded_prefixes mod_rm_byte)
                                  (pure (some (final_read_offset, (POP (operand_size, operand))))))
                              | (0x00, instruction_ptr, read_offset, decoded_prefixes) =>
                                (do
                                  let (new_read_offset, operand1, operand2) ← do
                                    (get_Eb_Gb_operands instruction_ptr read_offset
                                      decoded_prefixes.REX)
                                  (pure (some
                                      (new_read_offset, (ADD
                                        (decoded_prefixes.lock, 8, operand1, operand2))))))
                              | (0x01, instruction_ptr, read_offset, decoded_prefixes) =>
                                (do
                                  let (new_read_offset, operand_size, operand1, operand2) ← do
                                    (get_Ev_Gv_operands instruction_ptr read_offset decoded_prefixes)
                                  (pure (some
                                      (new_read_offset, (ADD
                                        (decoded_prefixes.lock, operand_size, operand1, operand2))))))
                              | (0x02, instruction_ptr, read_offset, decoded_prefixes) =>
                                (do
                                  let (new_read_offset, operand1, operand2) ← do
                                    (get_Gb_Eb_operands instruction_ptr read_offset
                                      decoded_prefixes.REX)
                                  (pure (some
                                      (new_read_offset, (ADD
                                        (decoded_prefixes.lock, 8, operand1, operand2))))))
                              | (0x03, instruction_ptr, read_offset, decoded_prefixes) =>
                                (do
                                  let (new_read_offset, operand_size, operand1, operand2) ← do
                                    (get_Gv_Ev_operands instruction_ptr read_offset decoded_prefixes)
                                  (pure (some
                                      (new_read_offset, (ADD
                                        (decoded_prefixes.lock, operand_size, operand1, operand2))))))
                              | (0x28, instruction_ptr, read_offset, decoded_prefixes) =>
                                (do
                                  let (new_read_offset, operand1, operand2) ← do
                                    (get_Eb_Gb_operands instruction_ptr read_offset
                                      decoded_prefixes.REX)
                                  (pure (some
                                      (new_read_offset, (SUB
                                        (decoded_prefixes.lock, 8, operand1, operand2))))))
                              | (0x29, instruction_ptr, read_offset, decoded_prefixes) =>
                                (do
                                  let (new_read_offset, operand_size, operand1, operand2) ← do
                                    (get_Ev_Gv_operands instruction_ptr read_offset decoded_prefixes)
                                  (pure (some
                                      (new_read_offset, (SUB
                                        (decoded_prefixes.lock, operand_size, operand1, operand2))))))
                              | (0x2A, instruction_ptr, read_offset, decoded_prefixes) =>
                                (do
                                  let (new_read_offset, operand1, operand2) ← do
                                    (get_Gb_Eb_operands instruction_ptr read_offset
                                      decoded_prefixes.REX)
                                  (pure (some
                                      (new_read_offset, (SUB
                                        (decoded_prefixes.lock, 8, operand1, operand2))))))
                              | (0x2B, instruction_ptr, read_offset, decoded_prefixes) =>
                                (do
                                  let (new_read_offset, operand_size, operand1, operand2) ← do
                                    (get_Gv_Ev_operands instruction_ptr read_offset decoded_prefixes)
                                  (pure (some
                                      (new_read_offset, (SUB
                                        (decoded_prefixes.lock, operand_size, operand1, operand2))))))
                              | (0xE8, instruction_ptr, read_offset, decoded_prefixes) =>
                                (do
                                  (fail_if_lock decoded_prefixes.lock "CALL")
                                  if (decoded_prefixes.op_size_override : Bool)
                                  then (fail "CALL rel16 is not supported in 64-bit mode")
                                  else (pure ())
                                  let operand ← do
                                    (read_memory 4 (BitVec.addInt instruction_ptr read_offset)
                                      (create_iFetchAccessDescriptor ()))
                                  let new_read_offset := (read_offset +i 4)
                                  (pure (some (new_read_offset, (CALL operand)))))
                              | (0xC9, instruction_ptr, read_offset, decoded_prefixes) =>
                                (do
                                  (fail_if_lock decoded_prefixes.lock "LEAVE")
                                  let operand_size :=
                                    (get_operand_size_ignoring_REX decoded_prefixes 64)
                                  (assert ((operand_size == 16) || (operand_size == 64)) "tiny-x86.sail:892.50-892.51")
                                  (pure (some (read_offset, (LEAVE operand_size)))))
                              | (0xC3, instruction_ptr, read_offset, decoded_prefixes) =>
                                (do
                                  (fail_if_lock decoded_prefixes.lock "RET")
                                  (pure (some (read_offset, (RET ())))))
                              | (v__0, instruction_ptr, read_offset, decoded_prefixes) =>
                                (do
                                  if (((v__0 == 0xEB#8) || ((v__0 == 0x79#8) || (v__0 == 0x75#8))) : Bool)
                                  then
                                    (do
                                      let string_op : String :=
                                        match v__0 with
                                        | 0xEB => "JMP"
                                        | 0x79 => "JNS"
                                        | 0x75 => "JNE"
                                        | _ => "Unreachable op"
                                      (fail_if_lock decoded_prefixes.lock string_op)
                                      let operand ← do
                                        (read_memory 1 (BitVec.addInt instruction_ptr read_offset)
                                          (create_iFetchAccessDescriptor ()))
                                      let new_read_offset := (read_offset +i 1)
                                      match v__0 with
                                      | 0xEB => (pure (some (new_read_offset, (JMP operand))))
                                      | 0x79 => (pure (some (new_read_offset, (JNS operand))))
                                      | 0x75 => (pure (some (new_read_offset, (JNE operand))))
                                      | _ => (pure none))
                                  else (pure none)))))))))

/-- Type quantifiers: arg2 : Int -/
def decode_two_byte_instruction (arg0 : (BitVec 16)) (arg1 : (BitVec 64)) (arg2 : Int) (arg3 : decodedPrefixes) : SailM (Option (Int × ast)) := do
  let merge_var := (arg0, arg1, arg2, arg3)
  match merge_var with
  | (0x0FAE, instruction_ptr, read_offset, decoded_prefixes) =>
    (do
      (fail_if_lock decoded_prefixes.lock "FENCE")
      let (new_read_offset, mod_rm_byte) ← do (read_mod_rm_byte instruction_ptr read_offset)
      if (((_get_modRMByte_Mod mod_rm_byte) == 0b11#2) : Bool)
      then
        (do
          match (_get_modRMByte_REG mod_rm_byte) with
          | 0b111 =>
            (do
              if (decoded_prefixes.op_size_override : Bool)
              then (fail "Prefix 66H is not allowed in the SFENCE instruction")
              else (pure (some (new_read_offset, (SFENCE ())))))
          | 0b101 =>
            (do
              if (decoded_prefixes.op_size_override : Bool)
              then (fail "Prefix 66H is not allowed in the LFENCE instruction")
              else (pure (some (new_read_offset, (LFENCE ())))))
          | 0b110 =>
            (do
              if (decoded_prefixes.op_size_override : Bool)
              then (fail "Prefix 66H is not allowed in the MFENCE instruction")
              else (pure (some (new_read_offset, (MFENCE ())))))
          | _ =>
            (fail "This instruction decode is either reserved or not implemented in this model"))
      else (fail "This instruction decode is not implemented in this model"))
  | (0x0FB0, instruction_ptr, read_offset, decoded_prefixes) =>
    (do
      let (new_read_offset, operand1, operand2) ← do
        (get_Eb_Gb_operands instruction_ptr read_offset decoded_prefixes.REX)
      match operand2 with
      | .rmi_REG reg_content =>
        (pure (some (new_read_offset, (CMPXCHG (decoded_prefixes.lock, 8, operand1, reg_content)))))
      | _ => (fail "Operand for CMPXCHG not allowed"))
  | (0x0FB1, instruction_ptr, read_offset, decoded_prefixes) =>
    (do
      let (new_read_offset, operand_size, operand1, operand2) ← do
        (get_Ev_Gv_operands instruction_ptr read_offset decoded_prefixes)
      match operand2 with
      | .rmi_REG reg_content =>
        (pure (some
            (new_read_offset, (CMPXCHG (decoded_prefixes.lock, operand_size, operand1, reg_content)))))
      | _ => (fail "Operand for CMPXCHG not allowed"))
  | (0x0FAF, instruction_ptr, read_offset, decoded_prefixes) =>
    (do
      (fail_if_lock decoded_prefixes.lock "IMUL")
      let (new_read_offset, operand_size, rm_operand1, rmi_operand2) ← do
        (get_Gv_Ev_operands instruction_ptr read_offset decoded_prefixes)
      match (rm_operand1, rmi_operand2) with
      | (.rm_REG (.REG_NORMAL reg_index_1), .rmi_REG reg_2) =>
        (pure (some (new_read_offset, (IMUL (operand_size, reg_index_1, (rm_REG reg_2))))))
      | (.rm_REG (.REG_NORMAL reg_index), .rmi_MEM mem_loc) =>
        (pure (some (new_read_offset, (IMUL (operand_size, reg_index, (rm_MEM mem_loc))))))
      | _ => (fail "Invalid decoding for IMUL r r/m instruction"))
  | (_, instruction_ptr, read_offset, decoded_prefixes) => (pure none)

/-- Type quantifiers: read_offset : Int -/
def decode_instruction (instruction_ptr : (BitVec 64)) (read_offset : Int) (decoded_prefixes : decodedPrefixes) : SailM (Option (Int × ast)) := do
  let one_byte_opcode ← do
    (read_memory 1 (BitVec.addInt instruction_ptr read_offset) (create_iFetchAccessDescriptor ()))
  let new_read_offset : Int := (read_offset +i 1)
  let res ← do
    (decode_one_byte_instruction one_byte_opcode instruction_ptr new_read_offset decoded_prefixes)
  if ((BEq.beq res none) : Bool)
  then
    (do
      let two_byte_opcode ← do
        (pure (one_byte_opcode +++ (← (read_memory 1
                (BitVec.addInt instruction_ptr new_read_offset) (create_iFetchAccessDescriptor ())))))
      let new_read_offset : Int := (new_read_offset +i 1)
      (decode_two_byte_instruction two_byte_opcode instruction_ptr new_read_offset decoded_prefixes))
  else (pure res)

def decode (instruction_ptr : (BitVec 64)) : SailM (Option ((BitVec 64) × ast)) := do
  let read_offset : Int := 0
  let decoded_prefixes : decodedPrefixes :=
    { lock := false
      op_size_override := false
      mandatory_prefix_66H := false
      REX := 0x00#8 }
  let (tup__0, tup__1) ← do (decode_prefix instruction_ptr decoded_prefixes)
  let read_offset : Int := tup__0
  let decoded_prefixes : decodedPrefixes := tup__1
  (pure ())
  let res ← do (decode_instruction instruction_ptr read_offset decoded_prefixes)
  match res with
  | none => (pure none)
  | .some (offset, instruction) =>
    (do
      if ((offset >b 15) : Bool)
      then (fail "Instruction is longer than 15 bytes, hence is not valid")
      else (pure (some ((BitVec.addInt instruction_ptr offset), instruction))))

