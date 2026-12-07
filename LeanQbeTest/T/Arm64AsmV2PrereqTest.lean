module

import LeanQbe.T.TargetAlong
import LeanQbe.T.Arm64.Targ
import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Arm64.AsmV2.ElfLower
meta import Kraken.Mem

/-!
# Arm64 Target E1/E3, `Target.along`, and `AsmV2` Prereq Tests (`Arm64AsmV2PrereqTest`)

Arch-isolated regression tests for Readiness R8 (`P0-08`):
1. `Target.along` transport (`MachineAlong.refl`) and `armMach.addrBits`/`ofBits` round-trip.
2. `Arm64/AsmV2`: `ADR`, `ADRP`, `ADD :lo12:`, pre/post-indexed `STP`/`LDP` bit-exact encoding,
   `decodeWord` round-trip, and `ElfLower` emission of `R_AARCH64_ADR_PREL_LO21`,
   `R_AARCH64_ADR_PREL_PG_HI21`, and `R_AARCH64_ADD_ABS_LO12_NC`.
3. Standard-axiom (`<= std3`) checks.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Arm64AsmV2PrereqTest

open LeanQbe.T Kraken.AArch64 LeanQbe.T.Arm64.AsmV2

def MachineAlong.refl (T : Target) : MachineAlong T T.mach where
  πHost := id
  πData := id
  πAddr := id
  πState := id
  πAddr_inj h := h
  πState_mk _ _ := rfl
  getGpr_eq _ _ := rfl
  getVec_eq _ _ := rfl
  evalCond_eq _ _ := rfl
  mem_eq _ := rfl
  prog_eq _ := rfl
  addrOf_eq _ _ := rfl
  labelAddr_eq _ _ := rfl
  label_spec := T.frameSpec.spec.label_spec
  sim h := h

def armTargetRefl : Target := Arm64.armTarget.along (MachineAlong.refl Arm64.armTarget)

theorem arm_addrBits_roundtrip (bv : BitVec 64) :
    Arm64.armMach.addrBits (Arm64.armMach.ofBits bv) = bv :=
  Arm64.armMach.addrBits_ofBits bv

-- `stp x29, x30, [sp, #-16]!` = `0xa9bf7bfd`
#guard
  let ins : Instr := ⟨.W64, .STP (.low (.reg .X29) .W64) (.low (.reg .X30) .W64)
    { base := .low .SP .W64, off := .imm { imm := .int64 (-16), index := some .Pre } }⟩
  match encodeInstr (fun _ => .error "no label") (fun _ => .error "no pool") ins with
  | .ok w => w == 0xa9bf7bfd#32 && (decodeWord w).map (·.op) == some .stpPre
  | .error _ => false

-- `ldp x29, x30, [sp], #16` = `0xa8c17bfd`
#guard
  let ins : Instr := ⟨.W64, .LDP (.low (.reg .X29) .W64) (.low (.reg .X30) .W64)
    { base := .low .SP .W64, off := .imm { imm := .int64 16, index := some .Post } }⟩
  match encodeInstr (fun _ => .error "no label") (fun _ => .error "no pool") ins with
  | .ok w => w == 0xa8c17bfd#32 && (decodeWord w).map (·.op) == some .ldpPost
  | .error _ => false

-- `adr x0, #16` = `0x10000080`
#guard
  let ins : Instr := ⟨.W64, .ADR (.low (.reg .X0) .W64) (.int64 16)⟩
  match encodeInstr (fun _ => .error "no label") (fun _ => .error "no pool") ins with
  | .ok w => w == 0x10000080#32 && (decodeWord w).map (·.op) == some .adr
  | .error _ => false

-- `adrp x0, #0` = `0x90000000`
#guard
  let ins : Instr := ⟨.W64, .ADRP (.low (.reg .X0) .W64) (.int64 0)⟩
  match encodeInstr (fun _ => .error "no label") (fun _ => .error "no pool") ins with
  | .ok w => w == 0x90000000#32 && (decodeWord w).map (·.op) == some .adrp
  | .error _ => false

-- `add x0, x0, :lo12:0x1234` => `imm12 = 0x234`, `0x9108d000`
#guard
  let ins : Instr := ⟨.W64, .ADD_e (.low (.reg .X0) .W64) (.low (.reg .X0) .W64)
    (.imm { imm := .lo12 (.int64 0x1234), shift := .S0 })⟩
  match encodeInstr (fun _ => .error "no label") (fun _ => .error "no pool") ins with
  | .ok w => w == 0x9108d000#32 && (decodeWord w).map (·.op) == some .addImm
  | .error _ => false

-- ELF lowering emits `aarch64AdrPrelLo21`, `aarch64AdrPrelPgHi21`, `aarch64AddAbsLo12Nc`
-- and serializes cleanly via `emitElf64`.
#guard
  let dirs : List Directive := [
    .label "entry",
    .instr ⟨.W64, .STP (.low (.reg .X29) .W64) (.low (.reg .X30) .W64)
      { base := .low .SP .W64, off := .imm { imm := .int64 (-16), index := some .Pre } }⟩,
    .instr ⟨.W64, .ADR (.low (.reg .X0) .W64) (.label "local_tgt")⟩,
    .instr ⟨.W64, .ADR (.low (.reg .X1) .W64) (.label "ext_sym")⟩,
    .instr ⟨.W64, .ADRP (.low (.reg .X2) .W64) (.label "ext_sym")⟩,
    .instr ⟨.W64, .ADD_e (.low (.reg .X2) .W64) (.low (.reg .X2) .W64)
      (.imm { imm := .lo12 (.label "ext_sym"), shift := .S0 })⟩,
    .label "local_tgt",
    .instr ⟨.W64, .LDP (.low (.reg .X29) .W64) (.low (.reg .X30) .W64)
      { base := .low .SP .W64, off := .imm { imm := .int64 16, index := some .Post } }⟩,
    .instr ⟨.W64, .RET (.low (.reg .X30) .W64)⟩
  ]
  match lowerDirectives ["entry"] dirs false false with
  | .ok lm =>
    let kinds := lm.relocs.map (·.kind)
    kinds == [.aarch64AdrPrelLo21, .aarch64AdrPrelPgHi21, .aarch64AddAbsLo12Nc] &&
    match emitElf64 lm with
    | .ok bs => bs.size > 64
    | .error _ => false
  | .error _ => false

/--
info: 'LeanQbe.T.Target.along' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms LeanQbe.T.Target.along

#print axioms LeanQbe.T.Arm64.AsmV2.encodeInstr_sound
#assert_std3 LeanQbe.T.Arm64.AsmV2.lowerDirectives_sound

end LeanQbeTest.T.Arm64AsmV2PrereqTest
