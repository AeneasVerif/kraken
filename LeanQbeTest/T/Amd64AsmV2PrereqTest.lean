module

import LeanQbe.T.TargetAlong
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.AsmV2.Codec
meta import LeanQbe.T.Amd64.AsmV2.Codec

/-!
# Amd64 Target E1/E3, `Target.along`, and `AsmV2` Prereq Tests (`Amd64AsmV2PrereqTest`)

Arch-isolated regression tests for Readiness R8 (`P0-08`):
1. `Target.along` transport (`MachineAlong.refl`) and `x64Mach.addrBits`/`ofBits` round-trip.
2. `Amd64/AsmV2`: VEX `XMM0..XMM15` encoding prep (`encXmmVex?`, `xmmRegName`) and symbolic
   label-difference `.word` evaluation (`evalWordWithLabelsX64`).
3. Standard-axiom (`<= std3`) checks.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Amd64AsmV2PrereqTest

open LeanQbe.T LeanQbe.T.Amd64.AsmV2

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

def x64TargetRefl : Target := Amd64.x64Target.along (MachineAlong.refl Amd64.x64Target)

theorem x64_addrBits_roundtrip (bv : BitVec 64) :
    Amd64.x64Mach.addrBits (Amd64.x64Mach.ofBits bv) = bv :=
  Amd64.x64Mach.addrBits_ofBits bv

#guard xmmRegName .mm0 == some "XMM0"
#guard xmmRegName .mm15 == some "XMM15"
#guard xmmRegName .mm16 == none
#guard encXmmVex? .mm0 == some (false, 0#3, 0#4)
#guard encXmmVex? .mm15 == some (true, 7#3, 15#4)
#guard encXmmVex? .mm16 == none

#guard
  let lookup : String → Option Nat
    | "L_dst" => some 40
    | "L_base" => some 16
    | _ => none
  match evalWordWithLabelsX64 lookup 4 (.sub (.label "L_dst") (.label "L_base")) with
  | .ok bs => bs == [24, 0, 0, 0]
  | .error _ => false

/--
info: 'LeanQbe.T.Target.along' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms LeanQbe.T.Target.along

end LeanQbeTest.T.Amd64AsmV2PrereqTest
