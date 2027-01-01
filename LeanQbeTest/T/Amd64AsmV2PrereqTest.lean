module

import LeanQbe.T.TargetAlong
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.AsmV2.Codec
import LeanQbe.T.Amd64.AsmV2.XedSpec
meta import LeanQbe.T.Amd64.AsmV2.Codec
meta import LeanQbe.T.Amd64.AsmV2.XedSpec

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

open Kraken.X64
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

/-! ## S5-17 `XedSpec` 64-Bit Prefix, `DF64`/`FORCE64`/`IMMUNE66`, `GPRz`, & SIB/ASZ Regression -/

private def xedDecodeFirst? (bs : List UInt8) : Option XedDecodedInst := Id.run do
  let ba := ByteArray.mk bs.toArray
  for bIdx in [0:xedSubsetBlocks.size] do
    for fIdx in [0:24] do
      if let some inst := decodeWithForm bIdx fIdx ba then
        return some inst
  return none

-- 1. DF64(): `66 48 50` (`0x66 + REX.W + PUSH RAX`) -> REX.W=1 overrides 0x66 (`EOSZ=3`, `"RAX"`).
#guard match xedDecodeFirst? [0x66, 0x48, 0x50] with
  | some x => x.iclass == "PUSH" && x.env.get "EOSZ" == 3 &&
              (x.ops.filter (·.vis != "SUPP")).map (·.reg?) == [some "RAX"]
  | none => false

-- 2. FORCE64(): `66 FF D0` (`0x66 + CALL RAX`) -> `EOSZ=3, OSZ=0, "RAX"` (`0x66` ignored).
#guard match xedDecodeFirst? [0x66, 0xFF, 0xD0] with
  | some x => x.iclass == "CALL_NEAR" && x.env.get "EOSZ" == 3 && x.env.get "OSZ" == 0 &&
              (x.ops.filter (·.vis != "SUPP")).map (·.reg?) == [some "RAX"]
  | none => false

-- 3. IMMUNE66(): `66 F3 0F 38 F6 C0` (`0x66 + 0xF3 + ADCX/ADOX`) -> `#UD` (`none`)!
#guard (xedDecodeFirst? [0x66, 0xF3, 0x0F, 0x38, 0xF6, 0xC0]).isNone

-- 4. IMMUNE66(): `66 0F 38 F6 C0` (`ADCX EAX, EAX`) -> `OSZ=0`, `PREFIX66=1`, `EOSZ=2`!
#guard match xedDecodeFirst? [0x66, 0x0F, 0x38, 0xF6, 0xC0] with
  | some x => x.iclass == "ADCX" && x.env.get "OSZ" == 0 &&
              x.env.get "PREFIX66" == 1 && x.env.get "EOSZ" == 2
  | none => false

-- 5. GPRz_B(): `66 63 C1` (`MOVSXD AX, CX` with `EOSZ=1`) -> 16-bit `"AX"`, `"CX"`!
#guard match xedDecodeFirst? [0x66, 0x63, 0xC1] with
  | some x => x.iclass == "MOVSXD" &&
              (x.ops.filter (·.vis != "SUPP")).map (·.reg?) == [some "AX", some "CX"]
  | none => false

-- 6. Prefix loop `resetRex`:
-- `48 66 89 D8` (non-final REX before `0x66`) -> REX cleared, `MOV AX, BX` (`EOSZ=1`)!
-- `48 40 89 D8` (`REX.W` overwritten by later `REX 0x40`) -> `REXW=0`, `MOV EAX, EBX` (`EOSZ=2`)!
#guard match xedDecodeFirst? [0x48, 0x66, 0x89, 0xD8] with
  | some x => x.iclass == "MOV" && x.env.get "REX" == 0 && x.env.get "REXW" == 0 &&
              x.env.get "EOSZ" == 1 &&
              (x.ops.filter (·.vis != "SUPP")).map (·.reg?) == [some "AX", some "BX"]
  | none => false
#guard match xedDecodeFirst? [0x48, 0x40, 0x89, 0xD8] with
  | some x => x.iclass == "MOV" && x.env.get "REX" == 1 && x.env.get "REXW" == 0 &&
              x.env.get "EOSZ" == 2 &&
              (x.ops.filter (·.vis != "SUPP")).map (·.reg?) == [some "EAX", some "EBX"]
  | none => false

-- 7. 64-bit `0x2E`/`0x3E` set `HINT` (`SEG_OVD = 0`), while `0x64` sets `SEG_OVD = 4`:
#guard match xedDecodeFirst? [0x2E, 0x90] with
  | some x => x.iclass == "NOP" && x.env.get "HINT" == 1 && x.env.get "SEG_OVD" == 0
  | none => false
#guard match xedDecodeFirst? [0x64, 0x90] with
  | some x => x.iclass == "NOP" && x.env.get "SEG_OVD" == 4
  | none => false

-- 8. `evalXedMem`: `67 8B 00` (`ASZ=1`) -> 32-bit base `"EAX"`, and
-- `48 8B 04 64` (`SIB = 0x64`: `scale_bits = 1`, `index = 4` none, `base = RSP`) -> `scale = 1`!
#guard match xedDecodeFirst? [0x67, 0x8B, 0x00] with
  | some x => (x.ops.filter (·.vis != "SUPP")).map (·.mem?) ==
              [none,
               some { base? := some "EAX", index? := none, scale := 1, disp := 0, dispWidth := 0 }]
  | none => false
#guard match xedDecodeFirst? [0x48, 0x8B, 0x04, 0x64] with
  | some x => (x.ops.filter (·.vis != "SUPP")).map (·.mem?) ==
              [none,
               some { base? := some "RSP", index? := none, scale := 1, disp := 0, dispWidth := 0 }]
  | none => false

end LeanQbeTest.T.Amd64AsmV2PrereqTest
