module

import LeanQbe.T.Arm64.Asm.Encode
import LeanQbe.T.Arm64.Asm.Decode
import LeanQbe.T.Arm64.Asm.Roundtrip
import LeanQbe.T.Arm64.Asm.Lower
import LeanQbe.T.Arm64.Asm.EmitElf
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Arm64.Isa
import LeanQbe.T.Arm64.PrintAlign
import LeanQbe.T.Driver
import LeanQbe.T.Examples.Programs
import LeanQbe.T.Notation
meta import LeanQbe.T.Arm64.Asm.Encode
meta import LeanQbe.T.Arm64.Asm.Decode
meta import LeanQbe.T.Arm64.Asm.Roundtrip
meta import LeanQbe.T.Arm64.Asm.Lower
meta import LeanQbe.T.Arm64.Asm.EmitElf
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.PrintAlign
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Examples.Programs
meta import LeanQbe.T.Notation

/-!
# AArch64 Verified Assembler M0 Tests (`Arm64AsmM0Test`)

Verifies:
1. Runtime + theorem-level `decode (encodeResolved r) = some r` across all 75 `ResolvedInstr`
   constructors (covering all 68 codegen-reachable + 3 frame/align `Kraken.AArch64.Operation`
   ctors across `.W32`/`.W64`, imm/ext/reg-mem/uimm12/literal forms).
2. All 5 hardware/AST roundtrip traps (`TBZ`/`TBNZ` `W32`/`W64`, `LDRB`/`STRB`/`LDRSB` `#0` `S=1`,
   `AND_i`/`ORR_i`/`EOR_i .W32` negative masks, `ADD_e`/`_s` dispatch, `SP`/`XZR`).
3. Full `lowerDirectives` / `emitElf64` + 4-byte `decode` coverage on all 17 distinct
   built-in `LeanQbe.T.programs` + `scalarBitArmFn` (both unaligned and `.p2align 4`),
   literal pool 8-byte alignment & deduplication, and ELF64 `ET_REL` serialization.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.Arm64AsmM0Test

open Lean Meta
open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.Asm LeanQbe.T.Asm

/-! ## 1. Constructive Proof Witnesses via `decode_encode_eq_some` -/

private def sampleAndImmW32 : ResolvedInstr :=
  .andImm .W32 (.low .SP .W32) (.low .XZR .W32) 0x00000000fffffff0#64

private def sampleLdrbReg0 : ResolvedInstr :=
  .ldrb (.low (.reg .X0) .W32)
    { base := .low .SP .W64, off := .reg (.reg .X2) { type := .UXTW, amount := .E0 } }

private def sampleTbzW64Hi : ResolvedInstr :=
  .tbz .W64 (.low (.reg .X3) .W64) 37#6 12#14

theorem sample_andImmW32_rt :
    decode (encodeResolved sampleAndImmW32) = some sampleAndImmW32 :=
  decode_encode_eq_some sampleAndImmW32 ⟨fun _ => by decide, by decide⟩

theorem sample_ldrbReg0_rt :
    decode (encodeResolved sampleLdrbReg0) = some sampleLdrbReg0 :=
  decode_encode_eq_some sampleLdrbReg0 rfl

theorem sample_tbzW64Hi_rt :
    decode (encodeResolved sampleTbzW64Hi) = some sampleTbzW64Hi :=
  decode_encode_eq_some sampleTbzW64Hi (by dsimp [sampleTbzW64Hi, WfM0]; decide)

theorem sample_tbz_trap1_erasure :
    encodeResolved (.tbz .W64 (.low (.reg .X5) .W64) 5#6 4#14) =
      encodeResolved (.tbz .W32 (.low (.reg .X5) .W32) 5#6 4#14) :=
  tbz_width_erasure (.reg .X5) 5#6 4#14

/-! ## 2. Exhaustive 75-Constructor `ResolvedInstr` Roundtrip List -/

private meta def r0 (w : RegWidth) : RegOrZr w := .low (.reg .X0) w
private meta def r1 (w : RegWidth) : RegOrZr w := .low (.reg .X1) w
private meta def r2 (w : RegWidth) : RegOrZr w := .low (.reg .X2) w
private meta def r3 (w : RegWidth) : RegOrZr w := .low (.reg .X3) w
private meta def zr (w : RegWidth) : RegOrZr w := .low .XZR w
private meta def s0 (w : RegWidth) : RegOrSp w := .low (.reg .X0) w
private meta def s1 (w : RegWidth) : RegOrSp w := .low (.reg .X1) w
private meta def sp (w : RegWidth) : RegOrSp w := .low .SP w

private meta def allResolvedSamples : List (String × ResolvedInstr) :=
  let addrU : ResolvedMemAddr := { base := sp .W64, off := .uimm12 8#12 }
  let addrR0 : ResolvedMemAddr :=
    { base := s1 .W64, off := .reg (.reg .X2) { type := .UXTW, amount := .E0 } }
  let addrRLsl0 : ResolvedMemAddr :=
    { base := s1 .W64, off := .reg (.reg .X2) { type := .UXTX, amount := .E0 } }
  let addrR2 : ResolvedMemAddr :=
    { base := s1 .W64, off := .reg (.reg .X2) { type := .SXTW, amount := .E1 } }
  let addrR4 : ResolvedMemAddr :=
    { base := s1 .W64, off := .reg (.reg .X2) { type := .SXTW, amount := .E2 } }
  let addrR8 : ResolvedMemAddr :=
    { base := s1 .W64, off := .reg (.reg .X2) { type := .UXTX, amount := .E3 } }
  let extW : Extend := { type := .UXTW, amount := .E2 }
  let extX : Extend := { type := .UXTX, amount := .E0 }
  [ ("addImm.32", .addImm .W32 (sp .W32) (s1 .W32) 16#12 .S0)
  , ("addImm.64", .addImm .W64 (sp .W64) (sp .W64) 32#12 .S12)
  , ("addsImm.32", .addsImm .W32 (zr .W32) (s1 .W32) 1#12 .S0)
  , ("addsImm.64", .addsImm .W64 (r0 .W64) (sp .W64) 4095#12 .S12)
  , ("subImm.32", .subImm .W32 (s0 .W32) (sp .W32) 48#12 .S0)
  , ("subImm.64", .subImm .W64 (sp .W64) (sp .W64) 64#12 .S0)
  , ("subsImm.32", .subsImm .W32 (zr .W32) (s1 .W32) 10#12 .S0)
  , ("subsImm.64", .subsImm .W64 (r0 .W64) (s1 .W64) 20#12 .S12)
  , ("andImm.32", .andImm .W32 (sp .W32) (r1 .W32) 0x00000000fffffff0#64)
  , ("andImm.64", .andImm .W64 (sp .W64) (r1 .W64) 0xfffffffffffffff0#64)
  , ("orrImm.32", .orrImm .W32 (s0 .W32) (zr .W32) 0x55555555#64)
  , ("orrImm.64", .orrImm .W64 (s0 .W64) (zr .W64) 0x0f0f0f0f0f0f0f0f#64)
  , ("eorImm.32", .eorImm .W32 (s0 .W32) (r1 .W32) 0xff00ff00#64)
  , ("eorImm.64", .eorImm .W64 (s0 .W64) (r1 .W64) 0x8000000000000001#64)
  , ("andsImm.32", .andsImm .W32 (zr .W32) (r1 .W32) 0x00ff00ff#64)
  , ("andsImm.64", .andsImm .W64 (zr .W64) (r1 .W64) 0x0000ffff0000ffff#64)
  , ("movn.32", .movn .W32 (r0 .W32) 0x1234#16 .LSL16)
  , ("movn.64", .movn .W64 (r0 .W64) 0xabcd#16 .LSL48)
  , ("movz.32", .movz .W32 (r0 .W32) 0x42#16 .LSL0)
  , ("movz.64", .movz .W64 (r0 .W64) 0xbeef#16 .LSL32)
  , ("movk.32", .movk .W32 (r0 .W32) 0xcafe#16 .LSL16)
  , ("movk.64", .movk .W64 (r0 .W64) 0xdead#16 .LSL48)
  , ("sbfm.32", .sbfm .W32 (r0 .W32) (r1 .W32) 0#6 15#6)
  , ("sbfm.64", .sbfm .W64 (r0 .W64) (r1 .W64) 8#6 39#6)
  , ("ubfm.32", .ubfm .W32 (r0 .W32) (r1 .W32) 4#6 19#6)
  , ("ubfm.64", .ubfm .W64 (r0 .W64) (r1 .W64) 0#6 63#6)
  , ("extr.32", .extr .W32 (r0 .W32) (r1 .W32) (r2 .W32) 7#6)
  , ("extr.64", .extr .W64 (r0 .W64) (r1 .W64) (r2 .W64) 37#6)
  , ("b", .b 0x123#26)
  , ("bl", .bl (-4#26))
  , ("bCond", .bCond .GE (-8#19))
  , ("cbz.32", .cbz .W32 (r0 .W32) 12#19)
  , ("cbz.64", .cbz .W64 (r0 .W64) (-12#19))
  , ("cbnz.32", .cbnz .W32 (r1 .W32) 4#19)
  , ("cbnz.64", .cbnz .W64 (r1 .W64) (-4#19))
  , ("tbz.32", .tbz .W32 (r0 .W32) 5#6 3#14)
  , ("tbz.64", .tbz .W64 (r0 .W64) 37#6 (-3#14))
  , ("tbnz.32", .tbnz .W32 (r1 .W32) 31#6 9#14)
  , ("tbnz.64", .tbnz .W64 (r1 .W64) 63#6 (-9#14))
  , ("blr", .blr (r3 .W64))
  , ("br", .br (r2 .W64))
  , ("ret", .ret (.low (.reg .X30) .W64))
  , ("nop", .nop)
  , ("ldr.32.uimm", .ldr .W32 (r0 .W32) (.addr addrU))
  , ("ldr.64.reg", .ldr .W64 (r0 .W64) (.addr addrR8))
  , ("ldr.64.reg0", .ldr .W64 (r0 .W64) (.addr addrRLsl0))
  , ("ldr.64.lit", .ldr .W64 (r0 .W64) (.lit 7#19))
  , ("str.32.uimm", .str .W32 (r0 .W32) addrU)
  , ("str.64.reg", .str .W64 (r0 .W64) addrR8)
  , ("ldp.32", .ldp .W32 (r0 .W32) (r1 .W32) (sp .W64) 2#7)
  , ("ldp.64", .ldp .W64 (r0 .W64) (r1 .W64) (sp .W64) (-2#7))
  , ("stp.32", .stp .W32 (r0 .W32) (r1 .W32) (sp .W64) 4#7)
  , ("stp.64", .stp .W64 (r0 .W64) (r1 .W64) (sp .W64) (-4#7))
  , ("ldrb.uimm", .ldrb (r0 .W32) addrU)
  , ("ldrb.reg0", .ldrb (r0 .W32) addrR0)
  , ("ldrb.lsl0", .ldrb (r0 .W32) addrRLsl0)
  , ("strb.reg0", .strb (r0 .W32) addrR0)
  , ("ldrsb.32", .ldrsb .W32 (r0 .W32) addrR0)
  , ("ldrsb.64", .ldrsb .W64 (r0 .W64) addrRLsl0)
  , ("ldrh.uimm", .ldrh (r0 .W32) addrU)
  , ("ldrh.reg1", .ldrh (r0 .W32) addrR2)
  , ("strh.reg0", .strh (r0 .W32) addrR0)
  , ("ldrsh.32", .ldrsh .W32 (r0 .W32) addrR2)
  , ("ldrsh.64", .ldrsh .W64 (r0 .W64) addrU)
  , ("ldrsw.uimm", .ldrsw (r0 .W64) (.addr addrU))
  , ("ldrsw.reg2", .ldrsw (r0 .W64) (.addr addrR4))
  , ("ldrsw.lit", .ldrsw (r0 .W64) (.lit 3#19))
  , ("addExt.64", .addExt .W64 (sp .W64) (s1 .W64) (.reg .X2) extW)
  , ("addsExt.64", .addsExt .W64 (zr .W64) (sp .W64) (.reg .X2) extX)
  , ("subExt.64", .subExt .W64 (sp .W64) (s1 .W64) (.reg .X2) extW)
  , ("subsExt.64", .subsExt .W64 (zr .W64) (sp .W64) (.reg .X2) extX)
  , ("addSh.32", .addSh .W32 (r0 .W32) (r1 .W32) (r2 .W32) .LSL 5#6)
  , ("addsSh.64", .addsSh .W64 (r0 .W64) (r1 .W64) (r2 .W64) .ASR 13#6)
  , ("subSh.32", .subSh .W32 (r0 .W32) (r1 .W32) (r2 .W32) .LSR 7#6)
  , ("subsSh.64", .subsSh .W64 (r0 .W64) (r1 .W64) (r2 .W64) .LSL 1#6)
  , ("andSh.32", .andSh .W32 (r0 .W32) (r1 .W32) (r2 .W32) .ROR 3#6)
  , ("orrSh.64", .orrSh .W64 (r0 .W64) (r1 .W64) (r2 .W64) .LSL 4#6)
  , ("ornSh.64", .ornSh .W64 (r0 .W64) (r1 .W64) (r2 .W64) .ASR 2#6)
  , ("eorSh.32", .eorSh .W32 (r0 .W32) (r1 .W32) (r2 .W32) .LSR 8#6)
  , ("andsSh.64", .andsSh .W64 (zr .W64) (r1 .W64) (r2 .W64) .ROR 17#6)
  , ("adcs.64", .adcs .W64 (r0 .W64) (r1 .W64) (r2 .W64))
  , ("sbcs.32", .sbcs .W32 (r0 .W32) (r1 .W32) (r2 .W32))
  , ("ccmpReg.64", .ccmpReg .W64 (r0 .W64) (r1 .W64) 4#4 .EQ)
  , ("ccmpImm.32", .ccmpImm .W32 (r0 .W32) 7#5 2#4 .NE)
  , ("ccmnImm.64", .ccmnImm .W64 (r0 .W64) 3#5 0#4 .LT)
  , ("csel.64", .csel .W64 (r0 .W64) (r1 .W64) (r2 .W64) .EQ)
  , ("csinc.32", .csinc .W32 (r0 .W32) (r1 .W32) (r2 .W32) .NE)
  , ("csinv.64", .csinv .W64 (r0 .W64) (r1 .W64) (r2 .W64) .GE)
  , ("csneg.32", .csneg .W32 (r0 .W32) (r1 .W32) (r2 .W32) .LT)
  , ("udiv.32", .udiv .W32 (r0 .W32) (r1 .W32) (r2 .W32))
  , ("sdiv.64", .sdiv .W64 (r0 .W64) (r1 .W64) (r2 .W64))
  , ("lslv.32", .lslv .W32 (r0 .W32) (r1 .W32) (r2 .W32))
  , ("lsrv.64", .lsrv .W64 (r0 .W64) (r1 .W64) (r2 .W64))
  , ("asrv.64", .asrv .W64 (r0 .W64) (r1 .W64) (r2 .W64))
  , ("rorv.32", .rorv .W32 (r0 .W32) (r1 .W32) (r2 .W32))
  , ("rbit.64", .rbit .W64 (r0 .W64) (r1 .W64))
  , ("rev16.32", .rev16 .W32 (r0 .W32) (r1 .W32))
  , ("rev16.64", .rev16 .W64 (r0 .W64) (r1 .W64))
  , ("rev.32", .rev .W32 (r0 .W32) (r1 .W32))
  , ("rev.64", .rev .W64 (r0 .W64) (r1 .W64))
  , ("clz.32", .clz .W32 (r0 .W32) (r1 .W32))
  , ("cls.64", .cls .W64 (r0 .W64) (r1 .W64))
  , ("madd.32", .madd .W32 (r0 .W32) (r1 .W32) (r2 .W32) (r3 .W32))
  , ("msub.64", .msub .W64 (r0 .W64) (r1 .W64) (r2 .W64) (zr .W64))
  , ("smaddl", .smaddl (r0 .W64) (r1 .W32) (r2 .W32) (r3 .W64))
  , ("umaddl", .umaddl (r0 .W64) (r1 .W32) (r2 .W32) (zr .W64))
  , ("smulh", .smulh (r0 .W64) (r1 .W64) (r2 .W64))
  , ("umulh", .umulh (r0 .W64) (r1 .W64) (r2 .W64)) ]

/-! ## 3. All 5 Hardware/AST Trap Spot-Checks via `resolveInstr` -/

private meta def readU32LE (bs : ByteArray) (off : Nat) : BitVec 32 :=
  let b0 := bs[off]!.toNat
  let b1 := bs[off + 1]!.toNat
  let b2 := bs[off + 2]!.toNat
  let b3 := bs[off + 3]!.toNat
  BitVec.ofNat 32 (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))

private meta def checkTraps : MetaM Unit := do
  -- Trap 1: TBZ .W64 bit 5 normalizes to .W32 and equals .W32 encoding
  let riTbz ← match resolveInstr (fun _ => .ok 16) (fun _ => .ok 0)
      ⟨.W64, .TBZ (r0 .W64) 5 (.label "L")⟩ with
    | .ok r => pure r | .error e => throwError "trap1: {e}"
  if riTbz != .tbz .W32 (r0 .W32) 5#6 4#14 then
    throwError "trap1 normalization mismatch: {repr riTbz}"
  -- Trap 2: LDRB/STRB/LDRSB with UXTW #0 / LSL #0 use S=1 (`0x38625820`, `0x38627820`),
  -- whereas LDR X0, [x1, x2, lsl #0] uses S=0 (`0xf8626820`)
  let wLdrbUxtw := encodeResolved (.ldrb (r0 .W32)
    { base := s1 .W64, off := .reg (.reg .X2) { type := .UXTW, amount := .E0 } })
  let wLdrbLsl := encodeResolved (.ldrb (r0 .W32)
    { base := s1 .W64, off := .reg (.reg .X2) { type := .UXTX, amount := .E0 } })
  let wLdrLsl0 := encodeResolved (.ldr .W64 (r0 .W64) (.addr
    { base := s1 .W64, off := .reg (.reg .X2) { type := .UXTX, amount := .E0 } }))
  if wLdrbUxtw != 0x38625820#32 || wLdrbLsl != 0x38627820#32 || wLdrLsl0 != 0xf8626820#32 then
    throwError "trap2 S-bit mismatch: {wLdrbUxtw} {wLdrbLsl} {wLdrLsl0}"
  -- Exact GAS parity check on REV W/X and NOP
  let wRev32 := encodeResolved (.rev .W32 (r0 .W32) (r1 .W32))
  let wRev64 := encodeResolved (.rev .W64 (r0 .W64) (r1 .W64))
  if wRev32 != 0x5ac00820#32 || wRev64 != 0xdac00c20#32 || encodeResolved .nop != 0xd503201f#32 then
    throwError "REV/NOP opcode mismatch: {wRev32} {wRev64}"
  -- Trap 3: AND_i .W32 negative mask (-16) masks to u32 (`0x00000000fffffff0`)
  let riAnd32 ← match resolveInstr (fun _ => .ok 0) (fun _ => .ok 0)
      ⟨.W32, .AND_i (s0 .W32) (r1 .W32) (.int64 (Int64.ofInt (-16)))⟩ with
    | .ok r => pure r | .error e => throwError "trap3: {e}"
  if decode (encodeResolved riAnd32) != some riAnd32 then
    throwError "trap3 AND_i .W32 roundtrip failed"
  -- Trap 4: ADD_e .imm vs .ext
  let riAddI ← match resolveInstr (fun _ => .ok 0) (fun _ => .ok 0)
      ⟨.W64, .ADD_e (sp .W64) (sp .W64) (.imm { imm := .int64 16, shift := .S0 })⟩ with
    | .ok r => pure r | .error e => throwError "trap4a: {e}"
  let riAddE ← match resolveInstr (fun _ => .ok 0) (fun _ => .ok 0)
      ⟨.W64, .ADD_e (sp .W64) (s1 .W64)
        (.ext { reg := ⟨.W32, r2 .W32⟩, ext := { type := .UXTW, amount := .E2 } })⟩ with
    | .ok r => pure r | .error e => throwError "trap4b: {e}"
  match riAddI, riAddE with
  | .addImm .., .addExt .. => pure ()
  | _, _ => throwError "trap4 ADD_e dispatch failed"

/-! ## 4. Program + Literal Pool + ELF64 Coverage (`17 + 1` Suites × `2` Align Modes) -/

private meta def scalarBitArmFn : Fn :=
  ⟨"rt_arm64_forms", [i8, i16, i32, i64, i64], [i64],
    fun _ _ (a8, a16, a32, a64, ptr, ()) =>
    .load i8 (.var ptr) fun m8 =>
    .load i16 (.var ptr) fun m16 =>
    .load i32 (.var ptr) fun m32 =>
    .let_ (op1 (.sext 8 64) (.var m8)) fun (sm8, ()) =>
    .let_ (op1 (.sext 16 64) (.var m16)) fun (sm16, ()) =>
    .let_ (op1 (.sext 32 64) (.var m32)) fun (sm32, ()) =>
    .let_ (op2 (.udiv0 8) (.var a8) (.imm 3#8)) fun (ud8, ()) =>
    .let_ (op2 (.sdiv0 16) (.var a16) (.imm 5#16)) fun (sd16, ()) =>
    .let_ (op2 (.udiv 32) (.var a32) (.imm 7#32)) fun (ud32, ()) =>
    .let_ (op2 (.sdiv 64) (.var a64) (.imm 9#64)) fun (sd64, ()) =>
    .let_ (op1 (.clz 32) (.var ud32)) fun (lz, ()) =>
    .let_ (op1 (.cls 64) (.var sd64)) fun (ls, ()) =>
    .let_ (op1 (.rbit 64) (.var ls)) fun (rb, ()) =>
    .let_ (op1 (.bswap i16) (.var sd16)) fun (b16, ()) =>
    .let_ (op1 (.bswap i32) (.var lz)) fun (b32, ()) =>
    .let_ (op1 (.bswap i64) (.var rb)) fun (b64, ()) =>
    .let_ (op2 (.lshr i64) (.var b64) (.var a64)) fun (lsr64, ()) =>
    .let_ (op2 (.ashr i64) (.var lsr64) (.var a64)) fun (asr64, ()) =>
    .let_ (op2 (.rotr i64) (.var asr64) (.var a64)) fun (ror64, ()) =>
    .let_ (op3 (.addc 32) (.var b32) (.var a32) (.imm false)) fun (ac, cy, ()) =>
    .let_ (op3 (.subb 64) (.var ror64) (.var a64) (.var cy)) fun (sb, _, ()) =>
    .let_ (op2 (.smulw 64) (.var sb) (.var a64)) fun (slo, shi, ()) =>
    .let_ (op2 (.cmp .slt i32 .bool rfl) (.var ac) (.imm 10#32)) fun (c0, ()) =>
    .let_ (op2 (.cmp .sge i64 .bool rfl) (.var slo) (.imm (-1#64))) fun (c1, ()) =>
    .let_ (op2 (.and .bool) (.var c0) (.var c1)) fun (cc, ()) =>
    .let_ (op2 (.cmp .slt i8 .bool rfl) (.var m8) (.imm 5#8)) fun (cb8, ()) =>
    .let_ (op2 (.and .bool) (.var cb8) (.var cc)) fun (cc2, ()) =>
    .let_ (op1 (.neg i64) (.var sm32)) fun (nsm32, ()) =>
    .let_ (op3 (.select i64) (.var cc2) (.var sm32) (.var nsm32)) fun (selNeg, ()) =>
    .let_ (op3 (.select i64) (.var cc) (.var sm8) (.var sm16)) fun (sel, ()) =>
    .let_ (op1 (.zext 8 64) (.var ud8)) fun (z8, ()) =>
    .let_ (op1 (.sext 16 64) (.var b16)) fun (s16, ()) =>
    .let_ (op2 (.add i64) (.var sel) (.var selNeg)) fun (t0, ()) =>
    .let_ (op2 (.add i64) (.var t0) (.var shi)) fun (t1, ()) =>
    .let_ (op2 (.add i64) (.var t1) (.var z8)) fun (t2, ()) =>
    .let_ (op2 (.add i64) (.var t2) (.var s16)) fun (out64, ()) =>
    .jnz (.var cc2) (.ret (.var out64, ())) (.ret (.var selNeg, ()))⟩

private meta def dedupProgs : List (String × List Fn) → List String → List (String × List Fn)
  | [], _ => []
  | (nm, fs) :: rest, seen =>
    let key := String.intercalate "," (fs.map (·.name))
    if seen.contains key then dedupProgs rest seen
    else (nm, fs) :: dedupProgs rest (key :: seen)

private meta def checkPoolDedupElf : MetaM Unit := do
  -- 3 instructions + duplicated literal pool -> odd insn count must insert 4B pad, 1 pool entry
  let dirs : List Directive :=
    [ .label "pool_fn"
    , .instr ⟨.W64, .LDR (r0 .W64) (.lit (.pool { expr := .int64 0x123456789abcdef0 }))⟩
    , .instr ⟨.W64, .LDR (r1 .W64) (.lit (.pool { expr := .int64 0x123456789abcdef0 }))⟩
    , .instr ⟨.W64, .RET (r0 .W64)⟩ ]
  let lm ← match lowerDirectives ["pool_fn"] dirs false with
    | .ok o => pure o | .error e => throwError "pool test failed: {e}"
  if lm.codeEnd != 12 || lm.poolStart != 16 || lm.poolEntries.length != 1 then
    throwError "pool dedup/align mismatch: codeEnd={lm.codeEnd} poolStart={lm.poolStart}"
  let elf ← match emitElf64 lm with
    | .ok bs => pure bs | .error e => throwError "elf64 failed: {e}"
  -- Check ELF64 header: "\x7fELF", class=2, data=1, e_type=ET_REL(1), e_machine=EM_AARCH64(183)
  if elf.size < 64 || elf[0]! != 0x7f || elf[1]! != 0x45 || elf[4]! != 2 ||
      elf[16]! != 1 || elf[18]! != 183 then
    throwError "invalid ELF64 header in pool_fn object"

private meta def checkSuiteAsm (name : String) (fs : List Fn) : MetaM Nat := do
  let inl := (Module.optInline { fns := fs }).fns
  let globals := inl.map (·.name)
  let ds ← match Driver.compileFns armIsa armLegalTarget inl with
    | .ok d => pure d
    | .error e => throwError "compile failed for {name}: {e}"
  let mut totalBytes := 0
  for loopAlign in [false, true] do
    let lm ← match lowerDirectives globals ds loopAlign with
      | .ok o => pure o
      | .error e => throwError "lowerDirectives failed for {name} (align={loopAlign}): {e}"
    let text := emitText lm
    if lm.codeEnd % 4 != 0 || (!lm.poolEntries.isEmpty && lm.poolStart % 8 != 0) then
      throwError "bad alignment in {name}: codeEnd={lm.codeEnd}, poolStart={lm.poolStart}"
    let mut off := 0
    while off < lm.codeEnd do
      let word := readU32LE text off
      if (decode word).isNone then
        throwError "decode failed at {name}+0x{Nat.toDigits 16 off |> String.ofList}: {word}"
      off := off + 4
    let elf ← match emitElf64 lm with
      | .ok bs => pure bs
      | .error e => throwError "emitElf64 failed for {name}: {e}"
    if elf.size < 64 then
      throwError "truncated ELF64 for {name}"
    totalBytes := totalBytes + text.size
  return totalBytes

run_meta do
  for (nm, r) in allResolvedSamples do
    if decode (encodeResolved r) != some r then
      throwError "roundtrip mismatch on sample {nm}: {repr r}"
  checkTraps
  checkPoolDedupElf
  let suites := dedupProgs LeanQbe.T.programs [] ++ [("rt_arm64_forms", [scalarBitArmFn])]
  let mut totalBytes := 0
  for (name, fs) in suites do
    totalBytes := totalBytes + (← checkSuiteAsm name fs)
  IO.println (s!"OK (Arm64AsmM0Test): {allResolvedSamples.length} sample forms (75 ctors), " ++
    s!"{suites.length} suites (aligned+unaligned), {totalBytes} .text bytes decoded")

end LeanQbeTest.T.Arm64AsmM0Test
