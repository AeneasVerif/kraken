module

import LeanQbe.T.Amd64.Asm.Encode
import LeanQbe.T.Amd64.Asm.Decode
import LeanQbe.T.Amd64.Asm.Roundtrip
import LeanQbe.T.Amd64.Asm.Lower
import LeanQbe.T.Amd64.Asm.EmitElf
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.ScalarTarg
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Driver
import LeanQbe.T.Examples.Programs
import LeanQbe.T.Notation
meta import LeanQbe.T.Amd64.Asm.Encode
meta import LeanQbe.T.Amd64.Asm.Decode
meta import LeanQbe.T.Amd64.Asm.Roundtrip
meta import LeanQbe.T.Amd64.Asm.Lower
meta import LeanQbe.T.Amd64.Asm.EmitElf
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.ScalarTarg
meta import LeanQbe.T.Amd64.PrintATTAlign
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Examples.Programs
meta import LeanQbe.T.Notation

/-!
# x86-64 Verified Assembler M0 Tests (`Amd64AsmM0Test`)

Verifies:
1. Constructive theorem-level witnesses via `decode_encode_eq_some` plus runtime roundtrip
   across all 31 `ResolvedInstr` constructors (all 48 reachable `Kraken.X64.Operation` forms
   + 1..12B `.p2align 5,,12` NOPs, `.W8`/`.W16`/`.W32`/`.W64`, REX `0x40` low-byte regs, ModR/M,
   SIB, base-less `idxOnly` SIB, `rbp`/`r13` zero-disp, `ripRel`, and VEX3).
2. Monotone `short`->`near` branch relaxation, `R_X86_64_PLT32` relocations, `.p2align 5,,12`
   NOP emission, and ELF64 `ET_REL` (`EM_X86_64`) header invariants.
3. Full `lowerDirectives` / `emitElf64` + `decodeAll` byte-stream decoding across all 17
   distinct `LeanQbe.T.programs` suites (`chacha20` via `x64ScalarIsa`, rest via `x64Isa`) plus
   `scalarBitX64Fn` in both unaligned and loop-aligned modes.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.Amd64AsmM0Test

open Lean Meta
open Kraken.X64
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.Asm LeanQbe.T.Asm

/-! ## 1. Constructive Proof Witnesses via `decode_encode_eq_some` -/

private def sampleAluImm8 : ResolvedInstr :=
  .alu .add .W8 (.reg .rsi) (.imm 7#32)

private def sampleIdxOnly : ResolvedInstr :=
  .mov .W64 (.reg .r10) (.mem (.idxOnly .rbx .W32 0#32))

private def sampleRbpZero : ResolvedInstr :=
  .mov .W64 (.reg .rax) (.mem (.baseDisp .rbp (.disp8 0#8)))

private def sampleRorx : ResolvedInstr :=
  .rorx .W64 .r11 (.reg .r15) 7#8

private def sampleNop12 : ResolvedInstr :=
  .nop .n12

private def sampleNop15 : ResolvedInstr :=
  .nop .n15

theorem sample_aluImm8_rt :
    decode (encodeResolved sampleAluImm8 ++ []) = some (sampleAluImm8, []) :=
  decode_encode_eq_some sampleAluImm8
    ⟨trivial, ⟨fun _ => by decide, fun _ => by decide⟩, fun h => by cases h⟩ []

theorem sample_idxOnly_rt :
    decode (encodeResolved sampleIdxOnly ++ []) = some (sampleIdxOnly, []) :=
  decode_encode_eq_some sampleIdxOnly
    (by refine ⟨trivial, ?_, ?_⟩ <;> intro h <;> cases h) []

theorem sample_rbpZero_rt :
    decode (encodeResolved sampleRbpZero ++ []) = some (sampleRbpZero, []) :=
  decode_encode_eq_some sampleRbpZero ⟨trivial, trivial, fun h => by cases h⟩ []

theorem sample_rorx_rt :
    decode (encodeResolved sampleRorx ++ []) = some (sampleRorx, []) :=
  decode_encode_eq_some sampleRorx ⟨Or.inr rfl, trivial⟩ []

theorem sample_nop12_rt :
    decode (encodeResolved sampleNop12 ++ []) = some (sampleNop12, []) :=
  decode_encode_eq_some sampleNop12 trivial []

theorem sample_nop15_rt :
    decode (encodeResolved sampleNop15 ++ []) = some (sampleNop15, []) :=
  decode_encode_eq_some sampleNop15 trivial []

theorem sample_pushRbp_rt :
    decode (encodeResolved (.push .rbp) ++ []) = some (.push .rbp, []) :=
  decode_encode_eq_some (.push .rbp) trivial []

theorem sample_pushR12_rt :
    decode (encodeResolved (.push .r12) ++ []) = some (.push .r12, []) :=
  decode_encode_eq_some (.push .r12) trivial []

theorem sample_popRbx_rt :
    decode (encodeResolved (.pop .rbx) ++ []) = some (.pop .rbx, []) :=
  decode_encode_eq_some (.pop .rbx) trivial []

theorem sample_popR15_rt :
    decode (encodeResolved (.pop .r15) ++ []) = some (.pop .r15, []) :=
  decode_encode_eq_some (.pop .r15) trivial []

/-! ## 2. Exhaustive 31-Constructor `ResolvedInstr` & Addressing-Mode Roundtrip List -/

private meta def allResolvedSamples : List (String × ResolvedInstr) :=
  let mBase : ResolvedMemAddr := .baseDisp .rax .none
  let mRbp0 : ResolvedMemAddr := .baseDisp .rbp (.disp8 0#8)
  let mRsp8 : ResolvedMemAddr := .baseDisp .rsp (.disp8 8#8)
  let mR12 : ResolvedMemAddr := .baseDisp .r12 (.disp32 256#32)
  let mR130 : ResolvedMemAddr := .baseDisp .r13 (.disp8 0#8)
  let mSib : ResolvedMemAddr := .sib .rsp .r10 .W8 (.disp8 (-16#8))
  let mIdx : ResolvedMemAddr := .idxOnly .rbx .W32 64#32
  let mRip : ResolvedMemAddr := .ripRel (-4#32)
  [ ("alu.add.8.sil.imm", .alu .add .W8 (.reg .rsi) (.imm 7#32))
  , ("alu.or.8.rax.imm", .alu .or .W8 (.reg .rax) (.imm 0x80#32))
  , ("alu.adc.16.imm8", .alu .adc .W16 (.reg .r9) (.imm 0xfff8#32))
  , ("alu.sbb.32.rax.imm32", .alu .sbb .W32 (.reg .rax) (.imm 0x12345678#32))
  , ("alu.and.64.imm32", .alu .and .W64 (.reg .r12) (.imm 0x00ff00ff#32))
  , ("alu.sub.64.reg", .alu .sub .W64 (.mem mRsp8) (.reg .r14))
  , ("alu.xor.8.reg", .alu .xor .W8 (.reg .rsp) (.reg .rdi))
  , ("alu.cmp.64.mem", .alu .cmp .W64 (.reg .r8) (.mem mSib))
  , ("unary.not.8", .unary .not .W8 (.reg .rbp))
  , ("unary.neg.16", .unary .neg .W16 (.mem mRbp0))
  , ("unary.mul.32", .unary .mul .W32 (.reg .r10))
  , ("unary.imul1.64", .unary .imul1 .W64 (.reg .r11))
  , ("unary.div.64", .unary .div .W64 (.mem mR12))
  , ("unary.idiv.32", .unary .idiv .W32 (.reg .rcx))
  , ("inc.8", .incDec .inc .W8 (.reg .rsi))
  , ("dec.64", .incDec .dec .W64 (.mem mR130))
  , ("shift.shl.64.cl", .shift .shl .W64 (.reg .rax) .cl)
  , ("shift.shr.32.imm1", .shift .shr .W32 (.reg .r8) (.imm8 1#8))
  , ("shift.sar.64.imm", .shift .sar .W64 (.mem mBase) (.imm8 7#8))
  , ("shift.rol.16.imm", .shift .rol .W16 (.reg .rcx) (.imm8 4#8))
  , ("shift.ror.8.cl", .shift .ror .W8 (.reg .rdi) .cl)
  , ("doubleShift.shld.64.imm", .doubleShift .shld .W64 (.reg .rax) .rbx (.imm8 12#8))
  , ("doubleShift.shrd.32.cl", .doubleShift .shrd .W32 (.mem mSib) .r9 .cl)
  , ("bmi2.shlx.64", .bmi2Shift .shlx .W64 .r8 (.reg .r9) .r10)
  , ("bmi2.shrx.32", .bmi2Shift .shrx .W32 .r11 (.mem mBase) .r12)
  , ("bmi2.sarx.64", .bmi2Shift .sarx .W64 .r13 (.reg .r14) .r15)
  , ("bitcnt.popcnt.64", .bitcnt .popcnt .W64 .rsi (.reg .rdi))
  , ("bitcnt.tzcnt.32", .bitcnt .tzcnt .W32 .rcx (.mem mIdx))
  , ("bitcnt.lzcnt.16", .bitcnt .lzcnt .W16 .rax (.reg .rbx))
  , ("adcx.64", .adcCarry .adcx .W64 .rdx (.reg .r8))
  , ("adox.32", .adcCarry .adox .W32 .r9 (.mem mRip))
  , ("mov.8.reg", .mov .W8 (.reg .rsp) (.reg .rbp))
  , ("mov.16.mem", .mov .W16 (.reg .r10) (.mem mIdx))
  , ("mov.32.imm", .mov .W32 (.reg .r11) (.imm 0xdeadbeef#32))
  , ("mov.64.imm", .mov .W64 (.reg .r12) (.imm 0xfffffff0#32))
  , ("mov.64.mem.imm", .mov .W64 (.mem mSib) (.imm 42#32))
  , ("movAbs", .movAbs .r15 0x0123456789abcdef#64)
  , ("movsx.8.64", .movsx .W64 .W8 .rax (.reg .rsi))
  , ("movsx.16.32", .movsx .W32 .W16 .r8 (.mem mRbp0))
  , ("movsx.32.64", .movsx .W64 .W32 .r9 (.mem mRip))
  , ("movzx.8.32", .movzx .W32 .W8 .rdx (.reg .rsp))
  , ("movzx.16.64", .movzx .W64 .W16 .r10 (.mem mR12))
  , ("setcc.ne", .setcc .nz (.reg .rdi))
  , ("setcc.le.mem", .setcc .le (.mem mBase))
  , ("cmovcc.ge.64", .cmovcc .W64 .ge .r8 (.reg .r9))
  , ("cmovcc.l.16", .cmovcc .W16 .l .rax (.mem mSib))
  , ("lea.64.sib", .lea .W64 .r14 mSib)
  , ("lea.32.rip", .lea .W32 .rbx mRip)
  , ("test.8.rax.imm", .test .W8 (.reg .rax) (.imm 1#32))
  , ("test.32.mem.imm", .test .W32 (.mem mBase) (.imm 0x100#32))
  , ("test.64.reg", .test .W64 (.reg .r12) (.reg .r13))
  , ("imul2.64.reg", .imul2 .W64 .r8 (.reg .r9))
  , ("imul2.32.mem", .imul2 .W32 .rax (.mem mSib))
  , ("imul2.64.imm8", .imul2 .W64 .rbx (.imm 0xfffffffc#32))
  , ("imul2.32.imm32", .imul2 .W32 .rcx (.imm 0x12345#32))
  , ("bswap.32", .bswap .W32 .r8)
  , ("bswap.64", .bswap .W64 .r15)
  , ("rorx.32", .rorx .W32 .rax (.mem mBase) 5#8)
  , ("rorx.64", .rorx .W64 .r11 (.reg .r12) 19#8)
  , ("mulx.32", .mulx .W32 .rdx .rax (.reg .rcx))
  , ("mulx.64", .mulx .W64 .r13 .r14 (.mem mSib))
  , ("jcc8", .jcc8 .z 12#8)
  , ("jcc32", .jcc32 .nz (-64#32))
  , ("jmp8", .jmp8 (-8#8))
  , ("jmp32", .jmp32 0x1000#32)
  , ("jmpInd.reg", .jmpInd (.reg .r11))
  , ("jmpInd.mem", .jmpInd (.mem mBase))
  , ("call32", .call32 (-32#32))
  , ("callInd.reg", .callInd (.reg .rax))
  , ("callInd.mem", .callInd (.mem mRsp8))
  , ("push.rbp", .push .rbp)
  , ("push.r12", .push .r12)
  , ("pop.rbx", .pop .rbx)
  , ("pop.r15", .pop .r15)
  , ("ret", .ret)
  , ("nop.1", .nop .n1)
  , ("nop.2", .nop .n2)
  , ("nop.3", .nop .n3)
  , ("nop.4", .nop .n4)
  , ("nop.5", .nop .n5)
  , ("nop.6", .nop .n6)
  , ("nop.7", .nop .n7)
  , ("nop.8", .nop .n8)
  , ("nop.9", .nop .n9)
  , ("nop.10", .nop .n10)
  , ("nop.11", .nop .n11)
  , ("nop.12", .nop .n12)
  , ("nop.13", .nop .n13)
  , ("nop.14", .nop .n14)
  , ("nop.15", .nop .n15) ]

/-! ## 3. Hardware Trap, Branch Relaxation & Relocation Checks -/

private meta def checkTrapsAndRelocs : MetaM Unit := do
  -- Trap 1: 8-bit low GPR (%spl/%bpl/%sil/%dil) requires REX `0x40`, whereas %al does not.
  if expectedRex? (.alu .add .W8 (.reg .rsi) (.imm 1#32)) != some 0x40 then
    throwError "expected REX 0x40 for %sil ALU"
  if expectedRex? (.alu .add .W8 (.reg .rax) (.imm 1#32)) != none then
    throwError "expected none REX for %al ALU imm8"
  -- Trap 2: monotone branch relaxation across >127B span + R_X86_64_PLT32 on external call/jmp
  let mut dirs : List Directive := [.label "rel_fn", .instr (.regular .W64 .W64 (.jcc .z "L_far"))]
  for _ in [0:46] do
    dirs := dirs ++
      [.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.reg (.low .rcx .W64))))]
  dirs := dirs ++
    [ .label "L_far"
    , .instr (.regular .W64 .W64 (.call (.rel (.label "ext_sym"))))
    , .instr (.regular .W64 .W64 (.jmp (.rel (.label "ext_tail"))))
    , .instr (.regular .W64 .W64 .ret) ]
  let lm ← match lowerDirectives ["rel_fn"] dirs false with
    | .ok o => pure o | .error e => throwError "rel_fn lower failed: {e}"
  if lm.relocs.length != 2 ||
      lm.relocs.any (fun r => r.kind != .x86_64Plt32 || r.addend != -4) then
    throwError "expected 2 R_X86_64_PLT32 relocs with addend -4"
  match decodeAll (emitText lm).toList with
  | none => throwError "decodeAll failed on rel_fn"
  | some insns =>
    match insns[0]? with
    | some (.jcc32 .z _) => pure ()
    | other => throwError "expected relaxed jcc32, got {repr other}"
  let elf ← match emitElf64 lm with
    | .ok bs => pure bs | .error e => throwError "rel_fn elf64 failed: {e}"
  -- Check ELF64 header: "\x7fELF", class=2, ET_REL=1, EM_X86_64=62
  if elf.size < 64 || elf[0]! != 0x7f || elf[1]! != 0x45 || elf[4]! != 2 ||
      elf[16]! != 1 || elf[18]! != 62 then
    throwError "invalid ELF64 header in x64 object"

/-! ## 4. Program + Loop Alignment + `decodeAll` Coverage (`17 + 1` Suites) -/

private meta def scalarBitX64Fn : Fn :=
  ⟨"rt_x64_forms", [i8, i16, i32, i64, i64], [i64],
    fun _ _ (a8, a16, a32, a64, ptr, ()) =>
    .load i8 (.var ptr) fun m8 =>
    .load i16 (.var ptr) fun m16 =>
    .load i32 (.var ptr) fun m32 =>
    .let_ (op1 (.sext 8 64) (.var m8)) fun (sm8, ()) =>
    .let_ (op1 (.sext 16 64) (.var m16)) fun (sm16, ()) =>
    .let_ (op1 (.sext 32 64) (.var m32)) fun (sm32, ()) =>
    .let_ (op2 (.udiv 8) (.var a8) (.imm 3#8)) fun (ud8, ()) =>
    .let_ (op2 (.sdiv 16) (.var a16) (.imm 5#16)) fun (sd16, ()) =>
    .let_ (op2 (.udiv 32) (.var a32) (.imm 7#32)) fun (ud32, ()) =>
    .let_ (op2 (.sdiv 64) (.var a64) (.imm 9#64)) fun (sd64, ()) =>
    .let_ (op1 (.clz 32) (.var ud32)) fun (lz, ()) =>
    .let_ (op1 (.ctz 64) (.var sd64)) fun (tz, ()) =>
    .let_ (op1 (.popcnt 64) (.var tz)) fun (pc, ()) =>
    .let_ (op1 (.bswap i16) (.var sd16)) fun (b16, ()) =>
    .let_ (op1 (.bswap i32) (.var lz)) fun (b32, ()) =>
    .let_ (op1 (.bswap i64) (.var pc)) fun (b64, ()) =>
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

private meta def checkSuiteAsm (name : String) (fs : List Fn) : MetaM Nat := do
  let inl := (Module.optInline { fns := fs }).fns
  let globals := inl.map (·.name)
  let ds ←
    if name == "chacha20" then
      match Driver.compileFns x64ScalarIsa x64ScalarLegalTarget inl with
      | .ok d => pure d
      | .error e => throwError "compile failed for {name}: {e}"
    else
      match Driver.compileFns x64Isa x64LegalTarget inl with
      | .ok d => pure d
      | .error e => throwError "compile failed for {name}: {e}"
  let mut totalBytes := 0
  for loopAlign in [false, true] do
    let lm ← match lowerDirectives globals ds loopAlign with
      | .ok o => pure o
      | .error e => throwError "lowerDirectives failed for {name} (align={loopAlign}): {e}"
    let text := emitText lm
    if (decodeAll text.toList).isNone then
      throwError "decodeAll failed on {name} (align={loopAlign})"
    let elf ← match emitElf64 lm with
      | .ok bs => pure bs
      | .error e => throwError "emitElf64 failed for {name}: {e}"
    if elf.size < 64 then
      throwError "truncated ELF64 for {name}"
    totalBytes := totalBytes + text.size
  return totalBytes

private meta def checkPushPopAll16 : MetaM Unit := do
  let all16 : List (Reg64 × Nat) :=
    [ (.rax, 0), (.rcx, 1), (.rdx, 2), (.rbx, 3)
    , (.rsp, 4), (.rbp, 5), (.rsi, 6), (.rdi, 7)
    , (.r8,  8), (.r9,  9), (.r10, 10), (.r11, 11)
    , (.r12, 12), (.r13, 13), (.r14, 14), (.r15, 15) ]
  let dummyRip : Nat → ConstExpr → Except String (BitVec 32) := fun _ _ => .ok 0#32
  for (r, idx) in all16 do
    let expPush : List UInt8 :=
      if idx < 8 then [UInt8.ofNat (0x50 + idx)]
      else [0x41, UInt8.ofNat (0x50 + (idx - 8))]
    let expPop : List UInt8 :=
      if idx < 8 then [UInt8.ofNat (0x58 + idx)]
      else [0x41, UInt8.ofNat (0x58 + (idx - 8))]
    if encodeResolved (.push r) != expPush then
      throwError "push byte mismatch for {repr r}: got {encodeResolved (.push r)}"
    if encodeResolved (.pop r) != expPop then
      throwError "pop byte mismatch for {repr r}: got {encodeResolved (.pop r)}"
    if decode (expPush ++ [0x90]) != some (.push r, [0x90]) then
      throwError "push decode mismatch for {repr r}"
    if decode (expPop ++ [0x90]) != some (.pop r, [0x90]) then
      throwError "pop decode mismatch for {repr r}"
    let insPush1 : Instr := .regular .W64 .W64 (.push (.reg (.low r .W64)))
    let insPush2 : Instr := .regular .W64 .W64 (.push (.regOrMem (.reg (.low r .W64))))
    let insPop : Instr := .regular .W64 .W64 (.pop (.reg (.low r .W64)))
    match resolveNonBranchInstr dummyRip insPush1 with
    | .ok (.push r') => if r' != r then throwError "resolve push1 mismatch for {repr r}"
    | other => throwError "resolve push1 failed for {repr r}: {repr other}"
    match resolveNonBranchInstr dummyRip insPush2 with
    | .ok (.push r') => if r' != r then throwError "resolve push2 mismatch for {repr r}"
    | other => throwError "resolve push2 failed for {repr r}: {repr other}"
    match resolveNonBranchInstr dummyRip insPop with
    | .ok (.pop r') => if r' != r then throwError "resolve pop mismatch for {repr r}"
    | other => throwError "resolve pop failed for {repr r}: {repr other}"
  -- Non-canonical REX/prefix forms for push/pop must be rejected by decoder.
  for bad in [ [0x48, 0x50], [0x40, 0x50], [0x49, 0x50], [0x66, 0x50], [0xF3, 0x50]
             , [0x48, 0x58], [0x40, 0x58], [0x49, 0x58], [0x66, 0x58], [0xF3, 0x58] ] do
    if (decode bad).isSome then
      throwError "non-canonical push/pop bytes decoded unexpectedly: {bad}"
  -- Non-W64 push/pop must be rejected by resolver.
  if (resolveNonBranchInstr dummyRip
      (.regular .W64 .W32 (.push (.reg (.low .rax .W32))))).isOk then
    throwError "expected W32 push to be rejected"
  if (resolveNonBranchInstr dummyRip
      (.regular .W64 .W32 (.pop (.reg (.low .rax .W32))))).isOk then
    throwError "expected W32 pop to be rejected"
  -- Callee-save prologue/epilogue sequence (`pushq %rbp; pushq %rbx; pushq %r12..%r15; ...`).
  let frameDirs : List Directive :=
    [ .label "callee_save_frame"
    , .instr (.regular .W64 .W64 (.push (.reg (q .rbp))))
    , .instr (.regular .W64 .W64 (.push (.reg (q .rbx))))
    , .instr (.regular .W64 .W64 (.push (.reg (q .r12))))
    , .instr (.regular .W64 .W64 (.push (.reg (q .r13))))
    , .instr (.regular .W64 .W64 (.push (.reg (q .r14))))
    , .instr (.regular .W64 .W64 (.push (.reg (q .r15))))
    , .instr (.regular .W64 .W64 (.sub (.reg (q .rsp)) (.imm (.int64 8))))
    , .instr (.regular .W64 .W64 (.add (.reg (q .rsp)) (.imm (.int64 8))))
    , .instr (.regular .W64 .W64 (.pop (.reg (q .r15))))
    , .instr (.regular .W64 .W64 (.pop (.reg (q .r14))))
    , .instr (.regular .W64 .W64 (.pop (.reg (q .r13))))
    , .instr (.regular .W64 .W64 (.pop (.reg (q .r12))))
    , .instr (.regular .W64 .W64 (.pop (.reg (q .rbx))))
    , .instr (.regular .W64 .W64 (.pop (.reg (q .rbp))))
    , .instr (.regular .W64 .W64 .ret) ]
  let frameLm ← match lowerDirectives ["callee_save_frame"] frameDirs false with
    | .ok o => pure o | .error e => throwError "callee_save_frame lower failed: {e}"
  let frameText := emitText frameLm
  let expFrameBytes : List UInt8 :=
    [ 0x55, 0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57
    , 0x48, 0x83, 0xEC, 0x08, 0x48, 0x83, 0xC4, 0x08
    , 0x41, 0x5F, 0x41, 0x5E, 0x41, 0x5D, 0x41, 0x5C, 0x5B, 0x5D, 0xC3 ]
  if frameText.toList != expFrameBytes then
    throwError "callee_save_frame bytes mismatch: {frameText.toList}"
  if (decodeAll frameText.toList).isNone then
    throwError "decodeAll failed on callee_save_frame"

run_meta do
  for (nm, r) in allResolvedSamples do
    let bs := encodeResolved r
    if bs.isEmpty || decode (bs ++ [0x90]) != some (r, [0x90]) then
      throwError "roundtrip mismatch on sample {nm}: {repr r}"
  checkPushPopAll16
  checkTrapsAndRelocs
  let suites := dedupProgs LeanQbe.T.programs [] ++ [("rt_x64_forms", [scalarBitX64Fn])]
  let mut totalBytes := 0
  for (name, fs) in suites do
    totalBytes := totalBytes + (← checkSuiteAsm name fs)
  IO.println (s!"OK (Amd64AsmM0Test): {allResolvedSamples.length} sample forms (31 ctors), " ++
    s!"all 16 push/pop GPRs + frame, {suites.length} suites (noalign+align), " ++
    s!"{totalBytes} .text bytes decoded")

end LeanQbeTest.T.Amd64AsmM0Test
