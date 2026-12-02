import LeanQbe.T.Arm64.Asm.EmitElf
import LeanQbe.T.Arm64.Asm.Decode
import LeanQbe.T.Arm64.Isa
import LeanQbe.T.Arm64.PrintAlign
import LeanQbe.T.Driver
import LeanQbe.T.Examples.Programs
import LeanQbe.T.Notation
import Kraken.AArch64.Print

open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.Asm

private def r0 (w : RegWidth) : RegOrZr w := .low (.reg .X0) w
private def r1 (w : RegWidth) : RegOrZr w := .low (.reg .X1) w
private def r2 (w : RegWidth) : RegOrZr w := .low (.reg .X2) w
private def r3 (w : RegWidth) : RegOrZr w := .low (.reg .X3) w
private def zr (w : RegWidth) : RegOrZr w := .low .XZR w
private def s0 (w : RegWidth) : RegOrSp w := .low (.reg .X0) w
private def s1 (w : RegWidth) : RegOrSp w := .low (.reg .X1) w
private def sp (w : RegWidth) : RegOrSp w := .low .SP w

private def scalarBitArmFn : Fn :=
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

private def dedupProgs : List (String × List Fn) → List String → List (String × List Fn)
  | [], _ => []
  | (nm, fs) :: rest, seen =>
    let key := String.intercalate "," (fs.map (·.name))
    if seen.contains key then dedupProgs rest seen
    else (nm, fs) :: dedupProgs rest (key :: seen)

/-- Unit assembly snippet covering all 68 codegen-reachable + 3 (`BLR`, `BR`, `NOP`) opcodes,
all 5 traps, literal pool dedup + 8B alignment, and external `BL` relocation. -/
private def unitAllOpcodesDirs : List Directive :=
  let mU : AddrExpr := { base := sp .W64, off := .imm { imm := .int64 16, index := none } }
  let mU8 : AddrExpr := { base := sp .W64, off := .imm { imm := .int64 8, index := none } }
  let mR0 : AddrExpr :=
    { base := s1 .W64,
      off := .reg { reg := ⟨.W32, r2 .W32⟩, ext := { type := .UXTW, amount := .E0 } } }
  let mLsl0 : AddrExpr :=
    { base := s1 .W64,
      off := .reg { reg := ⟨.W64, r2 .W64⟩, ext := { type := .UXTX, amount := .E0 } } }
  let mR1 : AddrExpr :=
    { base := s1 .W64,
      off := .reg { reg := ⟨.W32, r2 .W32⟩, ext := { type := .SXTW, amount := .E1 } } }
  let mR2 : AddrExpr :=
    { base := s1 .W64,
      off := .reg { reg := ⟨.W32, r2 .W32⟩, ext := { type := .SXTW, amount := .E2 } } }
  let mR3 : AddrExpr :=
    { base := s1 .W64,
      off := .reg { reg := ⟨.W64, r2 .W64⟩, ext := { type := .UXTX, amount := .E3 } } }
  let shL : ShiftRegExpr .W64 := { reg := r2 .W64, amount := 5, shift := .LSL }
  let shW : ShiftRegExpr .W32 := { reg := r2 .W32, amount := 3, shift := .ASR }
  let extW : ExtRegExpr := { reg := ⟨.W32, r2 .W32⟩, ext := { type := .UXTW, amount := .E2 } }
  let imm0 : ImmExpr := { imm := .int64 16, shift := .S0 }
  [ .label "unit_all_m0"
  -- Class 1
  , .instr ⟨.W64, .ADD_e (sp .W64) (sp .W64) (.imm imm0)⟩
  , .instr ⟨.W64, .ADDS_e (r0 .W64) (sp .W64) (.imm imm0)⟩
  , .instr ⟨.W64, .SUB_e (sp .W64) (sp .W64) (.imm imm0)⟩
  , .instr ⟨.W64, .SUBS_e (zr .W64) (s1 .W64) (.imm imm0)⟩
  , .instr ⟨.W32, .AND_i (s0 .W32) (r1 .W32) (.int64 (Int64.ofInt (-16)))⟩
  , .instr ⟨.W64, .ORR_i (s0 .W64) (zr .W64) (.int64 0x0f0f0f0f0f0f0f0f)⟩
  , .instr ⟨.W64, .EOR_i (s0 .W64) (r1 .W64) (.int64 0x5555555555555555)⟩
  , .instr ⟨.W32, .ANDS_i (zr .W32) (r1 .W32) (.int64 0x00ff00ff)⟩
  , .instr ⟨.W32, .MOVN (r0 .W32) 0x1234 .LSL16⟩
  , .instr ⟨.W64, .MOVZ (r0 .W64) 0xbeef .LSL32⟩
  , .instr ⟨.W64, .MOVK (r0 .W64) 0xdead .LSL48⟩
  , .instr ⟨.W64, .SBFM (r0 .W64) (r1 .W64) 8 39⟩
  , .instr ⟨.W32, .UBFM (r0 .W32) (r1 .W32) 4 19⟩
  , .instr ⟨.W64, .EXTR (r0 .W64) (r1 .W64) (r2 .W64) 37⟩
  -- Class 2
  , .instr ⟨.W64, .B (.label "L_next")⟩
  , .label "L_next"
  , .instr ⟨.W64, .BL (.label "L_sub")⟩
  , .instr ⟨.W64, .BL (.label "ext_helper")⟩
  , .instr ⟨.W64, .B_cond .GE (.label "L_target")⟩
  , .instr ⟨.W32, .CBZ (r0 .W32) (.label "L_target")⟩
  , .instr ⟨.W64, .CBNZ (r1 .W64) (.label "L_target")⟩
  , .instr ⟨.W64, .TBZ (r0 .W64) 5 (.label "L_target")⟩
  , .instr ⟨.W64, .TBNZ (r1 .W64) 37 (.label "L_target")⟩
  , .instr ⟨.W64, .BLR (r3 .W64)⟩
  , .instr ⟨.W64, .BR (r2 .W64)⟩
  , .instr ⟨.W64, .NOP⟩
  -- Class 3
  , .instr ⟨.W64, .LDR (r0 .W64) (.addr mU)⟩
  , .instr ⟨.W64, .LDR (r0 .W64) (.addr mR3)⟩
  , .instr ⟨.W64, .LDR (r0 .W64) (.addr mLsl0)⟩
  , .instr ⟨.W64, .LDR (r0 .W64) (.lit (.pool { expr := .int64 0x123456789abcdef0 }))⟩
  , .instr ⟨.W64, .LDR (r1 .W64) (.lit (.pool { expr := .int64 0x123456789abcdef0 }))⟩
  , .instr ⟨.W64, .LDR (r2 .W64) (.lit (.pool { expr := .int64 0x0123456789abcdef }))⟩
  , .instr ⟨.W64, .STR (r0 .W64) mU⟩
  , .instr ⟨.W64, .LDP (r0 .W64) (r1 .W64) mU⟩
  , .instr ⟨.W64, .STP (r0 .W64) (r1 .W64) mU8⟩
  , .instr ⟨.W32, .LDRB (r0 .W32) mR0⟩
  , .instr ⟨.W32, .LDRB (r0 .W32) mLsl0⟩
  , .instr ⟨.W32, .STRB (r0 .W32) mR0⟩
  , .instr ⟨.W64, .LDRSB (r0 .W64) mR0⟩
  , .instr ⟨.W32, .LDRH (r0 .W32) mR1⟩
  , .instr ⟨.W32, .STRH (r0 .W32) mU8⟩
  , .instr ⟨.W64, .LDRSH (r0 .W64) mR1⟩
  , .instr ⟨.W64, .LDRSW (r0 .W64) (.addr mR2)⟩
  -- Class 4 & 5
  , .instr ⟨.W64, .ADD_e (sp .W64) (s1 .W64) (.ext extW)⟩
  , .instr ⟨.W64, .ADDS_e (zr .W64) (s1 .W64) (.ext extW)⟩
  , .instr ⟨.W64, .SUB_e (sp .W64) (s1 .W64) (.ext extW)⟩
  , .instr ⟨.W64, .SUBS_e (zr .W64) (s1 .W64) (.ext extW)⟩
  , .instr ⟨.W64, .ADD_s (r0 .W64) (r1 .W64) shL⟩
  , .instr ⟨.W32, .ADDS_s (r0 .W32) (r1 .W32) shW⟩
  , .instr ⟨.W64, .SUB_s (r0 .W64) (r1 .W64) shL⟩
  , .instr ⟨.W32, .SUBS_s (r0 .W32) (r1 .W32) shW⟩
  , .instr ⟨.W32, .AND_s (r0 .W32) (r1 .W32) shW⟩
  , .instr ⟨.W64, .ORR_s (r0 .W64) (r1 .W64) shL⟩
  , .instr ⟨.W64, .ORN_s (r0 .W64) (r1 .W64) shL⟩
  , .instr ⟨.W32, .EOR_s (r0 .W32) (r1 .W32) shW⟩
  , .instr ⟨.W64, .ANDS_s (zr .W64) (r1 .W64) shL⟩
  -- Class 6, 7, 8
  , .instr ⟨.W64, .ADCS (r0 .W64) (r1 .W64) (r2 .W64)⟩
  , .instr ⟨.W32, .SBCS (r0 .W32) (r1 .W32) (r2 .W32)⟩
  , .instr ⟨.W64, .CCMP_reg (r0 .W64) (r1 .W64) 4 .EQ⟩
  , .instr ⟨.W32, .CCMP_imm (r0 .W32) 7 2 .NE⟩
  , .instr ⟨.W64, .CCMN_imm (r0 .W64) 3 0 .LT⟩
  , .instr ⟨.W64, .CSEL (r0 .W64) (r1 .W64) (r2 .W64) .EQ⟩
  , .instr ⟨.W32, .CSINC (r0 .W32) (r1 .W32) (r2 .W32) .NE⟩
  , .instr ⟨.W64, .CSINV (r0 .W64) (r1 .W64) (r2 .W64) .GE⟩
  , .instr ⟨.W32, .CSNEG (r0 .W32) (r1 .W32) (r2 .W32) .LT⟩
  , .instr ⟨.W32, .UDIV (r0 .W32) (r1 .W32) (r2 .W32)⟩
  , .instr ⟨.W64, .SDIV (r0 .W64) (r1 .W64) (r2 .W64)⟩
  , .instr ⟨.W32, .LSLV (r0 .W32) (r1 .W32) (r2 .W32)⟩
  , .instr ⟨.W64, .LSRV (r0 .W64) (r1 .W64) (r2 .W64)⟩
  , .instr ⟨.W64, .ASRV (r0 .W64) (r1 .W64) (r2 .W64)⟩
  , .instr ⟨.W32, .RORV (r0 .W32) (r1 .W32) (r2 .W32)⟩
  , .instr ⟨.W64, .RBIT (r0 .W64) (r1 .W64)⟩
  , .instr ⟨.W32, .REV16 (r0 .W32) (r1 .W32)⟩
  , .instr ⟨.W64, .REV (r0 .W64) (r1 .W64)⟩
  , .instr ⟨.W32, .REV (r0 .W32) (r1 .W32)⟩
  , .instr ⟨.W32, .CLZ (r0 .W32) (r1 .W32)⟩
  , .instr ⟨.W64, .CLS (r0 .W64) (r1 .W64)⟩
  , .instr ⟨.W32, .MADD (r0 .W32) (r1 .W32) (r2 .W32) (r3 .W32)⟩
  , .instr ⟨.W64, .MSUB (r0 .W64) (r1 .W64) (r2 .W64) (zr .W64)⟩
  , .instr ⟨.W64, .SMADDL (r0 .W64) (r1 .W32) (r2 .W32) (r3 .W64)⟩
  , .instr ⟨.W64, .UMADDL (r0 .W64) (r1 .W32) (r2 .W32) (zr .W64)⟩
  , .instr ⟨.W64, .SMULH (r0 .W64) (r1 .W64) (r2 .W64)⟩
  , .instr ⟨.W64, .UMULH (r0 .W64) (r1 .W64) (r2 .W64)⟩
  , .label "L_target"
  , .label "L_sub"
  , .instr ⟨.W64, .RET (.low (.reg .X30) .W64)⟩ ]

def main (args : List String) : IO UInt32 := do
  let outDir ← match args with
    | [d] => pure (System.FilePath.mk d)
    | _ => IO.eprintln "usage: emit_m0_test.lean <out_dir>"; return 2
  IO.FS.createDirAll outDir
  -- Emit unit_all_opcodes (.s and .lean.o)
  let unitAsm := ".text\n.globl unit_all_m0\n" ++ toAsm unitAllOpcodesDirs ++ "\n"
  IO.FS.writeFile (outDir / "unit_all_m0.s") unitAsm
  match assembleDirectivesToElf64 ["unit_all_m0"] unitAllOpcodesDirs false with
  | .ok bs => IO.FS.writeBinFile (outDir / "unit_all_m0.lean.o") bs
  | .error e => IO.eprintln s!"unit_all_m0 elf error: {e}"; return 1

  -- Emit all 17 distinct built-in suites + rt_arm64_forms
  let suites := dedupProgs LeanQbe.T.programs [] ++ [("rt_arm64_forms", [scalarBitArmFn])]
  for (name, fs) in suites do
    let inl := (Module.optInline { fns := fs }).fns
    let globals := inl.map (·.name)
    let ds ← match Driver.compileFns armIsa armLegalTarget inl with
      | .ok d => pure d
      | .error e => IO.eprintln s!"compile {name}: {e}"; return 1
    for loopAlign in [false, true] do
      let tag := if loopAlign then "align" else "noalign"
      let sTxt := if loopAlign then
          Driver.emitAsm toAsmAligned inl ds ++ "\n"
        else
          Driver.emitAsm toAsm inl ds ++ "\n"
      IO.FS.writeFile (outDir / s!"{name}_{tag}.s") sTxt
      match assembleDirectivesToElf64 globals ds loopAlign with
      | .ok bs => IO.FS.writeBinFile (outDir / s!"{name}_{tag}.lean.o") bs
      | .error e => IO.eprintln s!"elf {name}_{tag}: {e}"; return 1
  IO.println s!"emitted unit_all_m0 + {suites.length} suites (noalign + align) to {outDir}"
  return 0
