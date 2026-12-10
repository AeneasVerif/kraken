import LeanQbe.T.Amd64.AsmV2.ElfLower
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.ScalarTarg
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Driver
import LeanQbe.T.Examples.Programs
import LeanQbe.T.Notation
import Kraken.X64.PrintATT

open Kraken.X64
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2

private def w16 (r : Reg64) : Reg .W16 := .low r .W16

private def scalarBitX64Fn : Fn :=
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

private def dedupProgs : List (String × List Fn) → List String → List (String × List Fn)
  | [], _ => []
  | (nm, fs) :: rest, seen =>
    let key := String.intercalate "," (fs.map (·.name))
    if seen.contains key then dedupProgs rest seen
    else (nm, fs) :: dedupProgs rest (key :: seen)

/-- Unit assembly snippet covering all 46 reachable Kraken x86-64 opcodes, REX low8 regs,
ModR/M + SIB + idxOnly + rbp/r13 disp8=0 + RIP-relative addressing, and external relocs. -/
private def unitAllOpcodesDirs : List Directive :=
  let mBase : AddrExpr := { base := some (.reg .rax), idx := none, disp := .int64 0 }
  let mRbp0 : AddrExpr := { base := some (.reg .rbp), idx := none, disp := .int64 0 }
  let mRsp8 : AddrExpr := { base := some (.reg .rsp), idx := none, disp := .int64 8 }
  let mR12 : AddrExpr := { base := some (.reg .r12), idx := none, disp := .int64 256 }
  let mSib : AddrExpr :=
    { base := some (.reg .rsp), idx := some ⟨.r10, .W8⟩, disp := .int64 (-16) }
  let mIdx : AddrExpr := { base := none, idx := some ⟨.rbx, .W32⟩, disp := .int64 64 }
  let mRip : AddrExpr :=
    { base := some .rip, idx := none, disp := .sub (.label "L_target") .after_current_instruction }
  [ .label "unit_x64_m0"
  , .label "L_loop"
  , .instr (.regular .W64 .W64 (.mov (.reg (q .rax)) (.reg (q .rdi))))
  , .instr (.regular .W64 .W64 (.mov (.reg (q .r8)) (.imm (.int64 0x0123456789abcdef))))
  , .instr (.regular .W64 .W64 (.mov (.reg (q .r9)) (.imm (.int64 (-16)))))
  , .instr (.regular .W64 .W32 (.mov (.reg (d .r10)) (.reg (d .r11))))
  , .instr (.regular .W64 .W16 (.mov (.reg (w16 .r12)) (.reg (w16 .r13))))
  , .instr (.regular .W64 .W8 (.mov (.reg (b8 .rsp)) (.reg (b8 .rbp))))
  , .instr (.regular .W64 .W8 (.mov (.reg (b8 .rsi)) (.imm (.int64 7))))
  , .instr (.regular .W64 .W64 (.mov (.reg (q .r14)) (.mem mSib)))
  , .instr (.regular .W64 .W64 (.mov (.reg (q .r15)) (.mem mIdx)))
  , .instr (.regular .W64 .W64 (.mov (.reg (q .rcx)) (.mem mRbp0)))
  , .instr (.regular .W64 .W64 (.mov (.mem mR12) (.reg (q .rdx))))
  , .instr (.regular .W64 .W64 (.mov (.reg (q .rax)) (.mem mRip)))
  , .instr (.regular .W64 .W32 (.movzx (w' := .W8) (.reg (d .rax)) (.reg (b8 .rsi))))
  , .instr (.regular .W64 .W64 (.movzx (w' := .W16) (.reg (q .rcx)) (.mem mRsp8)))
  , .instr (.regular .W64 .W64 (.movsx (w' := .W8) (.reg (q .rdx)) (.reg (b8 .rdi))))
  , .instr (.regular .W64 .W32 (.movsx (w' := .W16) (.reg (d .r8)) (.mem mRbp0)))
  , .instr (.regular .W64 .W64 (.movsx (w' := .W32) (.reg (q .r9)) (.mem mRip)))
  , .instr (.regular .W64 .W64 (.lea (q .rdi) mSib))
  , .instr (.regular .W64 .W64 (.add (.reg (q .rax)) (.reg (q .rbx))))
  , .instr (.regular .W64 .W64 (.or (.reg (q .rax)) (.imm (.int64 0x100))))
  , .instr (.regular .W64 .W32 (.adc (.reg (d .rcx)) (.reg (d .rdx))))
  , .instr (.regular .W64 .W64 (.sbb (.reg (q .rsi)) (.imm (.int64 1))))
  , .instr (.regular .W64 .W16 (.and (.reg (w16 .r8)) (.imm (.int64 255))))
  , .instr (.regular .W64 .W8 (.sub (.reg (b8 .rdi)) (.imm (.int64 3))))
  , .instr (.regular .W64 .W64 (.xor (.mem mBase) (.reg (q .r9))))
  , .instr (.regular .W64 .W64 (.cmp (.reg (q .r10)) (.mem mRsp8)))
  , .instr (.regular .W64 .W8 (.test (.reg (b8 .rax)) (.imm (.int64 1))))
  , .instr (.regular .W64 .W64 (.test (.reg (q .r11)) (.reg (q .r12))))
  , .instr (.regular .W64 .W64 (.not (.reg (q .rbx))))
  , .instr (.regular .W64 .W32 (.neg (.reg (d .rcx))))
  , .instr (.regular .W64 .W64 (.mul (.reg (q .r8))))
  , .instr (.regular .W64 .W64 (.imul1 (.reg (q .r9))))
  , .instr (.regular .W64 .W64 (.imul none (.reg (q .r10)) (.reg (q .r11))))
  , .instr (.regular .W64 .W32 (.imul none (.reg (d .rax)) (.imm (.int64 123456))))
  , .instr (.regular .W64 .W64 (.div (.reg (q .r12))))
  , .instr (.regular .W64 .W32 (.idiv (.reg (d .r13))))
  , .instr (.regular .W64 .W64 (.inc (.reg (q .r14))))
  , .instr (.regular .W64 .W8 (.dec (.reg (b8 .rsi))))
  , .instr (.regular .W64 .W64 (.shl (.reg (q .rax)) .cl))
  , .instr (.regular .W64 .W32 (.shr (.reg (d .rbx)) (.imm8 (.int64 1))))
  , .instr (.regular .W64 .W64 (.sar (.reg (q .rcx)) (.imm8 (.int64 7))))
  , .instr (.regular .W64 .W16 (.rol (.reg (w16 .rdx)) (.imm8 (.int64 4))))
  , .instr (.regular .W64 .W8 (.ror (.reg (b8 .rdi)) .cl))
  , .instr (.regular .W64 .W64 (.shld (.reg (q .rax)) (q .rbx) (.imm8 (.int64 12))))
  , .instr (.regular .W64 .W32 (.shrd (.reg (d .rcx)) (d .rdx) .cl))
  , .instr (.regular .W64 .W64 (.shlx (q .r8) (.reg (q .r9)) (q .r10)))
  , .instr (.regular .W64 .W32 (.shrx (d .r11) (.reg (d .r12)) (d .r13)))
  , .instr (.regular .W64 .W64 (.sarx (q .r14) (.reg (q .r15)) (q .rax)))
  , .instr (.regular .W64 .W64 (.rorx (q .rbx) (.reg (q .rcx)) (.int64 7)))
  , .instr (.regular .W64 .W64 (.mulx (q .rdx) (q .rax) (.reg (q .rcx))))
  , .instr (.regular .W64 .W64 (.popcnt (q .rsi) (.reg (q .rdi))))
  , .instr (.regular .W64 .W32 (.tzcnt (d .rcx) (.mem mBase)))
  , .instr (.regular .W64 .W64 (.lzcnt (q .rax) (.reg (q .rbx))))
  , .instr (.regular .W64 .W64 (.adcx (q .rdx) (.reg (q .r8))))
  , .instr (.regular .W64 .W32 (.adox (d .r9) (.reg (d .r10))))
  , .instr (.regular .W64 .W32 (.bswap (d .r8)))
  , .instr (.regular .W64 .W64 (.bswap (q .r15)))
  , .instr (.regular .W64 .W8 (.setcc .nz (.reg (b8 .rsi))))
  , .instr (.regular .W64 .W64 (.cmovcc .ge (q .rax) (.reg (q .rbx))))
  , .instr (.regular .W64 .W64 (.jcc .nz "L_loop"))
  , .instr (.regular .W64 .W64 (.jcc .o "L_target"))
  , .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label "L_target") .after_current_instruction))))
  , .instr (.regular .W64 .W64 (.call (.rel (.sub (.label "L_sub") .after_current_instruction))))
  , .instr (.regular .W64 .W64
      (.call (.rel (.sub (.label "ext_helper") .after_current_instruction))))
  , .instr (.regular .W64 .W64 (.call (.reg (q .rax))))
  , .instr (.regular .W64 .W64 (.jmp (.reg (q .r11))))
  , .instr (.regular .W64 .W64 (.push (.reg (q .rax))))
  , .instr (.regular .W64 .W64 (.push (.reg (q .rcx))))
  , .instr (.regular .W64 .W64 (.push (.reg (q .rdx))))
  , .instr (.regular .W64 .W64 (.push (.reg (q .rbx))))
  , .instr (.regular .W64 .W64 (.push (.reg (q .rsp))))
  , .instr (.regular .W64 .W64 (.push (.reg (q .rbp))))
  , .instr (.regular .W64 .W64 (.push (.reg (q .rsi))))
  , .instr (.regular .W64 .W64 (.push (.reg (q .rdi))))
  , .instr (.regular .W64 .W64 (.push (.reg (q .r8))))
  , .instr (.regular .W64 .W64 (.push (.reg (q .r9))))
  , .instr (.regular .W64 .W64 (.push (.reg (q .r10))))
  , .instr (.regular .W64 .W64 (.push (.reg (q .r11))))
  , .instr (.regular .W64 .W64 (.push (.reg (q .r12))))
  , .instr (.regular .W64 .W64 (.push (.reg (q .r13))))
  , .instr (.regular .W64 .W64 (.push (.reg (q .r14))))
  , .instr (.regular .W64 .W64 (.push (.reg (q .r15))))
  , .instr (.regular .W64 .W64 (.pop (.reg (q .r15))))
  , .instr (.regular .W64 .W64 (.pop (.reg (q .r14))))
  , .instr (.regular .W64 .W64 (.pop (.reg (q .r13))))
  , .instr (.regular .W64 .W64 (.pop (.reg (q .r12))))
  , .instr (.regular .W64 .W64 (.pop (.reg (q .r11))))
  , .instr (.regular .W64 .W64 (.pop (.reg (q .r10))))
  , .instr (.regular .W64 .W64 (.pop (.reg (q .r9))))
  , .instr (.regular .W64 .W64 (.pop (.reg (q .r8))))
  , .instr (.regular .W64 .W64 (.pop (.reg (q .rdi))))
  , .instr (.regular .W64 .W64 (.pop (.reg (q .rsi))))
  , .instr (.regular .W64 .W64 (.pop (.reg (q .rbp))))
  , .instr (.regular .W64 .W64 (.pop (.reg (q .rsp))))
  , .instr (.regular .W64 .W64 (.pop (.reg (q .rbx))))
  , .instr (.regular .W64 .W64 (.pop (.reg (q .rdx))))
  , .instr (.regular .W64 .W64 (.pop (.reg (q .rcx))))
  , .instr (.regular .W64 .W64 (.pop (.reg (q .rax))))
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
  , .label "L_target"
  , .instr (.regular .W64 .W64 .ret)
  , .label "L_sub"
  , .instr (.regular .W64 .W64 .ret) ]

def main (args : List String) : IO UInt32 := do
  let outDir ← match args with
    | [d] => pure (System.FilePath.mk d)
    | _ => IO.eprintln "usage: emit_x64_m0_test.lean <out_dir>"; return 2
  IO.FS.createDirAll outDir
  let unitAsm := ".text\n.globl unit_x64_m0\n" ++ toATT unitAllOpcodesDirs ++ "\n"
  IO.FS.writeFile (outDir / "unit_x64_m0.s") unitAsm
  match assembleDirectivesToElf64 ["unit_x64_m0"] unitAllOpcodesDirs false with
  | .ok bs => IO.FS.writeBinFile (outDir / "unit_x64_m0.lean.o") bs
  | .error e => IO.eprintln s!"unit_x64_m0 elf error: {e}"; return 1

  let suites := dedupProgs LeanQbe.T.programs [] ++ [("rt_x64_forms", [scalarBitX64Fn])]
  for (name, fs) in suites do
    let inl := (Module.optInline { fns := fs }).fns
    let globals := inl.map (·.name)
    let ds ←
      if name == "chacha20" then
        match Driver.compileFns x64ScalarIsa x64ScalarLegalTarget inl with
        | .ok d => pure d
        | .error e => IO.eprintln s!"compile {name}: {e}"; return 1
      else
        match Driver.compileFns x64Isa x64LegalTarget inl with
        | .ok d => pure d
        | .error e => IO.eprintln s!"compile {name}: {e}"; return 1
    for loopAlign in [false, true] do
      let tag := if loopAlign then "align" else "noalign"
      let sTxt := if loopAlign then
          Driver.emitAsm toATTAligned inl ds ++ "\n"
        else
          Driver.emitAsm toATT inl ds ++ "\n"
      IO.FS.writeFile (outDir / s!"{name}_{tag}.s") sTxt
      match assembleDirectivesToElf64 globals ds loopAlign with
      | .ok bs => IO.FS.writeBinFile (outDir / s!"{name}_{tag}.lean.o") bs
      | .error e => IO.eprintln s!"elf {name}_{tag}: {e}"; return 1
  IO.println s!"emitted unit_x64_m0 + {suites.length} suites (noalign + align) to {outDir}"
  return 0
