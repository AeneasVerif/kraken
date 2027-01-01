module

public import LeanQbe.T.Amd64.Isel
public import LeanQbe.T.Amd64.IselStepRules
public import LeanQbe.T.OpsLemmas
public import LeanQbe.T.TargetLemmas
import LeanQbe.T.Logic.PeelTactics
import Kraken.X64.Parser

/-!
# Typed x64 Scalar Instruction Selection: Foundations & Non-`op` Specs

Part 1 of the verification of `x64Gpr`:
* `ParserChecks`: `rfl` checks against `Kraken.X64.Parser` covering every emitted directive form.
* `NoLab`: `AllInstr` and `∀ l, Kraken.Directive.label l ∉ ...` lemmas for `x64Gpr` generators.
* Shared BitVec, `Reg64s`, `GprHolds`, `UpdFlags`, `subFlags` (8/16/32/64), and `loadVal`/`storeMem`
  helper lemmas.
* Core `Directive.FallsTo` → `x64Mach.FallsTo` combinators and proofs of `negCond_reads`,
  `negCond_eval`, `clearFlags_spec`, `mov_spec`, `movi_spec`, `setcc_spec`, `jmp_spec`, `jcc_spec`,
  `jnzGpr_spec`, `load_spec`, and `store_spec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64

open Kraken.X64

open scoped LeanQbe.T.Amd64.IselStep LeanQbe.T.BvHom

/-! ## 1. `ParserChecks` (`rfl` against `Kraken.X64.Parser`) -/

section ParserChecks
open Kraken.X64.Parser

-- Moves, immediates, and extensions
example : ⸨prog| mov %rsi, %rax ⸩ = [movD .rax .rsi] := rfl
example : ⸨prog| movl %esi, %eax ⸩ = [movlD .rax .rsi] := rfl
example : ⸨prog| movl $5, %eax ⸩ = [moviD .rax 5] := rfl
example : ⸨prog| movl $4294967295, %eax ⸩ = [moviD .rax 0xffffffff] := rfl
example : ⸨prog| mov $4294967296, %rax ⸩ = [moviD .rax 0x100000000] := rfl
example : ⸨prog| mov $-1, %rax ⸩ = [moviD .rax (-1)] := rfl
example : ⸨prog| movzbl %sil, %eax ⸩ = [movzxW .W8 .rax .rsi] := rfl
example : ⸨prog| movzwl %si, %eax ⸩ = [movzxW .W16 .rax .rsi] := rfl
example : ⸨prog| movl %esi, %eax ⸩ = [movW .W8 .rax .rsi] := rfl
example : ⸨prog| movl %esi, %eax ⸩ = [movW .W16 .rax .rsi] := rfl
example : ⸨prog| movl %esi, %eax ⸩ = [movW .W32 .rax .rsi] := rfl
example : ⸨prog| mov %rsi, %rax ⸩ = [movW .W64 .rax .rsi] := rfl
example : ⸨prog| movb %sil, %r10b ⸩ = [ins8 (.mov (.reg (b8 .r10)) (.reg (b8 .rsi)))] := rfl
example : ⸨prog| movzbl %r11b, %esi ⸩ = [ins32 (.movzx (.reg (d .rsi)) (.reg (b8 .r11)))] := rfl
example : ⸨prog| movzwl %r11w, %esi ⸩ = [ins32 (.movzx (.reg (d .rsi)) (.reg (h16 .r11)))] := rfl
example : ⸨prog| movsbq %sil, %rax ⸩ = [ins (.movsx (.reg (q .rax)) (.reg (b8 .rsi)))] := rfl
example : ⸨prog| movsbl %sil, %eax ⸩ = [ins32 (.movsx (.reg (d .rax)) (.reg (b8 .rsi)))] := rfl
example : ⸨prog| movswq %si, %rax ⸩ = [ins (.movsx (.reg (q .rax)) (.reg (h16 .rsi)))] := rfl
example : ⸨prog| movswl %si, %eax ⸩ = [ins32 (.movsx (.reg (d .rax)) (.reg (h16 .rsi)))] := rfl
example : ⸨prog| movslq %esi, %rax ⸩ = [ins (.movsx (.reg (q .rax)) (.reg (d .rsi)))] := rfl

-- Control flow, flag clearing, and tests
example : ⸨prog| xorl %r10d, %r10d ⸩ = x64Gpr.clearFlags := rfl
example : ⸨prog| jmp L0 ⸩ = x64Gpr.jmp "L0" := rfl
example : ⸨prog| jnz L0 ⸩ = x64Gpr.jcc .nz "L0" := rfl
example : ⸨prog| je L0 ⸩ = x64Gpr.jcc .z "L0" := rfl
example : ⸨prog| jl L0 ⸩ = x64Gpr.jcc .l "L0" := rfl
example : ⸨prog| jb L0 ⸩ = x64Gpr.jcc .c "L0" := rfl
example : ⸨prog| testb %al, %al; jnz L0 ⸩ = (x64Gpr.jnzGpr .rax "L0").1 := rfl
example : ⸨prog| testb %al, %al; je L0 ⸩ = (x64JnzGpr .rax true "L0").1 := rfl
example : ⸨prog| sete %al ⸩ = x64Gpr.setcc .rax .z := rfl
example : ⸨prog| setne %al ⸩ = x64Gpr.setcc .rax .nz := rfl
example : ⸨prog| setb %al ⸩ = x64Gpr.setcc .rax .c := rfl
example : ⸨prog| seto %al ⸩ = x64Gpr.setcc .rax .o := rfl
example : ⸨prog| setle %al ⸩ = x64Gpr.setcc .rax .le := rfl
example : ⸨prog| setg %al ⸩ = x64Gpr.setcc .rax .g := rfl
example : ⸨prog| sete %al; movzbl %al, %eax ⸩ = setccMove .rax .z := rfl

-- Binary/unary ALU, LEA, inc/dec, and bswap
example : ⸨prog| addb %sil, %al ⸩ = [aluBinIns .W8 .add .rax (.reg (b8 .rsi))] := rfl
example : ⸨prog| subw %si, %ax ⸩ = [aluBinIns .W16 .sub .rax (.reg (h16 .rsi))] := rfl
example : ⸨prog| andl %esi, %eax ⸩ = [aluBinIns .W32 .and .rax (.reg (d .rsi))] := rfl
example : ⸨prog| orq %rsi, %rax ⸩ = [aluBinIns .W64 .or .rax (.reg (q .rsi))] := rfl
example : ⸨prog| xorq $7, %rax ⸩ = [aluBinIns .W64 .xor .rax (immBitsOp .W64 7)] := rfl
example : ⸨prog| imull %esi, %eax ⸩ = [aluBinIns .W8 .mul .rax (.reg (b8 .rsi))] := rfl
example : ⸨prog| imulw %si, %ax ⸩ = [aluBinIns .W16 .mul .rax (.reg (h16 .rsi))] := rfl
example : ⸨prog| imull $3, %eax ⸩ = [aluBinIns .W8 .mul .rax (.imm (.int64 3))] := rfl
example : ⸨prog| imulq %rsi, %rax ⸩ = [aluBinIns .W64 .mul .rax (.reg (q .rsi))] := rfl
example : ⸨prog| negb %al ⸩ = [ins8 (.neg (.reg (b8 .rax)))] := rfl
example : ⸨prog| notq %rax ⸩ = [ins (.not (.reg (q .rax)))] := rfl
example : ⸨prog| incl %eax ⸩ = [ins32 (.inc (.reg (d .rax)))] := rfl
example : ⸨prog| decq %rax ⸩ = [ins (.dec (.reg (q .rax)))] := rfl
example : ⸨prog| leal 8(%rax), %ecx ⸩ = [ins32 (.lea (d .rcx) (atDisp .rax 8))] := rfl
example : ⸨prog| leaq -16(%rbp), %rax ⸩ = [ins (.lea (q .rax) (atDisp .rbp (-16)))] := rfl
example : ⸨prog| rolw $8, %ax ⸩ = [ins16 (.rol (.reg (h16 .rax)) (.imm8 (.int64 8)))] := rfl
example : ⸨prog| bswapl %eax ⸩ = [ins32 (.bswap (d .rax))] := rfl
example : ⸨prog| bswapq %rax ⸩ = [ins (.bswap (q .rax))] := rfl

-- Shifts, rotates, funnel shifts, and masking
example : ⸨prog| shlb %cl, %r11b ⸩ = [ins8 (.shl (.reg (b8 .r11)) .cl)] := rfl
example : ⸨prog| shrw %cl, %r11w ⸩ = [ins16 (.shr (.reg (h16 .r11)) .cl)] := rfl
example : ⸨prog| sarl $3, %eax ⸩ = [ins32 (.sar (.reg (d .rax)) (.imm8 (.int64 3)))] := rfl
example : ⸨prog| rolq $5, %rax ⸩ = [ins (.rol (.reg (q .rax)) (.imm8 (.int64 5)))] := rfl
example : ⸨prog| rorq %cl, %r11 ⸩ = [ins (.ror (.reg (q .r11)) .cl)] := rfl
example : ⸨prog| andl $7, %ecx ⸩ = shiftMaskRcx .W8 := rfl
example : ⸨prog| andl $15, %ecx ⸩ = shiftMaskRcx .W16 := rfl
example : ⸨prog| shldl %cl, %r10d, %r11d ⸩ =
    [ins32 (.shld (.reg (d .r11)) (d .r10) .cl)] := rfl
example : ⸨prog| shrdq $4, %r10, %r11 ⸩ =
    [ins (.shrd (.reg (q .r11)) (q .r10) (.imm8 (.int64 4)))] := rfl

-- Compare, cmov, carry/borrow, wide multiply, and divide
example : ⸨prog| cmpb %sil, %al ⸩ = [ins8 (.cmp (.reg (b8 .rax)) (.reg (b8 .rsi)))] := rfl
example : ⸨prog| cmpl $42, %eax ⸩ = [ins32 (.cmp (.reg (d .rax)) (.imm (.int64 42)))] := rfl
example : ⸨prog| cmovnzl %esi, %eax ⸩ = [ins32 (.cmovcc .nz (d .rax) (.reg (d .rsi)))] := rfl
example : ⸨prog| cmovlq %rsi, %rax ⸩ = [ins (.cmovcc .l (q .rax) (.reg (q .rsi)))] := rfl
example : ⸨prog| adcl %esi, %eax ⸩ = [ins32 (.adc (.reg (d .rax)) (.reg (d .rsi)))] := rfl
example : ⸨prog| adcxl %esi, %eax ⸩ = [ins32 (.adcx (d .rax) (.reg (d .rsi)))] := rfl
example : ⸨prog| adoxq %rsi, %rax ⸩ = [ins (.adox (q .rax) (.reg (q .rsi)))] := rfl
example : ⸨prog| sbbq $1, %rax ⸩ = [ins (.sbb (.reg (q .rax)) (.imm (.int64 1)))] := rfl
example : ⸨prog| mulq %r11 ⸩ = [ins (.mul (.reg (q .r11)))] := rfl
example : ⸨prog| imulq %r11 ⸩ = [ins (.imul1 (.reg (q .r11)))] := rfl
example : ⸨prog| mulxl %r11d, %eax, %edx ⸩ =
    [ins32 (.mulx (d .rdx) (d .rax) (.reg (d .r11)))] := rfl
example : ⸨prog| mulxq %r11, %rax, %rdx ⸩ =
    [ins (.mulx (q .rdx) (q .rax) (.reg (q .r11)))] := rfl
example : ⸨prog| divl %r11d ⸩ = [ins32 (.div (.reg (d .r11)))] := rfl
example : ⸨prog| idivq %r11 ⸩ = [ins (.idiv (.reg (q .r11)))] := rfl
example : ⸨prog| sarl $31, %edx ⸩ = [ins32 (.sar (.reg (d .rdx)) (.imm8 (.int64 31)))] := rfl
example : ⸨prog| sarq $63, %rdx ⸩ = [ins (.sar (.reg (q .rdx)) (.imm8 (.int64 63)))] := rfl

-- Loads and stores
example : ⸨prog| movzbl (%rdx), %eax ⸩ = ((x64Load .bool .rax (.baseDisp .rdx 0)).get rfl).1 := rfl
example : ⸨prog| movzwl 8(%rdx), %eax ⸩ =
    ((x64Load (.bits 16) .rax (.baseDisp .rdx 8)).get rfl).1 := rfl
example : ⸨prog| movl (%rdx), %eax ⸩ =
    ((x64Load (.bits 32) .rax (.baseDisp .rdx 0)).get rfl).1 := rfl
example : ⸨prog| movq -8(%rdx), %rax ⸩ =
    ((x64Load (.bits 64) .rax (.baseDisp .rdx (-8))).get rfl).1 := rfl
example : ⸨prog| movb %sil, (%rdx) ⸩ =
    ((x64Store .bool (.gpr .rsi) (.baseDisp .rdx 0)).get rfl).1 := rfl
example : ⸨prog| movb $1, (%rdx) ⸩ =
    ((x64Store .bool (.imm true) (.baseDisp .rdx 0)).get rfl).1 := rfl
example : ⸨prog| movw %si, (%rdx) ⸩ =
    ((x64Store (.bits 16) (.gpr .rsi) (.baseDisp .rdx 0)).get rfl).1 := rfl
example : ⸨prog| movl $42, 8(%rdx) ⸩ =
    ((x64Store (.bits 32) (.imm 42#32) (.baseDisp .rdx 8)).get rfl).1 := rfl
example : ⸨prog| movq %rsi, (%rdx) ⸩ =
    ((x64Store (.bits 64) (.gpr .rsi) (.baseDisp .rdx 0)).get rfl).1 := rfl
example : ⸨prog| movl (%rdx,%rcx,4), %eax ⸩ =
    ((x64Load (.bits 32) .rax (.baseIdxDisp .rdx .rcx .s4 0)).get rfl).1 := rfl
example : ⸨prog| movl 8(%rdx,%rcx,4), %eax ⸩ =
    ((x64Load (.bits 32) .rax (.baseIdxDisp .rdx .rcx .s4 8)).get rfl).1 := rfl
example : ⸨prog| movzbl (%rdx,%rcx,1), %eax ⸩ =
    ((x64Load .bool .rax (.baseIdxDisp .rdx .rcx .s1 0)).get rfl).1 := rfl
example : ⸨prog| movq %rsi, -16(%rdx,%rcx,8) ⸩ =
    ((x64Store (.bits 64) (.gpr .rsi) (.baseIdxDisp .rdx .rcx .s8 (-16))).get rfl).1 := rfl
example : ⸨prog| leaq (%rdi,%r10,1), %r10 ⸩ =
    [ins (.lea (q .r10) (atSIB .rdi .r10 .s1 0))] := rfl
example : ⸨prog| testl %eax, %eax ⸩ =
    [ins32 (.test (.reg (d .rax)) (.reg (d .rax)))] := rfl
example : ⸨prog| testl $-2147483648, %eax ⸩ =
    [ins32 (.test (.reg (d .rax)) (immBitsOp .W32 0x80000000#32))] := rfl
example : ⸨prog| cmpb $0, (%rdi,%rsi,1) ⸩ =
    [ins8 (.cmp (.mem (atSIB .rdi .rsi .s1 0)) (immBitsOp .W8 0#8))] := rfl
example : ⸨prog| cmpq (%rdi,%rsi,8), %rcx ⸩ =
    [ins (.cmp (.reg (q .rcx)) (.regOrMem (.mem (atSIB .rdi .rsi .s8 0))))] := rfl
example : ⸨prog| testl $1, (%rdi,%rsi,4) ⸩ =
    [ins32 (.test (.mem (atSIB .rdi .rsi .s4 0)) (immBitsOp .W32 1#32))] := rfl
example : ⸨prog| testb %al, (%rdi,%rsi,1) ⸩ =
    [ins8 (.test (.mem (atSIB .rdi .rsi .s1 0)) (.reg (b8 .rax)))] := rfl
example : ⸨prog| addq 8(%rsp), %rax ⸩ =
    [aluBinIns .W64 .add .rax (.regOrMem (.mem (atDisp .rsp 8)))] := rfl
example : ⸨prog| subl 8(%rsp), %eax ⸩ =
    [aluBinIns .W32 .sub .rax (.regOrMem (.mem (atDisp .rsp 8)))] := rfl
example : ⸨prog| imulq 8(%rsp), %rax ⸩ =
    [aluBinIns .W64 .mul .rax (.regOrMem (.mem (atDisp .rsp 8)))] := rfl
example : ⸨prog| cmpb $0, 8(%rsp); jnz L0 ⸩ =
    ((x64JnzMem (.baseDisp .rsp 8) false "L0").get rfl).1 := rfl
example : ⸨prog| cmpb $0, 8(%rsp); je L0 ⸩ =
    ((x64JnzMem (.baseDisp .rsp 8) true "L0").get rfl).1 := rfl
example : ⸨prog| incq 8(%rdi) ⸩ = [ins (.inc (.mem (atDisp .rdi 8)))] := rfl
example : ⸨prog| decl (%rdi) ⸩ = [ins32 (.dec (.mem (atReg .rdi)))] := rfl
example : ⸨prog| addl %esi, (%rdi) ⸩ = [ins32 (.add (.mem (atReg .rdi)) (.reg (d .rsi)))] := rfl
example : ⸨prog| xorq $7, (%rdi) ⸩ = [ins (.xor (.mem (atReg .rdi)) (immBitsOp .W64 7))] := rfl
example : ⸨prog| testl %eax, %eax; js L0 ⸩ =
    ((x64TestJcc true 32 .rax 0x80000000#32 "L0").get rfl).1 := rfl
example : ⸨prog| testl %eax, %eax; jns L0 ⸩ =
    ((x64TestJcc false 32 .rax 0x80000000#32 "L0").get rfl).1 := rfl
example : ⸨prog| testq %rax, %rax; js L0 ⸩ =
    ((x64TestJcc true 64 .rax 0x8000000000000000#64 "L0").get rfl).1 := rfl
example : ⸨prog| leal (%rax,%rax,2), %ecx ⸩ =
    [ins32 (.lea (d .rcx) (atSIB .rax .rax .s2 0))] := rfl
example : ⸨prog| leaq (%rax,%rax,8), %rcx ⸩ =
    [ins (.lea (q .rcx) (atSIB .rax .rax .s8 0))] := rfl

end ParserChecks

public section

/-! ## 2. Width Eliminators and `NoLab` (`Kraken.Directive.label l ∉ ...`) -/

theorem withWidth_elim {F : Nat → Type} {α : Type} {n : Nat} {x : F n}
    {k : (w : Width) → F w.bits → Option α} {res : α} {P : Prop}
    (h : withWidth n x k = some res)
    (hk : ∀ (w : Width) (hn : n = w.bits), k w (hn ▸ x) = some res → P) : P := by
  by_cases h8 : n = 8; · subst h8; exact hk .W8 rfl h
  by_cases h16 : n = 16; · subst h16; exact hk .W16 rfl h
  by_cases h32 : n = 32; · subst h32; exact hk .W32 rfl h
  by_cases h64 : n = 64; · subst h64; exact hk .W64 rfl h
  delta withWidth withWidth.match_1 at h; dsimp only at h
  rw [dite_eq_right (fun e => absurd e h8), dite_eq_right (fun e => absurd e h16),
    dite_eq_right (fun e => absurd e h32), dite_eq_right (fun e => absurd e h64)] at h; cases h

theorem withWideWidth_elim {F : Nat → Type} {α : Type} {n : Nat} {x : F n}
    {k : (w : Width) → F w.bits → Option α} {res : α} {P : Prop}
    (h : withWideWidth n x k = some res)
    (hk : ∀ (w : Width) (hn : n = w.bits), k w (hn ▸ x) = some res → P) : P := by
  by_cases h32 : n = 32; · subst h32; exact hk .W32 rfl h
  by_cases h64 : n = 64; · subst h64; exact hk .W64 rfl h
  delta withWideWidth withWideWidth.match_1 at h; dsimp only at h
  rw [dite_eq_right (fun e => absurd e h32), dite_eq_right (fun e => absurd e h64)] at h; cases h

theorem x64Gpr_clearFlags_noLab : ∀ l, Kraken.Directive.label l ∉ x64Gpr.clearFlags :=
  emitClean_noLab _
theorem x64Gpr_mov_noLab (rd rs : Reg64) : ∀ l, Kraken.Directive.label l ∉ x64Gpr.mov rd rs :=
  emitClean_noLab _
theorem x64Gpr_movi_noLab (rd : Reg64) (c : BitVec 64) :
    ∀ l, Kraken.Directive.label l ∉ x64Gpr.movi rd c := emitClean_noLab _
theorem x64Gpr_setcc_noLab (rd : Reg64) (cc : CondCode) :
    ∀ l, Kraken.Directive.label l ∉ x64Gpr.setcc rd cc := emitClean_noLab _
theorem x64Gpr_jmp_noLab (lbl : Sym) : ∀ l, Kraken.Directive.label l ∉ x64Gpr.jmp lbl :=
  emitClean_noLab _
theorem x64Gpr_jcc_noLab (cc : CondCode) (lbl : Sym) :
    ∀ l, Kraken.Directive.label l ∉ x64Gpr.jcc cc lbl := emitClean_noLab _
theorem x64Gpr_jnzGpr_noLab (r : Reg64) (lbl : Sym) :
    ∀ l, Kraken.Directive.label l ∉ (x64Gpr.jnzGpr r lbl).1 := emitClean_noLab _
theorem x64Gpr_jnzGprInv_noLab (r : Reg64) (inv : Bool) (lbl : Sym) :
    ∀ l, Kraken.Directive.label l ∉ (x64JnzGpr r inv lbl).1 := emitClean_noLab _

theorem x64Gpr_load_noLab {t : Ty} {rd : Reg64} {a : AddrArg Reg64} {c : List Directive}
    {clob : FlagMask} (h : x64Gpr.load t rd a = some (c, clob)) :
    ∀ l, Kraken.Directive.label l ∉ c := by nolab_auto
theorem x64Gpr_store_noLab {t : Ty} {pa : PArg Reg64 RegMm CondCode t} {a : AddrArg Reg64}
    {c : List Directive} {clob : FlagMask} (h : x64Gpr.store t pa a = some (c, clob)) :
    ∀ l, Kraken.Directive.label l ∉ c := by nolab_auto
theorem x64Gpr_testOp_noLab {w : Nat} {neg : Bool}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w)} {pd : PDst Reg64 RegMm CondCode .bool}
    {c : List Directive} {clob : FlagMask} (h : x64Gpr.testOp w neg pa pb pd = some (c, clob)) :
    ∀ l, Kraken.Directive.label l ∉ c := by nolab_auto
theorem x64Gpr_testJcc_noLab {neg : Bool} {w : Nat} {r : Reg64} {mask : BitVec w} {l : Sym}
    {c : List Directive} {clob : FlagMask} (h : x64Gpr.testJcc neg w r mask l = some (c, clob)) :
    ∀ lab, Kraken.Directive.label lab ∉ c := by nolab_auto
theorem x64Gpr_cmpMem_noLab {co : CmpOp} {w : Nat} {a : AddrArg Reg64}
    {pb : PArg Reg64 RegMm CondCode (.bits w)} {pd : PDst Reg64 RegMm CondCode .bool}
    {c : List Directive} {clob : FlagMask} (h : x64Gpr.cmpMem co w a pb pd = some (c, clob)) :
    ∀ l, Kraken.Directive.label l ∉ c := by nolab_auto
theorem x64Gpr_testMem_noLab {w : Nat} {neg : Bool} {a : AddrArg Reg64}
    {pb : PArg Reg64 RegMm CondCode (.bits w)} {pd : PDst Reg64 RegMm CondCode .bool}
    {c : List Directive} {clob : FlagMask} (h : x64Gpr.testMem w neg a pb pd = some (c, clob)) :
    ∀ l, Kraken.Directive.label l ∉ c := by nolab_auto
theorem x64Gpr_testMemZextIdx_noLab {w : Nat} {neg : Bool} {rb ri : Reg64} {sc : AddrScale}
    {disp : Int64} {pb : PArg Reg64 RegMm CondCode (.bits w)}
    {pd : PDst Reg64 RegMm CondCode .bool} {c : List Directive} {clob : FlagMask}
    (h : x64TestMemZextIdx w neg rb ri sc disp pb pd = some (c, clob)) :
    ∀ l, Kraken.Directive.label l ∉ c := by nolab_auto
theorem x64Gpr_loadSext_noLab {m n : Nat} {rd : Reg64} {a : AddrArg Reg64} {c : List Directive}
    {clob : FlagMask} (h : x64Gpr.loadSext m n rd a = some (c, clob)) :
    ∀ l, Kraken.Directive.label l ∉ c := by nolab_auto
theorem x64Gpr_aluMem_noLab {n : Nat} {code : OpCode [.bits n, .bits n] [.bits n]}
    {memRhs : Bool} {a : AddrArg Reg64} {pb : PArg Reg64 RegMm CondCode (.bits n)}
    {rd : Reg64} {c : List Directive} {clob : FlagMask}
    (h : x64Gpr.aluMem n code memRhs a pb rd = some (c, clob)) :
    ∀ l, Kraken.Directive.label l ∉ c := by nolab_auto
theorem x64Gpr_jnzMem_noLab {a : AddrArg Reg64} {inv : Bool} {lbl : Sym} {c : List Directive}
    {clob : FlagMask} (h : x64Gpr.jnzMem a inv lbl = some (c, clob)) :
    ∀ l, Kraken.Directive.label l ∉ c := by nolab_auto
theorem x64Gpr_rmwMem_noLab {n : Nat} {code : OpCode [.bits n, .bits n] [.bits n]}
    {a : AddrArg Reg64} {pb : PArg Reg64 RegMm CondCode (.bits n)}
    {c : List Directive} {clob : FlagMask} (h : x64Gpr.rmwMem n code a pb = some (c, clob)) :
    ∀ l, Kraken.Directive.label l ∉ c := by nolab_auto
theorem x64Gpr_leaArith_noLab {w : Nat} {base? : Option Reg64} {idx : Reg64} {sc : AddrScale}
    {disp : Int64} {rd : Reg64} {c : List Directive} {clob : FlagMask}
    (h : x64Gpr.leaArith w base? idx sc disp rd = some (c, clob)) :
    ∀ l, Kraken.Directive.label l ∉ c := by nolab_auto

/-! ## 3. Shared BitVec, Register, Flag-Frame, `subFlags`, and Memory Helpers -/

theorem width_bits_le_64 (w : Width) : w.bits ≤ 64 := by cases w <;> decide
theorem width_bits_pos (w : Width) : 0 < w.bits := by cases w <;> decide

theorem GprHolds.bits_iff (w : Width) (rv : BitVec 64) (v : BitVec w.bits) :
    GprHolds rv (.bits w.bits) v ↔ rv.setWidth w.bits = v := by
  cases w <;> (delta GprHolds Width.bits; dsimp only; exact and_iff_right (by decide))

theorem GprHolds.of_eq {rv : BitVec 64} {w : Width} {v : BitVec w.bits}
    (h : rv.setWidth w.bits = v) : GprHolds rv (.bits w.bits) v :=
  (GprHolds.bits_iff w rv v).2 h

theorem GprHolds.bool_iff (rv : BitVec 64) (b : Bool) :
    GprHolds rv .bool b ↔ rv.setWidth 8 = BitVec.ofNat 8 b.toNat := Iff.rfl

theorem setWidth_64_setWidth (w : Width) (x : BitVec w.bits) :
    (x.setWidth 64).setWidth w.bits = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (width_bits_le_64 w), BitVec.setWidth_eq]

theorem replaceLow_setWidth_le {n : Nat} (hn : n ≤ 64) (old : BitVec 64) (v : BitVec n) :
    (old.replaceLow v).setWidth n = v :=
  setWidth_replaceLow hn old v

@[t_step_simp]
theorem get_regW (w : Width) (regs : Reg64s) (r : Reg64) :
    regs.get (regW w r) = (regs.get64 r).setWidth w.bits := by
  cases w <;> (dsimp only [regW, Width.bits]; simp only [t_step_simp, BitVec.setWidth_eq])

theorem truncate_signExtend_64 {n : Nat} (hn : n ≤ 64) (c : BitVec n) :
    (c.signExtend 64).truncate n = c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend,
    hi, Nat.lt_of_lt_of_le hi hn, decide_true, Bool.true_and, ↓reduceIte]

theorem setWidth_32_64 {n : Nat} (hn : n ≤ 32) (x : BitVec n) :
    (x.setWidth 32).setWidth 64 = x.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
    decide_eq_true hi, Bool.true_and, Bool.true_and]
  by_cases hlt : i < n
  · rw [decide_eq_true (Nat.lt_of_lt_of_le hlt hn), Bool.true_and]
  · rw [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hlt), Bool.and_false]

theorem updFlags_maskDecInc {s s' : MachineData} (hcf : s'.status.cf = s.status.cf) :
    x64Mach.UpdFlags x64CondReads s s' maskDecInc := by
  refine keepsFlags_of_bits (fun _ => hcf) ?_ ?_ ?_ ?_ <;>
    (intro hb; simp [maskDecInc, maskPF, maskAF, maskZF, maskSF, maskOF] at hb)

theorem updFlags_maskCF_OF {s s' : MachineData}
    (hpf : s'.status.pf = s.status.pf) (hzf : s'.status.zf = s.status.zf)
    (hsf : s'.status.sf = s.status.sf) :
    x64Mach.UpdFlags x64CondReads s s' (maskCF ||| maskOF) := by
  refine keepsFlags_of_bits ?_ (fun _ => hpf) (fun _ => hzf) (fun _ => hsf) ?_ <;>
    (intro hb; simp [maskCF, maskOF] at hb)

theorem updFlags_maskCF {s s' : MachineData}
    (hpf : s'.status.pf = s.status.pf) (hzf : s'.status.zf = s.status.zf)
    (hsf : s'.status.sf = s.status.sf) (hof : s'.status.of = s.status.of) :
    x64Mach.UpdFlags x64CondReads s s' maskCF := by
  refine keepsFlags_of_bits ?_ (fun _ => hpf) (fun _ => hzf) (fun _ => hsf) (fun _ => hof)
  intro hb; simp [maskCF] at hb

theorem updFlags_maskOF {s s' : MachineData}
    (hcf : s'.status.cf = s.status.cf) (hpf : s'.status.pf = s.status.pf)
    (hzf : s'.status.zf = s.status.zf) (hsf : s'.status.sf = s.status.sf) :
    x64Mach.UpdFlags x64CondReads s s' maskOF := by
  refine keepsFlags_of_bits (fun _ => hcf) (fun _ => hpf) (fun _ => hzf) (fun _ => hsf) ?_
  intro hb; simp [maskOF] at hb

/-- Flags computed by Kraken's `cmp` for `a - b` at width `n`. -/
@[expose] def subFlags {n : Nat} (a b : BitVec n) : StatusFlags :=
  StatusFlags.from_result (a - b)
    { cf := (a - b).unsigned != a.unsigned - b.unsigned,
      af := ((a - b).take 4).unsigned != (a.take 4).unsigned - (b.take 4).unsigned,
      of := (a - b).signed != a.signed - b.signed }

private theorem subFlags_cf {n : Nat} (x y : BitVec n) :
    (subFlags x y).cf = x.ult y := by
  dsimp only [subFlags, StatusFlags.from_result, BitVec.unsigned, BitVec.ult]
  have hx := x.isLt; have hy := y.isLt
  have hsub : (x - y).toNat = (2 ^ n - y.toNat + x.toNat) % 2 ^ n := BitVec.toNat_sub x y
  by_cases hlt : x.toNat < y.toNat
  · have hlt2 : 2 ^ n - y.toNat + x.toNat < 2 ^ n := by
      have := Nat.add_lt_add_left hlt (2 ^ n - y.toNat)
      rwa [Nat.sub_add_cancel (Nat.le_of_lt hy)] at this
    rw [hsub, Nat.mod_eq_of_lt hlt2, decide_eq_true hlt, bne_iff_ne]
    intro heq
    exact Int.not_le.mpr (Int.sub_neg_of_lt (Int.ofNat_lt.mpr hlt)) (heq ▸ Int.natCast_nonneg _)
  · have hge : y.toNat ≤ x.toNat := Nat.le_of_not_lt hlt
    have hsum : 2 ^ n - y.toNat + x.toNat = 2 ^ n + (x.toNat - y.toNat) := by
      rw [Nat.add_comm, ← Nat.add_sub_assoc (Nat.le_of_lt hy), Nat.add_comm, Nat.add_sub_assoc hge]
    have hmod : (2 ^ n - y.toNat + x.toNat) % 2 ^ n = x.toNat - y.toNat := by
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hx)]
    rw [hsub, hmod, decide_eq_false hlt, bne_eq_false_iff_eq, Int.ofNat_sub hge]

private theorem subFlags_zf {n : Nat} (x y : BitVec n) :
    (subFlags x y).zf = decide (x = y) := by
  show (x - y == 0#n) = decide (x = y)
  by_cases heq : x = y
  · subst heq; rw [BitVec.sub_self, beq_self_eq_true, decide_eq_true rfl]
  · have hne : x - y ≠ 0#n := fun h =>
      heq (by rw [← BitVec.sub_add_cancel x y, h, BitVec.zero_add])
    rw [beq_eq_false_iff_ne.mpr hne, decide_eq_false heq]

private theorem subFlags_l {n : Nat} (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64) (x y : BitVec n) :
    ((subFlags x y).sf != (subFlags x y).of) = x.slt y :=
  bitvec_sub_slt_iff (by rcases hn with rfl | rfl | rfl | rfl <;> decide) x y

private theorem bool_not_dec {p q : Prop} [Decidable p] [Decidable q] (h : (¬p) ↔ q) :
    (!decide p) = decide q := by by_cases hp : p <;> simp [hp, ← h]

private theorem bool_or_dec {a b c : Prop} [Decidable a] [Decidable b] [Decidable c]
    (h : (a ∨ b) ↔ c) : (decide a || decide b) = decide c := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb, ← h]

private theorem bool_nand_dec {a b c : Prop} [Decidable a] [Decidable b] [Decidable c]
    (h : (¬a ∧ ¬b) ↔ c) : (!decide a && !decide b) = decide c := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb, ← h]

theorem cond_subFlags {n : Nat} (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64) (co : CmpOp)
    (x y : BitVec n) :
    (condOf co).interp (subFlags x y) = co.evalBits x y := by
  have hcf := subFlags_cf x y; have hzf := subFlags_zf x y; have hl := subFlags_l hn x y
  have hbeq : ((subFlags x y).sf == (subFlags x y).of) =
      !((subFlags x y).sf != (subFlags x y).of) := by
    cases (subFlags x y).sf <;> cases (subFlags x y).of <;> rfl
  have heqN : decide (x = y) = decide (x.toNat = y.toNat) :=
    decide_eq_decide.mpr ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  have heqI : decide (x = y) = decide (x.toInt = y.toInt) :=
    decide_eq_decide.mpr ⟨congrArg BitVec.toInt, BitVec.eq_of_toInt_eq⟩
  cases co with
  | eq => exact hzf
  | ult => exact hcf
  | slt => exact hl
  | ne => dsimp only [condOf, CondCode.interp, CmpOp.evalBits]; rw [hzf]; exact bool_not_dec Iff.rfl
  | uge =>
    dsimp only [condOf, CondCode.interp, CmpOp.evalBits]
    rw [hcf, BitVec.ult, BitVec.ule]; exact bool_not_dec Nat.not_lt
  | sge =>
    dsimp only [condOf, CondCode.interp, CmpOp.evalBits]
    rw [hbeq, hl, BitVec.slt, BitVec.sle]; exact bool_not_dec Int.not_lt
  | ule =>
    dsimp only [condOf, CondCode.interp, CmpOp.evalBits]
    rw [hcf, hzf, heqN, BitVec.ult, BitVec.ule]; exact bool_or_dec Nat.le_iff_lt_or_eq.symm
  | sle =>
    dsimp only [condOf, CondCode.interp, CmpOp.evalBits]
    rw [hzf, hl, heqI, BitVec.slt, BitVec.sle]
    exact bool_or_dec ⟨fun h => h.elim Int.le_of_lt Int.le_of_eq, Int.lt_or_eq_of_le⟩
  | ugt =>
    dsimp only [condOf, CondCode.interp, CmpOp.evalBits]
    rw [hcf, hzf, heqN, BitVec.ult, BitVec.ult]
    exact bool_nand_dec ⟨fun ⟨h1, h2⟩ => Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm h2),
      fun h => ⟨Nat.lt_asymm h, Nat.ne_of_gt h⟩⟩
  | sgt =>
    dsimp only [condOf, CondCode.interp, CmpOp.evalBits]
    rw [hzf, hbeq, hl, heqI, BitVec.slt, BitVec.slt]
    exact bool_nand_dec ⟨fun ⟨h1, h2⟩ =>
      (Int.lt_or_eq_of_le (Int.not_lt.mp h2)).resolve_right (Ne.symm h1),
      fun h => ⟨Int.ne_of_gt h, Int.lt_asymm h⟩⟩

/-- Flags computed by Kraken's `test` for `a &&& b` at width `n`. -/
@[expose] def testFlags {n : Nat} (a b : BitVec n) (af : Bool) : StatusFlags :=
  StatusFlags.from_result (a &&& b) { cf := false, af, of := false }

theorem cond_testFlags_self {n : Nat} (x : BitVec n) (af : Bool) (cc : CondCode) :
    cc.interp (testFlags x x af) = cc.interp (subFlags x 0#n) := by
  have hsub : x - 0#n = x := BitVec.sub_zero x
  have hand : x &&& x = x := BitVec.and_self
  have h0u : (0#n).unsigned = 0 := by dsimp only [BitVec.unsigned]; rw [BitVec.toNat_zero]; rfl
  have h0s : (0#n).signed = 0 := by dsimp only [BitVec.signed]; exact BitVec.toInt_zero
  have hf : (testFlags x x af).cf = (subFlags x 0#n).cf ∧
      (testFlags x x af).of = (subFlags x 0#n).of ∧ (testFlags x x af).zf = (subFlags x 0#n).zf ∧
      (testFlags x x af).sf = (subFlags x 0#n).sf ∧
      (testFlags x x af).pf = (subFlags x 0#n).pf := by
    dsimp only [testFlags, subFlags, StatusFlags.from_result]
    rw [hand, hsub, h0u, h0s, Int.sub_zero, Int.sub_zero, bne_self_eq_false, bne_self_eq_false]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  cases cc <;> dsimp only [CondCode.interp] <;>
    simp only [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2]

theorem cond_testFlags_z {n : Nat} (a b : BitVec n) (af : Bool) (neg : Bool) :
    (if neg then CondCode.nz else CondCode.z).interp (testFlags a b af) =
      (if neg then CmpOp.ne else CmpOp.eq).evalBits (a &&& b) 0#n := by
  cases neg <;> dsimp only [CondCode.interp, CmpOp.evalBits] <;>
    by_cases h : (a &&& b) = 0#n <;>
    simp [testFlags, StatusFlags.from_result, BitVec.zero, h]

theorem x64FlagCmpOk_of_subFlags {n : Nat} (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64)
    {s : MachineData} {x y : BitVec n}
    (hst : ∀ cc : CondCode, cc.interp s.status = cc.interp (subFlags x y)) :
    FlagCmpOk x64Mach x64Gpr s x y false := fun co cc _ hcc => by
  cases hcc; exact (hst (condOf co)).trans (cond_subFlags hn co x y)

theorem x64FlagCmpOk_of_testFlags {n : Nat} (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64)
    {s : MachineData} {x : BitVec n} {af : Bool} (hst : s.status = testFlags x x af) :
    FlagCmpOk x64Mach x64Gpr s x 0#n false := fun co cc _ hcc => by
  cases hcc
  have hi : (condOf co).interp s.status = (condOf co).interp (subFlags x 0#n) := by
    rw [hst]; exact cond_testFlags_self x af (condOf co)
  exact hi.trans (cond_subFlags hn co x 0#n)

theorem x64FlagCmpOk_of_zf {n : Nat} {s : MachineData} {x : BitVec n}
    (hzf : s.status.zf = decide (x = 0#n)) :
    FlagCmpOk x64Mach x64Gpr s x 0#n true := fun co cc hco hcc => by
  cases hcc
  have hco' : co = .eq ∨ co = .ne := by revert hco; cases co <;> decide
  rcases hco' with rfl | rfl
  · exact hzf
  · change (!s.status.zf) = decide (x ≠ 0#n); rw [hzf]; by_cases hx : x = 0#n <;> simp [hx]

theorem loadVal_bool_spec {m : Mem 64} {a : BitVec 64} {b : Bool}
    (h : loadVal m .bool a = some b) :
    ∃ i : Int, m.loadInt a 1 = some i ∧ (i = 0 ∨ i = 1) ∧ b = (i == 1) := by
  simp only [loadVal, Ty.bytes, Ty.size] at h
  peel1 h => i hl; peel1 h => _ h01
  simp only [Bool.or_eq_true, beq_iff_eq] at h01
  exact ⟨i, rfl, h01, (Option.some.inj h).symm⟩

theorem loadVal_bits_spec {m : Mem 64} {n : Nat} {a : BitVec 64} {v : BitVec n}
    (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64) (h : loadVal m (.bits n) a = some v) :
    ∃ i : Int, m.loadInt a (n / 8) = some i ∧ v = BitVec.ofInt n i := by
  have hb : (Ty.bits n).bytes = n / 8 := by rcases hn with rfl | rfl | rfl | rfl <;> decide
  simp only [loadVal, hb] at h; peel1 h => i hl; exact ⟨i, rfl, (Option.some.inj h).symm⟩

theorem loadVal_width_spec {m : Mem 64} (w : Width) {a : BitVec 64} {v : BitVec w.bits}
    (h : loadVal m (.bits w.bits) a = some v) :
    ∃ i : Int, m.loadInt a w.bytes = some i ∧ v = BitVec.ofInt w.bits i := by
  have hwn : w.bits = 8 ∨ w.bits = 16 ∨ w.bits = 32 ∨ w.bits = 64 := by
    cases w <;> decide
  obtain ⟨i, hi, rfl⟩ := loadVal_bits_spec hwn h
  have hb : w.bits / 8 = w.bytes := by cases w <;> decide
  exact ⟨i, hb ▸ hi, rfl⟩

theorem storeMem_bool_eq (m : Mem 64) (a : BitVec 64) (b : Bool) :
    storeMem m .bool a b = Mem.storeInt m a 1 (BitVec.ofNat 8 b.toNat).toInt := by
  cases b <;> rfl

theorem storeMem_bits_eq (m : Mem 64) {n : Nat}
    (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64) (a : BitVec 64) (v : BitVec n) :
    storeMem m (.bits n) a v = Mem.storeInt m a (n / 8) v.toInt := by
  rcases hn with rfl | rfl | rfl | rfl <;> rfl

theorem storeMem_width_eq (m : Mem 64) (w : Width) (a : BitVec 64) (v : BitVec w.bits) :
    storeMem m (.bits w.bits) a v = Mem.storeInt m a w.bytes v.toInt := by
  have hwn : w.bits = 8 ∨ w.bits = 16 ∨ w.bits = 32 ∨ w.bits = 64 := by
    cases w <;> decide
  have hb : w.bits / 8 = w.bytes := by cases w <;> decide
  rw [storeMem_bits_eq m hwn a v, hb]

/-! ## 4. `Directive.FallsTo` / `x64Mach.FallsTo` Combinators and Primitive Directives -/

theorem x64_fallsTo_of_wp {c : List Directive} {g : List Reg64} {f : FlagMask}
    {s : MachineData} {Q : MachineData → Prop}
    (hwp : ∀ [Host] (E : Int64 → MachineData → Prop),
      _root_.Program.wp c (fun s' => Q s' ∧ x64Mach.Frame x64CondReads s s' g [] f) E s)
    {h : Host} {k : Nat} {post : MachineState → Prop} :
    x64Mach.FallsTo x64CondReads h k c g [] f s Q post :=
  fun hinf hcont =>
    Program.wp.eventually (@hwp h (fun _ _ => False)) hinf
      (fun s' ⟨hq, hf⟩ => hcont s' hq hf) (fun _ _ hf => hf.elim)

/-- Single-directive `FallsTo` bridge directly to `x64Mach.FallsTo`. -/
private theorem dir_to_x64FallsTo {dir : Directive} {g : List Reg64} {f : FlagMask}
    {s : MachineData} {Q P : MachineData → Prop}
    (hd : Directive.FallsTo dir s Q)
    (hqp : ∀ s', Q s' → P s' ∧ x64Mach.Frame x64CondReads s s' g [] f)
    {h : Host} {k : Nat} {post : MachineState → Prop} :
    x64Mach.FallsTo x64CondReads h k [dir] g [] f s P post :=
  x64_fallsTo_of_wp fun {_} _ => Program.wp.mono (Directive.FallsTo.wp hd) hqp

theorem fallsTo_argToBits {w : Width} (s : MachineData) (rd : Reg64)
    {pa : PArg Reg64 RegMm CondCode (.bits w.bits)} {v : BitVec w.bits} {dir : Instr}
    (hd : argToBitsI w rd pa = some dir) (hpa : x64Mach.PArgHolds s (.bits w.bits) pa v) :
    Directive.FallsTo (.instr dir) s (fun s' =>
      ∃ rv, rv.setWidth w.bits = v ∧ s' = { s with regs := s.regs.set64 rd rv }) := by
  cases pa with
  | vec _ => cases hd
  | gpr rs =>
    cases hd; have hrs := (GprHolds.bits_iff w _ _).1 hpa
    intro _ _ _ _ _ hk; refine fallsTo_movW w s rd rs _ _ _ _ ?_
    rintro s' rfl; exact hk _ ⟨_, by rw [setWidth_movWVal, hrs], rfl⟩
  | imm c0 =>
    cases hd; rcases hpa with rfl; intro _ _ _ _ _ hk
    refine fallsTo_moviD s rd (c0.setWidth 64) _ _ _ _ ?_
    rintro s' rfl; exact hk _ ⟨c0.setWidth 64, setWidth_64_setWidth w c0, rfl⟩

theorem wp_setccOnly [Host] {E : Int64 → MachineData → Prop} (s : MachineData)
    (rd : Reg64) (cc : CondCode) :
    _root_.Program.wp (setccOnly rd cc)
      (fun s' => s' = { s with
        regs := s.regs.set64 rd
          ((s.regs.get64 rd).replaceLow (BitVec.ofNat 8 (cc.interp s.status).toNat)) }) E s := by
  simp only [setccOnly, setccOnlyIns, emitClean_cons, emitClean_nil]
  exact Directive.FallsTo.wp (fallsTo_setcc s cc rd)

theorem wp_setccMove [Host] {E : Int64 → MachineData → Prop} (s : MachineData)
    (rd : Reg64) (cc : CondCode) :
    _root_.Program.wp (setccMove rd cc)
      (· = { s with regs := s.regs.set64 rd (BitVec.ofNat 64 (cc.interp s.status).toNat) })
      E s := by
  simp only [setccMove, setccMoveIns, emitClean_cons, emitClean_nil]; isel_steps; dsimp only
  rw [Reg64s.get64_set64_same, replaceLow_setWidth_le (n := 8) (by decide), Reg64s.set64_set64_same]
  cases cc.interp s.status <;> rfl

theorem fallsTo_boolArgTo8 (s : MachineData) (rd : Reg64)
    {pa : PArg Reg64 RegMm CondCode .bool} {b : Bool} {dir : Instr}
    (hd : boolArgTo8I rd pa = some dir) (hpa : x64Mach.PArgHolds s .bool pa b) :
    Directive.FallsTo (.instr dir) s (fun s' =>
      ∃ rv, rv.setWidth 8 = BitVec.ofNat 8 b.toNat ∧
        s' = { s with regs := s.regs.set64 rd rv }) := by
  cases pa with
  | vec _ => cases hd
  | gpr rs =>
    cases hd; have hrs : (s.regs.get64 rs).setWidth 8 = BitVec.ofNat 8 b.toNat := hpa
    intro _ _ _ _ _ hk; simp only [t_step_simp, hrs]; dsimp only [Reg64s.set]
    exact hk _ ⟨_, replaceLow_setWidth_le (by decide) _ _, rfl⟩
  | imm b0 =>
    cases hd; rcases hpa with rfl; intro _ _ _ _ _ hk
    refine fallsTo_moviD s rd (BitVec.ofNat 64 b0.toNat) _ _ _ _ ?_
    rintro s' rfl; exact hk _ ⟨BitVec.ofNat 64 b0.toNat, by cases b0 <;> rfl, rfl⟩
  | flag cc =>
    cases hd; have hcc : cc.interp s.status = b := hpa; intro _ _ _ _ _ hk
    refine fallsTo_setcc s cc rd _ _ _ _ ?_
    rintro s' rfl; rw [hcc]; exact hk _ ⟨_, replaceLow_setWidth_le (by decide) _ _, rfl⟩

private theorem fallsTo_clearFlags (s : MachineData) :
    Directive.FallsTo (ins32 (.xor (.reg (d .r10)) (.reg (d .r10)))) s (fun s' =>
      ∃ status, s' = { s with regs := s.regs.set64 .r10 0#64, status } ∧
        status.cf = false ∧ status.of = false) := by
  intro _ _ _ _ _ hk
  simp only [t_step_simp, StatusFlags.from_result]
  intro af
  rw [BitVec.xor_self, BitVec.zeroExtend_eq_setWidth]
  exact hk _ ⟨_, rfl, rfl, rfl⟩

theorem fallsTo_testb_self (s : MachineData) (r : Reg64) {b : Bool}
    (hb : GprHolds (s.regs.get64 r) .bool b) :
    Directive.FallsTo (ins8 (.test (.reg (b8 r)) (.reg (b8 r)))) s (fun s' =>
      ∃ status, s' = { s with status } ∧ CondCode.nz.interp status = b) := by
  intro _ _ _ _ _ hk
  have hr8 : (s.regs.get64 r).setWidth 8 = BitVec.ofNat 8 b.toNat := hb
  simp only [t_step_simp, hr8, StatusFlags.from_result]
  intro af
  refine hk _ ⟨_, rfl, ?_⟩
  cases b <;> rfl

theorem wp_addrToExpr [Host] {E : Int64 → MachineData → Prop} (s s₀ : MachineData)
    (a : AddrArg Reg64) (ha : ∀ r ∈ a.regs, r ∉ x64Scratch)
    (hr : ∀ r ∈ a.regs, s.regs.get64 r = s₀.regs.get64 r) :
    _root_.Program.wp (addrToExpr a).1 (fun s' =>
      s'.regs.get64 .r11 = s.regs.get64 .r11 ∧
      (∀ r, r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧
      s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
      (∀ (regs' : Reg64s), (∀ r ∈ .r10 :: a.regs, regs'.get64 r = s'.regs.get64 r) →
        ∀ [Kraken.Labels] (p : Std.Rco Int64),
          (@AddrExpr.interp _ ⟨.W64⟩ (addrToExpr a).2.1 regs' p).zeroExtend 64 =
            a.eval (s₀.regs.get64)) ∧
      x64Mach.UpdFlags x64CondReads s s' (addrToExpr a).2.2) E s := by
  have hset10 : ∀ v, (s.regs.set64 .r10 v).get64 .r11 = s.regs.get64 .r11 ∧
      ∀ r, r ≠ .r10 → (s.regs.set64 .r10 v).get64 r = s.regs.get64 r := fun v =>
    ⟨Reg64s.get64_set64_of_ne _ .r10 .r11 _ (by decide),
      fun r hr' => Reg64s.get64_set64_of_ne _ .r10 r _ hr'.symm⟩
  have hnil : ∀ {ae : AddrExpr}, (∀ (regs' : Reg64s),
      (∀ r ∈ .r10 :: a.regs, regs'.get64 r = s.regs.get64 r) →
      ∀ [Kraken.Labels] (p : Std.Rco Int64),
        (@AddrExpr.interp _ ⟨.W64⟩ ae regs' p).zeroExtend 64 = a.eval (s₀.regs.get64)) →
      _root_.Program.wp [] (fun s' => s'.regs.get64 .r11 = s.regs.get64 .r11 ∧
        (∀ r, r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧ s'.dmem = s.dmem ∧
        s'.zmms = s.zmms ∧ (∀ (regs' : Reg64s),
          (∀ r ∈ .r10 :: a.regs, regs'.get64 r = s'.regs.get64 r) →
          ∀ [Kraken.Labels] (p : Std.Rco Int64),
            (@AddrExpr.interp _ ⟨.W64⟩ ae regs' p).zeroExtend 64 = a.eval (s₀.regs.get64)) ∧
        x64Mach.UpdFlags x64CondReads s s' maskNone) E s :=
    fun h => _root_.Program.wp_nil ⟨rfl, fun _ _ => rfl, rfl, rfl, h, updFlags_of_status_eq rfl _⟩
  cases a with
  | baseDisp r off =>
    have hnr := ne_of_not_mem_x64Scratch (ha r List.mem_cons_self)
    have hr' : s.regs.get64 r = s₀.regs.get64 r := hr r List.mem_cons_self
    delta addrToExpr addrToExprIns; dsimp only
    cases h0 : (off == 0) with
    | true =>
      have hoff : off = 0 := beq_iff_eq.mp h0; simp only [↓reduceIte, emitClean_nil]
      refine hnil fun regs' hregs _ p => ?_
      rw [atReg_interp, hregs r (List.mem_cons_of_mem _ List.mem_cons_self), hr', hoff]
      delta AddrArg.eval; dsimp only; rw [Int64.toBitVec_zero, BitVec.add_zero]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hf : fitsImm32 off.toBitVec with
      | true =>
        simp only [↓reduceIte, emitClean_nil]
        refine hnil fun regs' hregs _ p => ?_
        rw [AddrExpr.interp_base_disp, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq (n := 64),
          hregs r (List.mem_cons_of_mem _ List.mem_cons_self), hr']; rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, emitClean_cons, emitClean_nil]; isel_steps
        · intro _ p; dsimp only
          simp only [atSIB_interp, AddrScale.shift, BitVec.shiftLeft_zero, Int64.toBitVec_zero,
            BitVec.add_zero]
          rw [Reg64s.get64_set64_of_ne _ .r10 r _ hnr.1.symm, Reg64s.get64_set64_same, hr']
        · dsimp only; rw [Reg64s.set64_set64_same]
          exact ⟨(hset10 _).1, (hset10 _).2, rfl, rfl, fun regs' hregs _ _ => by
            rw [atReg_interp, hregs .r10 List.mem_cons_self, Reg64s.get64_set64_same]; rfl,
            updFlags_of_status_eq rfl _⟩
  | baseIdxDisp rb ri sc off =>
    have hrb := ne_of_not_mem_x64Scratch (ha rb List.mem_cons_self)
    have hri := ne_of_not_mem_x64Scratch (ha ri (List.mem_cons_of_mem _ List.mem_cons_self))
    have hbr : s.regs.get64 rb = s₀.regs.get64 rb := hr rb List.mem_cons_self
    have hir : s.regs.get64 ri = s₀.regs.get64 ri :=
      hr ri (List.mem_cons_of_mem _ List.mem_cons_self)
    delta addrToExpr addrToExprIns; dsimp only
    cases hf : fitsImm32 off.toBitVec with
    | true =>
      simp only [↓reduceIte, emitClean_nil]
      refine hnil fun regs' hregs _ p => ?_
      rw [atSIB_interp, hregs rb (List.mem_cons_of_mem _ List.mem_cons_self),
        hregs ri (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
        hbr, hir]; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, emitClean_cons, emitClean_nil]; isel_steps
      · intro _ p; dsimp only
        simp only [atSIB_interp, AddrScale.shift, BitVec.shiftLeft_zero, Int64.toBitVec_zero,
          BitVec.add_zero]
        rw [Reg64s.get64_set64_of_ne _ .r10 rb _ hrb.1.symm, Reg64s.get64_set64_same, hbr]
      · dsimp only; rw [Reg64s.set64_set64_same]
        refine ⟨(hset10 _).1, (hset10 _).2, rfl, rfl, fun regs' hregs _ _ => ?_,
          updFlags_of_status_eq rfl _⟩
        rw [atSIB_interp, hregs .r10 List.mem_cons_self,
          hregs ri (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))]
        delta AddrArg.eval; dsimp only
        simp only [Reg64s.get64_set64_same, Reg64s.get64_set64_of_ne _ .r10 ri _ hri.1.symm, hir,
          AddrScale.shift, Int64.toBitVec_zero, BitVec.add_zero]; ac_rfl
  | imm addr =>
    delta addrToExpr addrToExprIns; dsimp only
    simp only [emitClean_cons, emitClean_nil]; isel_steps
    exact ⟨(hset10 _).1, (hset10 _).2, rfl, rfl, fun regs' hregs _ _ => by
      rw [atReg_interp, hregs .r10 List.mem_cons_self, Reg64s.get64_set64_same]; rfl,
      updFlags_of_status_eq rfl _⟩

private theorem singleNonZeroByteGo_spec (mask : BitVec 64) :
    ∀ (m : Nat) (found : Option (Nat × BitVec 8)) (k : Nat) (b8 : BitVec 8),
      singleNonZeroByteGo mask m found = some (k, b8) →
      (found = none →
        k < m ∧ b8 = (mask >>> (8 * k)).truncate 8 ∧
        ∀ j, j < m → j ≠ k → (mask >>> (8 * j)).truncate 8 = 0#8) ∧
      (∀ k₀ b₀, found = some (k₀, b₀) →
        k = k₀ ∧ b8 = b₀ ∧ ∀ j, j < m → (mask >>> (8 * j)).truncate 8 = 0#8)
  | 0, found, k, b8, h => by
    change found = some (k, b8) at h
    refine ⟨(fun hn => by rw [hn] at h; cases h), fun k₀ b₀ hs => ?_⟩
    rw [hs, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | m' + 1, found, k, b8, h => by
    dsimp only [singleNonZeroByteGo] at h
    by_cases hb : (mask >>> (8 * m')).truncate 8 == 0#8
    · simp only [hb, ↓reduceIte] at h
      have hb0 : (mask >>> (8 * m')).truncate 8 = 0#8 := beq_iff_eq.mp hb
      have ih := singleNonZeroByteGo_spec mask m' found k b8 h
      refine ⟨fun hn => let ⟨hk, hbm, hall⟩ := ih.1 hn; ⟨Nat.lt_succ_of_lt hk, hbm,
          fun j hj hne => (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (fun h' => hall j h' hne)
            (· ▸ hb0)⟩,
        fun k₀ b₀ hs => let ⟨hk, hbm, hall⟩ := ih.2 k₀ b₀ hs; ⟨hk, hbm,
          fun j hj => (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hall j) (· ▸ hb0)⟩⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      cases found with
      | some p => simp at h
      | none =>
        obtain ⟨rfl, rfl, hall⟩ :=
          (singleNonZeroByteGo_spec mask m' (some (m', _)) k b8 h).2 m' _ rfl
        exact ⟨fun _ => ⟨Nat.lt_succ_self _, rfl,
          fun j hj hne => hall j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hne)⟩,
          fun _ _ hs => by cases hs⟩

private theorem nat_mul8_add_lt {j r b : Nat} (hj : j < b) (hr : r < 8) :
    8 * j + r < 8 * b :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr _)
    (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 8 hj)

theorem singleNonZeroByte?_iff (w : Width) (va cy : BitVec w.bits)
    (k : Nat) (b8 : BitVec 8)
    (hs : singleNonZeroByte? w (cy.setWidth 64) = some (k, b8)) :
    (w = .W16 ∨ w = .W32 ∨ w = .W64) ∧ k < w.bytes ∧
    (((va >>> (8 * k)).truncate 8 &&& b8) = 0#8 ↔ (va &&& cy) = 0#w.bits) := by
  have hw : w = .W16 ∨ w = .W32 ∨ w = .W64 := by
    cases w <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl) | cases hs
  have hs' : singleNonZeroByteGo (cy.setWidth 64) w.bytes none = some (k, b8) := by
    rcases hw with rfl | rfl | rfl <;> exact hs
  obtain ⟨hk, rfl, hzero⟩ := (singleNonZeroByteGo_spec (cy.setWidth 64) w.bytes none k b8 hs').1 rfl
  refine ⟨hw, hk, ?_⟩
  have hbits : 8 * w.bytes = w.bits := by rcases hw with rfl | rfl | rfl <;> rfl
  have hle : w.bits ≤ 64 := width_bits_le_64 w
  have hcy : ∀ j (hj : j < w.bytes) (r : Nat) (hr : r < 8),
      cy.getLsbD (8 * j + r) = (((cy.setWidth 64) >>> (8 * j)).truncate 8).getLsbD r := by
    intro j hj r hr
    have hlt : 8 * j + r < w.bits := hbits ▸ nat_mul8_add_lt hj hr
    rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, decide_eq_true hr, Bool.true_and,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      decide_eq_true (Nat.lt_of_lt_of_le hlt hle), Bool.true_and]
  constructor
  · intro h8
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, Bool.and_eq_false_iff]
    have hij : i / 8 < w.bytes :=
      Nat.div_lt_of_lt_mul (hbits.symm ▸ hi)
    have hir : i % 8 < 8 := Nat.mod_lt _ (by decide)
    have hid : 8 * (i / 8) + i % 8 = i := Nat.div_add_mod i 8
    by_cases hjk : i / 8 = k
    · have hg := congrArg (fun x => x.getLsbD (i % 8)) h8
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, Bool.and_eq_false_iff] at hg
      have hcyk := hcy k hk (i % 8) hir
      rw [← hid, hjk, hcyk]
      rcases hg with hva | hvb
      · left
        rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, decide_eq_true hir, Bool.true_and,
          BitVec.getLsbD_ushiftRight] at hva
        exact hva
      · exact Or.inr hvb
    · right
      rw [← hid, hcy (i / 8) hij (i % 8) hir, hzero (i / 8) hij hjk, BitVec.getLsbD_zero]
  · intro hw0
    apply BitVec.eq_of_getLsbD_eq; intro r hr
    have hlt : 8 * k + r < w.bits := hbits ▸ nat_mul8_add_lt hk hr
    have hg := congrArg (fun x => x.getLsbD (8 * k + r)) hw0
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hg
    rw [BitVec.getLsbD_and, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      decide_eq_true hr, Bool.true_and, BitVec.getLsbD_ushiftRight, ← hcy k hk r hr,
      BitVec.getLsbD_zero]
    exact hg

theorem addAddrByteOff?_spec {a a' : AddrArg Reg64} {k : Nat}
    (h : addAddrByteOff? a k = some a') :
    (∀ get, a'.eval get = a.eval get + BitVec.ofNat 64 k) ∧
    a'.regs = a.regs ∧
    (x64AddrValid a = true → x64AddrValid a' = true) := by
  cases a with
  | imm _ => cases h
  | baseDisp r d =>
    delta addAddrByteOff? at h; dsimp only at h
    cases hf : fitsImm32 (d.toBitVec + BitVec.ofNat 64 k) with
    | false => rw [hf] at h; cases h
    | true =>
      rw [hf] at h; cases Option.some.inj h
      refine ⟨fun get => ?_, rfl, fun _ => rfl⟩
      delta AddrArg.eval; dsimp only; rw [Int64.toBitVec_ofBitVec, BitVec.add_assoc]
  | baseIdxDisp rb ri sc d =>
    delta addAddrByteOff? at h; dsimp only at h
    cases hf : fitsImm32 (d.toBitVec + BitVec.ofNat 64 k) with
    | false => rw [hf] at h; cases h
    | true =>
      rw [hf] at h; cases Option.some.inj h
      refine ⟨fun get => ?_, rfl, fun hv => ?_⟩
      · delta AddrArg.eval; dsimp only; rw [Int64.toBitVec_ofBitVec]; ac_rfl
      · cases ri <;> exact hv

theorem wp_addrToExpr_or_r10 [Host] {E : Int64 → MachineData → Prop} (s : MachineData)
    (a : AddrArg Reg64)
    (ha : (∀ r ∈ a.regs, r ∉ x64Scratch) ∨
      (∃ rb sc disp, a = AddrArg.baseIdxDisp rb .r10 sc disp ∧
        fitsImm32 disp.toBitVec = true ∧ rb ∉ x64Scratch)) :
    _root_.Program.wp (addrToExpr a).1 (fun s' =>
      s'.regs.get64 .r11 = s.regs.get64 .r11 ∧
      (∀ r, r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧
      (∀ r ∈ a.regs, s'.regs.get64 r = s.regs.get64 r) ∧
      s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
      (∀ (regs' : Reg64s), (∀ r ∈ .r10 :: a.regs, regs'.get64 r = s'.regs.get64 r) →
        ∀ [Kraken.Labels] (p : Std.Rco Int64),
          (@AddrExpr.interp _ ⟨.W64⟩ (addrToExpr a).2.1 regs' p).zeroExtend 64 =
            a.eval (s.regs.get64))) E s := by
  rcases ha with ha | ⟨rb, sc, disp, rfl, hfit, _⟩
  · refine Program.wp.mono (wp_addrToExpr s s a ha fun _ _ => rfl) ?_
    rintro s1 ⟨hr11, hr, hm, hz, haddr, _⟩
    refine ⟨hr11, hr, fun r hmem => hr r (ne_of_not_mem_x64Scratch (ha r hmem)).1,
      hm, hz, haddr⟩
  · delta addrToExpr addrToExprIns; dsimp only; simp only [hfit, ↓reduceIte, emitClean_nil]
    refine _root_.Program.wp_nil ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, ?_⟩
    intro regs' hregs _ p
    have hrb : regs'.get64 rb = s.regs.get64 rb :=
      hregs rb (List.mem_cons_of_mem _ List.mem_cons_self)
    have hr10 : regs'.get64 .r10 = s.regs.get64 .r10 := hregs .r10 List.mem_cons_self
    rw [atSIB_interp, hrb, hr10]
    rfl

/-! ## 5. Non-`op` `GprTarget` Specifications -/

theorem x64Gpr_negCond_reads (cc : CondCode) :
    x64Gpr.condReads (x64Gpr.negCond cc) = x64Gpr.condReads cc :=
  x64NegCond_reads cc

theorem x64Gpr_negCond_eval (s : MachineData) (cc : CondCode) :
    x64Mach.evalCond s (x64Gpr.negCond cc) = !x64Mach.evalCond s cc :=
  x64NegCond_interp cc s.status

theorem x64Gpr_clearFlags_spec {h : Host} {k : Nat} {s : MachineData}
    {post : MachineState → Prop} :
    x64Mach.FallsTo x64Gpr.condReads h k x64Gpr.clearFlags x64Scratch [] FlagMask.all s
      (fun s' => (∀ cc ∈ x64Gpr.zeroFlags, x64Mach.evalCond s' cc = false) ∧ s'.dmem = s.dmem)
      post := by
  refine dir_to_x64FallsTo (fallsTo_clearFlags s) ?_
  rintro s' ⟨st, rfl, hcf, hof⟩
  refine ⟨⟨fun cc hc => ?_, rfl⟩, by isel_x64_frame⟩
  rcases List.mem_cons.mp hc with rfl | hc
  · exact hcf
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact hof
    · nomatch hc

theorem x64Gpr_mov_spec {h : Host} {k : Nat} {rd rs : Reg64} {s : MachineData}
    {post : MachineState → Prop} :
    x64Mach.FallsTo x64Gpr.condReads h k (x64Gpr.mov rd rs) [rd] [] FlagMask.none s
      (fun s' => s'.regs.get64 rd = s.regs.get64 rs ∧ s'.dmem = s.dmem) post := by
  refine x64_fallsTo_of_wp fun {_} _ => ?_
  change _root_.Program.wp (emitClean [movI rd rs]) _ _ s
  simp only [emitClean_cons, emitClean_nil]; isel_steps; exact ⟨⟨by simp, rfl⟩, by isel_x64_frame⟩

theorem x64Gpr_movi_spec {h : Host} {k : Nat} {rd : Reg64} {c0 : BitVec 64} {s : MachineData}
    {post : MachineState → Prop} :
    x64Mach.FallsTo x64Gpr.condReads h k (x64Gpr.movi rd c0) (rd :: x64Scratch) [] FlagMask.none s
      (fun s' => s'.regs.get64 rd = c0 ∧ s'.dmem = s.dmem) post := by
  refine x64_fallsTo_of_wp fun {_} _ => ?_
  change _root_.Program.wp (emitClean [moviI rd c0]) _ _ s
  simp only [emitClean_cons, emitClean_nil]; isel_steps; exact ⟨⟨by simp, rfl⟩, by isel_x64_frame⟩

theorem x64Gpr_setcc_spec {h : Host} {k : Nat} {rd : Reg64} {cc : CondCode} {s : MachineData}
    {post : MachineState → Prop} (_hrd : rd ∉ x64Scratch) :
    x64Mach.FallsTo x64Gpr.condReads h k (x64Gpr.setcc rd cc) (rd :: x64Scratch) [] FlagMask.none s
      (fun s' => GprHolds (s'.regs.get64 rd) .bool (x64Mach.evalCond s cc) ∧ s'.dmem = s.dmem)
      post := by
  refine x64_fallsTo_of_wp fun {_} _ => Program.wp.mono (wp_setccOnly s rd cc) ?_
  rintro s' rfl; refine ⟨⟨?_, rfl⟩, by isel_x64_frame⟩
  delta GprHolds; dsimp only; rw [Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide)]

theorem x64Gpr_jmp_spec {h : Host} {k j : Nat} {l : Sym} {s : MachineData}
    {post : MachineState → Prop}
    (hc : (x64Gpr.jmp l).IsInfixAt (x64Mach.prog h) k)
    (hj : x64Mach.labelAddr h l = x64Mach.addrOf h j)
    (hk : ∀ s', x64Mach.Frame x64Gpr.condReads s s' x64Scratch [] FlagMask.none →
      x64Mach.mem s' = x64Mach.mem s → x64Mach.Run h j s' post) :
    x64Mach.Run h k s post := by
  letI := h; refine Host.eventually_of_interp_cps (List.isInfixAt_singleton.mp hc) ?_
  simp only [t_step_simp]; have hlab : Kraken.Labels.label! l = Host.addrOf j := hj
  rw [hlab, Int64.ofBitVec_toBitVec, Int64.add_comm, Int64.sub_add_cancel]
  exact hk s (Machine.Frame.refl _ _ _ _ _) rfl

theorem x64Gpr_jcc_spec {h : Host} {k j : Nat} {cc : CondCode} {l : Sym} {s : MachineData}
    {post : MachineState → Prop}
    (hc : (x64Gpr.jcc cc l).IsInfixAt (x64Mach.prog h) k)
    (hj : x64Mach.labelAddr h l = x64Mach.addrOf h j)
    (hk : ∀ s', x64Mach.Frame x64Gpr.condReads s s' x64Scratch [] FlagMask.none →
      x64Mach.mem s' = x64Mach.mem s →
      (x64Mach.evalCond s cc = true → x64Mach.Run h j s' post) ∧
      (x64Mach.evalCond s cc = false → x64Mach.Run h (k + (x64Gpr.jcc cc l).length) s' post)) :
    x64Mach.Run h k s post := by
  letI := h; refine Host.eventually_of_interp_cps (List.isInfixAt_singleton.mp hc) ?_
  simp only [t_step_simp]; have hlab : Kraken.Labels.label! l = Host.addrOf j := hj
  have hrun := hk s (Machine.Frame.refl _ _ _ _ _) rfl
  cases hcc : cc.interp s.status with
  | true => simp only [↓reduceIte, hlab]; dsimp only [Kraken.Effects.All]; exact hrun.1 hcc
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [Kraken.Effects.All]; exact hrun.2 hcc

private theorem x64JnzGpr_spec {h : Host} {k j : Nat} {r : Reg64} {inv : Bool} {l : Sym} {b : Bool}
    {s : MachineData} {post : MachineState → Prop}
    (hc : (x64JnzGpr r inv l).1.IsInfixAt (x64Mach.prog h) k)
    (hj : x64Mach.labelAddr h l = x64Mach.addrOf h j)
    (_hr : r ∉ x64Scratch)
    (hb : GprHolds (x64Mach.getGpr s r) .bool b)
    (hk : ∀ s', x64Mach.Frame x64Gpr.condReads s s' x64Scratch [] (x64JnzGpr r inv l).2 →
      x64Mach.mem s' = x64Mach.mem s →
      ((if inv then !b else b) = true → x64Mach.Run h j s' post) ∧
      ((if inv then !b else b) = false →
        x64Mach.Run h (k + (x64JnzGpr r inv l).1.length) s' post)) :
    x64Mach.Run h k s post := by
  letI := h
  have hw0 : _root_.Program.wp [ins8 (.test (.reg (b8 r)) (.reg (b8 r)))]
      (fun s' => ∃ status, s' = { s with status } ∧ CondCode.nz.interp status = b)
      (fun _ _ => False) s :=
    Directive.FallsTo.wp (fallsTo_testb_self s r hb)
  refine Program.wp.eventually hw0 (List.isInfixAt_singleton.mpr hc.cons.1) ?_
    (fun _ _ hf => hf.elim)
  rintro s1 ⟨st, rfl, hnz⟩
  refine Host.eventually_of_interp_cps hc.cons.2.cons.1 ?_
  simp only [t_step_simp]
  have hfr : x64Mach.Frame x64Gpr.condReads s { s with status := st } x64Scratch [] maskAll :=
    x64_frame_of_eq (fun _ _ => rfl) rfl (updFlags_maskAll s _)
  have hrun := hk { s with status := st } hfr rfl
  have hlab : Kraken.Labels.label! l = Host.addrOf j := hj
  have hcond : (if inv then CondCode.z else CondCode.nz).interp st = if inv then !b else b := by
    cases inv
    · exact hnz
    · simp only [↓reduceIte]; dsimp only [CondCode.interp] at hnz ⊢; rw [← hnz, Bool.not_not]
  cases hb' : (if inv then !b else b) with
  | true =>
    have hcc : (if inv then CondCode.z else CondCode.nz).interp st = true := hcond.trans hb'
    simp only [hcc, ↓reduceIte, hlab]; dsimp only [Kraken.Effects.All]
    exact hrun.1 hb'
  | false =>
    have hcc : (if inv then CondCode.z else CondCode.nz).interp st = false := hcond.trans hb'
    simp only [hcc, Bool.false_eq_true, ↓reduceIte]; dsimp only [Kraken.Effects.All]
    exact hrun.2 hb'

theorem x64Gpr_jnzGpr_spec {h : Host} {k j : Nat} {r : Reg64} {l : Sym} {b : Bool}
    {s : MachineData} {post : MachineState → Prop}
    (hc : (x64Gpr.jnzGpr r l).1.IsInfixAt (x64Mach.prog h) k)
    (hj : x64Mach.labelAddr h l = x64Mach.addrOf h j)
    (hr : r ∉ x64Scratch)
    (hb : GprHolds (x64Mach.getGpr s r) .bool b)
    (hk : ∀ s', x64Mach.Frame x64Gpr.condReads s s' x64Scratch [] (x64Gpr.jnzGpr r l).2 →
      x64Mach.mem s' = x64Mach.mem s →
      (b = true → x64Mach.Run h j s' post) ∧
      (b = false → x64Mach.Run h (k + (x64Gpr.jnzGpr r l).1.length) s' post)) :
    x64Mach.Run h k s post :=
  x64JnzGpr_spec hc hj hr hb hk

theorem x64Gpr_jnzGprInv_spec {fn : Reg64 → Bool → Sym → List Directive × FlagMask}
    {h : Host} {k j : Nat} {r : Reg64} {inv : Bool} {l : Sym} {b : Bool}
    {s : MachineData} {post : MachineState → Prop}
    (hfn : x64Gpr.jnzGprInv? = some fn)
    (hc : (fn r inv l).1.IsInfixAt (x64Mach.prog h) k)
    (hj : x64Mach.labelAddr h l = x64Mach.addrOf h j)
    (hr : r ∉ x64Scratch)
    (hb : GprHolds (x64Mach.getGpr s r) .bool b)
    (hk : ∀ s', x64Mach.Frame x64Gpr.condReads s s' x64Scratch [] (fn r inv l).2 →
      x64Mach.mem s' = x64Mach.mem s →
      ((if inv then !b else b) = true → x64Mach.Run h j s' post) ∧
      ((if inv then !b else b) = false → x64Mach.Run h (k + (fn r inv l).1.length) s' post)) :
    x64Mach.Run h k s post := by
  cases hfn
  exact x64JnzGpr_spec hc hj hr hb hk

private theorem nat_cases_width (n : Nat) :
    n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64 ∨ (n ≠ 8 ∧ n ≠ 16 ∧ n ≠ 32 ∧ n ≠ 64) :=
  if h8 : n = 8 then .inl h8 else if h16 : n = 16 then .inr (.inl h16)
  else if h32 : n = 32 then .inr (.inr (.inl h32))
  else if h64 : n = 64 then .inr (.inr (.inr (.inl h64)))
  else .inr (.inr (.inr (.inr ⟨h8, h16, h32, h64⟩)))

private def loadTailDir (t : Ty) (rd : Reg64) (addr : AddrExpr) (dir : Directive) : Prop :=
  match t with
  | .bool => dir = ins32 (.movzx (.reg (d rd)) (.mem addr : RegOrMem .W8))
  | .bits n =>
    if n = 8 then dir = ins32 (.movzx (.reg (d rd)) (.mem addr : RegOrMem .W8))
    else if n = 16 then dir = ins32 (.movzx (.reg (d rd)) (.mem addr : RegOrMem .W16))
    else if n = 32 then dir = ins32 (.mov (.reg (d rd)) (.mem addr))
    else if n = 64 then dir = ins (.mov (.reg (q rd)) (.mem addr)) else False
  | _ => False

private theorem setWidth_widen_64 {w : Nat} (x : BitVec w) (h : w ≤ 32) :
    (x.setWidth 32).setWidth 64 = x.setWidth 64 := setWidth_32_64 h x

private theorem load_All_of_loadInt (s : MachineData) (addr : BitVec 64) (w : Width)
    {i : Int} (h : Mem.loadInt s.dmem addr w.bytes = some i)
    (ret : w.type → MachineData → Effects) (post : MachineState → Prop) :
    (s.load addr w ret).All post ↔ (ret (.ofInt w.bits i) s).All post := by
  unfold Mem.loadInt at h
  cases hb : Mem.loadBytes s.dmem addr w.bytes with
  | none => rw [hb] at h; cases h
  | some bs =>
    rw [hb, Option.map_some, Option.some.injEq] at h
    subst h
    simp [MachineData.load, MachineData.loadBytes, Kraken.Effects.loadBytes,
      Kraken.Effects.All_require_read_access, hb]

private theorem store_All_of_loadInt (s : MachineData) (addr : BitVec 64) {w : Width}
    (v : w.type) {i : Int} (h : Mem.loadInt s.dmem addr w.bytes = some i)
    (ret : MachineData → Effects) (post : MachineState → Prop) :
    (s.store addr v ret).All post ↔
      (ret { s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt }).All post := by
  unfold Mem.loadInt at h
  cases hb : Mem.loadBytes s.dmem addr w.bytes with
  | none => rw [hb] at h; cases h
  | some bs =>
    simp [MachineData.store, MachineData.storeBytes, Kraken.Effects.storeBytes,
      Kraken.Effects.All_require_write_access, Int.toBytes_length, hb, Mem.storeInt]

private theorem wp_load_tail [Host] {E : Int64 → MachineData → Prop} (s : MachineData) (t : Ty)
    (rd : Reg64) (addr : AddrExpr) (addrVal : BitVec 64) (v : Val t)
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = addrVal)
    (hlv : loadVal s.dmem t addrVal = some v)
    (dir : Directive) (hd : loadTailDir t rd addr dir) :
    _root_.Program.wp [dir] (fun s' =>
      AbiGprHolds (s'.regs.get64 rd) t v ∧
      (∀ r, r ≠ rd → s'.regs.get64 r = s.regs.get64 r) ∧
      s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧ s'.status = s.status) E s := by
  cases t with
  | bool =>
    delta loadTailDir at hd; dsimp only at hd; subst hd
    obtain ⟨i, hi, h01, rfl⟩ := loadVal_bool_spec hlv
    refine _root_.Program.wp_singleton fun k _ => ?_
    simp only [t_step_simp, haddr]
    rw [load_All_of_loadInt (w := .W8) (h := hi)]
    simp only [t_step_simp]
    refine Or.inl ⟨trivial, ⟨?_, fun r hr => Reg64s.get64_set64_of_ne _ rd r _ hr.symm,
      trivial, trivial, trivial⟩⟩
    delta AbiGprHolds; dsimp only
    rw [Reg64s.get64_set64_same, BitVec.zeroExtend_eq_setWidth]
    rcases h01 with rfl | rfl <;> rfl
  | bits n =>
    rcases nat_cases_width n with rfl | rfl | rfl | rfl | hne
    all_goals first
      | (dsimp only [loadTailDir] at hd
         rw [ite_eq_right hne.1, ite_eq_right hne.2.1, ite_eq_right hne.2.2.1,
           ite_eq_right hne.2.2.2] at hd; exact hd.elim)
      | (dsimp only [loadTailDir] at hd; subst hd
         obtain ⟨i, hi, rfl⟩ := loadVal_bits_spec (by decide) hlv
         refine _root_.Program.wp_singleton fun k _ => ?_
         simp only [t_step_simp, haddr]
         rw [load_All_of_loadInt (h := hi)]
         simp only [t_step_simp]
         refine Or.inl ⟨trivial, ⟨⟨by decide, ?_⟩,
           fun r hr => Reg64s.get64_set64_of_ne _ rd r _ hr.symm, trivial, trivial, trivial⟩⟩
         rw [Reg64s.get64_set64_same]
         try first
           | (rw [BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth]
              exact setWidth_widen_64 _ (by decide))
           | exact BitVec.zeroExtend_eq_setWidth _ _
           | exact (BitVec.setWidth_eq _).symm)
  | float _ | pair _ _ => cases hd

/-- Every x64 scalar load (`movzbl`/`movzwl`/`movl`/`movq`) leaves canonical zero-extended form. -/
theorem x64Gpr_load_zext {h : Host} {k : Nat} {t : Ty} {rd : Reg64} {a : AddrArg Reg64}
    {c : List Directive} {clob : FlagMask} {v : Val t} {s : MachineData}
    {post : MachineState → Prop}
    (hl0 : x64Gpr.load t rd a = some (c, clob))
    (hrd : rd ∉ x64Scratch) (ha : ∀ r ∈ a.regs, r ∉ x64Scratch)
    (hlv : loadVal s.dmem t (a.eval s.regs.get64) = some v) :
    x64Mach.FallsTo x64Gpr.condReads h k c (rd :: x64Scratch) [] clob s
      (fun s' => AbiGprHolds (s'.regs.get64 rd) t v ∧ s'.dmem = s.dmem) post := by
  have _ := hrd
  obtain ⟨ci, hl, rfl⟩ := emitCleanPair_eq_some.mp hl0
  delta x64LoadIns at hl; dsimp only at hl
  cases hv : x64AddrValid a with
  | false => rw [hv] at hl; cases hl
  | true =>
    rw [hv, Bool.not_true, ite_eq_right Bool.false_ne_true] at hl
    have htail : ∃ d_last, emitClean ci = (addrToExpr a).1 ++ [d_last] ∧
        clob = (addrToExpr a).2.2 ∧ loadTailDir t rd (addrToExpr a).2.1 d_last := by
      cases t with
      | bool =>
        rcases Prod.mk.inj (Option.some.inj hl) with ⟨rfl, rfl⟩
        exact ⟨_, emitClean_append _ [_], rfl, rfl⟩
      | bits n =>
        rcases nat_cases_width n with rfl | rfl | rfl | rfl | hne
        all_goals first
          | (rcases Prod.mk.inj (Option.some.inj hl) with ⟨rfl, rfl⟩
             exact ⟨_, emitClean_append _ [_], rfl, rfl⟩)
          | (delta x64LoadIns.match_1 x64LoadIns._sparseCasesOn_1 at hl; dsimp only at hl
             rw [dite_eq_right (fun e => absurd e hne.1), dite_eq_right (fun e => absurd e hne.2.1),
               dite_eq_right (fun e => absurd e hne.2.2.1),
               dite_eq_right (fun e => absurd e hne.2.2.2)] at hl; cases hl)
      | float _ | pair _ _ => cases hl
    obtain ⟨d_last, hci_eq, rfl, hdl⟩ := htail
    rw [hci_eq]
    refine x64_fallsTo_of_wp fun {_} _ =>
      Program.wp.append (wp_addrToExpr s s a ha fun _ _ => rfl) ?_
    rintro s1 ⟨_, hr1, hm1, hz1, haddr1, hf1⟩
    refine Program.wp.mono (wp_load_tail s1 t rd _ (a.eval s.regs.get64) v
      (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p) (hm1 ▸ hlv) d_last hdl) ?_
    rintro s2 ⟨hhold, hr2, hm2, hz2, hst2⟩
    refine ⟨⟨hhold, hm2.trans hm1⟩, x64_frame_of_eq (fun r hr => ?_) (hz2.trans hz1)
      (fun cc hdisj => by dsimp only [x64Mach, Machine.evalCond]; rw [hst2]; exact hf1 cc hdisj)⟩
    rw [hr2 r (fun e => hr (e ▸ List.mem_cons_self)),
      hr1 r (ne_of_not_mem_x64Scratch (fun hm => hr (List.mem_cons_of_mem _ hm))).1]

theorem x64Gpr_load_spec {h : Host} {k : Nat} {t : Ty} {rd : Reg64} {a : AddrArg Reg64}
    {c : List Directive} {clob : FlagMask} {v : Val t} {s : MachineData}
    {post : MachineState → Prop}
    (hl0 : x64Gpr.load t rd a = some (c, clob))
    (hrd : rd ∉ x64Scratch) (ha : ∀ r ∈ a.regs, r ∉ x64Scratch)
    (hlv : loadVal s.dmem t (a.eval s.regs.get64) = some v) :
    x64Mach.FallsTo x64Gpr.condReads h k c (rd :: x64Scratch) [] clob s
      (fun s' => GprHolds (s'.regs.get64 rd) t v ∧ s'.dmem = s.dmem) post :=
  fun hinf kont => x64Gpr_load_zext hl0 hrd ha hlv hinf fun s' ⟨h1, h2⟩ hfr =>
    kont s' ⟨h1.toGprHolds, h2⟩ hfr

/-- Narrow `i32` load specification strengthening `GprHolds` to full 64-bit upper-zero. -/
theorem x64Gpr_load_zero32 (_ : x64Gpr.zeroUpper32Load = true) {h : Host} {k : Nat}
    {rd : Reg64} {a : AddrArg Reg64} {c : List Directive} {clob : FlagMask} {v : BitVec 32}
    {s : MachineData} {post : MachineState → Prop}
    (hl0 : x64Gpr.load (.bits 32) rd a = some (c, clob))
    (hrd : rd ∉ x64Scratch) (ha : ∀ r ∈ a.regs, r ∉ x64Scratch)
    (hlv : loadVal s.dmem (.bits 32) (a.eval s.regs.get64) = some v) :
    x64Mach.FallsTo x64Gpr.condReads h k c (rd :: x64Scratch) [] clob s
      (fun s' => s'.regs.get64 rd = v.setWidth 64 ∧ s'.dmem = s.dmem) post :=
  fun hinf kont => x64Gpr_load_zext hl0 hrd ha hlv hinf fun s' ⟨h1, h2⟩ hfr =>
    kont s' ⟨h1.2, h2⟩ hfr

private theorem x64_loadSext_core {h : Host} {k : Nat} (w : Width) {rd : Reg64}
    {a : AddrArg Reg64} {v : BitVec w.bits} {s : MachineData} {post : MachineState → Prop}
    (hw : w = .W8 ∨ w = .W16 ∨ w = .W32) (ha : ∀ r ∈ a.regs, r ∉ x64Scratch)
    (hlv : loadVal s.dmem (.bits w.bits) (a.eval s.regs.get64) = some v) :
    x64Mach.FallsTo x64Gpr.condReads h k
      ((addrToExpr a).1 ++ [ins (.movsx (.reg (q rd)) (.mem (addrToExpr a).2.1 : RegOrMem w))])
      (rd :: x64Scratch) [] (addrToExpr a).2.2 s
      (fun s' => s'.regs.get64 rd = v.signExtend 64 ∧ s'.dmem = s.dmem) post := by
  refine x64_fallsTo_of_wp fun {_} _ => ?_
  refine Program.wp.append (wp_addrToExpr s s a ha fun _ _ => rfl) ?_
  rintro s1 ⟨_, hr1, hm1, hz1, haddr1, hf1⟩
  have hb : w.bits = 8 ∨ w.bits = 16 ∨ w.bits = 32 ∨ w.bits = 64 := by
    rcases hw with rfl | rfl | rfl <;> decide
  obtain ⟨i, hi, rfl⟩ := loadVal_bits_spec hb (hm1 ▸ hlv)
  refine Program.wp.mono (Q := fun s2 => s2.regs.get64 rd = (BitVec.ofInt w.bits i).signExtend 64 ∧
      (∀ r, r ≠ rd → s2.regs.get64 r = s1.regs.get64 r) ∧
      s2.dmem = s1.dmem ∧ s2.zmms = s1.zmms ∧ s2.status = s1.status)
    (_root_.Program.wp_singleton fun _ _ => ?_) ?_
  · rcases hw with rfl | rfl | rfl <;> (
      dsimp only [Width.bits] at hi ⊢
      simp only [t_step_simp, haddr1 s1.regs (fun _ _ => rfl)]
      rw [load_All_of_loadInt (h := hi)]
      simp only [t_step_simp, Reg64s.get64_set64_same]
      exact Or.inl ⟨trivial, trivial, fun r hr => Reg64s.get64_set64_of_ne _ rd r _ hr.symm,
        trivial, trivial, trivial⟩)
  rintro s2 ⟨hhold, hr2, hm2, hz2, hst2⟩
  refine ⟨⟨hhold, hm2.trans hm1⟩, x64_frame_of_eq ?_ (hz2.trans hz1) ?_⟩
  · intro r hr
    have h1 : r ≠ rd := fun e => hr (e ▸ List.mem_cons_self)
    have h2 : r ∉ x64Scratch := fun hm => hr (List.mem_cons_of_mem _ hm)
    rw [hr2 r h1, hr1 r (ne_of_not_mem_x64Scratch h2).1]
  · intro cc hdisj; dsimp only [x64Mach, Machine.evalCond]; rw [hst2]; exact hf1 cc hdisj

/-- Fused sign-extending load `movs{b,w,l}q (addr), %rd`. -/
theorem x64Gpr_loadSext_spec {h : Host} {k m n : Nat} {rd : Reg64} {a : AddrArg Reg64}
    {c : List Directive} {clob : FlagMask} {v : BitVec m} {s : MachineData}
    {post : MachineState → Prop}
    (hl0 : x64Gpr.loadSext m n rd a = some (c, clob))
    (_hrd : rd ∉ x64Scratch) (ha : ∀ r ∈ a.regs, r ∉ x64Scratch)
    (hlv : loadVal s.dmem (.bits m) (a.eval s.regs.get64) = some v) :
    x64Mach.FallsTo x64Gpr.condReads h k c (rd :: x64Scratch) [] clob s
      (fun s' => s'.regs.get64 rd = v.signExtend 64 ∧ s'.dmem = s.dmem) post := by
  obtain ⟨ci, hl, rfl⟩ := emitCleanPair_eq_some.mp hl0
  delta x64LoadSextIns at hl; dsimp only at hl
  cases hv : (x64AddrValid a && Nat.blt m n && Nat.ble n 64) with
  | false => rw [hv] at hl; cases hl
  | true =>
    rw [hv, Bool.not_true, ite_eq_right Bool.false_ne_true] at hl
    by_cases h8 : m = 8
    · subst h8; rcases Prod.mk.inj (Option.some.inj hl) with ⟨rfl, rfl⟩
      rw [emitClean_append _ [_], emitClean_cons, emitClean_nil]
      exact x64_loadSext_core .W8 (Or.inl rfl) ha hlv
    by_cases h16 : m = 16
    · subst h16; rcases Prod.mk.inj (Option.some.inj hl) with ⟨rfl, rfl⟩
      rw [emitClean_append _ [_], emitClean_cons, emitClean_nil]
      exact x64_loadSext_core .W16 (Or.inr (Or.inl rfl)) ha hlv
    by_cases h32 : m = 32
    · subst h32; rcases Prod.mk.inj (Option.some.inj hl) with ⟨rfl, rfl⟩
      rw [emitClean_append _ [_], emitClean_cons, emitClean_nil]
      exact x64_loadSext_core .W32 (Or.inr (Or.inr rfl)) ha hlv
    simp at hl

private theorem wp_store_reg_tail [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (s : MachineData) (addr : AddrExpr) (addrVal : BitVec 64) (rx : Reg64) (v : BitVec w.bits)
    {iload : Int} (hload : s.dmem.loadInt addrVal w.bytes = some iload)
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = addrVal)
    (hrx : (s.regs.get64 rx).setWidth w.bits = v) :
    _root_.Program.wp [insW w (.mov (.mem addr) (.reg (regW w rx)))] (fun s' =>
      s'.dmem = Mem.storeInt s.dmem addrVal w.bytes v.toInt ∧
      s'.regs = s.regs ∧ s'.zmms = s.zmms ∧ s'.status = s.status) E s := by
  refine _root_.Program.wp_singleton fun _ _ => ?_
  cases w with
  | W64 =>
    dsimp only [Width.bits] at hrx; rw [BitVec.setWidth_eq] at hrx
    simp only [insW, regW, t_step_simp, haddr, hrx]
    rw [store_All_of_loadInt (h := hload)]
    exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩
  | W8 | W16 | W32 =>
    simp only [insW, regW, t_step_simp, haddr, hrx]
    rw [store_All_of_loadInt (h := hload)]
    exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem wp_store_imm_tail [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (s : MachineData) (addr : AddrExpr) (addrVal : BitVec 64) (c : BitVec w.bits)
    {iload : Int} (hload : s.dmem.loadInt addrVal w.bytes = some iload)
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = addrVal) :
    _root_.Program.wp [insW w (.mov (.mem addr) (immBitsOp w c))] (fun s' =>
      s'.dmem = Mem.storeInt s.dmem addrVal w.bytes c.toInt ∧
      s'.regs = s.regs ∧ s'.zmms = s.zmms ∧ s'.status = s.status) E s := by
  refine _root_.Program.wp_singleton fun _ _ => ?_
  have htr : (c.signExtend 64).truncate w.bits = c := truncate_signExtend_64 (width_bits_le_64 w) c
  cases w <;> (
    dsimp only [insW, immBitsOp]
    simp only [t_step_simp, Int64.toBitVec_ofBitVec, htr, haddr]
    rw [store_All_of_loadInt (h := hload)]
    exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)

private theorem fallsTo_addr_store_tail {h : Host} {k : Nat} {a : AddrArg Reg64}
    {s : MachineData} {d : Directive} {m' : Mem 64} {post : MachineState → Prop}
    (ha : ∀ r ∈ a.regs, r ∉ x64Scratch)
    (htail : ∀ [Host] (E : Int64 → MachineData → Prop) (s1 : MachineData),
      (∀ r, r ≠ .r10 → s1.regs.get64 r = s.regs.get64 r) →
      s1.dmem = s.dmem →
      (∀ (regs' : Reg64s), (∀ r ∈ .r10 :: a.regs, regs'.get64 r = s1.regs.get64 r) →
        ∀ [Kraken.Labels] (p : Std.Rco Int64),
          (@AddrExpr.interp _ ⟨.W64⟩ (addrToExpr a).2.1 regs' p).zeroExtend 64 =
            a.eval s.regs.get64) →
      _root_.Program.wp [d] (fun s' =>
        s'.dmem = m' ∧ s'.regs = s1.regs ∧ s'.zmms = s1.zmms ∧ s'.status = s1.status) E s1) :
    x64Mach.FallsTo x64Gpr.condReads h k ((addrToExpr a).1 ++ [d]) x64Scratch []
      (addrToExpr a).2.2 s (fun s' => s'.dmem = m') post := by
  refine x64_fallsTo_of_wp fun {_} _ => ?_
  refine Program.wp.append (wp_addrToExpr s s a ha fun _ _ => rfl) ?_
  rintro s1 ⟨_, hr1, hm1, hz1, haddr1, hf1⟩
  refine Program.wp.mono (htail _ s1 hr1 hm1 haddr1) ?_
  rintro s2 ⟨hdm, hr2, hz2, hst2⟩
  refine ⟨hdm, x64_frame_of_eq (fun r hr => by
    rw [hr2]; exact hr1 r (ne_of_not_mem_x64Scratch hr).1) (hz2.trans hz1) ?_⟩
  intro cc hdisj; dsimp only [x64Mach, Machine.evalCond]; rw [hst2]; exact hf1 cc hdisj

theorem x64Gpr_store_spec {h : Host} {k : Nat} {t : Ty} {pa : PArg Reg64 RegMm CondCode t}
    {a : AddrArg Reg64} {c : List Directive} {clob : FlagMask} {v : Val t} {s : MachineData}
    {post : MachineState → Prop}
    (hs0 : x64Gpr.store t pa a = some (c, clob))
    (hregs : ∀ r ∈ pa.gprs ++ a.regs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s t pa v)
    (hok : storeOk s.dmem t (a.eval s.regs.get64)) :
    x64Mach.FallsTo x64Gpr.condReads h k c x64Scratch [] clob s
      (fun s' => s'.dmem = storeMem s.dmem t (a.eval s.regs.get64) v) post := by
  have ha : ∀ r ∈ a.regs, r ∉ x64Scratch := fun r hr => hregs r (List.mem_append_right _ hr)
  obtain ⟨iload, hload⟩ := hok
  obtain ⟨ci, hs, rfl⟩ := emitCleanPair_eq_some.mp hs0
  cases t with
  | bool =>
    delta x64StoreIns at hs; dsimp only at hs
    cases hv : x64AddrValid a with
    | false => rw [hv] at hs; cases hs
    | true =>
      rw [hv, Bool.not_true, ite_eq_right Bool.false_ne_true] at hs
      have hload1 : s.dmem.loadInt (a.eval s.regs.get64) 1 = some iload := hload
      rw [storeMem_bool_eq]
      cases pa with
      | gpr rx =>
        rcases Prod.mk.inj (Option.some.inj hs) with ⟨rfl, rfl⟩
        rw [emitClean_append _ [_], emitClean_cons, emitClean_nil]
        have hrx := ne_of_not_mem_x64Scratch (hregs rx (List.mem_append_left _ List.mem_cons_self))
        exact fallsTo_addr_store_tail ha fun {_} _ s1 hr1 hm1 haddr1 =>
          hm1 ▸ wp_store_reg_tail .W8 s1 _ _ rx (BitVec.ofNat 8 v.toNat) (hm1 ▸ hload1)
            (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p) (by rw [hr1 rx hrx.1]; exact hpa)
      | imm b0 =>
        rcases Prod.mk.inj (Option.some.inj hs) with ⟨rfl, rfl⟩
        rcases hpa with rfl
        rw [emitClean_append _ [_], emitClean_cons, emitClean_nil]
        cases b0 with
        | false =>
          exact fallsTo_addr_store_tail ha fun {_} _ s1 _ hm1 haddr1 =>
            hm1 ▸ wp_store_imm_tail .W8 s1 _ _ 0#8 (hm1 ▸ hload1)
              (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p)
        | true =>
          exact fallsTo_addr_store_tail ha fun {_} _ s1 _ hm1 haddr1 =>
            hm1 ▸ wp_store_imm_tail .W8 s1 _ _ 1#8 (hm1 ▸ hload1)
              (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p)
      | flag cc =>
        rcases Prod.mk.inj (Option.some.inj hs) with ⟨rfl, rfl⟩
        simp only [emitClean_cons, emitClean_append, emitClean_nil]
        have hcc : cc.interp s.status = v := hpa
        refine x64_fallsTo_of_wp fun {_} _ => ?_
        refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_setcc s cc .r11)) ?_
        rintro s1 rfl
        have hr1a : ∀ w r, r ∈ a.regs → (s.regs.set64 .r11 w).get64 r = s.regs.get64 r :=
          fun w r hr =>
            Reg64s.get64_set64_of_ne _ .r11 r _ (ne_of_not_mem_x64Scratch (ha r hr)).2.symm
        refine Program.wp.append (wp_addrToExpr _ s a ha (hr1a _)) ?_
        rintro s2 ⟨hr2_11, hr2, hm2, hz2, haddr2, hf2⟩
        refine Program.wp.mono (wp_store_reg_tail .W8 s2 _ _ .r11 (BitVec.ofNat 8 v.toNat)
          (hm2 ▸ hload1) (fun {_} p => haddr2 s2.regs (fun _ _ => rfl) p)
          (by rw [hr2_11, Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide), hcc])) ?_
        rintro s3 ⟨hdm, hr3, hz3, hst3⟩
        refine ⟨hm2 ▸ hdm, x64_frame_of_eq (fun r hr => ?_) (hz3.trans hz2)
          (fun cc hd => by dsimp only [x64Mach, Machine.evalCond]; rw [hst3]; exact hf2 cc hd)⟩
        have hne := ne_of_not_mem_x64Scratch hr
        rw [hr3, hr2 r hne.1, Reg64s.get64_set64_of_ne _ .r11 r _ hne.2.symm]
      | vec _ => cases hs
  | bits n =>
    delta x64StoreIns at hs; dsimp only at hs
    cases hv : x64AddrValid a with
    | false => rw [hv] at hs; cases hs
    | true =>
      rw [hv, Bool.not_true, ite_eq_right Bool.false_ne_true] at hs
      refine withWidth_elim hs fun w hn hw => ?_; subst hn
      rw [storeMem_width_eq]
      have hb : (Ty.bits w.bits).bytes = w.bytes := by cases w <;> decide
      rw [hb] at hload
      cases pa with
      | gpr rx =>
        rcases Prod.mk.inj (Option.some.inj hw) with ⟨rfl, rfl⟩
        rw [emitClean_append _ [_], emitClean_cons, emitClean_nil]
        have hrx := ne_of_not_mem_x64Scratch (hregs rx (List.mem_append_left _ List.mem_cons_self))
        have hrxw : (s.regs.get64 rx).setWidth w.bits = v := (GprHolds.bits_iff w _ _).1 hpa
        exact fallsTo_addr_store_tail ha fun {_} _ s1 hr1 hm1 haddr1 =>
          hm1 ▸ wp_store_reg_tail w s1 _ _ rx v (hm1 ▸ hload)
            (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p) (by rw [hr1 rx hrx.1, hrxw])
      | imm c0 =>
        rcases hpa with rfl; dsimp only at hw
        cases hf : (w != .W64 || fitsImm32 (c0.setWidth 64)) with
        | true =>
          rw [hf, ite_eq_left rfl] at hw
          rcases Prod.mk.inj (Option.some.inj hw) with ⟨rfl, rfl⟩
          rw [emitClean_append _ [_], emitClean_cons, emitClean_nil]
          exact fallsTo_addr_store_tail ha fun {_} _ s1 _ hm1 haddr1 =>
            hm1 ▸ wp_store_imm_tail w s1 _ _ c0 (hm1 ▸ hload)
              (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p)
        | false =>
          rw [hf, ite_eq_right Bool.false_ne_true] at hw
          have hw64 : w = .W64 := by cases w <;> first | rfl | cases hf
          subst hw64
          rcases Prod.mk.inj (Option.some.inj hw) with ⟨rfl, rfl⟩
          rw [emitClean_append _ [_, _], emitClean_cons, emitClean_cons, emitClean_nil]
          refine x64_fallsTo_of_wp fun {_} _ => ?_
          refine Program.wp.append (wp_addrToExpr s s a ha fun _ _ => rfl) ?_
          rintro s1 ⟨_, hr1, hm1, hz1, haddr1, hf1⟩
          refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s1 .r11 (c0.setWidth 64))) ?_
          rintro s2 rfl
          have hregs_agree : ∀ r ∈ .r10 :: a.regs,
              (s1.regs.set64 .r11 (c0.setWidth 64)).get64 r = s1.regs.get64 r := fun r hr =>
            (List.mem_cons.mp hr).elim
              (fun h10 => h10 ▸ Reg64s.get64_set64_of_ne _ .r11 .r10 _ (by decide))
              (fun hra => Reg64s.get64_set64_of_ne _ .r11 r _
                (ne_of_not_mem_x64Scratch (ha r hra)).2.symm)
          refine Program.wp.mono (wp_store_reg_tail .W64
            { s1 with regs := s1.regs.set64 .r11 (c0.setWidth 64) }
            _ _ .r11 c0 (hm1 ▸ hload) (fun {_} p => haddr1 _ hregs_agree p)
            (by rw [Reg64s.get64_set64_same, BitVec.setWidth_eq, BitVec.setWidth_eq])) ?_
          rintro s3 ⟨hdm, hr3, hz3, hst3⟩
          refine ⟨hm1 ▸ hdm, x64_frame_of_eq (fun r hr => ?_) (hz3.trans hz1)
            (fun cc hd => by dsimp only [x64Mach, Machine.evalCond]; rw [hst3]; exact hf1 cc hd)⟩
          have hne := ne_of_not_mem_x64Scratch hr
          rw [hr3, Reg64s.get64_set64_of_ne _ .r11 r _ hne.2.symm, hr1 r hne.1]
      | vec _ => cases hw
  | float _ | pair _ _ => delta x64StoreIns at hs; dsimp only at hs; cases hs

/-! ## 6. Shared `BEq`, `BitVec`, `bswap`, `atDisp`, and `OpPost` Combinators (`IselLemmas2`–`3`) -/

private noncomputable def reg64OfIdx? : Nat → Option Reg64
  | 0 => some .rax | 1 => some .rbx | 2 => some .rcx | 3 => some .rdx | 4 => some .rsi
  | 5 => some .rdi | 6 => some .rsp | 7 => some .rbp | 8 => some .r8 | 9 => some .r9
  | 10 => some .r10 | 11 => some .r11 | 12 => some .r12 | 13 => some .r13 | 14 => some .r14
  | 15 => some .r15 | _ => none

private theorem reg64OfIdx_ctorIdx (r : Reg64) : reg64OfIdx? r.ctorIdx = some r := by
  cases r <;> rfl

private noncomputable def condOfIdx? : Nat → Option CondCode
  | 0 => some .o | 1 => some .no | 2 => some .c | 3 => some .nc | 4 => some .z | 5 => some .nz
  | 6 => some .be | 7 => some .a | 8 => some .s | 9 => some .ns | 10 => some .p | 11 => some .np
  | 12 => some .l | 13 => some .ge | 14 => some .le | 15 => some .g | _ => none

private theorem condOfIdx_ctorIdx (cc : CondCode) : condOfIdx? cc.ctorIdx = some cc := by
  cases cc <;> rfl

@[simp] theorem beq_reg64_iff (r1 r2 : Reg64) : (r1 == r2) = true ↔ r1 = r2 :=
  ⟨fun h => by
    have he : r1.ctorIdx = r2.ctorIdx := Nat.eq_of_beq_eq_true (by exact h)
    have ha := reg64OfIdx_ctorIdx r1; rw [he, reg64OfIdx_ctorIdx] at ha
    exact Option.some.inj ha.symm, fun h => h ▸ by cases r1 <;> rfl⟩

@[simp] theorem bne_reg64_iff (r1 r2 : Reg64) : (r1 != r2) = true ↔ r1 ≠ r2 := by
  rw [bne, Bool.not_eq_true', ← Bool.not_eq_true, beq_reg64_iff]

@[simp] theorem beq_cond_iff (c1 c2 : CondCode) : (c1 == c2) = true ↔ c1 = c2 :=
  ⟨fun h => by
    have he : c1.ctorIdx = c2.ctorIdx := Nat.eq_of_beq_eq_true (by exact h)
    have ha := condOfIdx_ctorIdx c1; rw [he, condOfIdx_ctorIdx] at ha
    exact Option.some.inj ha.symm, fun h => h ▸ by cases c1 <;> rfl⟩

@[simp] theorem beq_width_iff (w1 w2 : Width) : (w1 == w2) = true ↔ w1 = w2 := by
  cases w1 <;> cases w2 <;> decide

theorem setWidth_mul_le {m n : Nat} (hmn : m ≤ n) (x y : BitVec n) :
    (x * y).setWidth m = x.setWidth m * y.setWidth m := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_mul]
  have hdiv : 2 ^ m ∣ 2 ^ n := Nat.pow_dvd_pow 2 hmn
  rw [Nat.mod_mod_of_dvd _ hdiv, Nat.mul_mod]

theorem setWidth_add_le {m n : Nat} (hmn : m ≤ n) (x y : BitVec n) :
    (x + y).setWidth m = x.setWidth m + y.setWidth m :=
  BitVec.setWidth_add x y hmn

theorem setWidth_neg_le {m n : Nat} (hmn : m ≤ n) (x : BitVec n) :
    (-x).setWidth m = -(x.setWidth m) :=
  BitVec.setWidth_neg_of_le hmn

theorem setWidth_signExtend_of_le {m n k : Nat} (_hmn : m ≤ n) (hnk : n ≤ k) (v : BitVec m) :
    (v.signExtend k).setWidth n = v.signExtend n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, BitVec.getLsbD_signExtend,
    decide_eq_true hi, decide_eq_true (Nat.lt_of_lt_of_le hi hnk), Bool.true_and, Bool.true_and]

private theorem bv_setWidth_cast {m n k : Nat} (h : m = n) (x : BitVec m) :
    (x.cast h).setWidth k = x.setWidth k := by subst h; rfl

private theorem bv_append_cast_left {a a' b : Nat} (h : a = a') (x : BitVec a) (y : BitVec b) :
    x.cast h ++ y = (x ++ y).cast (by rw [h]) := by subst h; rfl

private theorem bv_nil_append {n : Nat} (x : BitVec n) :
    (0#0 ++ x) = x.cast (Nat.zero_add n).symm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi' : i < n := Nat.zero_add n ▸ hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, hi', ↓reduceIte]

private theorem bswap_go_step {w : Nat} (x : BitVec w) (m : Nat) :
    bswapBits.go x (m + 1) =
      (bswapBits.go x m ++ x.extractLsb' (8 * m) 8).cast (Nat.mul_succ 8 m).symm := rfl

theorem bswapBits_16 (x : BitVec 16) : x.rotateLeft 8 = bswapBits x := by
  dsimp only [bswapBits]
  rw [bswap_go_step, bswap_go_step, show bswapBits.go x 0 = 0#0 from rfl,
    bv_nil_append, BitVec.cast_cast, bv_append_cast_left, BitVec.cast_cast, bv_setWidth_cast]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
    BitVec.getLsbD_append]
  by_cases h8 : i < 8
  · simp only [h8, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
  · have hsub : i - 8 < 8 := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h8) hi
    simp only [h8, ↓reduceIte, BitVec.getLsbD_extractLsb', hsub, decide_true, Bool.true_and]
    rw [show 8 * 0 + (i - 8) = i - 8 from Nat.zero_add _]

theorem bswapBits_32 (x : BitVec 32) :
    ((x.take 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.drop 24).setWidth 32) =
      bswapBits x := by
  dsimp only [bswapBits]
  rw [bswap_go_step, bswap_go_step, bswap_go_step, bswap_go_step,
    show bswapBits.go x 0 = 0#0 from rfl, bv_nil_append]
  simp only [bv_append_cast_left, BitVec.cast_cast, bv_setWidth_cast]; rfl

theorem bswapBits_64 (x : BitVec 64) :
    ((x.take 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8 ++
      x.extractLsb' 32 8 ++ x.extractLsb' 40 8 ++ x.extractLsb' 48 8 ++ x.drop 56).setWidth 64) =
      bswapBits x := by
  dsimp only [bswapBits]
  rw [bswap_go_step, bswap_go_step, bswap_go_step, bswap_go_step,
    bswap_go_step, bswap_go_step, bswap_go_step, bswap_go_step,
    show bswapBits.go x 0 = 0#0 from rfl, bv_nil_append]
  simp only [bv_append_cast_left, BitVec.cast_cast, bv_setWidth_cast]; rfl

theorem atDisp_interp [Kraken.Labels] (regs : Reg64s) (rb : Reg64) (off : Int64) (p :
  Std.Rco Int64) :
    (@AddrExpr.interp _ ⟨.W64⟩ (atDisp rb off) regs p).zeroExtend 64 =
      regs.get64 rb + off.toBitVec := by
  rw [AddrExpr.interp_base_disp, BitVec.zeroExtend_eq_setWidth]; exact BitVec.setWidth_eq _

theorem atIdx_interp [Kraken.Labels] (regs : Reg64s) (ri : Reg64) (sc : AddrScale)
    (off : Int64) (p : Std.Rco Int64) :
    (@AddrExpr.interp _ ⟨.W64⟩ (atIdx ri sc off) regs p).zeroExtend 64 =
      (regs.get64 ri <<< sc.shift) + off.toBitVec := by
  dsimp only [atIdx, AddrExpr.interp, BitVec.toAddressSize, BitVec.take, ConstExpr.interp!,
    BitVec.signed, Width.bits]
  rw [BitVec.extractLsb'_eq_self, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq,
    BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_mul]
  simp only [BitVec.ofInt_toInt, BitVec.ofInt_natCast]
  congr 1
  · rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.zero_add]
    cases sc <;> apply BitVec.eq_of_toNat_eq <;> (
      delta scaleWidth AddrScale.shift Width.bytes; dsimp only
      rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
        Nat.mul_comm])
  · rw [← Int64.toInt_toBitVec, BitVec.ofInt_toInt]

/-- Standard single-GPR fallthrough postcondition for `x64Op`. -/
abbrev OpPost1 (t : Ty) (rd : Reg64) (v : Val t) (clob : FlagMask) (s s' : MachineData) : Prop :=
  GprHolds (s'.regs.get64 rd) t v ∧ s'.dmem = s.dmem ∧
    x64Mach.Frame x64CondReads s s' (rd :: x64Scratch) [] clob

theorem opPost1_fallsTo {t : Ty} {rd : Reg64} {c : List Directive} {clob : FlagMask}
    {s : MachineData} {v : Val t} {P : Tup Val [t] → Prop} (hp : P (v, ()))
    (hwp : ∀ [Host] (E : Int64 → MachineData → Prop),
      _root_.Program.wp c (OpPost1 t rd v clob s) E s)
    {h : Host} {k : Nat} {post : MachineState → Prop} :
    x64Mach.FallsTo x64Gpr.condReads h k c
      (@tupDstGprs Reg64 RegMm CondCode [t] (.gpr rd, ()) ++ x64Scratch)
      [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (.gpr rd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s)
      post :=
  x64_fallsTo_of_wp fun {_} _ => Program.wp.mono (hwp _) fun _ ⟨h1, h2, h3⟩ =>
    ⟨⟨⟨(v, ()), hp, TRel.cons h1 .nil⟩, h2⟩, h3⟩

/-- Single-destination (`PDst` `.gpr` or `.flag`) fallthrough postcondition for `x64Op`. -/
abbrev OpPostDst1 (t : Ty) (pd : PDst Reg64 RegMm CondCode t) (v : Val t) (clob : FlagMask)
    (s s' : MachineData) : Prop :=
  x64Mach.PDstHolds s' t pd v ∧ s'.dmem = s.dmem ∧
    x64Mach.Frame x64CondReads s s'
      (@tupDstGprs Reg64 RegMm CondCode [t] (pd, ()) ++ x64Scratch) [] clob

theorem opPostDst1_fallsTo {t : Ty} {pd : PDst Reg64 RegMm CondCode t} {c : List Directive}
    {clob : FlagMask} {s : MachineData} {v : Val t} {P : Tup Val [t] → Prop} (hp : P (v, ()))
    (hwp : ∀ [Host] (E : Int64 → MachineData → Prop),
      _root_.Program.wp c (OpPostDst1 t pd v clob s) E s)
    {h : Host} {k : Nat} {post : MachineState → Prop} :
    x64Mach.FallsTo x64Gpr.condReads h k c
      (@tupDstGprs Reg64 RegMm CondCode [t] (pd, ()) ++ x64Scratch)
      [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (pd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s)
      post :=
  x64_fallsTo_of_wp fun {_} _ => Program.wp.mono (hwp _) fun _ ⟨h1, h2, h3⟩ =>
    ⟨⟨⟨(v, ()), hp, TRel.cons h1 .nil⟩, h2⟩, h3⟩

theorem OpPost1.of_set64_bits {w : Width} {rd : Reg64} {rv : BitVec 64} {st : StatusFlags}
    {clob : FlagMask} {s : MachineData} {v : BitVec w.bits}
    (hrv : rv.setWidth w.bits = v)
    (hup : x64Mach.UpdFlags x64CondReads s
      { s with regs := s.regs.set64 rd rv, status := st } clob) :
    OpPost1 (.bits w.bits) rd v clob s { s with regs := s.regs.set64 rd rv, status := st } :=
  ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv]), rfl,
    x64_frame_of_eq (fun r hr =>
      Reg64s.get64_set64_of_ne _ rd r _ fun e => hr (e ▸ List.mem_cons_self)) rfl hup⟩

/-- `OpPost1` parameterized by upper-32-zero guarantee when `z32 = true` and `w = .W32`. -/
abbrev OpPostZ (z32 : Bool) (w : Width) (rd : Reg64) (v : BitVec w.bits) (clob : FlagMask)
    (s s' : MachineData) : Prop :=
  OpPost1 (.bits w.bits) rd v clob s s' ∧
    (z32 = true → w = .W32 → s'.regs.get64 rd = v.setWidth 64)

theorem OpPostZ.of_set64 {z32 : Bool} {w : Width} {rd : Reg64} {rv : BitVec 64}
    {st : StatusFlags} {clob : FlagMask} {s : MachineData} {v : BitVec w.bits}
    (hrv : rv.setWidth w.bits = v) (hrvz : z32 = true → w = .W32 → rv = v.setWidth 64)
    (hup : x64Mach.UpdFlags x64CondReads s
      { s with regs := s.regs.set64 rd rv, status := st } clob) :
    OpPostZ z32 w rd v clob s { s with regs := s.regs.set64 rd rv, status := st } :=
  ⟨OpPost1.of_set64_bits hrv hup, fun hz hw => by rw [Reg64s.get64_set64_same, hrvz hz hw]⟩

theorem opPostZ_fallsTo {P : Tup Val [.bits 32] → Prop} {rd : Reg64} {c : List Directive}
    {clob : FlagMask} {s : MachineData} {v : BitVec 32} (hp : P (v, ()))
    (hwp : ∀ [Host] (E : Int64 → MachineData → Prop),
      _root_.Program.wp c (OpPostZ true .W32 rd v clob s) E s)
    {h : Host} {k : Nat} {post : MachineState → Prop} :
    x64Mach.FallsTo x64Gpr.condReads h k c (rd :: x64Scratch) [] clob s
      (fun s' => (∃ rv : BitVec 32, P (rv, ()) ∧ s'.regs.get64 rd = rv.setWidth 64) ∧
        s'.dmem = s.dmem) post :=
  x64_fallsTo_of_wp fun {_} _ => Program.wp.mono (hwp _) fun _ ⟨⟨_, hm, hf⟩, hz⟩ =>
    ⟨⟨⟨v, hp, hz rfl rfl⟩, hm⟩, hf⟩

theorem wp_optMovW [Host] {E : Int64 → MachineData → Prop} (w : Width) (s : MachineData)
    (rd rs : Reg64) {va : BitVec w.bits} (hrs : (s.regs.get64 rs).setWidth w.bits = va) :
    _root_.Program.wp (if rs == rd then [] else [movW w rd rs]) (fun s1 =>
      (s1.regs.get64 rd).setWidth w.bits = va ∧
      (∀ r, r ≠ rd → s1.regs.get64 r = s.regs.get64 r) ∧
      s1.dmem = s.dmem ∧ s1.zmms = s.zmms ∧ s1.status = s.status) E s := by
  by_cases hrr : rs == rd
  · have heq := (beq_reg64_iff rs rd).1 hrr; subst heq
    simp only [hrr, ↓reduceIte]
    exact _root_.Program.wp_nil ⟨hrs, fun _ _ => rfl, rfl, rfl, rfl⟩
  · simp only [hrr, Bool.false_eq_true, ↓reduceIte]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movW w s rd rs)) ?_
    rintro s1 rfl
    refine ⟨?_, fun r hr => Reg64s.get64_set64_of_ne _ rd r _ hr.symm, rfl, rfl, rfl⟩
    rw [Reg64s.get64_set64_same, setWidth_movWVal, hrs]

/-! ## 7. `X64RegFrame`, `Reg64s` Read-After-Write, and Framing Combinators -/

/-- GPR preservation outside a clobber list `gClob`. -/
abbrev X64RegFrame (s s' : MachineData) (gClob : List Reg64) : Prop :=
  ∀ r : Reg64, r ∉ gClob → s'.regs.get64 r = s.regs.get64 r

@[simp] theorem X64RegFrame.refl (s : MachineData) (gClob : List Reg64) :
    X64RegFrame s s gClob := fun _ _ => rfl

@[simp] theorem X64RegFrame.get64 {s s' : MachineData} {gClob : List Reg64}
    (h : X64RegFrame s s' gClob) {r : Reg64} (hr : r ∉ gClob) :
    s'.regs.get64 r = s.regs.get64 r :=
  h r hr

theorem X64RegFrame.mono {s s' : MachineData} {g₁ g₂ : List Reg64}
    (h : X64RegFrame s s' g₁) (hsub : ∀ r ∈ g₁, r ∈ g₂) :
    X64RegFrame s s' g₂ :=
  fun r hr => h r fun h1 => hr (hsub r h1)

theorem X64RegFrame.trans {s₁ s₂ s₃ : MachineData} {g₁ g₂ : List Reg64}
    (h₁ : X64RegFrame s₁ s₂ g₁) (h₂ : X64RegFrame s₂ s₃ g₂) :
    X64RegFrame s₁ s₃ (g₁ ++ g₂) := fun r hr => by
  rw [List.mem_append, not_or] at hr
  exact (h₂ r hr.2).trans (h₁ r hr.1)

theorem X64RegFrame.of_set64 (s : MachineData) (r : Reg64) (v : BitVec 64)
    (st : StatusFlags) :
    X64RegFrame s { s with regs := s.regs.set64 r v, status := st } [r] := fun r' hr =>
  s.regs.get64_set64_of_ne r r' v fun h => hr (h ▸ List.mem_cons_self)

theorem X64RegFrame.set64 {s s₀ : MachineData} {g : List Reg64}
    (h : X64RegFrame s s₀ g) {w : Reg64} (hw : w ∈ g) (v : BitVec 64)
    (st : StatusFlags) :
    X64RegFrame s { s₀ with regs := s₀.regs.set64 w v, status := st } g := fun r hr =>
  (s₀.regs.get64_set64_of_ne w r v fun h1 => hr (h1 ▸ hw)).trans (h r hr)

theorem X64RegFrame.cons_set64 {s s₀ : MachineData} {g : List Reg64}
    (h : X64RegFrame s s₀ g) (w : Reg64) (v : BitVec 64) (st : StatusFlags) :
    X64RegFrame s { s₀ with regs := s₀.regs.set64 w v, status := st } (w :: g) :=
  (h.mono fun _ hr => List.mem_cons_of_mem w hr).set64 List.mem_cons_self v st

theorem X64RegFrame.restore_reg {s s' : MachineData} {tmp : Reg64} {g : List Reg64}
    (h : X64RegFrame s s' (tmp :: g)) (htmp : tmp ∉ g → s'.regs.get64 tmp = s.regs.get64 tmp) :
    X64RegFrame s s' g := fun r hr =>
  if heq : r = tmp then heq ▸ htmp (heq ▸ hr)
  else h r (fun hmem => (List.mem_cons.mp hmem).elim heq hr)

theorem X64RegFrame.append_scratch {s s' : MachineData} {rd : Reg64}
    (h : ∀ r : Reg64, r ≠ rd → r ∉ x64Scratch → s'.regs.get64 r = s.regs.get64 r) :
    X64RegFrame s s' (rd :: x64Scratch) := fun r hr => by
  rw [List.mem_cons, not_or] at hr
  exact h r hr.1 hr.2

@[simp] theorem reg64s_get64_set64_of_ne_symm (regs : Reg64s) {r r' : Reg64} (v : BitVec 64)
    (h : r' ≠ r) : (regs.set64 r v).get64 r' = regs.get64 r' :=
  regs.get64_set64_of_ne r r' v h.symm

@[simp] theorem reg64s_get64_set64_of_not_mem {regs : Reg64s} {gClob : List Reg64}
    {r w : Reg64} (hw : w ∈ gClob) (hr : r ∉ gClob) (v : BitVec 64) :
    (regs.set64 w v).get64 r = regs.get64 r :=
  regs.get64_set64_of_ne w r v fun h => hr (h ▸ hw)

theorem x64_pargHolds_bits_set64 {s : MachineData} {n : Nat}
    {pa : PArg Reg64 RegMm CondCode (.bits n)} {v : BitVec n}
    (w : Reg64) (rv : BitVec 64) (st : StatusFlags)
    (hp : x64Mach.PArgHolds s (.bits n) pa v) (hw : ∀ r ∈ pa.gprs, r ≠ w) :
    x64Mach.PArgHolds { s with regs := s.regs.set64 w rv, status := st } (.bits n) pa v := by
  cases pa with
  | imm _ | vec _ => exact hp
  | gpr r =>
    delta Machine.PArgHolds at hp ⊢; dsimp only at hp ⊢
    rw [Reg64s.get64_set64_of_ne _ w r _ (hw r List.mem_cons_self).symm]; exact hp

theorem OpPostZ.of_regFrame {z32 : Bool} {w : Width} {rd : Reg64} {clob : FlagMask}
    {s s' : MachineData} {v : BitVec w.bits}
    (hv : (s'.regs.get64 rd).setWidth w.bits = v)
    (hz : z32 = true → w = .W32 → s'.regs.get64 rd = v.setWidth 64)
    (hm : s'.dmem = s.dmem) (hkeep : X64RegFrame s s' (rd :: x64Scratch))
    (hzm : s'.zmms = s.zmms) (hup : x64Mach.UpdFlags x64CondReads s s' clob) :
    OpPostZ z32 w rd v clob s s' :=
  ⟨⟨(GprHolds.bits_iff w _ _).2 hv, hm, x64_frame_of_eq hkeep hzm hup⟩, hz⟩

@[simp] theorem reg64_beq_self (r : Reg64) : (r == r) = true := (beq_reg64_iff r r).2 rfl

@[simp] theorem reg64_bne_self (r : Reg64) : (r != r) = false := by
  rw [bne, reg64_beq_self]; rfl

theorem reg64_beq_false_of_ne {r₁ r₂ : Reg64} (h : r₁ ≠ r₂) : (r₁ == r₂) = false :=
  Bool.eq_false_iff.mpr fun hb => h ((beq_reg64_iff r₁ r₂).1 hb)

theorem reg64_bne_true_of_ne {r₁ r₂ : Reg64} (h : r₁ ≠ r₂) : (r₁ != r₂) = true :=
  (bne_reg64_iff r₁ r₂).2 h

end

end LeanQbe.T.Amd64

