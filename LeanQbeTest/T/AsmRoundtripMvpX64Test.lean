module

import LeanQbeTest.T.AsmLiftX64
import LeanQbeTest.T.AsmRoundtripMvpCommon
meta import LeanQbeTest.T.AsmLiftX64
meta import LeanQbeTest.T.AsmRoundtripMvpCommon

/-! # x86-64 Tier-0 Lifter & Oracle-1 Idempotence Tests (`AsmRoundtripMvpX64Test`) -/

set_option autoImplicit false

namespace LeanQbeTest.T.AsmRoundtripMvpX64Test

open LeanQbe.T LeanQbeTest.T.AsmLift LeanQbeTest.T.AsmLiftX64 LeanQbeTest.T.AsmRoundtripMvpCommon

private meta def checkX64Snippet (name asmText : String) (abi? : Option AbiSpec := none) :
    IO Unit := do
  match ← parseX64WithExt asmText with
  | .error e => throw (IO.userError s!"{name}: parse error: {e}")
  | .ok (items, _) => checkLiftAndCompile name (liftX64Items name items abi?) compileX64Flat

private meta def s1AluMem2reg : String :=
  "x64_alu_mem2reg:\n  pushq %rbx\n  movq (%rsi), %rax\n  movq 8(%rsi), %rbx\n" ++
  "  movq %rbx, -16(%rsp)\n  addq -16(%rsp), %rax\n  leaq (%rax,%rbx,4), %rcx\n" ++
  "  rorxq $13, %rcx, %rdx\n  cmpq %rbx, %rdx\n  cmovbq %rbx, %rdx\n  setb %al\n" ++
  "  movzbq %al, %rax\n  xorq %rdx, %rax\n  movq %rax, (%rdi)\n  popq %rbx\n  retq\n"

private meta def s2DualCarryCrypto : String :=
  "x64_dual_carry_crypto:\n  movq %rbx, -24(%rsp)\n  movq (%rsi), %rdx\n" ++
  "  mulxq (%rcx), %r8, %r9\n  mulxq 8(%rcx), %r10, %r11\n  __LQBE_EXT_CLC__\n" ++
  "  testb %al, %al\n  adcxq %r10, %r9\n  adoxq 8(%rsi), %r9\n  adcq $0, %r11\n" ++
  "  shrdq $51, %r11, %r9\n  movq $51, %rbx\n  __LQBE_EXT_BZHI__ r8 r8 rbx\n" ++
  "  addq %r9, %r8\n  movq %r8, (%rdi)\n  movq -24(%rsp), %rbx\n  retq\n"

private meta def s3CfgSumLoop : String :=
  "x64_cfg_sum_loop:\n  xorl %eax, %eax\n.Lhdr:\n  testq %rdi, %rdi\n  je .Ldone\n" ++
  "  addq %rdi, %rax\n  decq %rdi\n  jmp .Lhdr\n.Ldone:\n  retq\n"

#eval show IO Unit from do
  checkX64Snippet "x64_alu_mem2reg" s1AluMem2reg
    (some (mkX64PositionalAbi "x64_alu_mem2reg" 2 true))
  checkX64Snippet "x64_dual_carry_crypto" s2DualCarryCrypto
    (some (mkX64PositionalAbi "x64_dual_carry_crypto" 4 false))
  checkX64Snippet "x64_cfg_sum_loop" s3CfgSumLoop
    (some (mkX64PositionalAbi "x64_cfg_sum_loop" 1 true))
  runOracle1Corpus
    (fun fn => { fnName := fn.name, argRegs := (sysvArgRegs.take fn.as.length).map reg64Idx,
                 argTys := fn.as, retReg? := if fn.rs.isEmpty then none else some (reg64Idx .rax),
                 retTys := fn.rs })
    compileX64Fn parseX64Asm (fun nm p a => liftX64Program nm p a) compileX64Flat
    (fun d => match d with | .instr _ => true | _ => false)

end LeanQbeTest.T.AsmRoundtripMvpX64Test
