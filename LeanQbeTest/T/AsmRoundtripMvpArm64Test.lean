module

import LeanQbeTest.T.AsmLiftArm64
import LeanQbeTest.T.AsmRoundtripMvpCommon
meta import LeanQbeTest.T.AsmLiftArm64
meta import LeanQbeTest.T.AsmRoundtripMvpCommon

/-! # AArch64 Tier-0 Lifter & Oracle-1 Idempotence Tests (`AsmRoundtripMvpArm64Test`) -/

set_option autoImplicit false

namespace LeanQbeTest.T.AsmRoundtripMvpArm64Test

open LeanQbe.T LeanQbeTest.T.AsmLift LeanQbeTest.T.AsmLiftArm64 LeanQbeTest.T.AsmRoundtripMvpCommon

private meta def checkArmSnippet (name asmText : String) (abi? : Option AbiSpec := none) :
    IO Unit := do
  match ← parseArmAsm asmText with
  | .error e => throw (IO.userError s!"{name}: parse error: {e}")
  | .ok prog => checkLiftAndCompile name (liftArmProgram name prog abi?) compileArmFlat

private meta def s1ArmAluMem2reg : String :=
  "arm_alu_mem2reg:\n  stp x19, x20, [sp, #-32]!\n  ldp x2, x3, [x1]\n  str x3, [sp, #16]\n" ++
  "  ldr x19, [sp, #16]\n  movz x20, #0x1234\n  movk x20, #0x5678, lsl #16\n" ++
  "  add x4, x2, x19, lsl #2\n  extr x5, x4, x20, #13\n  ubfm x6, x5, #4, #35\n" ++
  "  subs xzr, x6, x19\n  csel x7, x6, x19, hi\n  str x7, [x0]\n  ldp x19, x20, [sp], #32\n  ret\n"

private meta def s2ArmCarryMulChain : String :=
  "arm_carry_mul_chain:\n  ldp x3, x4, [x1]\n  ldp x5, x6, [x2]\n  madd x7, x3, x5, xzr\n" ++
  "  umulh x8, x3, x5\n  umulh x10, x4, x6\n  madd x9, x4, x6, xzr\n  adds x7, x7, x9\n" ++
  "  adcs x8, x8, x10\n  subs x7, x7, x3\n  sbcs x8, x8, x4\n  stp x7, x8, [x0]\n  ret\n"

private meta def s3ArmCfgSumLoop : String :=
  "arm_cfg_sum_loop:\n  movz x1, #0\n.Lhdr:\n  cbz x0, .Ldone\n  tbz x0, #0, .Leven\n" ++
  "  add x1, x1, x0\n.Leven:\n  sub x0, x0, #1\n  b .Lhdr\n.Ldone:\n  orr x0, xzr, x1\n  ret\n"

#eval show IO Unit from do
  checkArmSnippet "arm_alu_mem2reg" s1ArmAluMem2reg
    (some (mkArmPositionalAbi "arm_alu_mem2reg" 2 false))
  checkArmSnippet "arm_carry_mul_chain" s2ArmCarryMulChain
    (some (mkArmPositionalAbi "arm_carry_mul_chain" 3 false))
  checkArmSnippet "arm_cfg_sum_loop" s3ArmCfgSumLoop
    (some (mkArmPositionalAbi "arm_cfg_sum_loop" 1 true))
  runOracle1Corpus
    (fun fn => { fnName := fn.name, argRegs := (aapcsArgRegs.take fn.as.length).map xregIdx,
                 argTys := fn.as, retReg? := if fn.rs.isEmpty then none else some (xregIdx .X0),
                 retTys := fn.rs })
    compileArmFn parseArmAsm (fun nm p a => liftArmProgram nm p a) compileArmFlat
    (fun d => match d with | .instr _ => true | _ => false)

end LeanQbeTest.T.AsmRoundtripMvpArm64Test
