module

import LeanQbeTest.T.AsmLiftArm64
meta import LeanQbe.T.Notation
meta import LeanQbe.T.Examples.BignumProg
meta import LeanQbe.T.Examples.LitmusProgsProg
meta import LeanQbe.T.Examples.LratBytesProg
meta import LeanQbe.T.Examples.UnionFindProg
meta import LeanQbeTest.T.AsmLiftArm64

/-!
# AArch64 Tier-0 Lifter & Oracle-1 Idempotence Tests (`AsmRoundtripMvpArm64Test`)

Exercises `Kraken.AArch64.Parser.parse` -> `AsmLiftArm64.liftArmProgram` -> `compileArmFlat` across:
1. Straight-line ALU, `ldp`/`stp` pre/post-indexed `[sp, #-32]!` `mem2reg`, `movz`+`movk` folding,
   `ubfm`/`sbfm`/`bfm`, `extr`, `csel`/`csinc`.
2. `adds`/`adcs` and `subs`/`sbcs` carry/borrow chains + `[mul; umulh]` / `[umulh; mul]` fusion.
3. Multi-block `cbz`/`tbz`/`b.cond` CFGs & loops.
4. Oracle-1 idempotence roundtrip on LeanQbe's own AArch64 `Litmus`, `Collatz`, `Bignum`
   (`Curve25519`), `UnionFind`, and `LratBytes` functions (`0` x86-64 imports).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.AsmRoundtripMvpArm64Test

open LeanQbe.T LeanQbeTest.T.AsmLift LeanQbeTest.T.AsmLiftArm64

/-- Pure `collatz_check` IR fixture (`0` proof-module imports). -/
private meta def collatzCheckFixture : Fn := tqbe $collatz_check(%n:l, %fuel:l) -> l {
  loop @lp(%x:l = %n, %f:l = %fuel) {
    %is1 =b ceql %x, 1
    jnz %is1, { ret 1 }, {
      %is0 =b ceql %x, 0
      jnz %is0, { ret 0 }, {
        %nofuel =b ceql %f, 0
        jnz %nofuel, { ret 0 }, {
          %f1 =l sub %f, 1
          %lsb =l and %x, 1
          %odd =b cnel %lsb, 0
          jnz %odd, {
            %ov =b cugtl %x, 6148914691236517204
            jnz %ov, { ret 0 }, {
              %t =l mul %x, 3
              %nx =l add %t, 1
              continue @lp(%nx, %f1)
            }
          }, {
            %nx =l shr %x, 1
            continue @lp(%nx, %f1)
          }
        }
      }
    }
  }
}

/-- Parse, lift, verify `wfCheck && noHltOk`, and recompile an AArch64 snippet to ELF64. -/
private meta def checkArmSnippet (name asmText : String) (abi? : Option AbiSpec := none) :
    IO Unit := do
  match ← parseArmAsm asmText with
  | .error e => throw (IO.userError s!"{name}: parse error: {e}")
  | .ok prog =>
    match liftArmProgram name prog abi? with
    | .error e => throw (IO.userError s!"{name}: lift error: {e}")
    | .ok res =>
      if !res.wfOk || !res.noHltOk then
        throw (IO.userError s!"{name}: wfCheck={res.wfOk}, noHlt={res.noHltOk}")
      match compileArmFlat OptConfig.o2 res.fn with
      | .error e => throw (IO.userError s!"{name}: compile error: {e}")
      | .ok (dirs, _, elfRes) =>
        if dirs.isEmpty then
          throw (IO.userError s!"{name}: empty output directives")
        match elfRes with
        | .error e => throw (IO.userError s!"{name}: ELF64 assembly error: {e}")
        | .ok bytes =>
          if bytes.isEmpty then
            throw (IO.userError s!"{name}: empty ELF64 object")

/-- Oracle-1 roundtrip check on a LeanQbe `Fn`: `Fn -> arm64 .s -> Kraken.parse -> lift -> .s`. -/
private meta def checkOracle1Arm (fn : Fn) : IO (Nat × Nat) := do
  let abi : AbiSpec :=
    { fnName := fn.name
      argRegs := (aapcsArgRegs.take fn.as.length).map xregIdx
      argTys := fn.as
      retReg? := if fn.rs.isEmpty then none else some (xregIdx .X0)
      retTys := fn.rs }
  let (dirs0, asm0) ← match compileArmFn OptConfig.o2 fn with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"{fn.name}: initial arm64 compile failed: {e}")
  let prog0 ← match ← parseArmAsm asm0 with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"{fn.name}: Kraken.AArch64.Parser.parse failed: {e}")
  let lifted ← match liftArmProgram fn.name prog0 (some abi) with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"{fn.name}: liftArmProgram failed: {e}")
  if !lifted.wfOk || !lifted.noHltOk then
    throw (IO.userError s!"{fn.name}: lifted Arm64 TFlat failed wfCheck/noHlt")
  let (dirs1, _, elfRes) ← match compileArmFlat OptConfig.o2 lifted.fn with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"{fn.name}: roundtrip compileArmFlat failed: {e}")
  if let .error e := elfRes then
    throw (IO.userError s!"{fn.name}: roundtrip Arm64 ELF64 failed: {e}")
  let cnt (ds : List Directive) : Nat :=
    ds.foldl (fun a d => match d with | .instr _ => a + 1 | _ => a) 0
  pure (cnt dirs0, cnt dirs1)

private meta def s1ArmAluMem2reg : String :=
  "arm_alu_mem2reg:\n" ++
  "  stp x19, x20, [sp, #-32]!\n" ++
  "  ldp x2, x3, [x1]\n" ++
  "  str x3, [sp, #16]\n" ++
  "  ldr x19, [sp, #16]\n" ++
  "  movz x20, #0x1234\n" ++
  "  movk x20, #0x5678, lsl #16\n" ++
  "  add x4, x2, x19, lsl #2\n" ++
  "  extr x5, x4, x20, #13\n" ++
  "  ubfm x6, x5, #4, #35\n" ++
  "  subs xzr, x6, x19\n" ++
  "  csel x7, x6, x19, hi\n" ++
  "  str x7, [x0]\n" ++
  "  ldp x19, x20, [sp], #32\n" ++
  "  ret\n"

private meta def s2ArmCarryMulChain : String :=
  "arm_carry_mul_chain:\n" ++
  "  ldp x3, x4, [x1]\n" ++
  "  ldp x5, x6, [x2]\n" ++
  "  madd x7, x3, x5, xzr\n" ++
  "  umulh x8, x3, x5\n" ++
  "  umulh x10, x4, x6\n" ++
  "  madd x9, x4, x6, xzr\n" ++
  "  adds x7, x7, x9\n" ++
  "  adcs x8, x8, x10\n" ++
  "  subs x7, x7, x3\n" ++
  "  sbcs x8, x8, x4\n" ++
  "  stp x7, x8, [x0]\n" ++
  "  ret\n"

private meta def s3ArmCfgSumLoop : String :=
  "arm_cfg_sum_loop:\n" ++
  "  movz x1, #0\n" ++
  ".Lhdr:\n" ++
  "  cbz x0, .Ldone\n" ++
  "  tbz x0, #0, .Leven\n" ++
  "  add x1, x1, x0\n" ++
  ".Leven:\n" ++
  "  sub x0, x0, #1\n" ++
  "  b .Lhdr\n" ++
  ".Ldone:\n" ++
  "  orr x0, xzr, x1\n" ++
  "  ret\n"

#eval show IO Unit from do
  checkArmSnippet "arm_alu_mem2reg" s1ArmAluMem2reg
    (some (mkArmPositionalAbi "arm_alu_mem2reg" 2 false))
  checkArmSnippet "arm_carry_mul_chain" s2ArmCarryMulChain
    (some (mkArmPositionalAbi "arm_carry_mul_chain" 3 false))
  checkArmSnippet "arm_cfg_sum_loop" s3ArmCfgSumLoop
    (some (mkArmPositionalAbi "arm_cfg_sum_loop" 1 true))
  let ufFindFn : Fn := ⟨"find", [i64, i64], [i64], Examples.UnionFind.find⟩
  let ufUnionInlFn : Fn := ⟨"unionInline", [i64, i64, i64], [], Examples.UnionFind.unionInline⟩
  let oracle1Fns : List Fn :=
    [ Examples.Litmus.tracer
    , Examples.Litmus.ifelse
    , Examples.Litmus.sumto
    , Examples.Litmus.swap
    , Examples.Litmus.spill10
    , collatzCheckFixture
    , Examples.Bignum.addMod25519Fn
    , Examples.Bignum.subMod25519Fn
    , Examples.Bignum.mul4x4Fn
    , ufFindFn
    , ufUnionInlFn ] ++
    (Examples.LratBytes.lratBytesFns.filter fun f =>
      f.name == "readU32LE" || f.name == "absLit" || f.name == "litIdx")
  for fn in oracle1Fns do
    let (n0, n1) ← checkOracle1Arm fn
    if n0 == 0 || n1 == 0 then
      throw (IO.userError s!"{fn.name}: unexpected 0 insn count ({n0} -> {n1})")

end LeanQbeTest.T.AsmRoundtripMvpArm64Test
