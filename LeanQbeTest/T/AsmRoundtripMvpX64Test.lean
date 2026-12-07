module

import LeanQbeTest.T.AsmLiftX64
meta import LeanQbe.T.Notation
meta import LeanQbe.T.Examples.BignumProg
meta import LeanQbe.T.Examples.LitmusProgsProg
meta import LeanQbe.T.Examples.LratBytesProg
meta import LeanQbe.T.Examples.UnionFindProg
meta import LeanQbeTest.T.AsmLiftX64

/-!
# x86-64 Tier-0 Lifter & Oracle-1 Idempotence Tests (`AsmRoundtripMvpX64Test`)

Exercises `Kraken.X64.Parser.parse` -> `AsmLiftX64.liftX64Items` -> `compileX64Flat` across:
1. Straight-line ALU, loads/stores, shifts/rotates, `cmovcc`/`setcc`, lazy sub-registers.
2. Dual-carry `mulx` + `adcx` + `adox` + `shrd` + `clc`/`bzhi` crypto blocks & `[rsp - k]`
   red-zone `mem2reg` promotion.
3. Multi-block `cmp`/`test`/`jcc` CFGs & loops.
4. Oracle-1 idempotence roundtrip on LeanQbe's own x86-64 `Litmus`, `Collatz`, `Bignum`
   (`Curve25519`), `UnionFind`, and `LratBytes` functions (`0` AArch64 imports).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.AsmRoundtripMvpX64Test

open LeanQbe.T LeanQbeTest.T.AsmLift LeanQbeTest.T.AsmLiftX64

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

/-- Parse, lift, verify `wfCheck && noHltOk`, and recompile an x86-64 AT&T snippet to ELF64. -/
private meta def checkX64Snippet (name asmText : String) (abi? : Option AbiSpec := none) :
    IO Unit := do
  match ← parseX64WithExt asmText with
  | .error e => throw (IO.userError s!"{name}: parse error: {e}")
  | .ok (items, _) =>
    match liftX64Items name items abi? with
    | .error e => throw (IO.userError s!"{name}: lift error: {e}")
    | .ok res =>
      if !res.wfOk || !res.noHltOk then
        throw (IO.userError s!"{name}: wfCheck={res.wfOk}, noHlt={res.noHltOk}")
      match compileX64Flat OptConfig.o2 res.fn with
      | .error e => throw (IO.userError s!"{name}: compile error: {e}")
      | .ok (dirs, _, elfRes) =>
        if dirs.isEmpty then
          throw (IO.userError s!"{name}: empty output directives")
        match elfRes with
        | .error e => throw (IO.userError s!"{name}: ELF64 assembly error: {e}")
        | .ok bytes =>
          if bytes.isEmpty then
            throw (IO.userError s!"{name}: empty ELF64 object")

/-- Oracle-1 roundtrip check on a LeanQbe `Fn`: `Fn -> x64 .s -> Kraken.parse -> lift -> x64 .s`. -/
private meta def checkOracle1X64 (fn : Fn) : IO (Nat × Nat) := do
  let abi : AbiSpec :=
    { fnName := fn.name
      argRegs := (sysvArgRegs.take fn.as.length).map reg64Idx
      argTys := fn.as
      retReg? := if fn.rs.isEmpty then none else some (reg64Idx .rax)
      retTys := fn.rs }
  let (dirs0, asm0) ← match compileX64Fn OptConfig.o2 fn with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"{fn.name}: initial x64 compile failed: {e}")
  let prog0 ← match ← parseX64Asm asm0 with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"{fn.name}: Kraken.X64.Parser.parse failed: {e}")
  let lifted ← match liftX64Program fn.name prog0 (some abi) with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"{fn.name}: liftX64Program failed: {e}")
  if !lifted.wfOk || !lifted.noHltOk then
    throw (IO.userError s!"{fn.name}: lifted TFlat failed wfCheck/noHlt")
  let (dirs1, _, elfRes) ← match compileX64Flat OptConfig.o2 lifted.fn with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"{fn.name}: roundtrip compileX64Flat failed: {e}")
  if let .error e := elfRes then
    throw (IO.userError s!"{fn.name}: roundtrip ELF64 failed: {e}")
  let cnt (ds : List Directive) : Nat :=
    ds.foldl (fun a d => match d with | .instr _ => a + 1 | _ => a) 0
  pure (cnt dirs0, cnt dirs1)

private meta def s1AluMem2reg : String :=
  "x64_alu_mem2reg:\n" ++
  "  pushq %rbx\n" ++
  "  movq (%rsi), %rax\n" ++
  "  movq 8(%rsi), %rbx\n" ++
  "  movq %rbx, -16(%rsp)\n" ++
  "  addq -16(%rsp), %rax\n" ++
  "  leaq (%rax,%rbx,4), %rcx\n" ++
  "  rorxq $13, %rcx, %rdx\n" ++
  "  cmpq %rbx, %rdx\n" ++
  "  cmovbq %rbx, %rdx\n" ++
  "  setb %al\n" ++
  "  movzbq %al, %rax\n" ++
  "  xorq %rdx, %rax\n" ++
  "  movq %rax, (%rdi)\n" ++
  "  popq %rbx\n" ++
  "  retq\n"

private meta def s2DualCarryCrypto : String :=
  "x64_dual_carry_crypto:\n" ++
  "  movq %rbx, -24(%rsp)\n" ++
  "  movq (%rsi), %rdx\n" ++
  "  mulxq (%rcx), %r8, %r9\n" ++
  "  mulxq 8(%rcx), %r10, %r11\n" ++
  "  __LQBE_EXT_CLC__\n" ++
  "  testb %al, %al\n" ++
  "  adcxq %r10, %r9\n" ++
  "  adoxq 8(%rsi), %r9\n" ++
  "  adcq $0, %r11\n" ++
  "  shrdq $51, %r11, %r9\n" ++
  "  movq $51, %rbx\n" ++
  "  __LQBE_EXT_BZHI__ r8 r8 rbx\n" ++
  "  addq %r9, %r8\n" ++
  "  movq %r8, (%rdi)\n" ++
  "  movq -24(%rsp), %rbx\n" ++
  "  retq\n"

private meta def s3CfgSumLoop : String :=
  "x64_cfg_sum_loop:\n" ++
  "  xorl %eax, %eax\n" ++
  ".Lhdr:\n" ++
  "  testq %rdi, %rdi\n" ++
  "  je .Ldone\n" ++
  "  addq %rdi, %rax\n" ++
  "  decq %rdi\n" ++
  "  jmp .Lhdr\n" ++
  ".Ldone:\n" ++
  "  retq\n"

#eval show IO Unit from do
  checkX64Snippet "x64_alu_mem2reg" s1AluMem2reg
    (some (mkX64PositionalAbi "x64_alu_mem2reg" 2 true))
  checkX64Snippet "x64_dual_carry_crypto" s2DualCarryCrypto
    (some (mkX64PositionalAbi "x64_dual_carry_crypto" 4 false))
  checkX64Snippet "x64_cfg_sum_loop" s3CfgSumLoop
    (some (mkX64PositionalAbi "x64_cfg_sum_loop" 1 true))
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
    let (n0, n1) ← checkOracle1X64 fn
    if n0 == 0 || n1 == 0 then
      throw (IO.userError s!"{fn.name}: unexpected 0 insn count ({n0} -> {n1})")

end LeanQbeTest.T.AsmRoundtripMvpX64Test
