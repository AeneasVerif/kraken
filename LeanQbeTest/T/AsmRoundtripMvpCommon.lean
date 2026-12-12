/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Driver
public import LeanQbeTest.T.AsmLiftCommon
meta import LeanQbe.T.Notation
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Examples.BignumProg
meta import LeanQbe.T.Examples.LitmusProgsProg
meta import LeanQbe.T.Examples.LratBytesProg
meta import LeanQbe.T.Examples.UnionFindProg
meta import LeanQbeTest.T.AsmLiftCommon

/-!
# Shared Arch-Free Tier-0 Lifter & Oracle-1 Corpus Harness (`AsmRoundtripMvpCommon`)

Architecture-neutral (`0` Amd64/Arm64/Kraken ISA imports) `collatz_check` IR fixture, 14-function
Oracle-1 benchmark corpus (`Litmus`, `Collatz`, `Bignum`, `UnionFind`, `LratBytes`), and generic
snippet / roundtrip checkers shared by `AsmRoundtripMvpX64Test` and `AsmRoundtripMvpArm64Test`.
-/

set_option autoImplicit false

public section
namespace LeanQbeTest.T.AsmRoundtripMvpCommon

open LeanQbe.T LeanQbeTest.T.AsmLift

meta def collatzCheckFixture : Fn := tqbe $collatz_check(%n:l, %fuel:l) -> l {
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

meta def oracle1CorpusFns : List Fn :=
  [ Examples.Litmus.tracer, Examples.Litmus.ifelse, Examples.Litmus.sumto
  , Examples.Litmus.swap, Examples.Litmus.spill10, collatzCheckFixture
  , Examples.Bignum.addMod25519Fn, Examples.Bignum.subMod25519Fn, Examples.Bignum.mul4x4Fn
  , ⟨"find", [i64, i64], [i64], Examples.UnionFind.find⟩
  , ⟨"unionInline", [i64, i64, i64], [], Examples.UnionFind.unionInline⟩ ] ++
  (Examples.LratBytes.lratBytesFns.filter fun f =>
    f.name == "readU32LE" || f.name == "absLit" || f.name == "litIdx")

abbrev CompileFlatFn (Dir : Type) : Type :=
  OptConfig → TFlatFn → Except String (List Dir × String × Except String ByteArray)

meta def checkLiftAndCompile {Dir : Type} (name : String) (liftRes : Except String LiftResult)
    (compileFlat : CompileFlatFn Dir) : IO Unit := do
  let res ← match liftRes with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"{name}: lift error: {e}")
  if !res.wfOk || !res.noHltOk then
    throw (IO.userError s!"{name}: wfCheck={res.wfOk}, noHlt={res.noHltOk}")
  let (dirs, _, elfRes) ← match compileFlat OptConfig.o2 res.fn with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"{name}: compile error: {e}")
  if dirs.isEmpty then throw (IO.userError s!"{name}: empty output directives")
  match elfRes with
  | .error e => throw (IO.userError s!"{name}: ELF64 assembly error: {e}")
  | .ok bytes => if bytes.isEmpty then throw (IO.userError s!"{name}: empty ELF64 object")

meta def runOracle1Corpus {Dir Prog : Type}
    (mkAbi : Fn → AbiSpec)
    (compileFn : OptConfig → Fn → Except String (List Dir × String))
    (parseAsm : String → IO (Except String Prog))
    (liftProg : String → Prog → Option AbiSpec → Except String LiftResult)
    (compileFlat : CompileFlatFn Dir)
    (isInstr : Dir → Bool) : IO Unit := do
  let cnt (ds : List Dir) : Nat := ds.foldl (fun a d => if isInstr d then a + 1 else a) 0
  for fn in oracle1CorpusFns do
    let (dirs0, asm0) ← match compileFn OptConfig.o2 fn with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"{fn.name}: initial compile failed: {e}")
    let prog0 ← match ← parseAsm asm0 with
      | .ok p => pure p
      | .error e => throw (IO.userError s!"{fn.name}: parse failed: {e}")
    let lifted ← match liftProg fn.name prog0 (some (mkAbi fn)) with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"{fn.name}: lift failed: {e}")
    if !lifted.wfOk || !lifted.noHltOk then
      throw (IO.userError s!"{fn.name}: lifted TFlat failed wfCheck/noHlt")
    let (dirs1, _, elfRes) ← match compileFlat OptConfig.o2 lifted.fn with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"{fn.name}: roundtrip compileFlat failed: {e}")
    if let .error e := elfRes then
      throw (IO.userError s!"{fn.name}: roundtrip ELF64 failed: {e}")
    let (n0, n1) := (cnt dirs0, cnt dirs1)
    if n0 == 0 || n1 == 0 then
      throw (IO.userError s!"{fn.name}: unexpected 0 insn count ({n0} -> {n1})")

end LeanQbeTest.T.AsmRoundtripMvpCommon
