/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.Accel.Cert
import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.Cert
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.Accel.Cert
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.Cert

/-!
# LeanKernel JIT Milestone 2b Verification Suite (`LkM2JitX64Test`)

Arch-isolated (`0` `Arm64` / `Kraken.AArch64` imports, strict `[M6]` private-import leaf test,
`<= std3`) end-to-end verification of Option J-A Direct Verified x86-64
`LQB0 -> sfiWrap -> MachineBytes` JIT:
1. **Architecture-Isolation Guard**: asserts `0` `Kraken.AArch64` / `LeanQbe.T.Arm64` imports.
2. **All-30-Opcode Program (`progAll30Ops`) & Symbolic Magic Check**: verifies every opcode `0..29`
   is lowered, encoded, decoded via Intel XED `decodeXed?`/`decodeToKraken`/`dirClean`, and executed
   directly through host-free `Amd64.Native.stepB` (`byteSem`) matching `runSafeMod0` identically!
3. **Positive & Adversarial Concrete `stepB` Machine-Byte Execution Witnesses**:
   - `progCopyXor` (`status = 0`, `rc = 4`, `outBuf = sampleOutBuf`),
   - `progAll30Ops` (`status = 0`, all 30 opcodes `0..29`, exact `rc` & 24-byte `outBuf`),
   - `progOobLoad`, `progWraparoundStore`, `progInfiniteRec`, `progOobStraddleLoad64`,
     `progMalformed`, `progExplicitTrap` (all trapping cleanly with `status = 1`, `rc = 0`,
     and full SysV AMD64 `RSP` + `RBX`/`RBP`/`R12..R15` preservation!),
   - invalid-magic wire rejection in `jitCompileLqb0`.
4. **Formal Theorem Instantiations & `#assert_std3` Kernel Guards**: instantiates
   `jitCompileMod_ok`, `jitCompileMod_spec_fuel`, `jitCompileMod_returns_ok_eq_evalFuelFree`,
   `jitX64Interp_eq_evalFuelFree`, and `jitX64Cert` with `#assert_std3` on every headline.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LkM2JitX64Test

open Kraken.X64
open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.Accel.JitX64

/-! ## 1. Architecture-Isolation Guard (`0` `Arm64` / `Kraken.AArch64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let armMods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !armMods.isEmpty then
    throwError "LkM2JitX64Test leaked Arm64 imports: {armMods.toList}"

/-! ## 2. Full 30-Opcode Program (`0..29`) & Adversarial Test Fixtures -/

/-- Comprehensive `LQB0` module explicitly containing every single opcode `0..29` (all ALU/bitops,
div/mod by 0, signed/unsigned shifts & cmps, load/store 8/32/64, `jmp`, `jnz` taken & not-taken,
2-arg `call`/`ret`, explicit `sfiCheckMem`, `sfiCheckDepth`, and skipped `trap`). -/
private def progAll30Ops : FlatMod0 :=
  { outLen := 24
    maxDepth := 3
    fns :=
      [ { numArgs := 6
          numRegs := 29
          code :=
            [ mkLoad opLoad32 6 0            --  0: op 18 (load32) r6 := 0x12345678
            , mkStore opStore32 4 6          --  1: op 21 (store32)
            , mkLoad opLoad8 26 4            --  2: op 17 (load8) r26 := 0x78
            , mkConstLo 7 0xFFFFFFF0         --  3: op 0  (constLo)
            , mkConstHi 7 0xFFFFFFFF         --  4: op 1  (constHi) r7 := -16
            , mkConstLo 8 2                  --  5: op 0  r8 := 2
            , mkBin opAshr 9 7 8             --  6: op 13 (ashr) r9 := -4
            , mkBin opLshr 10 7 8            --  7: op 12 (lshr) r10 := 0x3FFFFFFFFFFFFFFC
            , mkBin opCslt 11 7 8            --  8: op 16 (cslt) r11 := 1
            , mkBin opCult 12 7 8            --  9: op 15 (cult) r12 := 0
            , mkBin opCeq 13 11 12           -- 10: op 14 (ceq)  r13 := 0
            , mkConstLo 14 0                 -- 11: op 0  r14 := 0
            , mkBin opUdiv 15 6 14           -- 12: op 6  (udiv by 0) r15 := 0
            , mkBin opUmod 16 6 14           -- 13: op 7  (umod by 0) r16 := 0x12345678
            , mkBin opUdiv 17 6 8            -- 14: op 6  (udiv) r17 := 0x091A2B3C
            , mkBin opUmod 18 6 8            -- 15: op 7  (umod) r18 := 0
            , mkBin opSub 19 17 15           -- 16: op 4  (sub)  r19 := 0x091A2B3C
            , mkBin opMul 20 19 8            -- 17: op 5  (mul)  r20 := 0x12345678
            , mkBin opBand 21 20 6           -- 18: op 8  (band) r21 := 0x12345678
            , mkBin opBor 22 21 11           -- 19: op 9  (bor)  r22 := 0x12345679
            , mkBin opBxor 23 22 11          -- 20: op 10 (bxor) r23 := 0x12345678
            , mkBin opShl 24 11 8            -- 21: op 11 (shl)  r24 := 4
            , mkMov 25 23                    -- 22: op 2  (mov)  r25 := 0x12345678
            , mkSfiCheckMem 2 8              -- 23: op 27 (sfiCheckMem)
            , mkStore opStore64 2 9          -- 24: op 22 (store64) out[0..7] := r9
            , mkLoad opLoad64 27 2           -- 25: op 19 (load64) r27 := r9
            , mkStore opStore8 4 26          -- 26: op 20 (store8)
            , mkJnz 12 29                    -- 27: op 24 (jnz not taken)
            , mkJnz 11 30                    -- 28: op 24 (jnz taken -> 30)
            , mkTrap                         -- 29: op 29 (trap, skipped)
            , mkJmp 32                       -- 30: op 23 (jmp -> 32)
            , mkTrap                         -- 31: op 29 (trap, skipped)
            , mkSfiCheckDepth                -- 32: op 28 (sfiCheckDepth)
            , mkCall 28 24 2 1               -- 33: op 25 (call fn1(r24, r25))
            , mkConstLo 14 8                 -- 34: op 0
            , mkBin opAdd 15 2 14            -- 35: op 3  (add)
            , mkStore opStore64 15 10        -- 36: op 22 out[8..15] := r10
            , mkBin opAdd 15 15 14           -- 37: op 3
            , mkStore opStore64 15 28        -- 38: op 22 out[16..23] := 0x1234567C
            , mkBin opAdd 28 28 26           -- 39: op 3  0x123456F4
            , mkBin opAdd 28 28 11           -- 40: op 3  0x123456F5
            , mkBin opAdd 28 28 16           -- 41: op 3  0x2468AD6D
            , mkBin opAdd 28 28 18           -- 42: op 3  0x2468AD6D
            , mkBin opAdd 28 28 13           -- 43: op 3  0x2468AD6D
            , mkRet 28 ] }                   -- 44: op 26 (ret)
      , { numArgs := 2
          numRegs := 3
          code :=
            [ mkBin opAdd 2 0 1
            , mkRet 2 ] } ] }

private def all30InBs : List UInt8 := [0x78, 0x56, 0x34, 0x12, 0, 0, 0, 0]
private def all30InBuf : Nat := encodeBytesU8 all30InBs
private def all30ExpectedRc : Nat := 0x2468AD6D
private def all30ExpectedOut : Nat :=
  encodeBytesNat
    [ 0xFC, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF
    , 0xFC, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x3F
    , 0x7C, 0x56, 0x34, 0x12, 0x00, 0x00, 0x00, 0x00 ]

private def sampleInBs : List UInt8 := [0x10, 0x20, 0x30, 0x40]

private def progOobStraddleLoad64 : FlatMod0 :=
  { outLen := 0
    maxDepth := 1
    fns :=
      [ { numArgs := 6
          numRegs := 8
          code :=
            [ mkConstLo 6 4
            , mkLoad opLoad64 7 6
            , mkRet 7 ] } ] }

private def progExplicitTrap : FlatMod0 :=
  { outLen := 0
    maxDepth := 1
    fns :=
      [ { numArgs := 6
          numRegs := 6
          code := [mkTrap] } ] }

private def progInfiniteLoop : FlatMod0 :=
  { outLen := 0
    maxDepth := 1
    fns :=
      [ { numArgs := 6
          numRegs := 6
          code := [mkJmp 0] } ] }

/-! ## 3. Direct Computable x86-64 `stepB` Execution & Image Verification (`#eval`) -/

meta def writeMemBytes (dmem : Mem 64) (base : BitVec 64) (bs : List UInt8) : Mem 64 :=
  (bs.zipIdx).foldl (fun m (b, i) => m.insert (base + BitVec.ofNat 64 i) b) dmem

meta def checkAllX64Instrs (text : ByteArray) : Nat → Nat → Except String Unit
  | 0, off =>
    if off == text.size then .ok ()
    else .error s!"checkAllX64Instrs out of fuel at off={off}/{text.size}"
  | fuel + 1, off =>
    if off == text.size then .ok ()
    else
      let slice := text.extract off (min (off + 15) text.size)
      match decodeXed? slice with
      | none => .error s!"decodeXed? failed at byte offset {off}"
      | some x =>
        match decodeToKraken x with
        | none => .error s!"decodeToKraken failed at byte offset {off}"
        | some dec =>
          if dec.len == 0 || dec.len > slice.size then
            .error s!"invalid decoded length {dec.len} at byte offset {off}"
          else if !dirClean (.instr dec.instr) then
            .error s!"dirClean (opClean) failed at byte offset {off}"
          else
            checkAllX64Instrs text fuel (off + dec.len)

meta def runStepBLoop (img : CodeImage) (baseAddr ra : Int64) (seed : UInt64) :
    Nat → MachineState → Except String (Nat × MachineState)
  | 0, st => .error s!"stepB out of fuel at pc={st.pc}"
  | n + 1, st =>
    if st.pc == ra then .ok (n + 1, st)
    else do
      let st' ← (stepB img baseAddr st .done).run seed
      runStepBLoop img baseAddr ra seed n st'

/-- Execute a JIT-compiled x86-64 `CodeImage` directly via host-free `Amd64.Native.stepB`,
checking XED decoding + `dirClean` (`opClean`) over every byte of `img.text` and verifying SysV
AMD64 `RSP` and `RBX`/`RBP`/`R12..R15` preservation with canary values, returning
`(status, rc, outBuf)`. -/
meta def execJitStepB (p : FlatMod0) (inBs : List UInt8) (scrLen : Nat)
    (fuel : Nat := 2000) (dirtyFill : UInt8 := 0xAA)
    (maxSteps : Nat := 10000) : Except String (Nat × Nat × Nat) := do
  let m := sfiWrap p
  let img ← jitCompileMod p
  if img.text.size != totalX64Bytes m then
    throw s!"image size {img.text.size} != totalX64Bytes {totalX64Bytes m}"
  checkAllX64Instrs img.text img.text.size 0
  let baseAddr : Int64 := Int64.ofNat 0x10000000
  let ra : Int64 := Int64.ofNat 0x20000000
  let sp0 : BitVec 64 := BitVec.ofNat 64 0x30000008
  let inPtr : BitVec 64 := BitVec.ofNat 64 0x40000000
  let arenaBase : BitVec 64 := BitVec.ofNat 64 0x50000000
  let frameBase : BitVec 64 := BitVec.ofNat 64 0x60000000
  let arenaLen := inBs.length + m.outLen + scrLen
  let frameBytes := jitFrameBufBytes m.maxDepth
  let stkBound := jitStackBound m.maxDepth
  let dmem0 : Mem 64 := ∅
  let dmem1 := writeMemBytes dmem0 (sp0 - BitVec.ofNat 64 stkBound) (List.replicate stkBound 0)
  let dmem2 := writeMemBytes dmem1 sp0 (Int.toBytes 8 ra.toBitVec.toInt)
  let dmem3 := writeMemBytes dmem2 inPtr inBs
  -- Pre-fill arena with non-zero canary bytes (Wave 1 P0-6 dirty-arena tail-zeroing test)
  let dmem4 := writeMemBytes dmem3 arenaBase (List.replicate arenaLen dirtyFill)
  let dmem5 := writeMemBytes dmem4 frameBase (List.replicate frameBytes 0)
  let regs0 : Reg64s :=
    { rdi := UInt64.ofBitVec inPtr
      rsi := UInt64.ofNat inBs.length
      rdx := UInt64.ofBitVec arenaBase
      rcx := UInt64.ofNat arenaLen
      r8 := UInt64.ofBitVec frameBase
      r9 := UInt64.ofNat fuel
      rbx := 0x1111111111111111
      rbp := 0x2222222222222222
      r12 := 0x1212121212121212
      r13 := 0x1313131313131313
      r14 := 0x1414141414141414
      r15 := 0x1515151515151515
      rsp := UInt64.ofBitVec sp0 }
  let st0 : MachineState := ⟨{ regs := regs0, dmem := dmem5 }, baseAddr⟩
  let (_, stEnd) ← runStepBLoop img baseAddr ra 0x9e3779b97f4a7c15 maxSteps st0
  if stEnd.data.regs.get64 .rsp != sp0 + 8#64 then
    throw s!"RSP not restored! got {stEnd.data.regs.get64 .rsp}, expected {sp0 + 8#64}"
  for r in [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15] do
    if stEnd.data.regs.get64 r != regs0.get64 r then
      throw s!"callee-saved register {repr r} clobbered!"
  let statusBs ← match stEnd.data.dmem.loadBytes frameBase 8 with
    | some bs => pure bs
    | none => throw "failed to read status word"
  let arenaBs ← match stEnd.data.dmem.loadBytes arenaBase arenaLen with
    | some bs => pure bs
    | none => throw "failed to read arena"
  let status := decodeU64LE statusBs
  let rc := (stEnd.data.regs.get64 .rax).toNat
  let outBuf := encodeBytesU8 ((arenaBs.drop inBs.length).take m.outLen)
  pure (status, rc, outBuf)

#eval show Lean.CoreM Unit from do
  -- 1. Confirm `progAll30Ops` literally exercises every single opcode `0..29`!
  let ops := (progAll30Ops.fns.flatMap (·.code)).map (·.op)
  for op in List.range 30 do
    if !ops.contains op then
      throwError "progAll30Ops missing opcode {op}!"
  -- 2. Confirm wire-encoded `jitCompileLqb0` uses `Lqb0.lqb0Magic` symbolically
  --    and fails closed to `trapMod0` on bad magic / malformed wire bytes.
  match jitCompileLqb0 (encodeMod0 progCopyXor) with
  | .error e => throwError "jitCompileLqb0 failed on progCopyXor: {e}"
  | .ok img =>
    if img.text.size != totalX64Bytes (sfiWrap progCopyXor) then
      throwError "unexpected progCopyXor text size: {img.text.size}"
    if img.entry? jitEntrySym != some 0 then
      throwError "missing jitEntrySym in progCopyXor"
  if decodeMod0 0 != none then
    throwError "decodeMod0 unexpectedly accepted wire bytes 0!"
  if decodeMod0 (encodeMod0 progCopyXor + 1) != none then
    throwError "decodeMod0 unexpectedly accepted mutated-magic wire bytes!"
  match jitCompileLqb0 0, jitCompileMod trapMod0 with
  | .ok img0, .ok imgTrap =>
    if img0.text != imgTrap.text then
      throwError "jitCompileLqb0 0 did not fail closed to trapMod0!"
  | _, _ => throwError "jitCompileLqb0 0 / trapMod0 unexpectedly errored!"
  -- 3. Execute raw emitted x86-64 bytes via `stepB` on positive 30-opcode programs!
  match execJitStepB progCopyXor sampleInBs 8 with
  | .error e => throwError "execJitStepB progCopyXor failed: {e}"
  | .ok (st, rc, out) =>
    if st != 0 || rc != 4 || out != sampleOutBuf then
      throwError "progCopyXor mismatch: st={st} rc={rc} out={out} expected=(0, 4, {sampleOutBuf})"
  match execJitStepB progAll30Ops all30InBs 16 with
  | .error e => throwError "execJitStepB progAll30Ops failed: {e}"
  | .ok (st, rc, out) =>
    if st != 0 || rc != all30ExpectedRc || out != all30ExpectedOut then
      throwError "progAll30Ops mismatch: st={st} rc={rc} out={out}"
  -- 4. Execute raw emitted x86-64 bytes via `stepB` on adversarial trapping programs!
  let traps : List (String × FlatMod0 × List UInt8 × Nat) :=
    [ ("progOobLoad", progOobLoad, [1, 2], 0)
    , ("progWraparoundStore", progWraparoundStore, [1, 2], 8)
    , ("progInfiniteRec", progInfiniteRec, [], 0)
    , ("progOobStraddleLoad64", progOobStraddleLoad64, [1, 2, 3, 4, 5, 6, 7, 8], 0)
    , ("progMalformed", progMalformed, [], 0)
    , ("progExplicitTrap", progExplicitTrap, [], 0) ]
  for (name, prog, inBs, scrLen) in traps do
    match execJitStepB prog inBs scrLen with
    | .error e => throwError "execJitStepB {name} failed: {e}"
    | .ok (st, rc, _) =>
      if st != 1 || rc != 0 then
        throwError "{name} expected trap (status=1, rc=0), got (status={st}, rc={rc})"
  -- 5. Wave 1 P0-2 runtime fuel metering: out-of-fuel returns status = 2, rc = 0 cleanly!
  match execJitStepB progInfiniteLoop [] 0 (fuel := 10) with
  | .error e => throwError "execJitStepB progInfiniteLoop failed: {e}"
  | .ok (st, rc, _) =>
    if st != 2 || rc != 0 then
      throwError "progInfiniteLoop expected OOF (status=2, rc=0), got (status={st}, rc={rc})"
  match execJitStepB progCopyXor sampleInBs 8 (fuel := 3) with
  | .error e => throwError "execJitStepB progCopyXor low-fuel failed: {e}"
  | .ok (st, rc, _) =>
    if st != 2 || rc != 0 then
      throwError "progCopyXor(fuel=3) expected OOF (status=2, rc=0), got (status={st}, rc={rc})"

/-! ## 4. Formal Kernel Instantiations & `#assert_std3` Axiom Guards -/

private theorem test_copyXor_runSafe :
    runSafeLqb0 (encodeMod0 progCopyXor) sampleInBuf 8 (2 ^ 6) = .ok (4, sampleOutBuf) := rfl

private theorem test_all30_decode :
    decodeMod0 (encodeMod0 progAll30Ops) = some progAll30Ops := rfl

set_option maxRecDepth 4096 in
private theorem test_all30_runSafeMod0 :
    runSafeMod0 progAll30Ops all30InBuf 16 (2 ^ 6) =
      .ok (all30ExpectedRc, all30ExpectedOut) := rfl

private theorem test_all30_runSafe :
    runSafeLqb0 (encodeMod0 progAll30Ops) all30InBuf 16 (2 ^ 6) =
      .ok (all30ExpectedRc, all30ExpectedOut) := by
  unfold runSafeLqb0
  rw [test_all30_decode]
  exact test_all30_runSafeMod0

private theorem test_copyXor_dom :
    JitX64Dom (encodeMod0 progCopyXor) sampleInBuf 8 :=
  ⟨progCopyXor, rfl, show totalX64Bytes (sfiWrap progCopyXor) < jitMaxBytes by decide,
    2 ^ 6, by decide, by rw [test_copyXor_runSafe]; rfl⟩

private theorem test_all30_dom :
    JitX64Dom (encodeMod0 progAll30Ops) all30InBuf 16 :=
  ⟨progAll30Ops, rfl, show totalX64Bytes (sfiWrap progAll30Ops) < jitMaxBytes by decide,
    2 ^ 6, by decide, by rw [test_all30_runSafe]; rfl⟩

private theorem test_copyXor_compile_ok :
    ∃ img, jitCompileLqb0 (encodeMod0 progCopyXor) = .ok img :=
  jitCompileLqb0_ok (p := progCopyXor) rfl (by decide)

private theorem test_all30_compile_ok :
    ∃ img, jitCompileLqb0 (encodeMod0 progAll30Ops) = .ok img :=
  jitCompileLqb0_ok (p := progAll30Ops) rfl (by decide)

private theorem test_copyXor_spec {img : CodeImage}
    (hcomp : jitCompileMod progCopyXor = .ok img) :
    img.Spec byteSem (jitFuelDom progCopyXor 4 8 (2 ^ 7)) jitEntrySym
      (jitAbi 4 (sfiWrap progCopyXor).outLen 8 (sfiWrap progCopyXor).maxDepth (2 ^ 7))
      (jitFuelPost progCopyXor 8 (2 ^ 7)) :=
  jitCompileMod_spec_fuel progCopyXor 4 8 (2 ^ 7) hcomp

private theorem test_all30_spec {img : CodeImage}
    (hcomp : jitCompileMod progAll30Ops = .ok img) :
    img.Spec byteSem (jitFuelDom progAll30Ops 8 16 (2 ^ 8)) jitEntrySym
      (jitAbi 8 (sfiWrap progAll30Ops).outLen 16 (sfiWrap progAll30Ops).maxDepth (2 ^ 8))
      (jitFuelPost progAll30Ops 16 (2 ^ 8)) :=
  jitCompileMod_spec_fuel progAll30Ops 8 16 (2 ^ 8) hcomp

private theorem test_copyXor_interp_eq_evalFuelFree
    (hsafe : CallSafe (encodeMod0 progCopyXor) sampleInBuf 8) :
    jitX64Interp.run (encodeMod0 progCopyXor) sampleInBuf 8 hsafe test_copyXor_dom =
      (4, sampleOutBuf) := by
  have heq := (jitX64Interp_eq_evalFuelFree (encodeMod0 progCopyXor) sampleInBuf 8 hsafe
    test_copyXor_dom).symm
  rw [heq]
  exact evalFuelFree_eq_of_runSafe test_copyXor_runSafe _

private theorem test_all30_interp_eq_evalFuelFree
    (hsafe : CallSafe (encodeMod0 progAll30Ops) all30InBuf 16) :
    jitX64Interp.run (encodeMod0 progAll30Ops) all30InBuf 16 hsafe test_all30_dom =
      (all30ExpectedRc, all30ExpectedOut) := by
  have heq := (jitX64Interp_eq_evalFuelFree (encodeMod0 progAll30Ops) all30InBuf 16 hsafe
    test_all30_dom).symm
  rw [heq]
  exact evalFuelFree_eq_of_runSafe test_all30_runSafe _

private theorem test_oobLoad_returns_traps {img : CodeImage} {obs : NativeObs}
    (hcomp : jitCompileMod progOobLoad = .ok img)
    (hret : img.Returns byteSem jitEntrySym
      (jitAbi 2 (sfiWrap progOobLoad).outLen 0 (sfiWrap progOobLoad).maxDepth 32)
      #[[1, 2]] obs) :
    decodeU64LE obs.outs[1]! = 1 ∧ obs.rc = 0#64 := by
  have hdom : jitFuelDom progOobLoad 2 0 32 #[[1, 2]] = true := by decide
  have hrel := jitCompileMod_returns_sound (inBs := [1, 2]) (scrLen := 0) (fuel := 32)
    hcomp hdom hret
  have hst : runSafeMod0 (sfiWrap progOobLoad) (encodeBytesU8 [1, 2]) 0 32 = .stuck := rfl
  have hm := hrel.2.2.2
  rw [hst] at hm
  exact hm

private theorem test_wraparound_returns_traps {img : CodeImage} {obs : NativeObs}
    (hcomp : jitCompileMod progWraparoundStore = .ok img)
    (hret : img.Returns byteSem jitEntrySym
      (jitAbi 2 (sfiWrap progWraparoundStore).outLen 8 (sfiWrap progWraparoundStore).maxDepth 32)
      #[[1, 2]] obs) :
    decodeU64LE obs.outs[1]! = 1 ∧ obs.rc = 0#64 := by
  have hdom : jitFuelDom progWraparoundStore 2 8 32 #[[1, 2]] = true := by decide
  have hrel := jitCompileMod_returns_sound (inBs := [1, 2]) (scrLen := 8) (fuel := 32)
    hcomp hdom hret
  have hst : runSafeMod0 (sfiWrap progWraparoundStore) (encodeBytesU8 [1, 2]) 8 32 = .stuck := rfl
  have hm := hrel.2.2.2
  rw [hst] at hm
  exact hm

private theorem test_infRec_returns_traps {img : CodeImage} {obs : NativeObs}
    (hcomp : jitCompileMod progInfiniteRec = .ok img)
    (hret : img.Returns byteSem jitEntrySym
      (jitAbi 0 (sfiWrap progInfiniteRec).outLen 0 (sfiWrap progInfiniteRec).maxDepth 64)
      #[[]] obs) :
    decodeU64LE obs.outs[1]! = 1 ∧ obs.rc = 0#64 := by
  have hdom : jitFuelDom progInfiniteRec 0 0 64 #[[]] = true := by decide
  have hrel := jitCompileMod_returns_sound (inBs := []) (scrLen := 0) (fuel := 64)
    hcomp hdom hret
  have hst : runSafeMod0 (sfiWrap progInfiniteRec) (encodeBytesU8 []) 0 64 = .stuck := rfl
  have hm := hrel.2.2.2
  rw [hst] at hm
  exact hm

private theorem test_malformed_returns_traps {img : CodeImage} {obs : NativeObs}
    (hcomp : jitCompileMod progMalformed = .ok img)
    (hret : img.Returns byteSem jitEntrySym
      (jitAbi 0 (sfiWrap progMalformed).outLen 0 (sfiWrap progMalformed).maxDepth 8) #[[]] obs) :
    decodeU64LE obs.outs[1]! = 1 ∧ obs.rc = 0#64 := by
  have hdom : jitFuelDom progMalformed 0 0 8 #[[]] = true := by decide
  have hrel := jitCompileMod_returns_sound (inBs := []) (scrLen := 0) (fuel := 8)
    hcomp hdom hret
  have hst : runSafeMod0 (sfiWrap progMalformed) (encodeBytesU8 []) 0 8 = .stuck := rfl
  have hm := hrel.2.2.2
  rw [hst] at hm
  exact hm

private theorem test_infLoop_returns_oof {img : CodeImage} {obs : NativeObs}
    (hcomp : jitCompileMod progInfiniteLoop = .ok img)
    (hret : img.Returns byteSem jitEntrySym
      (jitAbi 0 (sfiWrap progInfiniteLoop).outLen 0 (sfiWrap progInfiniteLoop).maxDepth 10)
      #[[]] obs) :
    decodeU64LE obs.outs[1]! = 2 ∧ obs.rc = 0#64 := by
  have hdom : jitFuelDom progInfiniteLoop 0 0 10 #[[]] = true := by decide
  have hrel := jitCompileMod_returns_sound (inBs := []) (scrLen := 0) (fuel := 10)
    hcomp hdom hret
  have hst : runSafeMod0 (sfiWrap progInfiniteLoop) (encodeBytesU8 []) 0 10 = .outOfFuel := rfl
  have hm := hrel.2.2.2
  rw [hst] at hm
  exact hm

private theorem test_copyXor_reflect {img : CodeImage} {obs : NativeObs} {out : Nat × Nat}
    (hcomp : jitCompileLqb0 (encodeMod0 progCopyXor) = .ok img)
    (hret : img.Returns byteSem jitEntrySym
      (jitAbi 4 (sfiWrap progCopyXor).outLen 8 (sfiWrap progCopyXor).maxDepth 128)
      #[sampleInBs] obs)
    (hok : decodeJitOk 4 (sfiWrap progCopyXor).outLen obs = some out) :
    CallSpec (encodeMod0 progCopyXor) (encodeBytesU8 sampleInBs) 8 (Eq out) := by
  have hdom : jitFuelDom progCopyXor 4 8 128 #[sampleInBs] = true := by decide
  exact (jitCompileMod_returns_ok_reflect rfl hcomp hdom hret hok).2.2.1

private theorem test_jitX64Cert : JitX64Cert := jitX64Cert

private theorem lkM2JitX64Test_std3_bundle : True := by
  let _ := @test_copyXor_runSafe
  let _ := @test_all30_runSafe
  let _ := @test_copyXor_dom
  let _ := @test_all30_dom
  let _ := @test_copyXor_compile_ok
  let _ := @test_all30_compile_ok
  let _ := @test_copyXor_spec
  let _ := @test_all30_spec
  let _ := @test_copyXor_interp_eq_evalFuelFree
  let _ := @test_all30_interp_eq_evalFuelFree
  let _ := @test_oobLoad_returns_traps
  let _ := @test_wraparound_returns_traps
  let _ := @test_infRec_returns_traps
  let _ := @test_malformed_returns_traps
  let _ := @test_infLoop_returns_oof
  let _ := @test_copyXor_reflect
  let _ := @test_jitX64Cert
  let _ := @jitX64Backend
  let _ := @jitX64FuelInterp
  let _ := @jitX64Interp
  let _ := @jitX64Cert
  trivial

#assert_std3 lkM2JitX64Test_std3_bundle

end LeanQbeTest.T.LkM2JitX64Test
