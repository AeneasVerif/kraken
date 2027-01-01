/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.Accel.Cert
import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.Cert
import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.Cert
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.Accel.Cert
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.Cert
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.Cert

/-!
# Mode-V Zero-SFI, Zero-Fuel x86-64 `Wp`-Driven JIT Test & Benchmark (`LkM2eJitWpX64Test`)

Arch-isolated (`0` `Arm64` / `Kraken.AArch64` imports, `<= std3`) end-to-end verification of
`JitWpX64`:
1. Architecture-isolation guard (`0` AArch64 imports).
2. Live host-free `Amd64.Native.stepB` execution on `progCopyXor`, `progAll30Ops` (all 30
   opcodes `0..29`, including zero-byte erased `sfiCheckMem` / `sfiCheckDepth`), and
   `progReadZeroTail`, verifying Intel XED `decodeXed?`/`decodeToKraken`/`dirClean`, falsifiable
   dirty `0xAA` arena tail-zeroing, and full SysV AMD64 `RSP` + `RBX`/`RBP`/`R12..R15` canaries.
3. Quantitative Mode-V (`JitWpX64`) vs Mode-S (`JitX64`) code-size and dynamic `stepB`
   instruction-count comparison on `progCopyXor` and `progAll30Ops`.
4. Formal instantiations of `jitWpCompileMod_ok`, `jitWpCompileMod_spec_wp`,
   `jitWpX64_returns_eq_evalFuelFree`, `jitWpX64Interp_eq_evalFuelFree`, `jitWpX64Cert`, and
   `#assert_std3` guards.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LkM2eJitWpX64Test

open Kraken.X64
open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64

/-! ## 1. Architecture-Isolation Guard (`0` `Arm64` / `Kraken.AArch64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let armMods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !armMods.isEmpty then
    throwError "LkM2eJitWpX64Test leaked Arm64 imports: {armMods.toList}"

/-! ## 2. Test Fixtures (All 30 Opcodes `0..29`) -/

private def progAll30Ops : FlatMod0 :=
  { outLen := 24
    maxDepth := 3
    fns :=
      [ { numArgs := 6
          numRegs := 29
          code :=
            [ mkLoad opLoad32 6 0
            , mkStore opStore32 4 6
            , mkLoad opLoad8 26 4
            , mkConstLo 7 0xFFFFFFF0
            , mkConstHi 7 0xFFFFFFFF
            , mkConstLo 8 2
            , mkBin opAshr 9 7 8
            , mkBin opLshr 10 7 8
            , mkBin opCslt 11 7 8
            , mkBin opCult 12 7 8
            , mkBin opCeq 13 11 12
            , mkConstLo 14 0
            , mkBin opUdiv 15 6 14
            , mkBin opUmod 16 6 14
            , mkBin opUdiv 17 6 8
            , mkBin opUmod 18 6 8
            , mkBin opSub 19 17 15
            , mkBin opMul 20 19 8
            , mkBin opBand 21 20 6
            , mkBin opBor 22 21 11
            , mkBin opBxor 23 22 11
            , mkBin opShl 24 11 8
            , mkMov 25 23
            , mkSfiCheckMem 2 8
            , mkStore opStore64 2 9
            , mkLoad opLoad64 27 2
            , mkStore opStore8 4 26
            , mkJnz 12 29
            , mkJnz 11 30
            , mkTrap
            , mkJmp 32
            , mkTrap
            , mkSfiCheckDepth
            , mkCall 28 24 2 1
            , mkConstLo 14 8
            , mkBin opAdd 15 2 14
            , mkStore opStore64 15 10
            , mkBin opAdd 15 15 14
            , mkStore opStore64 15 28
            , mkBin opAdd 28 28 26
            , mkBin opAdd 28 28 11
            , mkBin opAdd 28 28 16
            , mkBin opAdd 28 28 18
            , mkBin opAdd 28 28 13
            , mkRet 28 ] }
      , { numArgs := 2
          numRegs := 3
          code := [mkBin opAdd 2 0 1, mkRet 2] } ] }

private def all30InBs : List UInt8 := [0x78, 0x56, 0x34, 0x12, 0, 0, 0, 0]
private def all30InBuf : Nat := JitCommon.encodeBytesU8 all30InBs
private def all30ExpectedRc : Nat := 0x2468AD6D
private def all30ExpectedOut : Nat :=
  encodeBytesNat
    [ 0xFC, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF
    , 0xFC, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x3F
    , 0x7C, 0x56, 0x34, 0x12, 0x00, 0x00, 0x00, 0x00 ]
private def sampleInBs : List UInt8 := [0x10, 0x20, 0x30, 0x40]

/-- Falsifiable dirty-arena tail-zeroing test: loads an 8-byte word from `out` (`r2`) and an
8-byte word from `scr` (`r4`), ORs them together, and returns the result without writing to
`out` or `scr` first. Under `dirtyFill := 0xAA`, deleting the entry stub's tail-zeroing loop
immediately yields `rc = 0xAAAAAAAAAAAAAAAA ≠ 0` and non-zero `out`/`scr` bytes. -/
private def progReadZeroTail : FlatMod0 :=
  { outLen := 8
    maxDepth := 1
    fns :=
      [ { numArgs := 6
          numRegs := 9
          code :=
            [ mkLoad opLoad64 6 2
            , mkLoad opLoad64 7 4
            , mkBin opBor 8 6 7
            , mkRet 8 ] } ] }

private def zeroTailExpectedOut : Nat := encodeBytesNat (List.replicate 8 0)

/-! ## 3. Direct Computable x86-64 `stepB` Execution & Mode-V vs Mode-S Benchmark -/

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

meta def runStepBLoop (img : CodeImage) (baseAddr ra : Int64) (seed : UInt64) (steps : Nat) :
    Nat → MachineState → Except String (Nat × MachineState)
  | 0, st => .error s!"stepB out of fuel at pc={st.pc}"
  | n + 1, st =>
    if st.pc == ra then .ok (steps, st)
    else do
      let st' ← (stepB img baseAddr st .done).run seed
      runStepBLoop img baseAddr ra seed (steps + 1) n st'

/-- Execute Mode-V (`JitWpX64`) bytes via host-free `stepB`, verifying XED decode + `dirClean`,
dirty `0xAA` tail-zeroing, and full SysV AMD64 callee-saved canaries (`RBX, RBP, R12..R15, RSP`).
Returns `(bytes, steps, rc, out, arenaBs)`. -/
meta def execWpStepB (m : FlatMod0) (inBs : List UInt8) (scrLen : Nat)
    (dirtyFill : UInt8 := 0xAA) (maxSteps : Nat := 10000) :
    Except String (Nat × Nat × Nat × Nat × List UInt8) := do
  let img ← jitWpCompileMod m
  if img.text.size != wpTotalX64Bytes m then
    throw s!"image size {img.text.size} != wpTotalX64Bytes {wpTotalX64Bytes m}"
  checkAllX64Instrs img.text img.text.size 0
  let baseAddr : Int64 := Int64.ofNat 0x10000000
  let ra : Int64 := Int64.ofNat 0x20000000
  let sp0 : BitVec 64 := BitVec.ofNat 64 0x30000008
  let inPtr : BitVec 64 := BitVec.ofNat 64 0x40000000
  let arenaBase : BitVec 64 := BitVec.ofNat 64 0x50000000
  let frameBase : BitVec 64 := BitVec.ofNat 64 0x60000000
  let arenaLen := inBs.length + m.outLen + scrLen
  let frameBytes := jitWpFrameBufBytes m.maxDepth
  let stkBound := wpStackBound m.maxDepth
  let dmem0 : Mem 64 := ∅
  let dmem1 := writeMemBytes dmem0 (sp0 - BitVec.ofNat 64 stkBound) (List.replicate stkBound 0)
  let dmem2 := writeMemBytes dmem1 sp0 (Int.toBytes 8 ra.toBitVec.toInt)
  let dmem3 := writeMemBytes dmem2 inPtr inBs
  let dmem4 := writeMemBytes dmem3 arenaBase (List.replicate arenaLen dirtyFill)
  let dmem5 := writeMemBytes dmem4 frameBase (List.replicate frameBytes 0)
  let regs0 : Reg64s :=
    { rdi := UInt64.ofBitVec inPtr
      rsi := UInt64.ofNat inBs.length
      rdx := UInt64.ofBitVec arenaBase
      rcx := UInt64.ofNat arenaLen
      r8 := UInt64.ofBitVec frameBase
      rbx := 0x1111111111111111
      rbp := 0x2222222222222222
      r12 := 0x1212121212121212
      r13 := 0x1313131313131313
      r14 := 0x1414141414141414
      r15 := 0x1515151515151515
      rsp := UInt64.ofBitVec sp0 }
  let st0 : MachineState := ⟨{ regs := regs0, dmem := dmem5 }, baseAddr⟩
  let (steps, stEnd) ← runStepBLoop img baseAddr ra 0x9e3779b97f4a7c15 0 maxSteps st0
  if stEnd.data.regs.get64 .rsp != sp0 + 8#64 then
    throw s!"RSP not restored! got {stEnd.data.regs.get64 .rsp}, expected {sp0 + 8#64}"
  for r in [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15] do
    if stEnd.data.regs.get64 r != regs0.get64 r then
      throw s!"callee-saved register {repr r} clobbered!"
  let arenaBs ← match stEnd.data.dmem.loadBytes arenaBase arenaLen with
    | some bs => pure bs | none => throw "failed to read arena"
  pure (img.text.size, steps, (stEnd.data.regs.get64 .rax).toNat,
    JitCommon.encodeBytesU8 ((arenaBs.drop inBs.length).take m.outLen), arenaBs)

/-- Execute Mode-S (`JitX64`, post-`C-ACCEL-5b` with runtime fuel in `R9` and dirty `0xAA`
arena tail-zeroing) via `stepB` for apples-to-apples Mode-V vs Mode-S benchmarking. -/
meta def execModeSStepB (p : FlatMod0) (inBs : List UInt8) (scrLen : Nat)
    (fuel : Nat := 2000) (dirtyFill : UInt8 := 0xAA) : Except String (Nat × Nat) := do
  let m := sfiWrap p
  let img ← JitX64.jitCompileMod p
  let baseAddr : Int64 := Int64.ofNat 0x10000000
  let ra : Int64 := Int64.ofNat 0x20000000
  let sp0 : BitVec 64 := BitVec.ofNat 64 0x30000008
  let inPtr : BitVec 64 := BitVec.ofNat 64 0x40000000
  let arenaBase : BitVec 64 := BitVec.ofNat 64 0x50000000
  let frameBase : BitVec 64 := BitVec.ofNat 64 0x60000000
  let arenaLen := inBs.length + m.outLen + scrLen
  let stkBound := JitX64.jitStackBound m.maxDepth
  let dmem0 := writeMemBytes ∅ (sp0 - BitVec.ofNat 64 stkBound) (List.replicate stkBound 0)
  let dmem1 := writeMemBytes dmem0 sp0 (Int.toBytes 8 ra.toBitVec.toInt)
  let dmem2 := writeMemBytes dmem1 inPtr inBs
  let dmem3 := writeMemBytes dmem2 arenaBase (List.replicate arenaLen dirtyFill)
  let dmem4 := writeMemBytes dmem3 frameBase (List.replicate (JitX64.jitFrameBufBytes m.maxDepth) 0)
  let regs0 : Reg64s :=
    { rdi := UInt64.ofBitVec inPtr
      rsi := UInt64.ofNat inBs.length
      rdx := UInt64.ofBitVec arenaBase
      rcx := UInt64.ofNat arenaLen
      r8 := UInt64.ofBitVec frameBase
      r9 := UInt64.ofNat fuel
      rsp := UInt64.ofBitVec sp0 }
  let (steps, _) ← runStepBLoop img baseAddr ra 0x9e3779b97f4a7c15 0 10000
    ⟨{ regs := regs0, dmem := dmem4 }, baseAddr⟩
  pure (img.text.size, steps)

#eval show Lean.CoreM Unit from do
  -- Confirm `progAll30Ops` literally exercises every single opcode `0..29`!
  let ops := (progAll30Ops.fns.flatMap (·.code)).map (·.op)
  for op in List.range 30 do
    if !ops.contains op then
      throwError "progAll30Ops missing opcode {op}!"
  match execWpStepB progCopyXor sampleInBs 8, execModeSStepB progCopyXor sampleInBs 8 with
  | .ok (wpBytes, wpSteps, rc, out, arenaBs), .ok (sfiBytes, sfiSteps) =>
    if rc != 4 || out != sampleOutBuf then
      throwError "progCopyXor mismatch: rc={rc} out={out} expected=(4, {sampleOutBuf})"
    if arenaBs.take sampleInBs.length != sampleInBs then
      throwError "progCopyXor arena input prefix corrupted"
    IO.println (s!"[JitWpX64] progCopyXor: Mode-V={wpBytes}B ({wpSteps} steps) " ++
      s!"vs Mode-S={sfiBytes}B ({sfiSteps} steps)")
    if !(wpBytes < sfiBytes && wpSteps < sfiSteps) then
      throwError (m!"Mode-V did not beat Mode-S on progCopyXor: " ++
        m!"({wpBytes}B, {wpSteps}) vs ({sfiBytes}B, {sfiSteps})")
  | .error e, _ => throwError "Mode-V progCopyXor failed: {e}"
  | _, .error e => throwError "Mode-S progCopyXor failed: {e}"
  match execWpStepB progAll30Ops all30InBs 16, execModeSStepB progAll30Ops all30InBs 16 with
  | .ok (wpBytes, wpSteps, rc, out, arenaBs), .ok (sfiBytes, sfiSteps) =>
    if rc != all30ExpectedRc || out != all30ExpectedOut then
      throwError "progAll30Ops mismatch: rc={rc} out={out}"
    let unwrittenScr := arenaBs.drop (all30InBs.length + progAll30Ops.outLen + 4)
    if unwrittenScr != List.replicate 12 0 then
      throwError "progAll30Ops unwritten scratch bytes not zeroed: {unwrittenScr}"
    IO.println (s!"[JitWpX64] progAll30Ops: Mode-V={wpBytes}B ({wpSteps} steps) " ++
      s!"vs Mode-S={sfiBytes}B ({sfiSteps} steps)")
    if !(wpBytes < sfiBytes && wpSteps < sfiSteps) then
      throwError (m!"Mode-V did not beat Mode-S on progAll30Ops: " ++
        m!"({wpBytes}B, {wpSteps}) vs ({sfiBytes}B, {sfiSteps})")
  | .error e, _ => throwError "Mode-V progAll30Ops failed: {e}"
  | _, .error e => throwError "Mode-S progAll30Ops failed: {e}"
  -- Falsifiable dirty-arena (`0xAA`) tail-zeroing check: reads unwritten `out` and `scr`.
  match execWpStepB progReadZeroTail sampleInBs 16 (dirtyFill := 0xAA) with
  | .ok (wpBytes, wpSteps, rc, out, arenaBs) =>
    if rc != 0 || out != zeroTailExpectedOut then
      throwError (m!"progReadZeroTail dirty-arena tail-zeroing failed: " ++
        m!"rc={rc} out={out} expected=(0, {zeroTailExpectedOut})")
    if arenaBs.take sampleInBs.length != sampleInBs then
      throwError "progReadZeroTail arena input prefix mismatch"
    let tailBs := arenaBs.drop sampleInBs.length
    if tailBs != List.replicate (progReadZeroTail.outLen + 16) 0 then
      throwError "progReadZeroTail unwritten out/scr bytes not all zero: {tailBs}"
    IO.println (s!"[JitWpX64] progReadZeroTail (dirtyFill=0xAA): Mode-V={wpBytes}B " ++
      s!"({wpSteps} steps), rc=0, {tailBs.length} unwritten out/scr bytes zeroed")
  | .error e => throwError "Mode-V progReadZeroTail failed: {e}"

/-! ## 4. Formal Kernel Instantiations & `#assert_std3` Axiom Guards -/

private theorem test_copyXor_runSafe :
    runSafeLqb0 (encodeMod0 progCopyXor) sampleInBuf 8 (2 ^ 6) = .ok (4, sampleOutBuf) := rfl

private theorem test_copyXor_safe : CallSafe (encodeMod0 progCopyXor) sampleInBuf 8 :=
  (runSafeLqb0_complete test_copyXor_runSafe).toSafe

private theorem test_copyXor_dom : JitWpX64Dom (encodeMod0 progCopyXor) sampleInBuf 8 :=
  ⟨progCopyXor, rfl, show wpTotalX64Bytes progCopyXor < wpMaxBytes by decide⟩

private theorem test_copyXor_compile_ok :
    ∃ img, jitWpCompileMod progCopyXor = .ok img ∧ WpCodeOk progCopyXor img :=
  jitWpCompileMod_ok (by decide) (by decide)

private theorem test_copyXor_wp_interp :
    jitWpX64Interp.run (encodeMod0 progCopyXor) sampleInBuf 8 test_copyXor_safe test_copyXor_dom =
      (4, sampleOutBuf) := by
  rw [← jitWpX64Interp_eq_evalFuelFree]
  exact evalFuelFree_eq_of_runSafe test_copyXor_runSafe _

private theorem test_copyXor_returns_eq_evalFuelFree {img : CodeImage} {obs : NativeObs}
    (hcomp : jitWpCompileMod progCopyXor = .ok img)
    (hret : img.Returns byteSem jitWpEntrySym
      (jitWpAbi sampleInBs.length progCopyXor.outLen 8 progCopyXor.maxDepth)
      #[sampleInBs] obs) :
    decodeJitWpOk sampleInBs.length progCopyXor.outLen obs =
      evalFuelFree (encodeMod0 progCopyXor) (JitCommon.encodeBytesU8 sampleInBs) 8
        ((callSafe_iff_exists_pow2_ok _ _ _).mp test_copyXor_safe) :=
  jitWpX64_returns_eq_evalFuelFree rfl hcomp test_copyXor_safe hret

private theorem test_all30_decode :
    decodeMod0 (encodeMod0 progAll30Ops) = some progAll30Ops := rfl

set_option maxRecDepth 4096 in
private theorem test_all30_runSafeMod0 :
    runSafeMod0 progAll30Ops all30InBuf 16 (2 ^ 6) =
      .ok (all30ExpectedRc, all30ExpectedOut) := rfl

private theorem test_all30_runSafe :
    runSafeLqb0 (encodeMod0 progAll30Ops) all30InBuf 16 (2 ^ 6) =
      .ok (all30ExpectedRc, all30ExpectedOut) := by
  unfold runSafeLqb0; rw [test_all30_decode]; exact test_all30_runSafeMod0

private theorem test_all30_safe : CallSafe (encodeMod0 progAll30Ops) all30InBuf 16 :=
  (runSafeLqb0_complete test_all30_runSafe).toSafe

private theorem test_all30_dom : JitWpX64Dom (encodeMod0 progAll30Ops) all30InBuf 16 :=
  ⟨progAll30Ops, test_all30_decode, show wpTotalX64Bytes progAll30Ops < wpMaxBytes by decide⟩

private theorem test_all30_compile_ok :
    ∃ img, jitWpCompileMod progAll30Ops = .ok img ∧ WpCodeOk progAll30Ops img :=
  jitWpCompileMod_ok (by decide) (by decide)

private theorem test_all30_wp_interp :
    jitWpX64Interp.run (encodeMod0 progAll30Ops) all30InBuf 16 test_all30_safe test_all30_dom =
      (all30ExpectedRc, all30ExpectedOut) := by
  rw [← jitWpX64Interp_eq_evalFuelFree]
  exact evalFuelFree_eq_of_runSafe test_all30_runSafe _

private theorem test_readZeroTail_runSafe :
    runSafeLqb0 (encodeMod0 progReadZeroTail) sampleInBuf 16 (2 ^ 4) =
      .ok (0, zeroTailExpectedOut) := rfl

private theorem test_readZeroTail_safe : CallSafe (encodeMod0 progReadZeroTail) sampleInBuf 16 :=
  (runSafeLqb0_complete test_readZeroTail_runSafe).toSafe

private theorem test_readZeroTail_dom :
    JitWpX64Dom (encodeMod0 progReadZeroTail) sampleInBuf 16 :=
  ⟨progReadZeroTail, rfl, show wpTotalX64Bytes progReadZeroTail < wpMaxBytes by decide⟩

private theorem test_readZeroTail_compile_ok :
    ∃ img, jitWpCompileMod progReadZeroTail = .ok img ∧ WpCodeOk progReadZeroTail img :=
  jitWpCompileMod_ok (by decide) (by decide)

private theorem test_readZeroTail_wp_interp :
    jitWpX64Interp.run (encodeMod0 progReadZeroTail) sampleInBuf 16
      test_readZeroTail_safe test_readZeroTail_dom = (0, zeroTailExpectedOut) := by
  rw [← jitWpX64Interp_eq_evalFuelFree]
  exact evalFuelFree_eq_of_runSafe test_readZeroTail_runSafe _

private theorem lkM2eJitWpX64Test_std3_bundle : True := by
  let _ := @test_copyXor_safe
  let _ := @test_copyXor_dom
  let _ := @test_copyXor_compile_ok
  let _ := @test_copyXor_wp_interp
  let _ := @test_copyXor_returns_eq_evalFuelFree
  let _ := @test_all30_safe
  let _ := @test_all30_dom
  let _ := @test_all30_compile_ok
  let _ := @test_all30_wp_interp
  let _ := @test_readZeroTail_safe
  let _ := @test_readZeroTail_dom
  let _ := @test_readZeroTail_compile_ok
  let _ := @test_readZeroTail_wp_interp
  let _ := @jitWpX64Backend
  let _ := @jitWpX64Interp
  let _ := @jitWpX64Cert
  trivial

#assert_std3 lkM2eJitWpX64Test_std3_bundle

end LeanQbeTest.T.LkM2eJitWpX64Test
