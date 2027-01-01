/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.Accel.Cert
import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.Cert
import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.Cert
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.Accel.Cert
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.Cert
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.Cert

/-!
# Mode-V Zero-SFI, Zero-Fuel AArch64 `Wp`-Driven JIT Test & Benchmark (`LkM2eJitWpA64Test`)

Arch-isolated (`0` `Amd64` / `Kraken.X64` imports, `<= std3`) end-to-end verification of
`JitWpA64`:
1. Architecture-isolation guard (`0` x86-64 imports).
2. Live host-free `Arm64.Native.stepB` execution on `progCopyXor`, `progAll30Ops` (all 30
   opcodes `0..29`, including zero-byte erased `sfiCheckMem` / `sfiCheckDepth`), and
   `progReadZeroTail`, verifying Arm XML `decodeWord`/`decodeToKraken`/`opClean`, falsifiable
   dirty `0xAA` arena tail-zeroing, and full AAPCS64 `SP` + `X19..X29` canary preservation.
3. Quantitative Mode-V (`JitWpA64`) vs Mode-S (`JitA64`) code-size and dynamic `stepB`
   instruction-count comparison on `progCopyXor` and `progAll30Ops`.
4. Formal instantiations of `jitWpCompileMod_ok`, `jitWpCompileMod_spec_wp`,
   `jitWpA64_returns_eq_evalFuelFree`, `jitWpA64Interp_eq_evalFuelFree`, `jitWpA64Cert`, and
   `#assert_std3` guards.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LkM2eJitWpA64Test

open Kraken.AArch64
open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64

/-! ## 1. Architecture-Isolation Guard (`0` `Amd64` / `Kraken.X64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let x64Mods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !x64Mods.isEmpty then
    throwError "LkM2eJitWpA64Test leaked x86-64 imports: {x64Mods.toList}"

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
private def all30InBuf : Nat := encodeBytesU8 all30InBs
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

/-! ## 3. Direct Computable AArch64 `stepB` Execution & Mode-V vs Mode-S Benchmark -/

meta def writeMemBytes (dmem : Mem 64) (base : BitVec 64) (bs : List UInt8) : Mem 64 :=
  (bs.zipIdx).foldl (fun m (b, i) => m.insert (base + BitVec.ofNat 64 i) b) dmem

meta def evalEffectsDet : Effects → Except String MachineState
  | .done st => .ok st
  | .require_read_access _ k => evalEffectsDet (k ())
  | .require_write_access _ k => evalEffectsDet (k ())
  | .require_exec_access _ k => evalEffectsDet (k ())
  | .unimplemented msg => .error s!"stepB unimplemented: {msg}"
  | .gp_unaligned addr w => .error s!"stepB gp_unaligned at {addr} w={w}"
  | .divide_error => .error "stepB divide_error"
  | .unaligned_sp sp => .error s!"stepB unaligned_sp {sp}"
  | .nonmem_load _ addr bits _ => .error s!"stepB nonmem_load at {addr} bits={bits}"
  | .nonmem_store _ addr _ _ => .error s!"stepB nonmem_store at {addr}"
  | _ => .error "stepB undefined"

meta def runStepBLoop (img : CodeImage) (baseAddr ra : Int64) (steps : Nat) :
    Nat → MachineState → Except String (Nat × MachineState)
  | 0, st => .error s!"stepB out of fuel at pc={st.pc}"
  | n + 1, st =>
    if st.pc == ra then .ok (steps, st)
    else do
      let st' ← evalEffectsDet (stepB img baseAddr st .done)
      runStepBLoop img baseAddr ra (steps + 1) n st'

/-- Execute Mode-V (`JitWpA64`) bytes via host-free `stepB`, returning
`(bytes, steps, rc, out, arenaBs)`. -/
meta def execWpStepB (m : FlatMod0) (inBs : List UInt8) (scrLen : Nat)
    (dirtyFill : UInt8 := 0xAA) (maxSteps : Nat := 10000) :
    Except String (Nat × Nat × Nat × Nat × List UInt8) := do
  let img ← jitWpCompileMod m
  let nWords := img.text.size / 4
  if img.text.size != 4 * nWords then
    throw s!"image size {img.text.size} not a multiple of 4"
  for k in List.range nWords do
    let w := readU32LE img.text (4 * k)
    match decodeWord w with
    | none => throw s!"decodeWord failed at word {k}"
    | some dec =>
      match decodeToKraken img.text (4 * k) dec with
      | none => throw s!"decodeToKraken failed at word {k}"
      | some ins =>
        if !opClean ins.operation then throw s!"opClean failed at word {k}"
  let baseAddr : Int64 := Int64.ofNat 0x10000000
  let ra : Int64 := Int64.ofNat 0x20000000
  let sp0 : BitVec 64 := BitVec.ofNat 64 0x30000000
  let inPtr : BitVec 64 := BitVec.ofNat 64 0x40000000
  let arenaBase : BitVec 64 := BitVec.ofNat 64 0x50000000
  let frameBase : BitVec 64 := BitVec.ofNat 64 0x60000000
  let arenaLen := inBs.length + m.outLen + scrLen
  let frameBytes := jitWpFrameBufBytes m.maxDepth
  let dmem0 : Mem 64 := ∅
  let dmem1 := writeMemBytes dmem0 (sp0 - BitVec.ofNat 64 wpStackBound)
    (List.replicate wpStackBound 0)
  let dmem2 := writeMemBytes dmem1 inPtr inBs
  let dmem3 := writeMemBytes dmem2 arenaBase (List.replicate arenaLen dirtyFill)
  let dmem4 := writeMemBytes dmem3 frameBase (List.replicate frameBytes 0)
  let regs0 : Reg64s :=
    { X0 := UInt64.ofBitVec inPtr, X1 := UInt64.ofNat inBs.length
      X2 := UInt64.ofBitVec arenaBase, X3 := UInt64.ofNat arenaLen
      X4 := UInt64.ofBitVec frameBase
      X19 := 0x1919191919191919, X20 := 0x2020202020202020
      X21 := 0x2121212121212121, X22 := 0x2222222222222222
      X23 := 0x2323232323232323, X24 := 0x2424242424242424
      X25 := 0x2525252525252525, X26 := 0x2626262626262626
      X27 := 0x2727272727272727, X28 := 0x2828282828282828
      X29 := 0x2929292929292929, X30 := ra.toUInt64, SP := UInt64.ofBitVec sp0 }
  let st0 : MachineState := ⟨{ regs := regs0, dmem := dmem4 }, baseAddr⟩
  let (steps, stEnd) ← runStepBLoop img baseAddr ra 0 maxSteps st0
  if stEnd.data.regs.SP != regs0.SP then throw "SP not restored!"
  for r in [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] do
    if stEnd.data.regs.getXReg r != regs0.getXReg r then
      throw s!"callee-saved register {repr r} clobbered!"
  let arenaBs ← match stEnd.data.dmem.loadBytes arenaBase arenaLen with
    | some bs => pure bs | none => throw "failed to read arena"
  pure (img.text.size, steps, stEnd.data.regs.X0.toNat,
    encodeBytesU8 ((arenaBs.drop inBs.length).take m.outLen), arenaBs)

/-- Execute Mode-S (`JitA64`) bytes via `stepB` solely to measure Mode-S vs Mode-V overhead. -/
meta def execModeSStepB (p : FlatMod0) (inBs : List UInt8) (scrLen : Nat) :
    Except String (Nat × Nat) := do
  let m := sfiWrap p
  let img ← JitA64.jitCompileMod p
  let baseAddr : Int64 := Int64.ofNat 0x10000000
  let ra : Int64 := Int64.ofNat 0x20000000
  let sp0 : BitVec 64 := BitVec.ofNat 64 0x30000000
  let inPtr : BitVec 64 := BitVec.ofNat 64 0x40000000
  let arenaBase : BitVec 64 := BitVec.ofNat 64 0x50000000
  let frameBase : BitVec 64 := BitVec.ofNat 64 0x60000000
  let arenaLen := inBs.length + m.outLen + scrLen
  let dmem0 := writeMemBytes ∅ (sp0 - BitVec.ofNat 64 JitA64.jitStackBound)
    (List.replicate JitA64.jitStackBound 0)
  let dmem1 := writeMemBytes dmem0 inPtr inBs
  let dmem2 := writeMemBytes dmem1 arenaBase (List.replicate arenaLen 0xAA)
  let dmem3 := writeMemBytes dmem2 frameBase
    (List.replicate (JitCommon.jitFrameBufBytes m.maxDepth) 0)
  let regs0 : Reg64s :=
    { X0 := UInt64.ofBitVec inPtr, X1 := UInt64.ofNat inBs.length
      X2 := UInt64.ofBitVec arenaBase, X3 := UInt64.ofNat arenaLen
      X4 := UInt64.ofBitVec frameBase, X5 := UInt64.ofNat 2000
      X30 := ra.toUInt64, SP := UInt64.ofBitVec sp0 }
  let (steps, _) ← runStepBLoop img baseAddr ra 0 10000 ⟨{ regs := regs0, dmem := dmem3 }, baseAddr⟩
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
    if !(wpBytes < sfiBytes && wpSteps < sfiSteps) then
      throwError (m!"Mode-V did not beat Mode-S on progCopyXor: " ++
        m!"({wpBytes}B, {wpSteps}) vs ({sfiBytes}B, {sfiSteps})")
    IO.println (s!"[JitWpA64] progCopyXor: Mode-V={wpBytes}B ({wpSteps} steps) " ++
      s!"vs Mode-S={sfiBytes}B ({sfiSteps} steps)")
  | .error e, _ => throwError "Mode-V progCopyXor failed: {e}"
  | _, .error e => throwError "Mode-S progCopyXor failed: {e}"
  match execWpStepB progAll30Ops all30InBs 16, execModeSStepB progAll30Ops all30InBs 16 with
  | .ok (wpBytes, wpSteps, rc, out, arenaBs), .ok (sfiBytes, sfiSteps) =>
    if rc != all30ExpectedRc || out != all30ExpectedOut then
      throwError "progAll30Ops mismatch: rc={rc} out={out}"
    let unwrittenScr := arenaBs.drop (all30InBs.length + progAll30Ops.outLen + 4)
    if unwrittenScr != List.replicate 12 0 then
      throwError "progAll30Ops unwritten scratch bytes not zeroed: {unwrittenScr}"
    if !(wpBytes < sfiBytes && wpSteps < sfiSteps) then
      throwError (m!"Mode-V did not beat Mode-S on progAll30Ops: " ++
        m!"({wpBytes}B, {wpSteps}) vs ({sfiBytes}B, {sfiSteps})")
    IO.println (s!"[JitWpA64] progAll30Ops: Mode-V={wpBytes}B ({wpSteps} steps) " ++
      s!"vs Mode-S={sfiBytes}B ({sfiSteps} steps)")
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
    IO.println (s!"[JitWpA64] progReadZeroTail (dirtyFill=0xAA): Mode-V={wpBytes}B " ++
      s!"({wpSteps} steps), rc=0, {tailBs.length} unwritten out/scr bytes zeroed")
  | .error e => throwError "Mode-V progReadZeroTail failed: {e}"

/-! ## 4. Formal Kernel Instantiations & `#assert_std3` Axiom Guards -/

private theorem test_copyXor_runSafe :
    runSafeLqb0 (encodeMod0 progCopyXor) sampleInBuf 8 (2 ^ 6) = .ok (4, sampleOutBuf) := rfl

private theorem test_copyXor_safe : CallSafe (encodeMod0 progCopyXor) sampleInBuf 8 :=
  (runSafeLqb0_complete test_copyXor_runSafe).toSafe

private theorem test_copyXor_dom : JitWpA64Dom (encodeMod0 progCopyXor) sampleInBuf 8 :=
  ⟨progCopyXor, rfl, show wpTotalArmInstrs progCopyXor < wpMaxInstrs by decide⟩

private theorem test_copyXor_compile_ok :
    ∃ img, jitWpCompileMod progCopyXor = .ok img ∧ WpCodeOk progCopyXor img :=
  jitWpCompileMod_ok (by decide) (by decide)

private theorem test_copyXor_wp_interp :
    jitWpA64Interp.run (encodeMod0 progCopyXor) sampleInBuf 8 test_copyXor_safe test_copyXor_dom =
      (4, sampleOutBuf) := by
  have heq := (jitWpA64Interp_eq_evalFuelFree (encodeMod0 progCopyXor) sampleInBuf 8
    test_copyXor_safe test_copyXor_dom).symm
  rw [heq]
  exact evalFuelFree_eq_of_runSafe test_copyXor_runSafe _

private theorem test_copyXor_returns_eq_evalFuelFree {img : CodeImage} {obs : NativeObs}
    (hcomp : jitWpCompileMod progCopyXor = .ok img)
    (hret : img.Returns byteSem jitWpEntrySym
      (jitWpAbi sampleInBs.length progCopyXor.outLen 8 progCopyXor.maxDepth)
      #[sampleInBs] obs) :
    decodeJitWpOk sampleInBs.length progCopyXor.outLen obs =
      evalFuelFree (encodeMod0 progCopyXor) (encodeBytesU8 sampleInBs) 8
        ((callSafe_iff_exists_pow2_ok _ _ _).mp test_copyXor_safe) :=
  jitWpA64_returns_eq_evalFuelFree rfl hcomp test_copyXor_safe hret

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

private theorem test_all30_dom : JitWpA64Dom (encodeMod0 progAll30Ops) all30InBuf 16 :=
  ⟨progAll30Ops, test_all30_decode,
    show wpTotalArmInstrs progAll30Ops < wpMaxInstrs by decide⟩

private theorem test_all30_compile_ok :
    ∃ img, jitWpCompileMod progAll30Ops = .ok img ∧ WpCodeOk progAll30Ops img :=
  jitWpCompileMod_ok (by decide) (by decide)

private theorem test_all30_wp_interp :
    jitWpA64Interp.run (encodeMod0 progAll30Ops) all30InBuf 16
      test_all30_safe test_all30_dom = (all30ExpectedRc, all30ExpectedOut) := by
  rw [← jitWpA64Interp_eq_evalFuelFree]
  exact evalFuelFree_eq_of_runSafe test_all30_runSafe _

private theorem test_readZeroTail_runSafe :
    runSafeLqb0 (encodeMod0 progReadZeroTail) sampleInBuf 16 (2 ^ 4) =
      .ok (0, zeroTailExpectedOut) := rfl

private theorem test_readZeroTail_safe : CallSafe (encodeMod0 progReadZeroTail) sampleInBuf 16 :=
  (runSafeLqb0_complete test_readZeroTail_runSafe).toSafe

private theorem test_readZeroTail_dom :
    JitWpA64Dom (encodeMod0 progReadZeroTail) sampleInBuf 16 :=
  ⟨progReadZeroTail, rfl, show wpTotalArmInstrs progReadZeroTail < wpMaxInstrs by decide⟩

private theorem test_readZeroTail_compile_ok :
    ∃ img, jitWpCompileMod progReadZeroTail = .ok img ∧ WpCodeOk progReadZeroTail img :=
  jitWpCompileMod_ok (by decide) (by decide)

private theorem test_readZeroTail_wp_interp :
    jitWpA64Interp.run (encodeMod0 progReadZeroTail) sampleInBuf 16
      test_readZeroTail_safe test_readZeroTail_dom = (0, zeroTailExpectedOut) := by
  rw [← jitWpA64Interp_eq_evalFuelFree]
  exact evalFuelFree_eq_of_runSafe test_readZeroTail_runSafe _

private theorem lkM2eJitWpA64Test_std3_bundle : True := by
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
  let _ := @jitWpA64Backend
  let _ := @jitWpA64Interp
  let _ := @jitWpA64Cert
  trivial

#assert_std3 lkM2eJitWpA64Test_std3_bundle

end LeanQbeTest.T.LkM2eJitWpA64Test
