/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.Accel.Lqb0
import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec
import LeanQbe.T.Examples.LeanKernel.Accel.Cert
import LeanQbe.T.Examples.LeanKernel.Accel.JitWp.Spec
import LeanQbe.T.Examples.LeanKernel.Accel.JitWp.Cert
import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.Lower
import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0Spec
import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0Bridge
import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0X64Real
import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0Cert
import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Amd64.Native.ByteSem
import LeanQbe.T.Amd64.Native.ByteSemInterp
import LeanQbe.T.Amd64.Native.Realize
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.Native.ByteSem
meta import LeanQbe.T.Amd64.Native.ByteSemInterp
meta import LeanQbe.T.Amd64.Native.ByteSemDecode
meta import LeanQbe.T.Amd64.Native.ByteSemInterpCore
meta import LeanQbe.T.Amd64.Native.AbiClean
meta import LeanQbe.T.Native.NatBytes
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.Accel.Lqb0
meta import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec
meta import LeanQbe.T.Examples.LeanKernel.Accel.Cert
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitWp.Spec
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitWp.Cert
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.Lower
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0Spec
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0Bridge
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0X64Real
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0Cert
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Arch-Isolated SysV x86-64 Test Suite for Mode-V `JitWpX64.EmitC0` (`LkM2fJitWpX64EmitC0X64Test`)

Single-architecture x86-64 leaf test (`0` Arm64 / AArch64 / JitA64 / JitWpA64 / Vll imports,
`<= std3`):
1. Architecture-isolation firewall guard (`0` Arm64 imports).
2. Dual parity verification (`FlatInterp` `runJitWpX64EmitQbe` + host-free realized SysV x86-64
   `Amd64.Native.stepB` on `jitWpX64EmitX64Img` == `JitWpX64.jitWpCompileMod`) across:
   - `progCopyXor`
   - 30-opcode `progAll30Ops` (all opcodes `0..29`, including zero-byte erased SFI checks & trap)
   - Dead-code OOB clamped `jmp`/`jnz`/`call` + bad opcode module
   - Status `2` (`OUT_TOO_SMALL`) with exact 1-retry `work[0] = totalBytes`
   - Status `3` (`WORK_TOO_SMALL`) with zeroed metadata
   - Status `4` (`INVALID_MOD`) on `progMalformed`, bad magic, and truncated wire bytes
3. Live SysV x86-64 `stepB` execution of the C0-emitted Mode-V images (dirty `0xAA` tail zeroing,
   XED + `dirClean`, full callee-saved canaries).
4. Kernel theorem instantiations (`jitWpX64EmitX64_meta`, `jitWpX64EmitX64_complete`,
   `jitWpX64EmitX64_exists_returns`, `runJitWpX64EmitQbe_sound`, `jitWpX64EmitCert`) guarded
   with `#assert_std3`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LkM2fJitWpX64EmitC0X64Test

open Kraken.X64
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64

/-! ## 0. Architecture-Isolation Firewall Guard (`0` Arm64 Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  LeanQbeTest.T.Common.AxiomAudit.checkNoForbiddenMods "LkM2fJitWpX64EmitC0X64Test"
    mods LeanQbeTest.T.Common.AxiomAudit.isForbiddenArmOrVllMod
  let a64Mods := mods.filter fun m =>
    (m.toString.splitOn "JitA64").length > 1 || (m.toString.splitOn "JitWpA64").length > 1
  if !a64Mods.isEmpty then
    throwError "LkM2fJitWpX64EmitC0X64Test leaked AArch64 JIT imports: {a64Mods.toList}"

/-! ## 1. Wire-Byte Fixtures & All-30-Opcode Benchmark -/

private def sampleInBs : List UInt8 := [0x10, 0x20, 0x30, 0x40]

private def modWireBytes (m : FlatMod0) : List UInt8 :=
  LeanQbe.T.Native.decodeBytes (encodeMod0 m)

private def badMagicWireBytes : List UInt8 :=
  wpU64LeBytes (lqb0Magic + 1) 4 ++ [0x01, 0x00, 0x00, 0x00] ++ List.replicate 8 0

private def truncMagicWireBytes : List UInt8 :=
  (wpU64LeBytes lqb0Magic 4).take 3

/-- All-30-opcode `LQB0` module exercising every numeric opcode `0..29` cleanly. -/
private def progAll30Ops : FlatMod0 :=
  { outLen := 16
    maxDepth := 3
    fns :=
      [ { numArgs := 6
          numRegs := 24
          code :=
            [ mkConstLo 6 0x5678             -- 0: op 0
            , mkConstHi 6 0x1234             -- 1: op 1
            , mkMov 7 6                      -- 2: op 2
            , mkConstLo 8 8                  -- 3: op 0
            , mkBin opAdd 9 7 8              -- 4: op 3
            , mkBin opSub 9 9 8              -- 5: op 4
            , mkConstLo 10 2                 -- 6: op 0
            , mkBin opMul 9 9 10             -- 7: op 5
            , mkBin opUdiv 9 9 10            -- 8: op 6
            , mkBin opUmod 11 9 8            -- 9: op 7
            , mkConstLo 12 0xFF              -- 10: op 0
            , mkBin opBand 13 9 12           -- 11: op 8
            , mkBin opBor 13 13 8            -- 12: op 9
            , mkBin opBxor 13 13 10          -- 13: op 10
            , mkBin opShl 13 13 10           -- 14: op 11
            , mkBin opLshr 13 13 10          -- 15: op 12
            , mkConstLo 14 0xFFFFFFFF        -- 16: op 0
            , mkConstHi 14 0xFFFFFFFF        -- 17: op 1
            , mkConstLo 15 1                 -- 18: op 0
            , mkBin opAshr 16 14 15          -- 19: op 13
            , mkBin opCeq 17 16 14           -- 20: op 14
            , mkBin opCult 18 15 14          -- 21: op 15
            , mkBin opCslt 19 14 15          -- 22: op 16
            , mkLoad opLoad8 20 0            -- 23: op 17
            , mkLoad opLoad32 21 0           -- 24: op 18
            , mkLoad opLoad64 22 0           -- 25: op 19
            , mkStore opStore8 4 20          -- 26: op 20
            , mkStore opStore32 2 21         -- 27: op 21
            , mkBin opAdd 23 2 8             -- 28: op 3
            , mkStore opStore64 23 22        -- 29: op 22
            , mkJmp 32                       -- 30: op 23
            , mkTrap                         -- 31: op 29 (0 bytes in Mode V)
            , mkJnz 17 34                    -- 32: op 24
            , mkTrap                         -- 33: op 29 (0 bytes in Mode V)
            , mkSfiCheckMem 0 1              -- 34: op 27 (0 bytes in Mode V)
            , mkSfiCheckDepth                -- 35: op 28 (0 bytes in Mode V)
            , mkCall 20 20 2 1               -- 36: op 25
            , mkBin opAdd 20 20 17           -- 37: op 3
            , mkBin opAdd 20 20 18           -- 38: op 3
            , mkBin opAdd 20 20 19           -- 39: op 3
            , mkRet 20 ] }                   -- 40: op 26
      , { numArgs := 2
          numRegs := 3
          code := [mkBin opAdd 2 0 1, mkRet 2] } ] }

private def all30InBs : List UInt8 :=
  [0x78, 0x56, 0x34, 0x12, 0xEF, 0xBE, 0xAD, 0xDE]

private def all30ExpectedRc : Nat := 0x123456F3

private def all30ExpectedOut : Nat :=
  encodeBytesNat
    [ 0x78, 0x56, 0x34, 0x12, 0x00, 0x00, 0x00, 0x00
    , 0x78, 0x56, 0x34, 0x12, 0xEF, 0xBE, 0xAD, 0xDE ]

/-- Dead-code target clamping & bad-opcode erasure stress fixture. -/
private def progDeadClamped : FlatMod0 :=
  { outLen := 4
    maxDepth := 2
    fns :=
      [ { numArgs := 6
          numRegs := 8
          code :=
            [ mkConstLo 6 42
            , mkRet 6
            , mkJmp 99
            , mkJnz 6 99
            , mkCall 7 6 1 99
            , { op := 35, dst := 0, src1 := 0, src2 := 0, imm := 0 } ] } ] }

/-! ## 2. Computable `FlatInterp` & SysV x86-64 `stepB` Dual-Execution Harness (`#eval`) -/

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
            .error s!"dirClean failed at byte offset {off}"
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

/-- Execute realized SysV x86-64 `jitWpX64EmitX64Img` (`jitwpx64_emit`) via host-free `stepB`
with callee-saved canaries, returning `(rc, meta_, emittedBs)`. -/
meta def execWpEmitC0StepB (progBs : List UInt8) (outCap workWords : Nat)
    (maxSteps : Nat := 200000) : Except String (Nat × JitEmitMeta × List UInt8) := do
  let off ← match jitWpX64EmitX64Img.entry? "jitwpx64_emit" with
    | some o => pure o
    | none => throw "missing entry jitwpx64_emit in jitWpX64EmitX64Img"
  let baseAddr : Int64 := Int64.ofNat 0x10000000
  let ra : Int64 := Int64.ofNat 0x20000000
  let sp0 : BitVec 64 := BitVec.ofNat 64 0x30000008
  let modPtr : BitVec 64 := BitVec.ofNat 64 0x40000000
  let outPtr : BitVec 64 := BitVec.ofNat 64 0x50000000
  let workPtr : BitVec 64 := BitVec.ofNat 64 0x60000000
  let stkBound : Nat := maxNativeStack
  let dmem0 : Mem 64 := ∅
  let dmem1 := writeMemBytes dmem0 (sp0 - BitVec.ofNat 64 stkBound) (List.replicate stkBound 0)
  let dmem2 := writeMemBytes dmem1 sp0 (Int.toBytes 8 ra.toBitVec.toInt)
  let dmem3 := writeMemBytes dmem2 modPtr progBs
  let dmem4 := writeMemBytes dmem3 outPtr (List.replicate outCap 0)
  let dmem5 := writeMemBytes dmem4 workPtr (List.replicate (8 * workWords) 0xAA)
  let regs0 : Reg64s :=
    { rdi := UInt64.ofBitVec modPtr
      rsi := UInt64.ofNat progBs.length
      rdx := UInt64.ofBitVec outPtr
      rcx := UInt64.ofNat outCap
      r8 := UInt64.ofBitVec workPtr
      r9 := UInt64.ofNat (8 * workWords)
      rbx := 0x1111111111111111
      rbp := 0x2222222222222222
      r12 := 0x1212121212121212
      r13 := 0x1313131313131313
      r14 := 0x1414141414141414
      r15 := 0x1515151515151515
      rsp := UInt64.ofBitVec sp0 }
  let entryPc := Int64.ofNat (baseAddr.toUInt64.toNat + off)
  let st0 : MachineState := ⟨{ regs := regs0, dmem := dmem5 }, entryPc⟩
  let (_, stEnd) ← runStepBLoop jitWpX64EmitX64Img baseAddr ra 0x9e3779b97f4a7c15 maxSteps st0
  if stEnd.data.regs.get64 .rsp != sp0 + 8#64 then
    throw s!"C0 emitter RSP not restored: {stEnd.data.regs.get64 .rsp}"
  for r in [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15] do
    if stEnd.data.regs.get64 r != regs0.get64 r then
      throw s!"C0 emitter clobbered callee-saved {repr r}"
  let rc := (stEnd.data.regs.get64 .rax).toNat
  let metaBs ← match stEnd.data.dmem.loadBytes workPtr 32 with
    | some bs => pure bs
    | none => throw "failed to read work_ptr[0..3]"
  let meta_ := decodeWpEmitMeta metaBs
  if rc != 0 then
    pure (rc, meta_, [])
  else
    if meta_.totalBytes > outCap then
      throw s!"C0 emitter totalBytes={meta_.totalBytes} > outCap={outCap}"
    let codeBs ← match stEnd.data.dmem.loadBytes outPtr meta_.totalBytes with
      | some bs => pure bs
      | none => throw "failed to read emitted machine bytes"
    pure (rc, meta_, codeBs)

/-- Execute a Mode-V zero-SFI `CodeImage` directly via host-free `Amd64.Native.stepB`
(5-register Mode-V ABI + dirty `0xAA` arena tail), returning `(rc, outBuf)`. -/
meta def execWpJitImgStepB (img : CodeImage) (m : FlatMod0) (inBs : List UInt8) (scrLen : Nat)
    (maxSteps : Nat := 10000) : Except String (Nat × Nat) := do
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
  let dmem4 := writeMemBytes dmem3 arenaBase (List.replicate arenaLen 0xAA)
  let dmem5 := writeMemBytes dmem4 frameBase (List.replicate frameBytes 0x55)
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
  let (_, stEnd) ← runStepBLoop img baseAddr ra 0x9e3779b97f4a7c15 maxSteps st0
  if stEnd.data.regs.get64 .rsp != sp0 + 8#64 then
    throw s!"Mode-V JIT RSP not restored: {stEnd.data.regs.get64 .rsp}"
  for r in [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15] do
    if stEnd.data.regs.get64 r != regs0.get64 r then
      throw s!"Mode-V JIT callee-saved {repr r} clobbered"
  let arenaBs ← match stEnd.data.dmem.loadBytes arenaBase arenaLen with
    | some bs => pure bs
    | none => throw "failed to read Mode-V JIT arena"
  pure ((stEnd.data.regs.get64 .rax).toNat,
    JitCommon.encodeBytesU8 ((arenaBs.drop inBs.length).take m.outLen))

/-- Verify exact 3-way parity (`FlatInterp` == realized x86-64 `stepB` == `jitWpCompileMod`)
and execute the emitted Mode-V machine code under `stepB`. -/
meta def runDualParityAndExec (name : String) (m : FlatMod0) (inBs : List UInt8)
    (scrLen : Nat) : Except String (Nat × Nat) := do
  let progBs := LeanQbe.T.Native.decodeBytes (encodeMod0 m)
  let ww := requiredWpWorkWords progBs.length
  let outCap := 8192
  let jitImg ← jitWpCompileMod m
  -- 1. Machine-free FlatInterp parity
  let flatObs ← match runJitWpX64EmitQbe progBs outCap ww 500000 with
    | .ok obs => pure obs
    | other => throw s!"{name}: FlatInterp failed: {repr other}"
  let flatMeta := decodeWpEmitMeta flatObs.outs[1]!
  let flatBs := flatObs.outs[0]!.take flatMeta.totalBytes
  if flatObs.rc.toNat != 0 then
    throw s!"{name}: FlatInterp returned status {flatObs.rc.toNat}"
  if flatMeta != ⟨jitImg.text.size, m.outLen, m.maxDepth, true⟩ then
    throw s!"{name}: FlatInterp meta mismatch: {repr flatMeta}"
  if flatBs != jitImg.text.toList then
    throw s!"{name}: FlatInterp bytes != jitWpCompileMod"
  -- 2. Realized SysV x86-64 byteSem (`stepB`) parity
  let (x64Rc, x64Meta, x64Bs) ← execWpEmitC0StepB progBs outCap ww
  if x64Rc != 0 then
    throw s!"{name}: x86-64 emitter returned status {x64Rc}"
  if x64Meta != flatMeta then
    throw s!"{name}: x86-64 meta {repr x64Meta} != FlatInterp {repr flatMeta}"
  if x64Bs != jitImg.text.toList then
    throw s!"{name}: x86-64 bytes ({x64Bs.length}B) != jitWpCompileMod ({jitImg.text.size}B)"
  -- 3. Execute C0-emitted Mode-V machine code under x86-64 stepB
  execWpJitImgStepB (jitWpX64EmitCodeImage x64Bs) m inBs scrLen

meta def checkDualStatus (name : String) (progBs : List UInt8) (outCap workWords : Nat)
    (expRc : Nat) (expMeta : JitEmitMeta) : Except String Unit := do
  let flatObs ← match runJitWpX64EmitQbe progBs outCap workWords 200000 with
    | .ok obs => pure obs
    | other => throw s!"{name}: FlatInterp failed: {repr other}"
  let flatMeta := decodeWpEmitMeta flatObs.outs[1]!
  if flatObs.rc.toNat != expRc || flatMeta != expMeta then
    throw s!"{name}: FlatInterp ({flatObs.rc.toNat}, {repr flatMeta}) != ({expRc}, {repr expMeta})"
  let (x64Rc, x64Meta, _) ← execWpEmitC0StepB progBs outCap workWords
  if x64Rc != expRc || x64Meta != expMeta then
    throw s!"{name}: x86-64 got ({x64Rc}, {repr x64Meta}), expected ({expRc}, {repr expMeta})"

#eval show Lean.CoreM Unit from do
  -- 1. Confirm `progAll30Ops` exercises all 30 numeric opcodes `0..29`
  let ops := (progAll30Ops.fns.flatMap (·.code)).map (·.op)
  for op in List.range 30 do
    if !ops.contains op then
      throwError "progAll30Ops missing opcode {op}"
  -- 2. Positive 3-way parity + live Mode-V exec (`progCopyXor`, `progAll30Ops`, `progDeadClamped`)
  match runDualParityAndExec "progCopyXor" progCopyXor sampleInBs 8 with
  | .error e => throwError "{e}"
  | .ok (rc, out) =>
    if rc != 4 || out != sampleOutBuf then
      throwError "progCopyXor mismatch: ({rc}, {out})"
  match runDualParityAndExec "progAll30Ops" progAll30Ops all30InBs 16 with
  | .error e => throwError "{e}"
  | .ok (rc, out) =>
    if rc != all30ExpectedRc || out != all30ExpectedOut then
      throwError "progAll30Ops mismatch: ({rc}, {out})"
  match runDualParityAndExec "progDeadClamped" progDeadClamped [] 0 with
  | .error e => throwError "{e}"
  | .ok (rc, _) =>
    if rc != 42 then throwError "progDeadClamped expected rc=42, got {rc}"
  -- 3. Status 2 (`OUT_TOO_SMALL`) with exact 1-retry totalBytes metadata
  let copyBs := modWireBytes progCopyXor
  let copySz := wpTotalX64Bytes progCopyXor
  match checkDualStatus "status2_outTooSmall" copyBs 64 (requiredWpWorkWords copyBs.length)
      emitStatusOutTooSmall ⟨copySz, progCopyXor.outLen, progCopyXor.maxDepth, true⟩ with
  | .error e => throwError "{e}"
  | .ok () => pure ()
  -- 4. Status 3 (`WORK_TOO_SMALL`) with zeroed metadata
  match checkDualStatus "status3_workTooSmall" copyBs 8192 4
      emitStatusWorkTooSmall ⟨0, 0, 0, false⟩ with
  | .error e => throwError "{e}"
  | .ok () => pure ()
  -- 5. Status 4 (`INVALID_MOD`) on malformed header, bad magic, and truncated wire bytes
  for (nm, wbs) in [("progMalformed", modWireBytes progMalformed),
                    ("badMagic", badMagicWireBytes),
                    ("truncMagic", truncMagicWireBytes)] do
    match checkDualStatus s!"status4_{nm}" wbs 8192 4
        emitStatusInvalidMod ⟨0, 0, 0, false⟩ with
    | .error e => throwError "{e}"
    | .ok () => pure ()

/-! ## 3. Formal Kernel Instantiations & Single-Pass `#assert_std3` Audit -/

private theorem modWireBytes_enc {n len : Nat} (h : sizedBytesLen? n = some len) :
    JitCommon.encodeBytesU8 (LeanQbe.T.Native.decodeBytes n) = n :=
  encodeBytesU8_decodeBytes (sizedBytesLen?_iff_native.mp h).2.1

private theorem modWireBytes_len {n len : Nat} (h : sizedBytesLen? n = some len) :
    (LeanQbe.T.Native.decodeBytes n).length = len := by
  rw [LeanQbe.T.Native.decodeBytes_length]
  exact (sizedBytesLen?_iff_native.mp h).2.2

private theorem test_copyXor_enc :
    JitCommon.encodeBytesU8 (modWireBytes progCopyXor) = encodeMod0 progCopyXor :=
  modWireBytes_enc (len := 184) rfl

private theorem test_copyXor_len :
    (modWireBytes progCopyXor).length = 184 :=
  modWireBytes_len rfl

private theorem test_copyXor_dec :
    decodeMod0 (JitCommon.encodeBytesU8 (modWireBytes progCopyXor)) = some progCopyXor := by
  rw [test_copyXor_enc]; rfl

private theorem test_copyXor_wp_x64_meta
    {outCap workWords : Nat} {obs : NativeObs}
    (hws : requiredWpWorkWords (modWireBytes progCopyXor).length ≤ workWords)
    (hfit : (modWireBytes progCopyXor).length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hret : jitWpX64EmitX64Img.Returns Amd64.Native.byteSem "jitwpx64_emit"
      (jitWpX64EmitAbi outCap workWords) #[modWireBytes progCopyXor] obs) :
    JitWpEmitMetaRel (modWireBytes progCopyXor) outCap obs.rc.toNat
      (decodeWpEmitMeta obs.outs[1]!) obs.outs[0]! := by
  generalize modWireBytes progCopyXor = p at hws hfit hret ⊢
  exact jitWpX64EmitX64_meta hws hfit hret

private theorem test_copyXor_wp_x64_complete
    {outCap workWords : Nat} {obs : NativeObs} {img : CodeImage}
    (hws : requiredWpWorkWords (modWireBytes progCopyXor).length ≤ workWords)
    (hfit : (modWireBytes progCopyXor).length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hret : jitWpX64EmitX64Img.Returns Amd64.Native.byteSem "jitwpx64_emit"
      (jitWpX64EmitAbi outCap workWords) #[modWireBytes progCopyXor] obs)
    (hc : jitWpCompileMod progCopyXor = .ok img)
    (hcap : img.text.size ≤ outCap) :
    obs.rc.toNat = emitStatusOk ∧
    decodeWpEmitMeta obs.outs[1]! =
      ⟨img.text.size, progCopyXor.outLen, progCopyXor.maxDepth, true⟩ ∧
    obs.outs[0]!.take img.text.size = img.text.toList :=
  jitWpX64EmitX64_complete hws hfit hret test_copyXor_dec hc hcap

private theorem test_copyXor_wp_x64_exists_returns :
    ∃ obs,
      jitWpX64EmitX64Img.Returns Amd64.Native.byteSem "jitwpx64_emit"
        (jitWpX64EmitAbi 8192 (requiredWpWorkWords (modWireBytes progCopyXor).length))
        #[modWireBytes progCopyXor] obs ∧
      (jitWpX64EmitProc 8192 (requiredWpWorkWords (modWireBytes progCopyXor).length)
        (Nat.le_max_left _ _)).Returns #[modWireBytes progCopyXor] obs ∧
      jitWpX64EmitPost 8192 (requiredWpWorkWords (modWireBytes progCopyXor).length)
        #[modWireBytes progCopyXor] obs :=
  jitWpX64EmitX64_exists_returns (Nat.le_max_left _ _)
    (by rw [test_copyXor_len]; decide)

private theorem test_copyXor_runSafe :
    runSafeLqb0 (JitCommon.encodeBytesU8 (modWireBytes progCopyXor))
      (JitCommon.encodeBytesU8 sampleInBs) 8 (2 ^ 6) = .ok (4, sampleOutBuf) := by
  rw [test_copyXor_enc]; rfl

private theorem test_copyXor_safe :
    CallSafe (JitCommon.encodeBytesU8 (modWireBytes progCopyXor))
      (JitCommon.encodeBytesU8 sampleInBs) 8 :=
  (runSafeLqb0_complete test_copyXor_runSafe).toSafe

private theorem test_copyXor_emitC0X64_wp_evalFuelFree
    {outCap workWords : Nat} {emitObs jitObs : NativeObs}
    (hws : requiredWpWorkWords (modWireBytes progCopyXor).length ≤ workWords)
    (hfit : (modWireBytes progCopyXor).length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hEmit : jitWpX64EmitX64Img.Returns Amd64.Native.byteSem "jitwpx64_emit"
      (jitWpX64EmitAbi outCap workWords) #[modWireBytes progCopyXor] emitObs)
    (hrc : emitObs.rc.toNat = emitStatusOk)
    (hJit : (jitWpX64EmitCodeImage (jitWpX64EmitEmittedBytes emitObs)).Returns
      Amd64.Native.byteSem jitWpEntrySym
      (jitWpAbi sampleInBs.length (decodeWpEmitMeta emitObs.outs[1]!).effOutLen 8
        (decodeWpEmitMeta emitObs.outs[1]!).effMaxDepth)
      #[sampleInBs] jitObs) :
    decodeJitWpOk sampleInBs.length (decodeWpEmitMeta emitObs.outs[1]!).effOutLen jitObs =
      (4, sampleOutBuf) := by
  have h1 := emitC0X64_wp_compiled_returns_eq_evalFuelFree hws hfit hEmit hrc test_copyXor_safe hJit
  rw [evalFuelFree_eq_of_runSafe (e := 6) test_copyXor_runSafe] at h1
  exact h1

/-- Closed hypothesis-free two-stage native-to-native SysV x86-64 witness on `progCopyXor`. -/
private theorem test_copyXor_emitC0X64_wp_two_stage_witness :
    ∃ emitObs jitObs : NativeObs,
      jitWpX64EmitX64Img.Returns Amd64.Native.byteSem "jitwpx64_emit"
        (jitWpX64EmitAbi 8192 (requiredWpWorkWords (modWireBytes progCopyXor).length))
        #[modWireBytes progCopyXor] emitObs ∧
      emitObs.rc.toNat = emitStatusOk ∧
      (jitWpX64EmitCodeImage (jitWpX64EmitEmittedBytes emitObs)).Returns
        Amd64.Native.byteSem jitWpEntrySym
        (jitWpAbi sampleInBs.length (decodeWpEmitMeta emitObs.outs[1]!).effOutLen 8
          (decodeWpEmitMeta emitObs.outs[1]!).effMaxDepth)
        #[sampleInBs] jitObs ∧
      decodeJitWpOk sampleInBs.length (decodeWpEmitMeta emitObs.outs[1]!).effOutLen jitObs =
        (4, sampleOutBuf) := by
  obtain ⟨emitObs, jitObs, hEmit, hrc, hJit, hEq⟩ :=
    emitC0X64_wp_two_stage_exists test_copyXor_dec test_copyXor_safe
      (by decide : wpTotalX64Bytes progCopyXor < wpMaxBytes)
      (by decide : wpTotalX64Bytes progCopyXor ≤ 8192)
      (Nat.le_refl _) (by rw [test_copyXor_len]; decide)
  rw [evalFuelFree_eq_of_runSafe (e := 6) test_copyXor_runSafe] at hEq
  exact ⟨emitObs, jitObs, hEmit, hrc, hJit, hEq⟩

private theorem test_std3_bundle : True :=
  let _ := @jitWpX64EmitCert
  let _ := @test_copyXor_wp_x64_meta
  let _ := @test_copyXor_wp_x64_complete
  let _ := @test_copyXor_wp_x64_exists_returns
  let _ := @test_copyXor_emitC0X64_wp_evalFuelFree
  let _ := @test_copyXor_emitC0X64_wp_two_stage_witness
  let _ := @runJitWpX64EmitQbe_sound
  True.intro

#assert_std3 test_std3_bundle

end LeanQbeTest.T.LkM2fJitWpX64EmitC0X64Test
