/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.Accel.Lqb0
import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec
import LeanQbe.T.Examples.LeanKernel.Accel.SfiWrap
import LeanQbe.T.Examples.LeanKernel.Accel.Proofs
import LeanQbe.T.Examples.LeanKernel.Accel.Cert
import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.Lower
import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.Spec
import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.Cert
import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0Spec
import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0Bridge
import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0X64Real
import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0Cert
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
meta import LeanQbe.T.Examples.LeanKernel.Accel.SfiWrap
meta import LeanQbe.T.Examples.LeanKernel.Accel.Cert
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.Lower
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.Spec
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.Cert
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0Spec
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0Bridge
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0X64Real
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0Cert
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Arch-Isolated SysV x86-64 Test Suite for `JitX64.EmitC0` (`LkM2dJitX64EmitC0X64Test`)

Single-architecture x86-64 leaf test (`0` Arm64 / AArch64 / JitA64 / Vll imports, `<= std3`):
1. Symbolic `Lqb0.lqb0Magic` (`0x4142514C`, `"LQBA"`) wire-header and fail-closed `trapMod0` checks.
2. Dual `Amd64.Native.stepB` execution: runs the realized SysV x86-64 C0 emitter `emitC0X64Img`
   (`jit_x64_emit_lqb0`) on encoded `LQB0` wire bytes, checks XED + `dirClean`, verifies
   byte-for-byte equality with `JitX64.jitCompileLqb0`, and executes the C0-emitted x86-64 machine
   code under `stepB` on `progCopyXor`, 30-opcode `progAll30Ops`, SFI-trapping programs,
   `progMalformed` (`headerOk = false`), bad magic / truncated bytes (`decodeMod0 = none`),
   and small-buffer / zero-work status returns.
3. Kernel instantiations of `emitC0X64_compiled_jit_spec_fuel`,
   `emitC0X64_compiled_jit_returns_ok_eq_evalFuelFree`, `emitC0X64_decode_none_trapMod0`,
   `emitC0X64_header_false_trapMod0`, and `emitC0X64_exists_returns` guarded with `#assert_std3`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LkM2dJitX64EmitC0X64Test

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.Accel.JitX64
open LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0

/-! ## 0. Architecture-Isolation Firewall Guard (`0` Arm64 Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  LeanQbeTest.T.Common.AxiomAudit.checkNoForbiddenMods "LkM2dJitX64EmitC0X64Test"
    mods LeanQbeTest.T.Common.AxiomAudit.isForbiddenArmOrVllMod
  let a64Mods := mods.filter fun m =>
    (m.toString.splitOn "JitA64").length > 1
  if !a64Mods.isEmpty then
    throwError "LkM2dJitX64EmitC0X64Test leaked JitA64 imports: {a64Mods.toList}"

/-! ## 1. Wire-Byte Fixtures & All-30-Opcode Benchmark -/

private def sampleInBs : List UInt8 := [0x10, 0x20, 0x30, 0x40]

private def modWireBytes (m : FlatMod0) : List UInt8 :=
  LeanQbe.T.Native.decodeBytes (encodeMod0 m)

private def badMagicWireBytes : List UInt8 :=
  u64LeBytes (lqb0Magic + 1) 4 ++ [0x01, 0x00, 0x00, 0x00] ++ List.replicate 8 0

private def truncMagicWireBytes : List UInt8 :=
  (u64LeBytes lqb0Magic 4).take 3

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
            , mkJmp 32                       -- 30: op 23 (jumps over mkTrap)
            , mkTrap                         -- 31: op 29 (trap)
            , mkJnz 17 34                    -- 32: op 24 (jumps over mkTrap)
            , mkTrap                         -- 33: op 29
            , mkSfiCheckMem 0 1              -- 34: op 27
            , mkSfiCheckDepth                -- 35: op 28
            , mkCall 20 20 2 1               -- 36: op 25 (call fn1(r20, r21))
            , mkBin opAdd 20 20 17           -- 37: op 3
            , mkBin opAdd 20 20 18           -- 38: op 3
            , mkBin opAdd 20 20 19           -- 39: op 3
            , mkRet 20 ] }                   -- 40: op 26
      , { numArgs := 2
          numRegs := 3
          code := [mkBin opAdd 2 0 1, mkRet 2] } ] }

private def all30InBs : List UInt8 :=
  [0x78, 0x56, 0x34, 0x12, 0xEF, 0xBE, 0xAD, 0xDE]

private def all30InBuf : Nat := EmitC0.encodeBytesU8 all30InBs

private def all30ExpectedRc : Nat := 0x123456F3

private def all30ExpectedOut : Nat :=
  encodeBytesNat
    [ 0x78, 0x56, 0x34, 0x12, 0x00, 0x00, 0x00, 0x00
    , 0x78, 0x56, 0x34, 0x12, 0xEF, 0xBE, 0xAD, 0xDE ]

private def progOobStraddleLoad64 : FlatMod0 :=
  { outLen := 0
    maxDepth := 1
    fns :=
      [ { numArgs := 6
          numRegs := 8
          code := [mkConstLo 6 4, mkLoad opLoad64 7 6, mkRet 7] } ] }

private def progExplicitTrap : FlatMod0 :=
  { outLen := 0
    maxDepth := 1
    fns := [{ numArgs := 6, numRegs := 6, code := [mkTrap] }] }

/-! ## 2. Computable SysV x86-64 `stepB` Dual-Execution Harness (`#eval`) -/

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

/-- Execute the realized C0 emitter `emitC0X64Img` (`jit_x64_emit_lqb0`) directly via host-free
`Amd64.Native.stepB` with SysV callee-saved canary registers, returning `(rc, emittedBs)`. -/
meta def execEmitC0StepB (progBs : List UInt8) (outCap workWords : Nat)
    (maxSteps : Nat := 200000) : Except String (Nat × List UInt8) := do
  let off ← match emitC0X64Img.entry? "jit_x64_emit_lqb0" with
    | some o => pure o
    | none => throw "missing entry jit_x64_emit_lqb0 in emitC0X64Img"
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
  let dmem5 := writeMemBytes dmem4 workPtr (List.replicate (8 * workWords) 0)
  let regs0 : Reg64s :=
    { rdi := UInt64.ofBitVec modPtr
      rsi := UInt64.ofNat progBs.length
      rdx := UInt64.ofBitVec outPtr
      rcx := UInt64.ofNat outCap
      r8 := UInt64.ofBitVec workPtr
      r9 := UInt64.ofNat workWords
      rbx := 0x1111111111111111
      rbp := 0x2222222222222222
      r12 := 0x1212121212121212
      r13 := 0x1313131313131313
      r14 := 0x1414141414141414
      r15 := 0x1515151515151515
      rsp := UInt64.ofBitVec sp0 }
  let entryPc := Int64.ofNat (baseAddr.toUInt64.toNat + off)
  let st0 : MachineState := ⟨{ regs := regs0, dmem := dmem5 }, entryPc⟩
  let (_, stEnd) ← runStepBLoop emitC0X64Img baseAddr ra 0x9e3779b97f4a7c15 maxSteps st0
  if stEnd.data.regs.get64 .rsp != sp0 + 8#64 then
    throw s!"C0 emitter RSP not restored: {stEnd.data.regs.get64 .rsp}"
  for r in [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15] do
    if stEnd.data.regs.get64 r != regs0.get64 r then
      throw s!"C0 emitter clobbered callee-saved {repr r}"
  let rc := (stEnd.data.regs.get64 .rax).toNat
  if rc != 0 then
    pure (rc, [])
  else
    let lenBs ← match stEnd.data.dmem.loadBytes workPtr 8 with
      | some bs => pure bs
      | none => throw "failed to read work_ptr[0]"
    let outLen := EmitC0.decodeU64LE lenBs
    if outLen > outCap then
      throw s!"C0 emitter outLen={outLen} > outCap={outCap}"
    let codeBs ← match stEnd.data.dmem.loadBytes outPtr outLen with
      | some bs => pure bs
      | none => throw "failed to read emitted machine bytes"
    pure (rc, codeBs)

/-- Execute a `CodeImage` directly via host-free `Amd64.Native.stepB`, returning
`(status, rc, outBuf)`. -/
meta def execJitImgStepB (img : CodeImage) (m : FlatMod0) (inBs : List UInt8) (scrLen : Nat)
    (maxSteps : Nat := 10000) : Except String (Nat × Nat × Nat) := do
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
  let dmem4 := writeMemBytes dmem3 arenaBase (List.replicate arenaLen 0)
  let dmem5 := writeMemBytes dmem4 frameBase (List.replicate frameBytes 0)
  let regs0 : Reg64s :=
    { rdi := UInt64.ofBitVec inPtr
      rsi := UInt64.ofNat inBs.length
      rdx := UInt64.ofBitVec arenaBase
      rcx := UInt64.ofNat arenaLen
      r8 := UInt64.ofBitVec frameBase
      r9 := UInt64.ofNat m.outLen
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
    throw s!"JIT RSP not restored: {stEnd.data.regs.get64 .rsp}"
  for r in [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15] do
    if stEnd.data.regs.get64 r != regs0.get64 r then
      throw s!"JIT callee-saved {repr r} clobbered"
  let statusBs ← match stEnd.data.dmem.loadBytes frameBase 8 with
    | some bs => pure bs
    | none => throw "failed to read JIT status word"
  let arenaBs ← match stEnd.data.dmem.loadBytes arenaBase arenaLen with
    | some bs => pure bs
    | none => throw "failed to read JIT arena"
  pure (EmitC0.decodeU64LE statusBs, (stEnd.data.regs.get64 .rax).toNat,
    EmitC0.encodeBytesU8 ((arenaBs.drop inBs.length).take m.outLen))

meta def runC0AndVerifyJit (name : String) (progBs : List UInt8) (inBs : List UInt8)
    (scrLen : Nat) : Except String (Nat × Nat × Nat) := do
  let workWords := requiredEmitWorkWords progBs.length
  let outCap := 8192
  let (rc, codeBs) ← execEmitC0StepB progBs outCap workWords
  if rc != 0 then
    throw s!"{name}: C0 emitter returned non-zero status {rc}"
  let jitImg ← jitCompileLqb0 (EmitC0.encodeBytesU8 progBs)
  if codeBs != jitImg.text.data.toList then
    throw s!"{name}: C0 emitted bytes ({codeBs.length}B) != jitCompileLqb0 ({jitImg.text.size}B)"
  let tgt := targetModOfBytes progBs
  if codeBs != specLowerModBytes tgt then
    throw s!"{name}: C0 emitted bytes != specLowerModBytes"
  execJitImgStepB (emitC0CodeImage codeBs) tgt inBs scrLen

#eval show Lean.CoreM Unit from do
  -- 1. Confirm `progAll30Ops` exercises all 30 numeric opcodes `0..29` and wire magic matches
  --    `Lqb0.lqb0Magic` symbolically.
  let ops := (progAll30Ops.fns.flatMap (·.code)).map (·.op)
  for op in List.range 30 do
    if !ops.contains op then
      throwError "progAll30Ops missing opcode {op}"
  let copyBs := modWireBytes progCopyXor
  if EmitC0.decodeU64LE (copyBs.take 4) != lqb0Magic then
    throwError "progCopyXor wire header does not match lqb0Magic"
  -- 2. Positive C0 -> JIT x86-64 `stepB` runs (`progCopyXor` & 30-opcode `progAll30Ops`).
  match runC0AndVerifyJit "progCopyXor" copyBs sampleInBs 8 with
  | .error e => throwError "{e}"
  | .ok (st, rc, out) =>
    if st != 0 || rc != 4 || out != sampleOutBuf then
      throwError "progCopyXor mismatch: ({st}, {rc}, {out})"
  match runC0AndVerifyJit "progAll30Ops" (modWireBytes progAll30Ops) all30InBs 16 with
  | .error e => throwError "{e}"
  | .ok (st, rc, out) =>
    if st != 0 || rc != all30ExpectedRc || out != all30ExpectedOut then
      throwError "progAll30Ops mismatch: ({st}, {rc}, {out})"
  -- 3. Adversarial SFI & fail-closed wire/header cases.
  let traps : List (String × List UInt8 × List UInt8 × Nat) :=
    [ ("progOobLoad", modWireBytes progOobLoad, [1, 2], 0)
    , ("progWraparoundStore", modWireBytes progWraparoundStore, [1, 2], 8)
    , ("progInfiniteRec", modWireBytes progInfiniteRec, [], 0)
    , ("progOobStraddleLoad64", modWireBytes progOobStraddleLoad64, [1, 2, 3, 4, 5, 6, 7, 8], 0)
    , ("progExplicitTrap", modWireBytes progExplicitTrap, [], 0)
    , ("progMalformed", modWireBytes progMalformed, [], 0)
    , ("badMagicWireBytes", badMagicWireBytes, [], 0)
    , ("truncMagicWireBytes", truncMagicWireBytes, [], 0) ]
  for (nm, wbs, inBs, scrLen) in traps do
    match runC0AndVerifyJit nm wbs inBs scrLen with
    | .error e => throwError "{nm}: {e}"
    | .ok (st, rc, _) =>
      if st != 1 || rc != 0 then
        throwError "{nm} expected trap (1, 0), got ({st}, {rc})"
  -- 4. Status error checks: tiny outCap & zero workWords -> `emitC0StatusBufTooSmall` (2).
  match execEmitC0StepB copyBs 64 (requiredEmitWorkWords copyBs.length) with
  | .error e => throwError "small outCap check failed: {e}"
  | .ok (rc, _) =>
    if rc != 2 then throwError "expected status=2 for outCap=64, got {rc}"
  match execEmitC0StepB copyBs 8192 0 with
  | .error e => throwError "zero workWords check failed: {e}"
  | .ok (rc, _) =>
    if rc != 2 then throwError "expected status=2 for workWords=0, got {rc}"

/-! ## 3. Formal Kernel Instantiations & Single-Pass `#assert_std3` Audit -/

private theorem modWireBytes_enc {n len : Nat} (h : sizedBytesLen? n = some len) :
    EmitC0.encodeBytesU8 (LeanQbe.T.Native.decodeBytes n) = n :=
  encodeBytesU8_decodeBytes (sizedBytesLen?_iff_native.mp h).2.1

private theorem modWireBytes_len {n len : Nat} (h : sizedBytesLen? n = some len) :
    (LeanQbe.T.Native.decodeBytes n).length = len := by
  rw [LeanQbe.T.Native.decodeBytes_length]
  exact (sizedBytesLen?_iff_native.mp h).2.2

private theorem test_copyXor_enc :
    EmitC0.encodeBytesU8 (modWireBytes progCopyXor) = encodeMod0 progCopyXor :=
  modWireBytes_enc (len := 184) rfl

private theorem test_copyXor_len :
    (modWireBytes progCopyXor).length = 184 :=
  modWireBytes_len rfl

private theorem test_copyXor_dec :
    decodeMod0 (EmitC0.encodeBytesU8 (modWireBytes progCopyXor)) = some progCopyXor := by
  rw [test_copyXor_enc]
  rfl

private theorem test_copyXor_runSafe :
    runSafeMod0 progCopyXor (EmitC0.encodeBytesU8 sampleInBs) 8 (2 ^ 6) = .ok (4, sampleOutBuf) :=
  rfl

private theorem test_badMagic_dec_none :
    decodeMod0 (EmitC0.encodeBytesU8 badMagicWireBytes) = none := by
  have hm : (lqb0Magic + 1) % u32Mod ≠ lqb0Magic := by decide
  have h1 : readWord64 (EmitC0.encodeBytesU8 badMagicWireBytes) 0 % u32Mod =
      (lqb0Magic + 1) % u32Mod := rfl
  have hsz : sizedBytesLen? (EmitC0.encodeBytesU8 badMagicWireBytes) = some 16 :=
    sizedBytesLen?_encodeBytesNat (by decide)
  unfold decodeMod0
  rw [hsz]; dsimp only
  have hne : Nat.beq (readWord64 (EmitC0.encodeBytesU8 badMagicWireBytes) 0 % u32Mod)
      lqb0Magic = false := by
    rw [h1]; decide
  simp only [show Nat.beq (16 % 8) 0 = true from rfl, ↓reduceIte,
    show Nat.ble 2 (16 / 8) = true from rfl, hne, Bool.false_eq_true]

private theorem test_truncMagic_dec_none :
    decodeMod0 (EmitC0.encodeBytesU8 truncMagicWireBytes) = none := by
  have hsz : sizedBytesLen? (EmitC0.encodeBytesU8 truncMagicWireBytes) = some 3 :=
    sizedBytesLen?_encodeBytesNat (by decide)
  unfold decodeMod0
  rw [hsz]; simp

private theorem test_malformed_enc :
    EmitC0.encodeBytesU8 (modWireBytes progMalformed) = encodeMod0 progMalformed :=
  modWireBytes_enc (len := 16) rfl

private theorem test_malformed_len :
    (modWireBytes progMalformed).length = 16 :=
  modWireBytes_len rfl

private theorem test_malformed_dec :
    decodeMod0 (EmitC0.encodeBytesU8 (modWireBytes progMalformed)) = some progMalformed := by
  rw [test_malformed_enc]
  rfl

private theorem test_malformed_header_false :
    headerOk progMalformed = false := by decide

private theorem test_copyXor_emitC0X64_spec_fuel
    {outCap workWords : Nat} {obs : NativeObs}
    (hw1 : 1 ≤ workWords)
    (hdom : emitC0ExecDom outCap workWords #[modWireBytes progCopyXor] = true)
    (hr : emitC0X64Img.Returns Amd64.Native.byteSem "jit_x64_emit_lqb0"
      (emitC0ExecAbi outCap workWords) #[modWireBytes progCopyXor] obs)
    (hrc : obs.rc = emitC0StatusOk) :
    let jitImg := emitC0CodeImage (emitC0EmittedBytes obs)
    JitX64.jitCompileLqb0 (encodeMod0 progCopyXor) = .ok jitImg ∧
    jitImg.text.data.toList = specLowerModBytes (sfiWrap progCopyXor) ∧
    jitImg.Spec Amd64.Native.byteSem (JitX64.jitFuelDom progCopyXor 4 8 (2 ^ 7))
      JitX64.jitEntrySym
      (JitX64.jitAbi 4 (sfiWrap progCopyXor).outLen 8 (sfiWrap progCopyXor).maxDepth)
      (JitX64.jitFuelPost progCopyXor 8 (2 ^ 7)) := by
  have hmax : (modWireBytes progCopyXor).length < maxArenaLen := by
    rw [test_copyXor_len]; decide
  have ht := emitC0X64_compiled_jit_spec_fuel 4 8 (2 ^ 7) hw1 hdom hr hrc
    test_copyXor_dec hmax
  simpa [test_copyXor_enc] using ht

private theorem test_copyXor_emitC0X64_evalFuelFree
    {outCap workWords : Nat} {obs jitObs : NativeObs}
    (hw1 : 1 ≤ workWords)
    (hdomEmit : emitC0ExecDom outCap workWords #[modWireBytes progCopyXor] = true)
    (hrEmit : emitC0X64Img.Returns Amd64.Native.byteSem "jit_x64_emit_lqb0"
      (emitC0ExecAbi outCap workWords) #[modWireBytes progCopyXor] obs)
    (hrc : obs.rc = emitC0StatusOk)
    (hdomJit : JitX64.jitFuelDom progCopyXor sampleInBs.length 8 (2 * 2 ^ 6) #[sampleInBs] = true)
    (hrJit : (emitC0CodeImage (emitC0EmittedBytes obs)).Returns Amd64.Native.byteSem
      JitX64.jitEntrySym
      (JitX64.jitAbi sampleInBs.length (sfiWrap progCopyXor).outLen 8
        (sfiWrap progCopyXor).maxDepth)
      #[sampleInBs] jitObs) :
    JitX64.decodeJitOk sampleInBs.length (sfiWrap progCopyXor).outLen jitObs =
      some (4, sampleOutBuf) := by
  have hmax : (modWireBytes progCopyXor).length < maxArenaLen := by
    rw [test_copyXor_len]; decide
  have hrun : runSafeLqb0 (EmitC0.encodeBytesU8 (modWireBytes progCopyXor))
      (EmitC0.encodeBytesU8 sampleInBs) 8 (2 ^ 6) = .ok (4, sampleOutBuf) := by
    unfold runSafeLqb0
    rw [test_copyXor_dec]
    exact test_copyXor_runSafe
  have hsafe : ∃ e,
      (runSafeLqb0 (EmitC0.encodeBytesU8 (modWireBytes progCopyXor))
        (EmitC0.encodeBytesU8 sampleInBs) 8 (2 ^ e)).isOk :=
    ⟨6, by rw [hrun]; rfl⟩
  have h1 := emitC0X64_compiled_jit_returns_ok_eq_evalFuelFree hw1 hdomEmit hrEmit hrc
    test_copyXor_dec hmax test_copyXor_runSafe hdomJit hrJit hsafe
  rw [evalFuelFree_eq_of_runSafe (e := 6) hrun hsafe] at h1
  exact h1

private theorem test_badMagic_emitC0X64_trapMod0
    {outCap workWords : Nat} {obs : NativeObs}
    (hw1 : 1 ≤ workWords)
    (hdom : emitC0ExecDom outCap workWords #[badMagicWireBytes] = true)
    (hr : emitC0X64Img.Returns Amd64.Native.byteSem "jit_x64_emit_lqb0"
      (emitC0ExecAbi outCap workWords) #[badMagicWireBytes] obs)
    (hrc : obs.rc = emitC0StatusOk) :
    let jitImg := emitC0CodeImage (emitC0EmittedBytes obs)
    JitX64.jitCompileLqb0 (EmitC0.encodeBytesU8 badMagicWireBytes) = .ok jitImg ∧
    JitX64.jitCompileMod trapMod0 = .ok jitImg ∧
    jitImg.text.data.toList = specLowerModBytes trapMod0 := by
  obtain ⟨h1, h2, h3, -⟩ := emitC0X64_decode_none_trapMod0 0 0 1 hw1 hdom hr hrc
    test_badMagic_dec_none
  exact ⟨h1, h2, h3⟩

private theorem test_malformed_emitC0X64_trapMod0
    {outCap workWords : Nat} {obs : NativeObs}
    (hw1 : 1 ≤ workWords)
    (hdom : emitC0ExecDom outCap workWords #[modWireBytes progMalformed] = true)
    (hr : emitC0X64Img.Returns Amd64.Native.byteSem "jit_x64_emit_lqb0"
      (emitC0ExecAbi outCap workWords) #[modWireBytes progMalformed] obs)
    (hrc : obs.rc = emitC0StatusOk) :
    let jitImg := emitC0CodeImage (emitC0EmittedBytes obs)
    JitX64.jitCompileLqb0 (EmitC0.encodeBytesU8 (modWireBytes progMalformed)) = .ok jitImg ∧
    JitX64.jitCompileMod trapMod0 = .ok jitImg ∧
    jitImg.text.data.toList = specLowerModBytes trapMod0 := by
  have hmax : (modWireBytes progMalformed).length < maxArenaLen := by
    rw [test_malformed_len]; decide
  obtain ⟨h1, h2, h3, -⟩ := emitC0X64_header_false_trapMod0 0 0 1 hw1 hdom hr hrc
    test_malformed_dec hmax test_malformed_header_false
  exact ⟨h1, h2, h3⟩

private theorem test_copyXor_emitC0X64_exists_returns :
    ∃ obs : NativeObs,
      emitC0X64Img.Returns Amd64.Native.byteSem "jit_x64_emit_lqb0"
        (emitC0ExecAbi 8192 (requiredEmitWorkWords (modWireBytes progCopyXor).length))
        #[modWireBytes progCopyXor] obs ∧
      obs.outs.size = 2 ∧
      EmitC0Rel (modWireBytes progCopyXor) 8192
        (requiredEmitWorkWords (modWireBytes progCopyXor).length)
        obs.rc obs.outs[0]! obs.outs[1]! :=
  emitC0X64_exists_returns (by unfold requiredEmitWorkWords; omega)
    (by rw [test_copyXor_len]; decide)

private theorem test_std3_bundle : True :=
  let _ := @test_copyXor_emitC0X64_spec_fuel
  let _ := @test_copyXor_emitC0X64_evalFuelFree
  let _ := @test_badMagic_emitC0X64_trapMod0
  let _ := @test_malformed_emitC0X64_trapMod0
  let _ := @test_copyXor_emitC0X64_exists_returns
  True.intro

#assert_std3 test_std3_bundle

end LeanQbeTest.T.LkM2dJitX64EmitC0X64Test
