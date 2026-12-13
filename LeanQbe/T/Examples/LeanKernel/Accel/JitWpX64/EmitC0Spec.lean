/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Module
public import LeanQbe.T.Logic.SpecTable
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Examples.LeanKernel.Accel.Lqb0
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.JitCommon.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWp.Spec

/-!
# Pure Mathematical & Separation-Logic Specifications for Mode-V `EmitC0` (`JitWpX64.EmitC0Spec`)

Architecture-free (`0` `Amd64`/`Arm64`/`Kraken` imports, `0` proof tactics, `0` `EmitC0Program`
imports) specifications for all 17 functions of `jitWpX64Emit_module`:
1. Pure `List UInt8` byte codecs (`wpU64LeBytes`, `wpSpliceBytes`, `decodeWpEmitMeta`,
   `wpMetaOfWords`) and workspace sizing (`requiredWpWorkWords`).
2. Pure `List UInt8` Mode-V zero-SFI, zero-fuel byte-emission specification
   `wpSpecLowerModBytes : FlatMod0 → List UInt8` matching `JitWpX64.Lower.encodeJitInstrs
   (lowerWpMod m)` byte-for-byte (proved in `EmitC0Bridge`).
3. Per-function `Spec` contracts (`wpEmitLeSpec` .. `jitwpx64EmitSpec`), composed with the 3
   reused `CoreVM` wire-helper specs (`jitWpX64EmitSpecs`, `jitWpX64EmitEnv`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp

@[expose] public section

/-! ## 1. Layout Constants, Workspace Sizing, & Pure Byte Codecs -/

abbrev wpEntryStubBytesSpec : Nat := 137
abbrev wpMaxBytesSpec : Nat := 2 ^ 30

/-- Encode the low `w` little-endian bytes of `val : Nat`. -/
def wpU64LeBytes (val : Nat) : Nat → List UInt8
  | 0 => []
  | k + 1 => UInt8.ofNat (val % 256) :: wpU64LeBytes (val / 256) k

/-- Replace `bs.length` bytes starting at byte offset `pos` in `outBs`. -/
def wpSpliceBytes (outBs : List UInt8) (pos : Nat) (bs : List UInt8) : List UInt8 :=
  outBs.take pos ++ bs ++ outBs.drop (pos + bs.length)

/-- Strictly linear required `u64` workspace word count for `jitwpx64_emit` (`max 4 (modLen / 8)`):
holds `[0..numFns)` function offsets + `[numFns..numFns+totalInstrs)` instruction offsets
(`numFns + totalInstrs = totalWords - 2 < totalWords`), and at least `4` words for metadata. -/
def requiredWpWorkWords (modLen : Nat) : Nat :=
  max 4 (modLen / 8)

/-- Decode the 4-word (`32`-byte) Stage-T2 metadata header written into `work_ptr[0..3]`. -/
def decodeWpEmitMeta (bs : List UInt8) : JitEmitMeta :=
  { totalBytes := JitCommon.decodeU64LE (bs.take 8)
    effOutLen := JitCommon.decodeU64LE ((bs.drop 8).take 8)
    effMaxDepth := JitCommon.decodeU64LE ((bs.drop 16).take 8)
    validHeader := JitCommon.decodeU64LE ((bs.drop 24).take 8) != 0 }

/-- Decode the 4-word Stage-T2 metadata directly from `ws[0..3]`. -/
def wpMetaOfWords (ws : List (BitVec 64)) : JitEmitMeta :=
  { totalBytes := (ws[0]?.getD 0#64).toNat
    effOutLen := (ws[1]?.getD 0#64).toNat
    effMaxDepth := (ws[2]?.getD 0#64).toNat
    validHeader := (ws[3]?.getD 0#64).toNat != 0 }

/-- Cumulative instruction count of functions `0 .. i - 1`. -/
def fnInstrOffAux : List FlatFn0 → Nat → Nat → Nat
  | [], acc, _ => acc
  | _, acc, 0 => acc
  | fn :: rest, acc, i + 1 => fnInstrOffAux rest (acc + fn.code.length) i

/-- Cumulative instruction index of function `i`'s first instruction (`0` for `fn0`). -/
def fnInstrOff (fns : List FlatFn0) (i : Nat) : Nat :=
  fnInstrOffAux fns 0 i

/-- Total instruction count across all functions in `fns`. -/
def totalInstrs : List FlatFn0 → Nat
  | [] => 0
  | fn :: rest => fn.code.length + totalInstrs rest

/-! ## 2. Pure Mode-V Zero-SFI Byte-Length & Offset Layout Spec (Zero ISA Imports) -/

def wpSlotDispBytesSpec (r : Nat) : Nat :=
  let idx := r % 256
  if idx == 0 then 0 else if idx ≤ 15 then 1 else 4

def wpBinOpBytesSpec (ins : Instr0) : Nat :=
  let d1 := wpSlotDispBytesSpec ins.src1
  let d2 := wpSlotDispBytesSpec ins.src2
  let dd := wpSlotDispBytesSpec ins.dst
  match ins.op with
  | 3 | 4 | 8 | 9 | 10 | 11 | 12 | 13 => 12 + d1 + d2 + dd
  | 5 => 13 + d1 + d2 + dd
  | 6 => 32 + d1 + d2 + dd
  | 7 => 30 + d1 + d2 + dd
  | 14 | 15 | 16 => 19 + d1 + d2 + dd
  | _ => 14 + d1 + d2 + dd

def wpInstrBytesSpec (ins : Instr0) : Nat :=
  match opKind ins.op with
  | .constLo => 8 + wpSlotDispBytesSpec ins.dst
  | .constHi => 20 + 2 * wpSlotDispBytesSpec ins.dst
  | .mov => 6 + wpSlotDispBytesSpec ins.src1 + wpSlotDispBytesSpec ins.dst
  | .binOp => wpBinOpBytesSpec ins
  | .load =>
    let ldB := if ins.op == opLoad8 then 4 else if ins.op == opLoad32 then 2 else 3
    9 + ldB + wpSlotDispBytesSpec ins.src1 + wpSlotDispBytesSpec ins.dst
  | .store =>
    let stB := if ins.op == opStore8 then 2 else if ins.op == opStore32 then 2 else 3
    9 + stB + wpSlotDispBytesSpec ins.src1 + wpSlotDispBytesSpec ins.src2
  | .jmp => 5
  | .jnz => 13 + wpSlotDispBytesSpec ins.src1
  | .call => 70 + wpSlotDispBytesSpec ins.src1 + wpSlotDispBytesSpec ins.dst
  | .ret => 4 + wpSlotDispBytesSpec ins.src1
  | .checkMem | .checkDepth | .trap | .bad => 0

def wpCodeBytesSpec : List Instr0 → Nat
  | [] => 0
  | ins :: rest => wpInstrBytesSpec ins + wpCodeBytesSpec rest

def wpFnPrologueBytesSpec (fn : FlatFn0) : Nat :=
  38 + wpSlotDispBytesSpec fn.numArgs

def wpFnBytesSpec (fn : FlatFn0) : Nat :=
  wpFnPrologueBytesSpec fn + wpCodeBytesSpec fn.code

def wpFnsBytesSpec : List FlatFn0 → Nat
  | [] => 0
  | fn :: rest => wpFnBytesSpec fn + wpFnsBytesSpec rest

def wpFnStartOffAuxSpec (acc : Nat) : List FlatFn0 → Nat → Nat
  | [], _ => acc
  | _, 0 => acc
  | fn :: rest, k + 1 => wpFnStartOffAuxSpec (acc + wpFnBytesSpec fn) rest k

def wpFnStartOffSpec (m : FlatMod0) (fnIdx : Nat) : Nat :=
  wpFnStartOffAuxSpec wpEntryStubBytesSpec m.fns fnIdx

def wpPcOffsetAuxSpec (acc : Nat) : List Instr0 → Nat → Nat
  | [], _ => acc
  | _, 0 => acc
  | ins :: rest, k + 1 => wpPcOffsetAuxSpec (acc + wpInstrBytesSpec ins) rest k

def wpInstrStartOffSpec (m : FlatMod0) (fnIdx pc : Nat) : Nat :=
  match getFn? m.fns fnIdx with
  | none => wpFnStartOffSpec m fnIdx
  | some fn => wpPcOffsetAuxSpec (wpFnStartOffSpec m fnIdx + wpFnPrologueBytesSpec fn) fn.code pc

def wpTotalBytesSpec (m : FlatMod0) : Nat :=
  wpEntryStubBytesSpec + wpFnsBytesSpec m.fns

def wpJmpTargetSpec (m : FlatMod0) (fnIdx cur tgtPc : Nat) : Nat :=
  match getFn? m.fns fnIdx with
  | some fn => if tgtPc < fn.code.length then wpInstrStartOffSpec m fnIdx tgtPc else cur
  | none => cur

def wpCallTargetSpec (m : FlatMod0) (cur tgtFn : Nat) : Nat :=
  if tgtFn < m.fns.length then wpFnStartOffSpec m tgtFn else cur

/-! ## 3. Pure Mode-V Byte-Emission Spec (`wpSpecLowerModBytes`, Zero ISA Imports) -/

def wpSpecR15Op (opc reg3 slot : Nat) : List UInt8 :=
  let idx := slot % 256
  let disp := 8 * idx
  let modBits := if idx == 0 then 0 else if idx ≤ 15 then 1 else 2
  let db := if idx == 0 then 0 else if idx ≤ 15 then 1 else 4
  let modrm := modBits * 64 + (reg3 % 8) * 8 + 7
  [UInt8.ofNat 0x49, UInt8.ofNat (opc % 256), UInt8.ofNat modrm] ++ wpU64LeBytes disp db

def wpSpecRel32 (fromOff insLen toOff : Nat) : List UInt8 :=
  let delta := (BitVec.ofNat 64 toOff - BitVec.ofNat 64 (fromOff + insLen)).toNat
  wpU64LeBytes delta 4

def wpSpecEntryStubBytes (outLen : Nat) : List UInt8 :=
  wpU64LeBytes 0x8949D38948574153 8 ++
  wpU64LeBytes 0x48DA8948C7894DC9 8 ++
  wpU64LeBytes 0x840F00F98348F189 8 ++
  wpU64LeBytes 0x07B60F4800000017 8 ++
  wpU64LeBytes 0x834801C783480288 8 ++
  wpU64LeBytes 0xDFE901E9834801C2 8 ++
  wpU64LeBytes 0x2948C9894CFFFFFF 8 ++
  wpU64LeBytes 0x834800000000B8F1 8 ++
  wpU64LeBytes 0x0000000F840F00F9 8 ++
  wpU64LeBytes 0x834801C283480288 8 ++
  wpU64LeBytes 0x49FFFFFFE7E901E9 8 ++
  wpU64LeBytes 0x89490000000007C7 8 ++
  wpU64LeBytes 0x00B8107789490877 7 ++
  wpU64LeBytes (outLen % u32Mod) 4 ++
  wpU64LeBytes 0x49F0014818478949 8 ++
  wpU64LeBytes 0x2948CA894C204789 8 ++
  wpU64LeBytes 0x0004E828578949C2 8 ++
  wpU64LeBytes 0xC35B5F410000 6

def wpSpecFnPrologueBytes (na nr : Nat) : List UInt8 :=
  wpSpecR15Op 0x8D 7 na ++
  wpU64LeBytes 0xB9 1 ++
  wpU64LeBytes ((BitVec.ofNat 64 nr - BitVec.ofNat 64 na).toNat % u32Mod) 4 ++
  wpU64LeBytes 0x0014840F00F98348 8 ++
  wpU64LeBytes 0x00000007C7480000 8 ++
  wpU64LeBytes 0xE9834808C7834800 8 ++
  wpU64LeBytes 0xFFFFFFE2E901 6

def wpSpecBinOpBytes (ins : Instr0) : List UInt8 :=
  let ld1 := wpSpecR15Op 0x8B 0 ins.src1
  let ld2 := wpSpecR15Op 0x8B 1 ins.src2
  let st := wpSpecR15Op 0x89 0 ins.dst
  let d1 := wpSlotDispBytesSpec ins.src1
  match ins.op with
  | 6 =>
    ld2 ++ wpU64LeBytes 0xB8 5 ++ wpU64LeBytes 0x840F00F98348 6 ++
    wpU64LeBytes (11 + d1) 4 ++ ld1 ++ wpU64LeBytes 0xBA 5 ++ wpU64LeBytes 0xF1F748 3 ++ st
  | 7 =>
    ld1 ++ ld2 ++ wpU64LeBytes 0x00F98348C28948 7 ++ wpU64LeBytes 0x00000008840F 6 ++
    wpU64LeBytes 0xBA 5 ++ wpU64LeBytes 0xF1F748 3 ++ wpSpecR15Op 0x89 2 ins.dst
  | 3 => ld1 ++ ld2 ++ wpU64LeBytes 0xC80148 3 ++ st
  | 4 => ld1 ++ ld2 ++ wpU64LeBytes 0xC82948 3 ++ st
  | 5 => ld1 ++ ld2 ++ wpU64LeBytes 0xC1AF0F48 4 ++ st
  | 8 => ld1 ++ ld2 ++ wpU64LeBytes 0xC82148 3 ++ st
  | 9 => ld1 ++ ld2 ++ wpU64LeBytes 0xC80948 3 ++ st
  | 10 => ld1 ++ ld2 ++ wpU64LeBytes 0xC83148 3 ++ st
  | 11 => ld1 ++ ld2 ++ wpU64LeBytes 0xE0D348 3 ++ st
  | 12 => ld1 ++ ld2 ++ wpU64LeBytes 0xE8D348 3 ++ st
  | 13 => ld1 ++ ld2 ++ wpU64LeBytes 0xF8D348 3 ++ st
  | 14 => ld1 ++ ld2 ++ wpU64LeBytes 0xC83948 3 ++ wpU64LeBytes 0xC0940F 3 ++
      wpU64LeBytes 0xC0B60F48 4 ++ st
  | 15 => ld1 ++ ld2 ++ wpU64LeBytes 0xC83948 3 ++ wpU64LeBytes 0xC0920F 3 ++
      wpU64LeBytes 0xC0B60F48 4 ++ st
  | 16 => ld1 ++ ld2 ++ wpU64LeBytes 0xC83948 3 ++ wpU64LeBytes 0xC09C0F 3 ++
      wpU64LeBytes 0xC0B60F48 4 ++ st
  | _ => ld1 ++ ld2 ++ wpU64LeBytes 0xB8 5 ++ st

def wpSpecCallBytes (cur : Nat) (ins : Instr0) (callTgt : Nat) : List UInt8 :=
  let d1 := wpSlotDispBytesSpec ins.src1
  wpSpecR15Op 0x8D 7 ins.src1 ++
  wpU64LeBytes 0x00000800B78D49 7 ++
  wpU64LeBytes 0xB9 1 ++
  wpU64LeBytes (ins.src2 % 256) 4 ++
  wpU64LeBytes 0x17840F00F98348 7 ++
  wpU64LeBytes 0x078B48000000 6 ++
  wpU64LeBytes 0x08C78348068948 7 ++
  wpU64LeBytes 0x01E9834808C68348 8 ++
  wpU64LeBytes 0xFFFFFFDFE9 5 ++
  wpU64LeBytes 0xE800000800C78149 8 ++
  wpSpecRel32 (cur + 55 + d1) 5 callTgt ++
  wpU64LeBytes 0x00000800EF8149 7 ++
  wpSpecR15Op 0x89 0 ins.dst

def wpSpecInstrBytes (cur : Nat) (ins : Instr0) (jmpTgt callTgt : Nat) : List UInt8 :=
  match opKind ins.op with
  | .constLo =>
    wpU64LeBytes 0xB8 1 ++ wpU64LeBytes (ins.imm % u32Mod) 4 ++ wpSpecR15Op 0x89 0 ins.dst
  | .constHi =>
    wpSpecR15Op 0x8B 0 ins.dst ++ wpU64LeBytes 0xBAC089 3 ++
    wpU64LeBytes (ins.imm % u32Mod) 4 ++ wpU64LeBytes 0xD0094820E2C148 7 ++
    wpSpecR15Op 0x89 0 ins.dst
  | .mov =>
    wpSpecR15Op 0x8B 0 ins.src1 ++ wpSpecR15Op 0x89 0 ins.dst
  | .binOp => wpSpecBinOpBytes ins
  | .load =>
    let ldBytes :=
      if ins.op == opLoad8 then wpU64LeBytes 0x00B60F48 4
      else if ins.op == opLoad32 then wpU64LeBytes 0x008B 2
      else wpU64LeBytes 0x008B48 3
    wpSpecR15Op 0x8B 0 ins.src1 ++ wpU64LeBytes 0xD80148 3 ++ ldBytes ++
    wpSpecR15Op 0x89 0 ins.dst
  | .store =>
    let stBytes :=
      if ins.op == opStore8 then wpU64LeBytes 0x0888 2
      else if ins.op == opStore32 then wpU64LeBytes 0x0889 2
      else wpU64LeBytes 0x088948 3
    wpSpecR15Op 0x8B 0 ins.src1 ++ wpSpecR15Op 0x8B 1 ins.src2 ++
    wpU64LeBytes 0xD80148 3 ++ stBytes
  | .jmp => wpU64LeBytes 0xE9 1 ++ wpSpecRel32 cur 5 jmpTgt
  | .jnz =>
    let d1 := wpSlotDispBytesSpec ins.src1
    wpSpecR15Op 0x8B 0 ins.src1 ++ wpU64LeBytes 0x850F00F88348 6 ++
    wpSpecRel32 (cur + 7 + d1) 6 jmpTgt
  | .call => wpSpecCallBytes cur ins callTgt
  | .ret => wpSpecR15Op 0x8B 0 ins.src1 ++ wpU64LeBytes 0xC3 1
  | .checkMem | .checkDepth | .trap | .bad => []

def wpSpecLowerCodeBytes (m : FlatMod0) (fnIdx : Nat) : Nat → List Instr0 → List UInt8
  | _, [] => []
  | cur, ins :: rest =>
    wpSpecInstrBytes cur ins (wpJmpTargetSpec m fnIdx cur ins.imm)
      (wpCallTargetSpec m cur ins.imm) ++
    wpSpecLowerCodeBytes m fnIdx (cur + wpInstrBytesSpec ins) rest

def wpSpecLowerFnBytes (m : FlatMod0) (fnIdx cur : Nat) (fn : FlatFn0) : List UInt8 :=
  wpSpecFnPrologueBytes fn.numArgs fn.numRegs ++
  wpSpecLowerCodeBytes m fnIdx (cur + wpFnPrologueBytesSpec fn) fn.code

def wpSpecLowerFnsBytes (m : FlatMod0) : Nat → Nat → List FlatFn0 → List UInt8
  | _, _, [] => []
  | fnIdx, cur, fn :: rest =>
    wpSpecLowerFnBytes m fnIdx cur fn ++
    wpSpecLowerFnsBytes m (fnIdx + 1) (cur + wpFnBytesSpec fn) rest

def wpSpecLowerModBytes (m : FlatMod0) : List UInt8 :=
  wpSpecEntryStubBytes m.outLen ++ wpSpecLowerFnsBytes m 0 wpEntryStubBytesSpec m.fns

/-! ## 4. Top-Level Arch-Free Stage-T2 Workspace Relation -/

/-- Exact arch-free Stage-T2 relational contract for `jitwpx64_emit` over `workWords ≥ 4`:
- invalid module (`¬ ValidModBytes`): returns `4` (`emitStatusInvalidMod`) with zeroed metadata;
- valid module with `workWords < requiredWpWorkWords progBs.length`: returns `3`
  (`emitStatusWorkTooSmall`) with zeroed metadata;
- valid module with sufficient workspace: populates `[totalBytes, m.outLen, m.maxDepth, 1]` and
  returns `1` (`CODE_TOO_LARGE`), `2` (`OUT_TOO_SMALL`), or `0` (`OK`) with exact
  `wpSpecLowerModBytes m` bytes in `outBs'[0..totalBytes)`. -/
def WpEmitSpecRel (progBs : List UInt8) (outCap workWords rc : Nat)
    (meta_ : JitEmitMeta) (outBs' : List UInt8) : Prop :=
  outBs'.length = outCap ∧
  match decodeMod0 (JitCommon.encodeBytesU8 progBs) with
  | some m =>
    if progBs.length < maxArenaLen ∧ headerOk m = true then
      if workWords < requiredWpWorkWords progBs.length then
        rc = emitStatusWorkTooSmall ∧ meta_ = ⟨0, 0, 0, false⟩
      else
        let codeBs := wpSpecLowerModBytes m
        meta_.totalBytes = wpTotalBytesSpec m ∧
        meta_.effOutLen = m.outLen ∧
        meta_.effMaxDepth = m.maxDepth ∧
        meta_.validHeader = true ∧
        if wpMaxBytesSpec ≤ wpTotalBytesSpec m then
          rc = emitStatusCodeTooLarge
        else if outCap < wpTotalBytesSpec m then
          rc = emitStatusOutTooSmall
        else
          rc = emitStatusOk ∧ outBs'.take codeBs.length = codeBs
    else
      rc = emitStatusInvalidMod ∧ meta_ = ⟨0, 0, 0, false⟩
  | none =>
    rc = emitStatusInvalidMod ∧ meta_ = ⟨0, 0, 0, false⟩

/-! ## 5. Per-Function `Spec` Contracts (`wp_emit_le` .. `jitwpx64_emit`) -/

def wpEmitLeSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (outPtr, pos, val, w, ()) m Q _ =>
    ∃ (outBs : List UInt8) (R : Mem 64 → Prop),
      outBs.length < 2 ^ 64 ∧
      w.toNat ≤ 8 ∧
      pos.toNat + w.toNat ≤ outBs.length ∧
      (Eq (outBs.At outPtr) ⋆ R) m ∧
      ∀ (m' : Mem 64),
        (Eq ((wpSpliceBytes outBs pos.toNat (wpU64LeBytes val.toNat w.toNat)).At outPtr) ⋆ R) m' →
        Q (pos + w, ()) m'

def wpSlotDispBytesSpecFn : Spec [i64] [i64] :=
  fun (r, ()) m Q _ =>
    Q (BitVec.ofNat 64 (wpSlotDispBytesSpec r.toNat), ()) m

def wpEmitR15OpSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (outPtr, pos, opc, reg3, slot, ()) m Q _ =>
    let bs := wpSpecR15Op opc.toNat reg3.toNat slot.toNat
    ∃ (outBs : List UInt8) (R : Mem 64 → Prop),
      outBs.length < 2 ^ 64 ∧
      pos.toNat + bs.length ≤ outBs.length ∧
      (Eq (outBs.At outPtr) ⋆ R) m ∧
      ∀ (m' : Mem 64),
        (Eq ((wpSpliceBytes outBs pos.toNat bs).At outPtr) ⋆ R) m' →
        Q (pos + BitVec.ofNat 64 bs.length, ()) m'

def wpEmitRel32Spec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (outPtr, pos, fromOff, insLen, toOff, ()) m Q _ =>
    let bs := wpSpecRel32 fromOff.toNat insLen.toNat toOff.toNat
    ∃ (outBs : List UInt8) (R : Mem 64 → Prop),
      outBs.length < 2 ^ 64 ∧
      pos.toNat + 4 ≤ outBs.length ∧
      (Eq (outBs.At outPtr) ⋆ R) m ∧
      ∀ (m' : Mem 64),
        (Eq ((wpSpliceBytes outBs pos.toNat bs).At outPtr) ⋆ R) m' →
        Q (pos + 4#64, ()) m'

def wpEmitEntryStubSpec : Spec [i64, i64] [i64] :=
  fun (outPtr, outLen, ()) m Q _ =>
    let bs := wpSpecEntryStubBytes outLen.toNat
    ∃ (outBs : List UInt8) (R : Mem 64 → Prop),
      outBs.length < 2 ^ 64 ∧
      wpEntryStubBytesSpec ≤ outBs.length ∧
      (Eq (outBs.At outPtr) ⋆ R) m ∧
      ∀ (m' : Mem 64),
        (Eq ((wpSpliceBytes outBs 0 bs).At outPtr) ⋆ R) m' →
        Q (BitVec.ofNat 64 wpEntryStubBytesSpec, ()) m'

def wpEmitFnPrologueSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (outPtr, pos, numArgs, numRegs, ()) m Q _ =>
    let bs := wpSpecFnPrologueBytes numArgs.toNat numRegs.toNat
    ∃ (outBs : List UInt8) (R : Mem 64 → Prop),
      outBs.length < 2 ^ 64 ∧
      pos.toNat + bs.length ≤ outBs.length ∧
      (Eq (outBs.At outPtr) ⋆ R) m ∧
      ∀ (m' : Mem 64),
        (Eq ((wpSpliceBytes outBs pos.toNat bs).At outPtr) ⋆ R) m' →
        Q (pos + BitVec.ofNat 64 bs.length, ()) m'

def wpBinopBytesSpecFn : Spec [i64, i64, i64, i64] [i64] :=
  fun (op, dst, src1, src2, ()) m Q _ =>
    Q (BitVec.ofNat 64 (wpBinOpBytesSpec
      { op := op.toNat, dst := dst.toNat, src1 := src1.toNat, src2 := src2.toNat, imm := 0 }),
      ()) m

def wpInstrBytesSpecFn : Spec [i64, i64, i64, i64] [i64] :=
  fun (op, dst, src1, src2, ()) m Q _ =>
    Q (BitVec.ofNat 64 (wpInstrBytesSpec
      { op := op.toNat, dst := dst.toNat, src1 := src1.toNat, src2 := src2.toNat, imm := 0 }),
      ()) m

def wpEmitBinopSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (outPtr, pos, op, dst, src1, src2, ()) m Q _ =>
    let ins : Instr0 :=
      { op := op.toNat, dst := dst.toNat, src1 := src1.toNat, src2 := src2.toNat, imm := 0 }
    let bs := wpSpecBinOpBytes ins
    ∃ (outBs : List UInt8) (R : Mem 64 → Prop),
      outBs.length < 2 ^ 64 ∧
      pos.toNat + bs.length ≤ outBs.length ∧
      (Eq (outBs.At outPtr) ⋆ R) m ∧
      ∀ (m' : Mem 64),
        (Eq ((wpSpliceBytes outBs pos.toNat bs).At outPtr) ⋆ R) m' →
        Q (pos + BitVec.ofNat 64 bs.length, ()) m'

def wpEmitCallSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (outPtr, pos, dst, src1, src2, callTgt, ()) m Q _ =>
    let ins : Instr0 :=
      { op := opCall, dst := dst.toNat, src1 := src1.toNat, src2 := src2.toNat, imm := 0 }
    let bs := wpSpecCallBytes pos.toNat ins callTgt.toNat
    ∃ (outBs : List UInt8) (R : Mem 64 → Prop),
      outBs.length < 2 ^ 64 ∧
      pos.toNat + bs.length ≤ outBs.length ∧
      (Eq (outBs.At outPtr) ⋆ R) m ∧
      ∀ (m' : Mem 64),
        (Eq ((wpSpliceBytes outBs pos.toNat bs).At outPtr) ⋆ R) m' →
        Q (pos + BitVec.ofNat 64 bs.length, ()) m'

def wpEmitInstrSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (outPtr, pos, w, jmpTgt, callTgt, ()) m Q _ =>
    let ins := decodeInstr0 w.toNat
    let bs := wpSpecInstrBytes pos.toNat ins jmpTgt.toNat callTgt.toNat
    ∃ (outBs : List UInt8) (R : Mem 64 → Prop),
      outBs.length < 2 ^ 64 ∧
      pos.toNat + bs.length ≤ outBs.length ∧
      (Eq (outBs.At outPtr) ⋆ R) m ∧
      ∀ (m' : Mem 64),
        (Eq ((wpSpliceBytes outBs pos.toNat bs).At outPtr) ⋆ R) m' →
        Q (pos + BitVec.ofNat 64 bs.length, ()) m'

/-- Post-Pass-1 layout invariant on `workWs`: stores `wpFnStartOffSpec m fi` at `workWs[fi]`
(`0 ≤ fi < m.fns.length`) and `wpInstrStartOffSpec m fi pc` at
`workWs[m.fns.length + fnInstrOff m.fns fi + pc]` (`pc < fn.code.length`). -/
def WpPass1WorkOk (m : FlatMod0) (workWs : List (BitVec 64)) : Prop :=
  m.fns.length + totalInstrs m.fns ≤ workWs.length ∧
  (∀ fi, fi < m.fns.length →
    workWs[fi]?.getD 0#64 = BitVec.ofNat 64 (wpFnStartOffSpec m fi)) ∧
  (∀ fi fn pc ins,
    getFn? m.fns fi = some fn →
    getInstr? fn.code pc = some ins →
    workWs[m.fns.length + fnInstrOff m.fns fi + pc]?.getD 0#64 =
      BitVec.ofNat 64 (wpInstrStartOffSpec m fi pc))

def wpX64Pass1Spec : Spec [i64, i64, i64] [i64] :=
  fun (modPtr, numFns, workPtr, ()) mem Q _ =>
    ∃ (progBs : List UInt8) (m : FlatMod0) (workWs : List (BitVec 64)) (R : Mem 64 → Prop),
      ValidModBytes progBs m ∧
      numFns = BitVec.ofNat 64 m.fns.length ∧
      m.fns.length + totalInstrs m.fns ≤ workWs.length ∧
      8 * workWs.length < 2 ^ 64 ∧
      (Eq (progBs.At modPtr) ⋆ array64 workPtr workWs ⋆ R) mem ∧
      ∀ (workWs' : List (BitVec 64)) (mem' : Mem 64),
        workWs'.length = workWs.length →
        WpPass1WorkOk m workWs' →
        (Eq (progBs.At modPtr) ⋆ array64 workPtr workWs' ⋆ R) mem' →
        Q (BitVec.ofNat 64 (wpTotalBytesSpec m), ()) mem'

def wpX64Pass2Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (modPtr, numFns, outPtr, workPtr, ()) mem Q _ =>
    ∃ (progBs : List UInt8) (m : FlatMod0) (outBs : List UInt8)
      (workWs : List (BitVec 64)) (R : Mem 64 → Prop),
      ValidModBytes progBs m ∧
      let codeBs := wpSpecLowerModBytes m
      numFns = BitVec.ofNat 64 m.fns.length ∧
      WpPass1WorkOk m workWs ∧
      wpTotalBytesSpec m < wpMaxBytesSpec ∧
      outBs.length < 2 ^ 64 ∧
      codeBs.length ≤ outBs.length ∧
      8 * workWs.length < 2 ^ 64 ∧
      (Eq (progBs.At modPtr) ⋆ Eq (outBs.At outPtr) ⋆ array64 workPtr workWs ⋆ R) mem ∧
      ∀ (mem' : Mem 64),
        (Eq (progBs.At modPtr) ⋆ Eq ((wpSpliceBytes outBs 0 codeBs).At outPtr) ⋆
          array64 workPtr workWs ⋆ R) mem' →
        Q (BitVec.ofNat 64 codeBs.length, ()) mem'

def jitwpx64EmitSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (modPtr, modLen, outPtr, outCap, workPtr, workCapBytes, ()) mem Q _ =>
    ∃ (progBs outBs : List UInt8) (workWs : List (BitVec 64)) (R : Mem 64 → Prop),
      progBs.length = modLen.toNat ∧
      outBs.length = outCap.toNat ∧
      4 ≤ workWs.length ∧
      workCapBytes.toNat = 8 * workWs.length ∧
      progBs.length < 2 ^ 64 ∧
      outBs.length < 2 ^ 64 ∧
      8 * workWs.length < 2 ^ 64 ∧
      (Eq (progBs.At modPtr) ⋆ Eq (outBs.At outPtr) ⋆ array64 workPtr workWs ⋆ R) mem ∧
      ∀ (rc : BitVec 64) (outBs' : List UInt8) (workWs' : List (BitVec 64)) (mem' : Mem 64),
        workWs'.length = workWs.length →
        WpEmitSpecRel progBs outCap.toNat workWs.length rc.toNat (wpMetaOfWords workWs') outBs' →
        (Eq (progBs.At modPtr) ⋆ Eq (outBs'.At outPtr) ⋆ array64 workPtr workWs' ⋆ R) mem' →
        Q (rc, ()) mem'

/-! ## 6. Canonical Composed Specification Table & Environment (`17` Functions) -/

def jitWpX64BackendSpecs : List SpecEntry :=
  [ ⟨"wp_emit_le", [i64, i64, i64, i64], [i64], wpEmitLeSpec, true⟩
  , ⟨"wp_slot_disp_bytes", [i64], [i64], wpSlotDispBytesSpecFn, true⟩
  , ⟨"wp_emit_r15_op", [i64, i64, i64, i64, i64], [i64], wpEmitR15OpSpec, true⟩
  , ⟨"wp_emit_rel32", [i64, i64, i64, i64, i64], [i64], wpEmitRel32Spec, true⟩
  , ⟨"wp_emit_entry_stub", [i64, i64], [i64], wpEmitEntryStubSpec, true⟩
  , ⟨"wp_emit_fn_prologue", [i64, i64, i64, i64], [i64], wpEmitFnPrologueSpec, true⟩
  , ⟨"wp_binop_bytes", [i64, i64, i64, i64], [i64], wpBinopBytesSpecFn, true⟩
  , ⟨"wp_instr_bytes", [i64, i64, i64, i64], [i64], wpInstrBytesSpecFn, true⟩
  , ⟨"wp_emit_binop", [i64, i64, i64, i64, i64, i64], [i64], wpEmitBinopSpec, true⟩
  , ⟨"wp_emit_call", [i64, i64, i64, i64, i64, i64], [i64], wpEmitCallSpec, true⟩
  , ⟨"wp_emit_instr", [i64, i64, i64, i64, i64], [i64], wpEmitInstrSpec, true⟩
  , ⟨"wp_x64_pass1", [i64, i64, i64], [i64], wpX64Pass1Spec, true⟩
  , ⟨"wp_x64_pass2", [i64, i64, i64, i64], [i64], wpX64Pass2Spec, true⟩
  , ⟨"jitwpx64_emit", [i64, i64, i64, i64, i64, i64], [i64], jitwpx64EmitSpec, true⟩ ]

def jitWpX64EmitSpecs : List SpecEntry :=
  [ ⟨"lqb0_load_le", [i64, i64, i64], [i64], lqb0LoadLeSpec, true⟩
  , ⟨"lqb0_store_le", [i64, i64, i64, i64], [], lqb0StoreLeSpec, true⟩
  , ⟨"lqb0_validate_mod", [i64, i64], [i64], lqb0ValidateModSpec, true⟩ ] ++
  jitWpX64BackendSpecs

abbrev jitWpX64EmitEnv : Env := Env.ofTable jitWpX64EmitSpecs

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64
