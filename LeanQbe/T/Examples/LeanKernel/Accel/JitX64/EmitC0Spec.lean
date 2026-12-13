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
public import LeanQbe.T.Examples.LeanKernel.Accel.SfiWrapC0.Spec

/-!
# Pure Mathematical & Separation-Logic Specifications for `EmitC0` (`JitX64.EmitC0Spec`)

Architecture-free (`0` `Amd64`/`Arm64`/`Kraken` imports, `0` proof tactics, `0` `EmitC0Program`
imports) specifications for all 31 functions of `emitC0_module` (`15` shared `SfiWrapC0` + `16`
x86-64 backend functions):
1. Re-exports canonical `JitCommon` byte codecs and Stage T2 `JitEmitMeta` definitions, plus
   `u64LeBytes`, `spliceBytes`, `decodeJitEmitMeta`, `metaOfWords`, and `jitX64EmitWsWords`.
2. Pure `List UInt8` byte-emission specification `specLowerModBytes : FlatMod0 → List UInt8`
   (227-byte fuel-metered + dirty-arena-zeroing entry stub, 22-byte per-op fuel prefix + opcode
   body) matching `JitX64.Lower.encodeJitInstrs (lowerMod m)` byte-for-byte (proven in
   `EmitC0Bridge`).
3. Per-function `Spec` contracts (`jitEmitLeSpec` .. `jitX64EmitLqb0Spec`), composed
   `emitC0Specs := sfiWrapC0Specs ++ jitX64BackendSpecs`, and `emitC0Env`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.SfiWrapC0

@[expose] public section

export LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
  (bytesToNats encodeBytesU8 decodeU64LE Instr0Fits ModFits JitModOk WsHolds emitMod
   requiredSfiWsWords wireHeaderOk JitEmitMeta emitStatusOk emitStatusCodeTooLarge
   emitStatusOutTooSmall emitStatusWorkTooSmall JitEmitMetaRelOf JitEmitRelOf)

/-! ## 1. Layout Constants, Workspace Formula, & Pure Byte Codecs -/

abbrev jitEntryStubBytesSpec : Nat := 227
abbrev jitTrapOffSpec : Nat := 175
abbrev jitOofOffSpec : Nat := 201
abbrev jitFuelPrefixBytesSpec : Nat := 22
abbrev jitMaxBytesSpec : Nat := 2 ^ 30
abbrev jitTrapModBytesSpec : Nat := 293

/-- Encode the low `w` little-endian bytes of `val : Nat`. -/
def u64LeBytes (val : Nat) : Nat → List UInt8
  | 0 => []
  | k + 1 => UInt8.ofNat (val % 256) :: u64LeBytes (val / 256) k

/-- Replace `bs.length` bytes starting at byte offset `pos` in `outBs`. -/
def spliceBytes (outBs : List UInt8) (pos : Nat) (bs : List UInt8) : List UInt8 :=
  outBs.take pos ++ bs ++ outBs.drop (pos + bs.length)

/-- Minimum `u64` scratch word count required by `jit_x64_emit_lqb0` for a `progLen`-byte wire
module (`max 9 (5 * (progLen / 8))` covers `[M | instrStartOff | fnStartOff]` strictly disjointly
for both 4-word `trapMod0` and `<= 2*(progLen/8)`-word `sfiWrap p` in linear `O(total_words)`). -/
def jitX64EmitWsWords (progLen : Nat) : Nat :=
  max 9 (5 * (progLen / 8))

/-- Decode the 4-word (`32`-byte) Stage T2 metadata header written into `work_ptr[0..3]`. -/
def decodeJitEmitMeta (bs : List UInt8) : JitEmitMeta :=
  { totalBytes := JitCommon.decodeU64LE (bs.take 8)
    effOutLen := JitCommon.decodeU64LE ((bs.drop 8).take 8)
    effMaxDepth := JitCommon.decodeU64LE ((bs.drop 16).take 8)
    validHeader := JitCommon.decodeU64LE ((bs.drop 24).take 8) != 0 }

/-- Decode the 4-word Stage T2 metadata directly from `ws[0..3]`. -/
def metaOfWords (ws : List (BitVec 64)) : JitEmitMeta :=
  { totalBytes := (ws[0]?.getD 0#64).toNat
    effOutLen := (ws[1]?.getD 0#64).toNat
    effMaxDepth := (ws[2]?.getD 0#64).toNat
    validHeader := (ws[3]?.getD 0#64).toNat != 0 }

/-! ## 2. Pure Byte-Length & Offset Layout Spec (Zero ISA Imports) -/

def slotOffSpec (r : Nat) : Nat :=
  8 * (r % 256)

def slotDispBytesSpec (r : Nat) : Nat :=
  let idx := r % 256
  if idx == 0 then 0 else if idx ≤ 15 then 1 else 4

def binOpBytesSpec (ins : Instr0) : Nat :=
  let d1 := slotDispBytesSpec ins.src1
  let d2 := slotDispBytesSpec ins.src2
  let dd := slotDispBytesSpec ins.dst
  match ins.op with
  | 3 | 4 | 8 | 9 | 10 | 11 | 12 | 13 => 12 + d1 + d2 + dd
  | 5 => 13 + d1 + d2 + dd
  | 6 => 32 + d1 + d2 + dd
  | 7 => 30 + d1 + d2 + dd
  | 14 | 15 | 16 => 19 + d1 + d2 + dd
  | _ => 14 + d1 + d2 + dd

def instrBodyBytesSpec (ins : Instr0) : Nat :=
  match opKind ins.op with
  | .constLo => 8 + slotDispBytesSpec ins.dst
  | .constHi => 20 + 2 * slotDispBytesSpec ins.dst
  | .mov => 6 + slotDispBytesSpec ins.src1 + slotDispBytesSpec ins.dst
  | .binOp => binOpBytesSpec ins
  | .load =>
    let ldB := if ins.op == opLoad8 then 4 else if ins.op == opLoad32 then 2 else 3
    9 + ldB + slotDispBytesSpec ins.src1 + slotDispBytesSpec ins.dst
  | .store =>
    let stB := if ins.op == opStore8 then 2 else if ins.op == opStore32 then 2 else 3
    9 + stB + slotDispBytesSpec ins.src1 + slotDispBytesSpec ins.src2
  | .jmp => 5
  | .jnz => 13 + slotDispBytesSpec ins.src1
  | .call => 78 + slotDispBytesSpec ins.src1 + slotDispBytesSpec ins.dst
  | .ret => 4 + slotDispBytesSpec ins.src1
  | .checkMem => 29 + slotDispBytesSpec ins.src1
  | .checkDepth => 10
  | .trap | .bad => 5

def instrBytesSpec (ins : Instr0) : Nat :=
  jitFuelPrefixBytesSpec + instrBodyBytesSpec ins

def codeBytesSpec : List Instr0 → Nat
  | [] => 0
  | ins :: rest => instrBytesSpec ins + codeBytesSpec rest

def fnPrologueBytesSpec (fn : FlatFn0) : Nat :=
  38 + slotDispBytesSpec fn.numArgs

def fnBytesSpec (fn : FlatFn0) : Nat :=
  fnPrologueBytesSpec fn + codeBytesSpec fn.code

def fnsBytesSpec : List FlatFn0 → Nat
  | [] => 0
  | fn :: rest => fnBytesSpec fn + fnsBytesSpec rest

def fnStartOffAuxSpec (acc : Nat) : List FlatFn0 → Nat → Nat
  | [], _ => acc
  | _, 0 => acc
  | fn :: rest, k + 1 => fnStartOffAuxSpec (acc + fnBytesSpec fn) rest k

def fnStartOffSpec (m : FlatMod0) (fnIdx : Nat) : Nat :=
  fnStartOffAuxSpec jitEntryStubBytesSpec m.fns fnIdx

def pcOffsetAuxSpec (acc : Nat) : List Instr0 → Nat → Nat
  | [], _ => acc
  | _, 0 => acc
  | ins :: rest, k + 1 => pcOffsetAuxSpec (acc + instrBytesSpec ins) rest k

def instrStartOffSpec (m : FlatMod0) (fnIdx pc : Nat) : Nat :=
  match getFn? m.fns fnIdx with
  | none => fnStartOffSpec m fnIdx
  | some fn => pcOffsetAuxSpec (fnStartOffSpec m fnIdx + fnPrologueBytesSpec fn) fn.code pc

def totalBytesSpec (m : FlatMod0) : Nat :=
  jitEntryStubBytesSpec + fnsBytesSpec m.fns

/-! ## 3. Pure Byte-Emission Spec (`specLowerModBytes`, Zero ISA Imports) -/

def specR15Op (opc reg3 slot : Nat) : List UInt8 :=
  let idx := slot % 256
  let disp := 8 * idx
  let modBits := if idx == 0 then 0 else if idx ≤ 15 then 1 else 2
  let db := if idx == 0 then 0 else if idx ≤ 15 then 1 else 4
  let modrm := modBits * 64 + (reg3 % 8) * 8 + 7
  [UInt8.ofNat 0x49, UInt8.ofNat (opc % 256), UInt8.ofNat modrm] ++ u64LeBytes disp db

def specRel32 (fromOff insLen toOff : Nat) : List UInt8 :=
  let delta := (BitVec.ofNat 64 toOff - BitVec.ofNat 64 (fromOff + insLen)).toNat
  u64LeBytes delta 4

def specEntryStubPart1 : List UInt8 :=
  u64LeBytes 0x5641554154415553 8 ++
  u64LeBytes 0xCD8948D389485741 8 ++
  u64LeBytes 0x4D084E894DC6894D 8 ++
  u64LeBytes 0xBC41107E8D 5

def specEntryStubPart2 : List UInt8 :=
  u64LeBytes 0x8948DA8948E58949 8 ++
  u64LeBytes 0x17840F00F98348F1 8 ++
  u64LeBytes 0x8807B60F48000000 8 ++
  u64LeBytes 0xC2834801C7834802 8 ++
  u64LeBytes 0xFFDFE901E9834801 8 ++
  u64LeBytes 0xF12948E98948FFFF 8 ++
  u64LeBytes 0xF9834800000000B8 8 ++
  u64LeBytes 0x880000000F840F00 8 ++
  u64LeBytes 0xE9834801C2834802 8 ++
  u64LeBytes 0xC749FFFFFFE7E901 8 ++
  u64LeBytes 0x7789490000000007 8 ++
  u64LeBytes 0xB81077894908 6

def specEntryStubPart3 : List UInt8 :=
  u64LeBytes 0x49F0014818478949 8 ++
  u64LeBytes 0x2948EA8948204789 8 ++
  u64LeBytes 0x0046E828578949C2 8 ++
  u64LeBytes 0x00000006C7490000 8 ++
  u64LeBytes 0x415D415E415F4100 8 ++
  u64LeBytes 0x0106C749C35B5D5C 8 ++
  u64LeBytes 0x00000000B8000000 8 ++
  u64LeBytes 0x415E415F41EC894C 8 ++
  u64LeBytes 0xC749C35B5D5C415D 8 ++
  u64LeBytes 0x0000B80000000206 8 ++
  u64LeBytes 0x415F41EC894C0000 8 ++
  u64LeBytes 0xC35B5D5C415D415E 8

def specEntryStubBytes (outLen maxDepth : Nat) : List UInt8 :=
  specEntryStubPart1 ++
  u64LeBytes (maxDepth % u32Mod) 4 ++
  specEntryStubPart2 ++
  u64LeBytes (outLen % u32Mod) 4 ++
  specEntryStubPart3

def specFnPrologueBytes (na nr : Nat) : List UInt8 :=
  specR15Op 0x8D 7 na ++
  u64LeBytes 0xB9 1 ++
  u64LeBytes ((BitVec.ofNat 64 nr - BitVec.ofNat 64 na).toNat % u32Mod) 4 ++
  u64LeBytes 0x0014840F00F98348 8 ++
  u64LeBytes 0x00000007C7480000 8 ++
  u64LeBytes 0xE9834808C7834800 8 ++
  u64LeBytes 0xFFFFFFE2E901 6

def specFuelPrefixBytes (cur : Nat) : List UInt8 :=
  u64LeBytes 0x00F8834808468B49 8 ++
  u64LeBytes 0x840F 2 ++
  specRel32 (cur + 8) 6 jitOofOffSpec ++
  u64LeBytes 0x0846894901E88348 8

def specBinOpBytes (ins : Instr0) : List UInt8 :=
  let ld1 := specR15Op 0x8B 0 ins.src1
  let ld2 := specR15Op 0x8B 1 ins.src2
  let st := specR15Op 0x89 0 ins.dst
  let d1 := slotDispBytesSpec ins.src1
  match ins.op with
  | 6 =>
    ld2 ++ u64LeBytes 0xB8 5 ++ u64LeBytes 0x840F00F98348 6 ++
    u64LeBytes (11 + d1) 4 ++ ld1 ++ u64LeBytes 0xBA 5 ++ u64LeBytes 0xF1F748 3 ++ st
  | 7 =>
    ld1 ++ ld2 ++ u64LeBytes 0x00F98348C28948 7 ++ u64LeBytes 0x00000008840F 6 ++
    u64LeBytes 0xBA 5 ++ u64LeBytes 0xF1F748 3 ++ specR15Op 0x89 2 ins.dst
  | 3 => ld1 ++ ld2 ++ u64LeBytes 0xC80148 3 ++ st
  | 4 => ld1 ++ ld2 ++ u64LeBytes 0xC82948 3 ++ st
  | 5 => ld1 ++ ld2 ++ u64LeBytes 0xC1AF0F48 4 ++ st
  | 8 => ld1 ++ ld2 ++ u64LeBytes 0xC82148 3 ++ st
  | 9 => ld1 ++ ld2 ++ u64LeBytes 0xC80948 3 ++ st
  | 10 => ld1 ++ ld2 ++ u64LeBytes 0xC83148 3 ++ st
  | 11 => ld1 ++ ld2 ++ u64LeBytes 0xE0D348 3 ++ st
  | 12 => ld1 ++ ld2 ++ u64LeBytes 0xE8D348 3 ++ st
  | 13 => ld1 ++ ld2 ++ u64LeBytes 0xF8D348 3 ++ st
  | 14 => ld1 ++ ld2 ++ u64LeBytes 0xC83948 3 ++ u64LeBytes 0xC0940F 3 ++
      u64LeBytes 0xC0B60F48 4 ++ st
  | 15 => ld1 ++ ld2 ++ u64LeBytes 0xC83948 3 ++ u64LeBytes 0xC0920F 3 ++
      u64LeBytes 0xC0B60F48 4 ++ st
  | 16 => ld1 ++ ld2 ++ u64LeBytes 0xC83948 3 ++ u64LeBytes 0xC09C0F 3 ++
      u64LeBytes 0xC0B60F48 4 ++ st
  | _ => ld1 ++ ld2 ++ u64LeBytes 0xB8 5 ++ st

def specCallBytes (cur : Nat) (ins : Instr0) (callTgt : Nat) : List UInt8 :=
  let d1 := slotDispBytesSpec ins.src1
  specR15Op 0x8D 7 ins.src1 ++
  u64LeBytes 0x00000800B78D49 7 ++
  u64LeBytes 0xB9 1 ++
  u64LeBytes (ins.src2 % 256) 4 ++
  u64LeBytes 0x17840F00F98348 7 ++
  u64LeBytes 0x078B48000000 6 ++
  u64LeBytes 0x08C78348068948 7 ++
  u64LeBytes 0x01E9834808C68348 8 ++
  u64LeBytes 0xFFFFFFDFE9 5 ++
  u64LeBytes 0x00000800C78149 7 ++
  u64LeBytes 0xE801EC8349 5 ++
  specRel32 (cur + 59 + d1) 5 callTgt ++
  u64LeBytes 0x00000800EF8149 7 ++
  u64LeBytes 0x01C48349 4 ++
  specR15Op 0x89 0 ins.dst

def specInstrBodyBytes (cur : Nat) (ins : Instr0) (jmpTgt callTgt : Nat) : List UInt8 :=
  match opKind ins.op with
  | .constLo =>
    u64LeBytes 0xB8 1 ++ u64LeBytes (ins.imm % u32Mod) 4 ++ specR15Op 0x89 0 ins.dst
  | .constHi =>
    specR15Op 0x8B 0 ins.dst ++ u64LeBytes 0xBAC089 3 ++
    u64LeBytes (ins.imm % u32Mod) 4 ++ u64LeBytes 0xD0094820E2C148 7 ++
    specR15Op 0x89 0 ins.dst
  | .mov =>
    specR15Op 0x8B 0 ins.src1 ++ specR15Op 0x89 0 ins.dst
  | .binOp => specBinOpBytes ins
  | .load =>
    let ldBytes :=
      if ins.op == opLoad8 then u64LeBytes 0x00B60F48 4
      else if ins.op == opLoad32 then u64LeBytes 0x008B 2
      else u64LeBytes 0x008B48 3
    specR15Op 0x8B 0 ins.src1 ++ u64LeBytes 0xD80148 3 ++ ldBytes ++
    specR15Op 0x89 0 ins.dst
  | .store =>
    let stBytes :=
      if ins.op == opStore8 then u64LeBytes 0x0888 2
      else if ins.op == opStore32 then u64LeBytes 0x0889 2
      else u64LeBytes 0x088948 3
    specR15Op 0x8B 0 ins.src1 ++ specR15Op 0x8B 1 ins.src2 ++
    u64LeBytes 0xD80148 3 ++ stBytes
  | .jmp => u64LeBytes 0xE9 1 ++ specRel32 cur 5 jmpTgt
  | .jnz =>
    let d1 := slotDispBytesSpec ins.src1
    specR15Op 0x8B 0 ins.src1 ++ u64LeBytes 0x850F00F88348 6 ++
    specRel32 (cur + 7 + d1) 6 jmpTgt
  | .call => specCallBytes cur ins callTgt
  | .ret => specR15Op 0x8B 0 ins.src1 ++ u64LeBytes 0xC3 1
  | .checkMem =>
    let d1 := slotDispBytesSpec ins.src1
    specR15Op 0x8B 0 ins.src1 ++ u64LeBytes 0xBA 1 ++
    u64LeBytes (ins.imm % u32Mod) 4 ++
    u64LeBytes 0x820FD12948E98948 8 ++ specRel32 (cur + 14 + d1) 6 jitTrapOffSpec ++
    u64LeBytes 0x820FC13948 5 ++ specRel32 (cur + 23 + d1) 6 jitTrapOffSpec
  | .checkDepth =>
    u64LeBytes 0x840F00FC8349 6 ++ specRel32 (cur + 4) 6 jitTrapOffSpec
  | .trap | .bad =>
    u64LeBytes 0xE9 1 ++ specRel32 cur 5 jitTrapOffSpec

def specInstrBytes (cur : Nat) (ins : Instr0) (jmpTgt callTgt : Nat) : List UInt8 :=
  specFuelPrefixBytes cur ++ specInstrBodyBytes (cur + jitFuelPrefixBytesSpec) ins jmpTgt callTgt

def specLowerCodeBytes (m : FlatMod0) (fnIdx : Nat) : Nat → List Instr0 → List UInt8
  | _, [] => []
  | cur, ins :: rest =>
    specInstrBytes cur ins (instrStartOffSpec m fnIdx ins.imm) (fnStartOffSpec m ins.imm) ++
    specLowerCodeBytes m fnIdx (cur + instrBytesSpec ins) rest

def specLowerFnBytes (m : FlatMod0) (fnIdx cur : Nat) (fn : FlatFn0) : List UInt8 :=
  specFnPrologueBytes fn.numArgs fn.numRegs ++
  specLowerCodeBytes m fnIdx (cur + fnPrologueBytesSpec fn) fn.code

def specLowerFnsBytes (m : FlatMod0) : Nat → Nat → List FlatFn0 → List UInt8
  | _, _, [] => []
  | fnIdx, cur, fn :: rest =>
    specLowerFnBytes m fnIdx cur fn ++
    specLowerFnsBytes m (fnIdx + 1) (cur + fnBytesSpec fn) rest

def specLowerModBytes (m : FlatMod0) : List UInt8 :=
  specEntryStubBytes m.outLen m.maxDepth ++ specLowerFnsBytes m 0 jitEntryStubBytesSpec m.fns

/-! ## 4. Stage T2 Metadata & Workspace-Aware Relational Contracts -/

/-- Pure zero-ISA Stage T2 metadata relation for `jit_x64_emit_lqb0` against
`specLowerModBytes (emitMod progBs)` (bridged to `JitEmitMetaRelOf JitX64.jitCompileLqb0` in
`EmitC0Bridge`). -/
def SpecEmitMetaRel (progBs : List UInt8) (outCap rc : Nat)
    (meta_ : JitEmitMeta) (outBs' : List UInt8) : Prop :=
  let m := emitMod progBs
  let codeBs := specLowerModBytes m
  meta_.effOutLen = m.outLen ∧
  meta_.effMaxDepth = m.maxDepth ∧
  meta_.validHeader = wireHeaderOk progBs ∧
  meta_.totalBytes = totalBytesSpec m ∧
  if totalBytesSpec m < jitMaxBytesSpec then
    if totalBytesSpec m ≤ outCap then
      rc = emitStatusOk ∧ outBs'.take codeBs.length = codeBs
    else
      rc = emitStatusOutTooSmall
  else
    rc = emitStatusCodeTooLarge

/-- Total workspace-aware contract of `jit_x64_emit_lqb0` for any `workWords ≥ 4`:
- when `jitX64EmitWsWords progBs.length ≤ workWords`, unconditionally satisfies `SpecEmitMetaRel`
  (`rc ∈ {0, 1, 2}`);
- when `workWords` is smaller, safely returns `rc = emitStatusWorkTooSmall` (`3`) with zeroed
  metadata (or `SpecEmitMetaRel` for invalid wire streams that fit in `9` words). -/
def SpecEmitWorkRel (progBs : List UInt8) (outCap workWords rc : Nat)
    (meta_ : JitEmitMeta) (outBs' : List UInt8) : Prop :=
  if jitX64EmitWsWords progBs.length ≤ workWords then
    SpecEmitMetaRel progBs outCap rc meta_ outBs'
  else
    (rc = emitStatusWorkTooSmall ∧ meta_ = ⟨0, 0, 0, false⟩) ∨
    SpecEmitMetaRel progBs outCap rc meta_ outBs'

/-! ## 5. Per-Function `Spec` Contracts (`jit_emit_le` .. `jit_x64_emit_lqb0`) -/

def jitEmitLeSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (outPtr, pos, val, w, ()) m Q _ =>
    ∃ (outBs : List UInt8) (R : Mem 64 → Prop),
      outBs.length < 2 ^ 64 ∧
      w.toNat ≤ 8 ∧
      pos.toNat + w.toNat ≤ outBs.length ∧
      (Eq (outBs.At outPtr) ⋆ R) m ∧
      ∀ (m' : Mem 64),
        (Eq ((spliceBytes outBs pos.toNat (u64LeBytes val.toNat w.toNat)).At outPtr) ⋆ R) m' →
        Q (pos + w, ()) m'

def jitSlotDispBytesSpec : Spec [i64] [i64] :=
  fun (r, ()) m Q _ =>
    Q (BitVec.ofNat 64 (slotDispBytesSpec r.toNat), ()) m

def jitEmitR15OpSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (outPtr, pos, opc, reg3, slot, ()) m Q _ =>
    let bs := specR15Op opc.toNat reg3.toNat slot.toNat
    ∃ (outBs : List UInt8) (R : Mem 64 → Prop),
      outBs.length < 2 ^ 64 ∧
      pos.toNat + bs.length ≤ outBs.length ∧
      (Eq (outBs.At outPtr) ⋆ R) m ∧
      ∀ (m' : Mem 64),
        (Eq ((spliceBytes outBs pos.toNat bs).At outPtr) ⋆ R) m' →
        Q (pos + BitVec.ofNat 64 bs.length, ()) m'

def jitEmitRel32Spec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (outPtr, pos, fromOff, insLen, toOff, ()) m Q _ =>
    let bs := specRel32 fromOff.toNat insLen.toNat toOff.toNat
    ∃ (outBs : List UInt8) (R : Mem 64 → Prop),
      outBs.length < 2 ^ 64 ∧
      pos.toNat + 4 ≤ outBs.length ∧
      (Eq (outBs.At outPtr) ⋆ R) m ∧
      ∀ (m' : Mem 64),
        (Eq ((spliceBytes outBs pos.toNat bs).At outPtr) ⋆ R) m' →
        Q (pos + 4#64, ()) m'

def jitEmitEntryStubSpec : Spec [i64, i64, i64] [i64] :=
  fun (outPtr, outLen, maxDepth, ()) m Q _ =>
    let bs := specEntryStubBytes outLen.toNat maxDepth.toNat
    ∃ (outBs : List UInt8) (R : Mem 64 → Prop),
      outBs.length < 2 ^ 64 ∧
      jitEntryStubBytesSpec ≤ outBs.length ∧
      (Eq (outBs.At outPtr) ⋆ R) m ∧
      ∀ (m' : Mem 64),
        (Eq ((spliceBytes outBs 0 bs).At outPtr) ⋆ R) m' →
        Q (BitVec.ofNat 64 jitEntryStubBytesSpec, ()) m'

def jitEmitFnPrologueSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (outPtr, pos, numArgs, numRegs, ()) m Q _ =>
    let bs := specFnPrologueBytes numArgs.toNat numRegs.toNat
    ∃ (outBs : List UInt8) (R : Mem 64 → Prop),
      outBs.length < 2 ^ 64 ∧
      pos.toNat + bs.length ≤ outBs.length ∧
      (Eq (outBs.At outPtr) ⋆ R) m ∧
      ∀ (m' : Mem 64),
        (Eq ((spliceBytes outBs pos.toNat bs).At outPtr) ⋆ R) m' →
        Q (pos + BitVec.ofNat 64 bs.length, ()) m'

def jitEmitFuelPrefixSpec : Spec [i64, i64] [i64] :=
  fun (outPtr, pos, ()) m Q _ =>
    let bs := specFuelPrefixBytes pos.toNat
    ∃ (outBs : List UInt8) (R : Mem 64 → Prop),
      outBs.length < 2 ^ 64 ∧
      pos.toNat + jitFuelPrefixBytesSpec ≤ outBs.length ∧
      (Eq (outBs.At outPtr) ⋆ R) m ∧
      ∀ (m' : Mem 64),
        (Eq ((spliceBytes outBs pos.toNat bs).At outPtr) ⋆ R) m' →
        Q (pos + BitVec.ofNat 64 jitFuelPrefixBytesSpec, ()) m'

def jitBinopBytesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (op, dst, src1, src2, ()) m Q _ =>
    Q (BitVec.ofNat 64 (binOpBytesSpec
      { op := op.toNat, dst := dst.toNat, src1 := src1.toNat, src2 := src2.toNat, imm := 0 }),
      ()) m

def jitInstrBytesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (op, dst, src1, src2, ()) m Q _ =>
    Q (BitVec.ofNat 64 (instrBytesSpec
      { op := op.toNat, dst := dst.toNat, src1 := src1.toNat, src2 := src2.toNat, imm := 0 }),
      ()) m

def jitEmitBinopSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (outPtr, pos, op, dst, src1, src2, ()) m Q _ =>
    let ins : Instr0 :=
      { op := op.toNat, dst := dst.toNat, src1 := src1.toNat, src2 := src2.toNat, imm := 0 }
    let bs := specBinOpBytes ins
    ∃ (outBs : List UInt8) (R : Mem 64 → Prop),
      outBs.length < 2 ^ 64 ∧
      pos.toNat + bs.length ≤ outBs.length ∧
      (Eq (outBs.At outPtr) ⋆ R) m ∧
      ∀ (m' : Mem 64),
        (Eq ((spliceBytes outBs pos.toNat bs).At outPtr) ⋆ R) m' →
        Q (pos + BitVec.ofNat 64 bs.length, ()) m'

def jitEmitCallSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (outPtr, pos, dst, src1, src2, callTgt, ()) m Q _ =>
    let ins : Instr0 :=
      { op := opCall, dst := dst.toNat, src1 := src1.toNat, src2 := src2.toNat, imm := 0 }
    let bs := specCallBytes pos.toNat ins callTgt.toNat
    ∃ (outBs : List UInt8) (R : Mem 64 → Prop),
      outBs.length < 2 ^ 64 ∧
      pos.toNat + bs.length ≤ outBs.length ∧
      (Eq (outBs.At outPtr) ⋆ R) m ∧
      ∀ (m' : Mem 64),
        (Eq ((spliceBytes outBs pos.toNat bs).At outPtr) ⋆ R) m' →
        Q (pos + BitVec.ofNat 64 bs.length, ()) m'

def jitEmitInstrBodySpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (outPtr, pos, w, jmpTgt, callTgt, ()) m Q _ =>
    let ins := decodeInstr0 w.toNat
    let bs := specInstrBodyBytes pos.toNat ins jmpTgt.toNat callTgt.toNat
    ∃ (outBs : List UInt8) (R : Mem 64 → Prop),
      outBs.length < 2 ^ 64 ∧
      pos.toNat + bs.length ≤ outBs.length ∧
      (Eq (outBs.At outPtr) ⋆ R) m ∧
      ∀ (m' : Mem 64),
        (Eq ((spliceBytes outBs pos.toNat bs).At outPtr) ⋆ R) m' →
        Q (pos + BitVec.ofNat 64 bs.length, ()) m'

def jitEmitInstrSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (outPtr, pos, w, jmpTgt, callTgt, ()) m Q _ =>
    let ins := decodeInstr0 w.toNat
    let bs := specInstrBytes pos.toNat ins jmpTgt.toNat callTgt.toNat
    ∃ (outBs : List UInt8) (R : Mem 64 → Prop),
      outBs.length < 2 ^ 64 ∧
      pos.toNat + bs.length ≤ outBs.length ∧
      (Eq (outBs.At outPtr) ⋆ R) m ∧
      ∀ (m' : Mem 64),
        (Eq ((spliceBytes outBs pos.toNat bs).At outPtr) ⋆ R) m' →
        Q (pos + BitVec.ofNat 64 bs.length, ()) m'

/-- Post-Pass-1 layout invariant on `workWs` for materialized module `M` (`WsHolds workWs M`):
stores `fnStartOffSpec M fi` at `2 * mCap + fi` and `instrStartOffSpec M fi pc` at
`mCap + fnWordOff M.fns fi + 1 + pc`, keeping `workWs[0..mWords)` untouched. -/
def Pass1WorkOk (M : FlatMod0) (mCap : Nat) (workWs : List (BitVec 64)) : Prop :=
  WsHolds workWs M ∧
  (encodeMod0Words M).length ≤ mCap ∧
  2 * mCap + M.fns.length ≤ workWs.length ∧
  (∀ fi, fi < M.fns.length →
    workWs[2 * mCap + fi]?.getD 0#64 = BitVec.ofNat 64 (fnStartOffSpec M fi)) ∧
  (∀ fi fn pc ins,
    getFn? M.fns fi = some fn →
    getInstr? fn.code pc = some ins →
    workWs[mCap + fnWordOff M.fns fi + 1 + pc]?.getD 0#64 =
      BitVec.ofNat 64 (instrStartOffSpec M fi pc))

def jitX64Pass1Spec : Spec [i64, i64, i64] [i64] :=
  fun (workPtr, mCap, numFns, ()) m Q _ =>
    ∃ (M : FlatMod0) (workWs : List (BitVec 64)) (R : Mem 64 → Prop),
      WsHolds workWs M ∧
      JitModOk M ∧
      (encodeMod0Words M).length ≤ mCap.toNat ∧
      numFns = BitVec.ofNat 64 M.fns.length ∧
      2 * mCap.toNat + M.fns.length ≤ workWs.length ∧
      8 * workWs.length < 2 ^ 64 ∧
      (array64 workPtr workWs ⋆ R) m ∧
      ∀ (workWs' : List (BitVec 64)) (m' : Mem 64),
        workWs'.length = workWs.length →
        Pass1WorkOk M mCap.toNat workWs' →
        (array64 workPtr workWs' ⋆ R) m' →
        Q (BitVec.ofNat 64 (totalBytesSpec M), ()) m'

def jitX64Pass2Spec : Spec [i64, i64, i64] [i64] :=
  fun (workPtr, mCap, outPtr, ()) m Q _ =>
    ∃ (M : FlatMod0) (outBs : List UInt8) (workWs : List (BitVec 64)) (R : Mem 64 → Prop),
      JitModOk M ∧
      Pass1WorkOk M mCap.toNat workWs ∧
      totalBytesSpec M < jitMaxBytesSpec ∧
      outBs.length < 2 ^ 64 ∧
      (specLowerModBytes M).length ≤ outBs.length ∧
      8 * workWs.length < 2 ^ 64 ∧
      (Eq (outBs.At outPtr) ⋆ array64 workPtr workWs ⋆ R) m ∧
      ∀ (m' : Mem 64),
        (Eq ((spliceBytes outBs 0 (specLowerModBytes M)).At outPtr) ⋆
          array64 workPtr workWs ⋆ R) m' →
        Q (BitVec.ofNat 64 (specLowerModBytes M).length, ()) m'

def jitX64EmitLqb0Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (modPtr, modLen, outPtr, outCap, workPtr, workCapBytes, ()) m Q _ =>
    ∃ (progBs outBs : List UInt8) (workWs : List (BitVec 64)) (R : Mem 64 → Prop),
      progBs.length = modLen.toNat ∧
      progBs.length < maxArenaLen ∧
      outBs.length = outCap.toNat ∧
      outBs.length < 2 ^ 64 ∧
      4 ≤ workWs.length ∧
      workCapBytes.toNat = 8 * workWs.length ∧
      8 * workWs.length < 2 ^ 64 ∧
      (Eq (progBs.At modPtr) ⋆ Eq (outBs.At outPtr) ⋆ array64 workPtr workWs ⋆ R) m ∧
      ∀ (rc : BitVec 64) (outBs' : List UInt8) (workWs' : List (BitVec 64)) (m' : Mem 64),
        outBs'.length = outBs.length →
        workWs'.length = workWs.length →
        SpecEmitWorkRel progBs outCap.toNat workWs.length rc.toNat (metaOfWords workWs') outBs' →
        (Eq (progBs.At modPtr) ⋆ Eq (outBs'.At outPtr) ⋆ array64 workPtr workWs' ⋆ R) m' →
        Q (rc, ()) m'

def jitX64BackendSpecs : List SpecEntry :=
  [ ⟨"jit_emit_le", [i64, i64, i64, i64], [i64], jitEmitLeSpec, true⟩
  , ⟨"jit_slot_disp_bytes", [i64], [i64], jitSlotDispBytesSpec, true⟩
  , ⟨"jit_emit_r15_op", [i64, i64, i64, i64, i64], [i64], jitEmitR15OpSpec, true⟩
  , ⟨"jit_emit_rel32", [i64, i64, i64, i64, i64], [i64], jitEmitRel32Spec, true⟩
  , ⟨"jit_emit_entry_stub", [i64, i64, i64], [i64], jitEmitEntryStubSpec, true⟩
  , ⟨"jit_emit_fn_prologue", [i64, i64, i64, i64], [i64], jitEmitFnPrologueSpec, true⟩
  , ⟨"jit_emit_fuel_prefix", [i64, i64], [i64], jitEmitFuelPrefixSpec, true⟩
  , ⟨"jit_binop_bytes", [i64, i64, i64, i64], [i64], jitBinopBytesSpec, true⟩
  , ⟨"jit_instr_bytes", [i64, i64, i64, i64], [i64], jitInstrBytesSpec, true⟩
  , ⟨"jit_emit_binop", [i64, i64, i64, i64, i64, i64], [i64], jitEmitBinopSpec, true⟩
  , ⟨"jit_emit_call", [i64, i64, i64, i64, i64, i64], [i64], jitEmitCallSpec, true⟩
  , ⟨"jit_emit_op_body", [i64, i64, i64, i64, i64], [i64], jitEmitInstrBodySpec, true⟩
  , ⟨"jit_emit_instr", [i64, i64, i64, i64, i64], [i64], jitEmitInstrSpec, true⟩
  , ⟨"jit_x64_pass1", [i64, i64, i64], [i64], jitX64Pass1Spec, true⟩
  , ⟨"jit_x64_pass2", [i64, i64, i64], [i64], jitX64Pass2Spec, true⟩
  , ⟨"jit_x64_emit_lqb0", [i64, i64, i64, i64, i64, i64], [i64], jitX64EmitLqb0Spec, true⟩ ]

def emitC0Specs : List SpecEntry :=
  sfiWrapC0Specs ++ jitX64BackendSpecs

abbrev emitC0Env : Env := Env.ofTable emitC0Specs

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0
