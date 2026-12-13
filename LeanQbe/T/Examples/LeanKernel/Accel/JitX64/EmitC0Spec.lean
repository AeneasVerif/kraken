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
public import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec
public import LeanQbe.T.Examples.LeanKernel.Accel.SfiWrap

/-!
# Pure Mathematical & Separation-Logic Specifications for `EmitC0` (`JitX64.EmitC0Spec`)

Architecture-free (`0` `Amd64`/`Arm64`/`Kraken` imports, `0` proof tactics, `0` `EmitC0Program`
imports) specifications for all 19 functions of `emitC0_module`:
1. Pure `List UInt8` byte codecs (`u64LeBytes`, `spliceBytes`, `encodeBytesU8`, `decodeU64LE`) and
   wire-header predicate `ValidHeaderMod` referencing `Lqb0.lqb0Magic` (`0x4142514C`) symbolically.
2. Pure `List UInt8` byte-emission specification `specLowerModBytes : FlatMod0 → List UInt8`
   matching `JitX64.Lower.encodeJitInstrs (lowerMod m)` byte-for-byte (proven in `EmitC0Bridge`).
3. Per-function `Spec` contracts (`jitLoadLe64Spec` .. `jitX64EmitLqb0Spec`), `emitC0Specs`, and
   `emitC0Env`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.LeanKernel.Accel

@[expose] public section

/-! ## 1. Status Constants, Layout Bounds, & Pure Byte Codecs -/

abbrev emitC0StatusOk : BitVec 64 := 0#64
abbrev emitC0StatusTooLarge : BitVec 64 := 1#64
abbrev emitC0StatusBufTooSmall : BitVec 64 := 2#64

abbrev jitEntryStubBytesSpec : Nat := 159
abbrev jitTrapOffSpec : Nat := 133
abbrev jitMaxBytesSpec : Nat := 2 ^ 30
abbrev jitTrapModBytesSpec : Nat := 203

def bytesToNats (bs : List UInt8) : List Nat :=
  bs.map UInt8.toNat

def encodeBytesU8 (bs : List UInt8) : Nat :=
  encodeBytesNat (bytesToNats bs)

def decodeU64LE (bs : List UInt8) : Nat :=
  loadLE (bytesToNats bs) 0 8

/-- Encode the low `w` little-endian bytes of `val : Nat`. -/
def u64LeBytes (val : Nat) : Nat → List UInt8
  | 0 => []
  | k + 1 => UInt8.ofNat (val % 256) :: u64LeBytes (val / 256) k

/-- Replace `bs.length` bytes starting at byte offset `pos` in `outBs`. -/
def spliceBytes (outBs : List UInt8) (pos : Nat) (bs : List UInt8) : List UInt8 :=
  outBs.take pos ++ bs ++ outBs.drop (pos + bs.length)

/-- Required `work_words` (`u64` word count) for `jit_x64_emit_lqb0`. -/
def requiredEmitWorkWords (modLen : Nat) : Nat :=
  max 1 (1 + 2 * (modLen / 8))

/-- Validated decoded module with passing `headerOk` over raw wire bytes `progBs`. -/
def ValidHeaderMod (progBs : List UInt8) (m : FlatMod0) : Prop :=
  progBs.length < maxArenaLen ∧
  decodeMod0 (encodeBytesU8 progBs) = some m ∧
  headerOk m = true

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

def instrBytesSpec (ins : Instr0) : Nat :=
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

def specEntryStubBytes (maxDepth : Nat) : List UInt8 :=
  u64LeBytes 0x5641554154415553 8 ++
  u64LeBytes 0xCD8948D389485741 8 ++
  u64LeBytes 0x41107E8D4DC6894D 8 ++
  u64LeBytes 0xBC 1 ++
  u64LeBytes (maxDepth % u32Mod) 4 ++
  u64LeBytes 0x8948DA8948E58949 8 ++
  u64LeBytes 0x17840F00F98348F1 8 ++
  u64LeBytes 0x8807B60F48000000 8 ++
  u64LeBytes 0xC2834801C7834802 8 ++
  u64LeBytes 0xFFDFE901E9834801 8 ++
  u64LeBytes 0x00000007C749FFFF 8 ++
  u64LeBytes 0x7789490877894900 8 ++
  u64LeBytes 0xF08948184F894D10 8 ++
  u64LeBytes 0x4820478949C8014C 8 ++
  u64LeBytes 0x578949C22948EA89 8 ++
  u64LeBytes 0xC7490000002CE828 8 ++
  u64LeBytes 0x415F410000000006 8 ++
  u64LeBytes 0xC35B5D5C415D415E 8 ++
  u64LeBytes 0xB80000000106C749 8 ++
  u64LeBytes 0x41EC894C00000000 8 ++
  u64LeBytes 0x5D5C415D415E415F 8 ++
  u64LeBytes 0xC35B 2

def specFnPrologueBytes (na nr : Nat) : List UInt8 :=
  specR15Op 0x8D 7 na ++
  u64LeBytes 0xB9 1 ++
  u64LeBytes ((BitVec.ofNat 64 nr - BitVec.ofNat 64 na).toNat % u32Mod) 4 ++
  u64LeBytes 0x0014840F00F98348 8 ++
  u64LeBytes 0x00000007C7480000 8 ++
  u64LeBytes 0xE9834808C7834800 8 ++
  u64LeBytes 0xFFFFFFE2E901 6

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

def specInstrBytes (cur : Nat) (ins : Instr0) (jmpTgt callTgt : Nat) : List UInt8 :=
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
  specEntryStubBytes m.maxDepth ++ specLowerFnsBytes m 0 jitEntryStubBytesSpec m.fns

/-- Canonical `sfiWrap`-guarded target module decoded from raw wire bytes `progBs`
(mapping invalid wire bytes or invalid headers to `trapMod0`). -/
def targetModOfBytes (progBs : List UInt8) : FlatMod0 :=
  match decodeMod0 (encodeBytesU8 progBs) with
  | none => trapMod0
  | some p => sfiWrap p

/-- Exact top-level relational contract for `jit_x64_emit_lqb0`. -/
def EmitC0Rel (progBs : List UInt8) (outCap workWords : Nat)
    (rc : BitVec 64) (outBs outLenWord : List UInt8) : Prop :=
  let m := targetModOfBytes progBs
  let codeBs := specLowerModBytes m
  let totalW := progBs.length / 8
  outBs.length = outCap ∧
  outLenWord.length = 8 ∧
  if workWords < 1 then
    rc = emitC0StatusBufTooSmall
  else
    match decodeMod0 (encodeBytesU8 progBs) with
    | none =>
      if outCap < jitTrapModBytesSpec then
        rc = emitC0StatusBufTooSmall
      else
        rc = emitC0StatusOk ∧
        decodeU64LE outLenWord = jitTrapModBytesSpec ∧
        outBs.take jitTrapModBytesSpec = specLowerModBytes trapMod0
    | some p =>
      if progBs.length < maxArenaLen && headerOk p then
        if workWords < 1 + 2 * totalW then
          rc = emitC0StatusBufTooSmall
        else if jitMaxBytesSpec ≤ totalBytesSpec m then
          rc = emitC0StatusTooLarge
        else if outCap < totalBytesSpec m then
          rc = emitC0StatusBufTooSmall
        else
          rc = emitC0StatusOk ∧
          decodeU64LE outLenWord = codeBs.length ∧
          outBs.take codeBs.length = codeBs
      else
        if outCap < jitTrapModBytesSpec then
          rc = emitC0StatusBufTooSmall
        else
          rc = emitC0StatusOk ∧
          decodeU64LE outLenWord = jitTrapModBytesSpec ∧
          outBs.take jitTrapModBytesSpec = specLowerModBytes trapMod0

/-! ## 4. Per-Function `Spec` Contracts (`jit_load_le64` .. `jit_x64_emit_lqb0`) -/

def jitLoadLe64Spec : Spec [i64, i64] [i64] :=
  fun (bufPtr, byteOff, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      bs.length ≤ 2 ^ 64 ∧
      byteOff.toNat + 8 ≤ bs.length ∧
      (Eq (bs.At bufPtr) ⋆ R) m ∧
      Q (BitVec.ofNat 64 (loadLE (bytesToNats bs) byteOff.toNat 8), ()) m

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

def jitEmitEntryStubSpec : Spec [i64, i64] [i64] :=
  fun (outPtr, maxDepth, ()) m Q _ =>
    let bs := specEntryStubBytes maxDepth.toNat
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

def jitValidateHeaderModSpec : Spec [i64, i64] [i64] :=
  fun (modPtr, modLen, ()) m Q _ =>
    ∃ (progBs : List UInt8) (R : Mem 64 → Prop),
      progBs.length = modLen.toNat ∧
      (Eq (progBs.At modPtr) ⋆ R) m ∧
      (∀ p, ValidHeaderMod progBs p → Q (1#64, ()) m) ∧
      ((∀ p, ¬ ValidHeaderMod progBs p) → Q (0#64, ()) m)

def fnWordOffAux : List FlatFn0 → Nat → Nat → Nat
  | [], acc, _ => acc
  | _, acc, 0 => acc
  | fn :: rest, acc, i + 1 => fnWordOffAux rest (acc + 1 + fn.code.length) i

def fnWordOff (fns : List FlatFn0) (i : Nat) : Nat :=
  fnWordOffAux fns 2 i

def jitFindFnSpec : Spec [i64, i64] [i64] :=
  fun (modPtr, targetIdx, ()) m Q _ =>
    ∃ (progBs : List UInt8) (p : FlatMod0) (R : Mem 64 → Prop),
      ValidHeaderMod progBs p ∧
      targetIdx.toNat < p.fns.length ∧
      (Eq (progBs.At modPtr) ⋆ R) m ∧
      Q (BitVec.ofNat 64 (fnWordOff p.fns targetIdx.toNat), ()) m

def jitInstrValidRawSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (modPtr, numFns, nr, codeLen, w, ()) m Q _ =>
    ∃ (progBs : List UInt8) (p : FlatMod0) (fn : FlatFn0) (R : Mem 64 → Prop),
      ValidHeaderMod progBs p ∧
      fn.numRegs < 2 ^ 64 ∧
      fn.code.length < 2 ^ 64 ∧
      numFns = BitVec.ofNat 64 p.fns.length ∧
      nr = BitVec.ofNat 64 fn.numRegs ∧
      codeLen = BitVec.ofNat 64 fn.code.length ∧
      (Eq (progBs.At modPtr) ⋆ R) m ∧
      Q (if instrValidRaw p.fns fn (decodeInstr0 w.toNat) then 1#64 else 0#64, ()) m

def jitIsGuardedOpSpec : Spec [i64] [i64] :=
  fun (op, ()) m Q _ =>
    Q (if isGuardedOp op.toNat then 1#64 else 0#64, ()) m

def jitMemWidthSpec : Spec [i64] [i64] :=
  fun (op, ()) m Q _ =>
    Q (BitVec.ofNat 64 (memOpWidth op.toNat), ()) m

def jitIsModuleOkSpec : Spec [i64, i64] [i64] :=
  fun (modPtr, numFns, ()) m Q _ =>
    ∃ (progBs : List UInt8) (p : FlatMod0) (R : Mem 64 → Prop),
      ValidHeaderMod progBs p ∧
      numFns = BitVec.ofNat 64 p.fns.length ∧
      (Eq (progBs.At modPtr) ⋆ R) m ∧
      Q (if moduleOkBool p then 1#64 else 0#64, ()) m

/-- Post-Pass-1 layout invariant on `workWords`: stores `fnStartOffSpec (sfiWrap p) fi` at
`1 + totalW + fi` and the starting byte offset of original `(fnIdx, pc)` inside `sfiWrap p` at
`1 + fnWordOff p.fns fnIdx + 1 + pc`. -/
def Pass1WorkOk (p : FlatMod0) (totalW : Nat) (workWords : List (BitVec 64)) : Prop :=
  let m := sfiWrap p
  workWords.length ≥ 1 + 2 * totalW ∧
  (∀ fi, fi < p.fns.length →
    workWords[1 + totalW + fi]?.getD 0#64 = BitVec.ofNat 64 (fnStartOffSpec m fi)) ∧
  (∀ fi fn pc ins,
    getFn? p.fns fi = some fn →
    getInstr? fn.code pc = some ins →
    let wrapPc := if moduleOkBool p then pc else nthNat (pcMap p.fns fn) pc
    workWords[1 + fnWordOff p.fns fi + 1 + pc]?.getD 0#64 =
      BitVec.ofNat 64 (instrStartOffSpec m fi wrapPc))

def jitX64Pass1Spec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (modPtr, totalW, numFns, wrapMode, workPtr, ()) m Q _ =>
    ∃ (progBs : List UInt8) (p : FlatMod0) (workWs : List (BitVec 64)) (R : Mem 64 → Prop),
      ValidHeaderMod progBs p ∧
      totalW = BitVec.ofNat 64 (progBs.length / 8) ∧
      numFns = BitVec.ofNat 64 p.fns.length ∧
      wrapMode = (if moduleOkBool p then 0#64 else 1#64) ∧
      1 + 2 * (progBs.length / 8) ≤ workWs.length ∧
      8 * workWs.length < 2 ^ 64 ∧
      (Eq (progBs.At modPtr) ⋆ array64 workPtr workWs ⋆ R) m ∧
      ∀ (workWs' : List (BitVec 64)) (m' : Mem 64),
        workWs'.length = workWs.length →
        Pass1WorkOk p (progBs.length / 8) workWs' →
        (Eq (progBs.At modPtr) ⋆ array64 workPtr workWs' ⋆ R) m' →
        Q (BitVec.ofNat 64 (totalBytesSpec (sfiWrap p)), ()) m'

def jitX64Pass2Spec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (modPtr, totalW, wrapMode, outPtr, workPtr, ()) m Q _ =>
    ∃ (progBs : List UInt8) (p : FlatMod0) (outBs : List UInt8)
      (workWs : List (BitVec 64)) (R : Mem 64 → Prop),
      ValidHeaderMod progBs p ∧
      let codeBs := specLowerModBytes (sfiWrap p)
      totalW = BitVec.ofNat 64 (progBs.length / 8) ∧
      wrapMode = (if moduleOkBool p then 0#64 else 1#64) ∧
      Pass1WorkOk p (progBs.length / 8) workWs ∧
      totalBytesSpec (sfiWrap p) < jitMaxBytesSpec ∧
      outBs.length < 2 ^ 64 ∧
      codeBs.length ≤ outBs.length ∧
      8 * workWs.length < 2 ^ 64 ∧
      (Eq (progBs.At modPtr) ⋆ Eq (outBs.At outPtr) ⋆ array64 workPtr workWs ⋆ R) m ∧
      ∀ (m' : Mem 64),
        (Eq (progBs.At modPtr) ⋆ Eq ((spliceBytes outBs 0 codeBs).At outPtr) ⋆
          array64 workPtr workWs ⋆ R) m' →
        Q (BitVec.ofNat 64 codeBs.length, ()) m'

def jitX64EmitLqb0Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (modPtr, modLen, outPtr, outCap, workPtr, workWords, ()) m Q _ =>
    ∃ (progBs outBs : List UInt8) (workWs : List (BitVec 64)) (R : Mem 64 → Prop),
      progBs.length = modLen.toNat ∧
      outBs.length = outCap.toNat ∧
      workWs.length = workWords.toNat ∧
      progBs.length < 2 ^ 64 ∧
      outBs.length < 2 ^ 64 ∧
      8 * workWs.length < 2 ^ 64 ∧
      (Eq (progBs.At modPtr) ⋆ Eq (outBs.At outPtr) ⋆ array64 workPtr workWs ⋆ R) m ∧
      ∀ (rc : BitVec 64) (outBs' : List UInt8) (workWs' : List (BitVec 64)) (m' : Mem 64),
        workWs'.length = workWs.length →
        EmitC0Rel progBs outCap.toNat workWords.toNat rc outBs'
          (u64LeBytes (workWs'[0]?.getD 0#64).toNat 8) →
        (Eq (progBs.At modPtr) ⋆ Eq (outBs'.At outPtr) ⋆ array64 workPtr workWs' ⋆ R) m' →
        Q (rc, ()) m'

def emitC0Specs : List SpecEntry :=
  [ ⟨"jit_load_le64", [i64, i64], [i64], jitLoadLe64Spec, true⟩
  , ⟨"jit_emit_le", [i64, i64, i64, i64], [i64], jitEmitLeSpec, true⟩
  , ⟨"jit_slot_disp_bytes", [i64], [i64], jitSlotDispBytesSpec, true⟩
  , ⟨"jit_emit_r15_op", [i64, i64, i64, i64, i64], [i64], jitEmitR15OpSpec, true⟩
  , ⟨"jit_emit_rel32", [i64, i64, i64, i64, i64], [i64], jitEmitRel32Spec, true⟩
  , ⟨"jit_emit_entry_stub", [i64, i64], [i64], jitEmitEntryStubSpec, true⟩
  , ⟨"jit_emit_fn_prologue", [i64, i64, i64, i64], [i64], jitEmitFnPrologueSpec, true⟩
  , ⟨"jit_binop_bytes", [i64, i64, i64, i64], [i64], jitBinopBytesSpec, true⟩
  , ⟨"jit_instr_bytes", [i64, i64, i64, i64], [i64], jitInstrBytesSpec, true⟩
  , ⟨"jit_emit_binop", [i64, i64, i64, i64, i64, i64], [i64], jitEmitBinopSpec, true⟩
  , ⟨"jit_emit_call", [i64, i64, i64, i64, i64, i64], [i64], jitEmitCallSpec, true⟩
  , ⟨"jit_emit_instr", [i64, i64, i64, i64, i64], [i64], jitEmitInstrSpec, true⟩
  , ⟨"jit_validate_header_mod", [i64, i64], [i64], jitValidateHeaderModSpec, true⟩
  , ⟨"jit_find_fn", [i64, i64], [i64], jitFindFnSpec, true⟩
  , ⟨"jit_instr_valid_raw", [i64, i64, i64, i64, i64], [i64], jitInstrValidRawSpec, true⟩
  , ⟨"jit_is_guarded_op", [i64], [i64], jitIsGuardedOpSpec, true⟩
  , ⟨"jit_mem_width", [i64], [i64], jitMemWidthSpec, true⟩
  , ⟨"jit_is_module_ok", [i64, i64], [i64], jitIsModuleOkSpec, true⟩
  , ⟨"jit_x64_pass1", [i64, i64, i64, i64, i64], [i64], jitX64Pass1Spec, true⟩
  , ⟨"jit_x64_pass2", [i64, i64, i64, i64, i64], [i64], jitX64Pass2Spec, true⟩
  , ⟨"jit_x64_emit_lqb0", [i64, i64, i64, i64, i64, i64], [i64], jitX64EmitLqb0Spec, true⟩ ]

abbrev emitC0Env : Env := Env.ofTable emitC0Specs

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0
