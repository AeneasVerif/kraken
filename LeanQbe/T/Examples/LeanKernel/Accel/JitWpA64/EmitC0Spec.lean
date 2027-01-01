/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWp.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.Lower

/-!
# Specifications & Word-Level Reference for the Mode-V C0 AArch64 Emitter (`JitWpA64.EmitC0Spec`)

Zero proofs, zero ISA semantics, zero `SfiWrapC0`:
1. **Output buffer model**: `wpWordLE` / `wpWordsLE`, `wpOutWords`, `wpEmitPre`.
2. **Word-level reference** (`wpRefStubWords`, `wpRefPrologueWords`, `wpRefBinopWords`,
   `wpRefMemWords`, `wpRefCallWords`, `wpRefInstrWords`, `wpRefFnsWords`) mirroring
   `JitWpA64.EmitC0` bit-for-bit.
3. **Linear table layout**: `fnInstrOff`, `totalInstrs`, `FnTblOk`, `InsTblOk`,
   `requiredWpWsWords`.
4. **Stage-T2 4-word metadata contract**: `wpDecodeJitEmitMeta`, `wpMetaOfWords`,
   `JitWpEmitMetaRel`, `JitWpEmitWorkRel`.
5. Per-function `Spec` contracts for all 17 functions (`3` `CoreVM` + `14` Mode-V backend)
   in `jitWpA64EmitSpecs` / `jitWpA64EmitEnv`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.JitA64
open Kraken.AArch64

@[expose] public section

/-! ## 1. Output Buffer Model -/

/-- Little-endian bytes of the low 32 bits of `w`. -/
def wpWordLE (w : Nat) : List Nat :=
  [w % 256, w / 256 % 256, w / 65536 % 256, w / 16777216 % 256]

/-- Little-endian bytes of a list of 32-bit instruction words. -/
def wpWordsLE : List Nat → List Nat
  | [] => []
  | w :: ws => wpWordLE w ++ wpWordsLE ws

/-- The first `4 * X.length` bytes of `outBs` hold the little-endian words `X`. -/
def wpOutWords (outBs : List UInt8) (X : List Nat) : Prop :=
  4 * X.length ≤ outBs.length ∧ (CoreVM.bytesToNats outBs).take (4 * X.length) = wpWordsLE X

/-- Generic emitter contract: with words `X` (`X.length = cur`) already emitted into
`outBs`, append `chunk` (requires `4 * (cur + chunk.length) ≤ outBs.length`). -/
def wpEmitPre (outPtr : BitVec 64) (cur : Nat) (chunk : List Nat) (m : Mem 64)
    (Q : Tup Val [] → Mem 64 → Prop) : Prop :=
  ∃ (outBs : List UInt8) (X : List Nat) (R : Mem 64 → Prop),
    wpOutWords outBs X ∧
    X.length = cur ∧
    4 * (cur + chunk.length) ≤ outBs.length ∧
    outBs.length ≤ 2 ^ 64 ∧
    (Eq (outBs.At outPtr) ⋆ R) m ∧
    ∀ (outBs' : List UInt8) (m' : Mem 64),
      outBs'.length = outBs.length →
      wpOutWords outBs' (X ++ chunk) →
      (Eq (outBs'.At outPtr) ⋆ R) m' →
      Q () m'

/-- Encoded 32-bit word of one lowered instruction (`0` on encoder failure). -/
def wpEncWord (ins : Instr) : Nat :=
  match encodeJitInstr ins with
  | .ok w => w.toNat
  | .error _ => 0

/-- Encoded 32-bit words of a lowered instruction list. -/
def wpEncWords (L : List Instr) : List Nat :=
  L.map wpEncWord

/-! ## 2. Word-Level Reference Mirroring `JitWpA64.EmitC0` -/

/-- 26-bit PC-relative word displacement field from instruction index `fromIdx` to `toIdx`. -/
def wpBDisp (fromIdx toIdx : Nat) : Nat :=
  (((toIdx : Int) - (fromIdx : Int)) % 67108864).toNat

/-- Words of the compact 37-instruction Mode-V entry stub (`lowerWpEntryStub`). -/
def wpRefStubWords (outLen : Nat) : List Nat :=
  [ 0xD10083FF, 0xA9005BF3, 0xA9017BFD, 0xAA0203F3, 0xAA0403F6,
    0xAA0003E9, 0xAA1303EA, 0xAA0103EB,
    0xB40000EB, 0x3940012C, 0x3900014C, 0x91000529, 0x9100054A, 0xD100056B, 0x17FFFFFA,
    0xCB01006B, 0xD280000C, 0xB40000AB, 0x3900014C, 0x9100054A, 0xD100056B, 0x17FFFFFC,
    0xF90002DF, 0xF90006C1, 0xF9000AC1,
    0xD2800009 + (outLen % 65536) * 32,
    0xF2A00009 + ((outLen / 65536) % 65536) * 32,
    0xF9000EC9, 0x8B090029, 0xF90012C9, 0xCB09006A, 0xF90016CA,
    0x94000005,
    0xA9405BF3, 0xA9417BFD, 0x910083FF, 0xD65F03C0 ]

/-- Words of the fixed 8-instruction function prologue (`lowerWpFnPrologue`). -/
def wpRefPrologueWords (na nr : Nat) : List Nat :=
  [ 0xF903FEDE, 0x910002CA + na * 8192, 0xD280000B + ((nr - na) % 65536) * 32, 0xB40000AB,
    0xF900015F, 0x9100214A, 0xD100056B, 0x17FFFFFC ]

/-- `LDR X9, [X22, #8 * r]`. -/
def wpLdrX9 (r : Nat) : Nat := 0xF94002C9 + r * 1024

/-- `LDR X10, [X22, #8 * r]`. -/
def wpLdrX10 (r : Nat) : Nat := 0xF94002CA + r * 1024

/-- `STR X9, [X22, #8 * r]`. -/
def wpStrX9 (r : Nat) : Nat := 0xF90002C9 + r * 1024

/-- Middle ALU word of a 4-instruction binary op (`lowerWpBinOp`). -/
def wpAluWord (op : Nat) : Nat :=
  if op = 3 then 0x8B0A0129
  else if op = 4 then 0xCB0A0129
  else if op = 5 then 0x9B0A7D29
  else if op = 6 then 0x9ACA0929
  else if op = 8 then 0x8A0A0129
  else if op = 9 then 0xAA0A0129
  else if op = 10 then 0xCA0A0129
  else if op = 11 then 0x9ACA2129
  else if op = 12 then 0x9ACA2529
  else if op = 13 then 0x9ACA2929
  else 0xD2800009

/-- `CSET X9, cc` word of comparison ops `14..16`. -/
def wpCsetWord (op : Nat) : Nat :=
  if op = 15 then 0x9A9F27E9
  else if op = 16 then 0x9A9FA7E9
  else 0x9A9F17E9

def wpRefBinopWords (ins : Instr0) : List Nat :=
  if ins.op = 7 then
    [wpLdrX9 ins.src1, wpLdrX10 ins.src2, 0x9ACA092B, 0x9B0AA569, wpStrX9 ins.dst]
  else if ins.op = 14 ∨ ins.op = 15 ∨ ins.op = 16 then
    [wpLdrX9 ins.src1, wpLdrX10 ins.src2, 0xEB0A013F, wpCsetWord ins.op, wpStrX9 ins.dst]
  else
    [wpLdrX9 ins.src1, wpLdrX10 ins.src2, wpAluWord ins.op, wpStrX9 ins.dst]

def wpRefMemWords (ins : Instr0) : List Nat :=
  if ins.op ≤ 19 then
    [ wpLdrX9 ins.src1, 0x8B090269,
      if ins.op = 17 then 0x3940012A else if ins.op = 18 then 0xB940012A else 0xF940012A,
      0xF90002CA + ins.dst * 1024 ]
  else
    [ wpLdrX9 ins.src1, wpLdrX10 ins.src2, 0x8B090269,
      if ins.op = 20 then 0x3900012A else if ins.op = 21 then 0xB900012A else 0xF900012A ]

def wpRefCallWords (cur tgt : Nat) (ins : Instr0) : List Nat :=
  [ 0x910002C9 + ins.src1 * 8192, 0x912002CA, 0xD280000B + ins.src2 * 32, 0xB40000EB,
    0xF940012C, 0xF900014C, 0x91002129, 0x9100214A, 0xD100056B, 0x17FFFFFA, 0x912002D6,
    0x94000000 + wpBDisp (cur + 11) tgt, 0xD12002D6, 0xF90002C0 + ins.dst * 1024 ]

/-- Words emitted for one `LQB0` instruction `ins` at AArch64 index `cur` (zero fuel prefix,
zero SFI checks; `op ≥ 27` erases to `[]`). -/
def wpRefInstrWords (cur tgt : Nat) (ins : Instr0) : List Nat :=
  if ins.op = 0 then
    [ 0xD2800009 + (ins.imm % 65536) * 32, 0xF2A00009 + (ins.imm / 65536) * 32,
      wpStrX9 ins.dst ]
  else if ins.op = 1 then
    [ wpLdrX9 ins.dst, 0xF2C00009 + (ins.imm % 65536) * 32,
      0xF2E00009 + (ins.imm / 65536) * 32, wpStrX9 ins.dst ]
  else if ins.op = 2 then [wpLdrX9 ins.src1, wpStrX9 ins.dst]
  else if ins.op ≤ 16 then wpRefBinopWords ins
  else if ins.op ≤ 22 then wpRefMemWords ins
  else if ins.op = 23 then [0x14000000 + wpBDisp cur tgt]
  else if ins.op = 24 then [wpLdrX9 ins.src1, 0xB4000049, 0x14000000 + wpBDisp (cur + 2) tgt]
  else if ins.op = 25 then wpRefCallWords cur tgt ins
  else if ins.op = 26 then [0xF94002C0 + ins.src1 * 1024, 0xF943FEDE, 0xD65F03C0]
  else []

/-- Clamped branch/call target resolved by `jwa_emit_fns` for `ins` at `(fnIdx, cur)` of `m`. -/
def wpRefTgt (m : FlatMod0) (fnIdx cur : Nat) (ins : Instr0) : Nat :=
  match opKind ins.op with
  | .jmp | .jnz => wpJmpTarget m fnIdx cur ins.imm
  | .call => wpCallTarget m cur ins.imm
  | _ => cur

def wpRefCodeWords (m : FlatMod0) (fnIdx : Nat) : Nat → List Instr0 → List Nat
  | _, [] => []
  | cur, ins :: rest =>
    wpRefInstrWords cur (wpRefTgt m fnIdx cur ins) ins ++
      wpRefCodeWords m fnIdx (cur + wpInstrArmLen ins) rest

def wpRefFnsWordsAux (m : FlatMod0) : Nat → Nat → List FlatFn0 → List Nat
  | _, _, [] => []
  | fnIdx, cur, fn :: rest =>
    wpRefPrologueWords fn.numArgs fn.numRegs ++
      wpRefCodeWords m fnIdx (cur + wpFnPrologueLen) fn.code ++
      wpRefFnsWordsAux m (fnIdx + 1) (cur + wpFnArmLen fn) rest

/-- Words of all lowered functions of `m` (everything after the 37-instruction entry stub). -/
def wpRefFnsWords (m : FlatMod0) : List Nat :=
  wpRefFnsWordsAux m 0 wpEntryStubLen m.fns

/-! ## 3. Strictly-Linear Table Layout & Stage-T2 Metadata Relations -/

/-- Starting instruction offset of function `i` inside the flat `ins_tbl` array. -/
def fnInstrOffAux : List FlatFn0 → Nat → Nat → Nat
  | [], acc, _ => acc
  | _, acc, 0 => acc
  | fn :: rest, acc, i + 1 => fnInstrOffAux rest (acc + fn.code.length) i

def fnInstrOff (fns : List FlatFn0) (i : Nat) : Nat :=
  fnInstrOffAux fns 0 i

/-- Total number of `LQB0` instructions across all functions of `fns`. -/
def totalInstrs : List FlatFn0 → Nat
  | [] => 0
  | fn :: rest => fn.code.length + totalInstrs rest

/-- Pass-1 function-start table invariant: `fnTbl[fi] = wpFnStartIdx m fi`. -/
def FnTblOk (m : FlatMod0) (fnTbl : List (BitVec 64)) : Prop :=
  fnTbl.length = m.fns.length ∧
  ∀ fi, fi < m.fns.length →
    fnTbl[fi]?.getD 0#64 = BitVec.ofNat 64 (wpFnStartIdx m fi)

/-- Pass-1 instruction-start table invariant:
`insTbl[fnInstrOff m.fns fi + pc] = wpInstrStartIdx m fi pc`. -/
def InsTblOk (m : FlatMod0) (insTbl : List (BitVec 64)) : Prop :=
  insTbl.length = totalInstrs m.fns ∧
  ∀ fi fn, getFn? m.fns fi = some fn →
    ∀ pc, pc < fn.code.length →
      insTbl[fnInstrOff m.fns fi + pc]?.getD 0#64 =
        BitVec.ofNat 64 (wpInstrStartIdx m fi pc)

/-- Minimum `u64` scratch word count required by `jitwpa64_emit` for a `progLen`-byte module:
`max 4 (progLen / 8)` (strictly linear `1x` `total_words`, covering both `[fn_tbl | ins_tbl]`
and the 4-word `work[0..3]` Stage-T2 metadata header). -/
def requiredWpWsWords (progLen : Nat) : Nat :=
  max 4 (progLen / 8)

/-- Decode the 4-word (`32`-byte) Stage-T2 metadata header written into `work_ptr[0..3]`. -/
def wpDecodeJitEmitMeta (bs : List UInt8) : JitEmitMeta :=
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

/-- Stage-T2 metadata contract specialized to `JitWpA64.Lower.jitWpCompileMod`. -/
abbrev JitWpEmitMetaRel (progBs : List UInt8) (cap rc : Nat)
    (meta_ : JitEmitMeta) (outBs' : List UInt8) : Prop :=
  JitWpEmitMetaRelOf jitWpCompileMod progBs cap rc meta_ outBs'

/-- Total workspace-aware contract of `jitwpa64_emit` for any `workWords ≥ 4`:
- when `requiredWpWsWords progBs.length ≤ workWords`, unconditionally satisfies `JitWpEmitMetaRel`
  (`rc ∈ {0, 1, 2, 4}`);
- when `workWords` is smaller, safely returns `rc = 3` (`WORK_TOO_SMALL`) with zeroed metadata
  (or `rc = 4` / `JitWpEmitMetaRel` for invalid wire streams caught by `lqb0_validate_mod`). -/
def JitWpEmitWorkRel (progBs : List UInt8) (cap workWords rc : Nat)
    (meta_ : JitEmitMeta) (outBs' : List UInt8) : Prop :=
  if requiredWpWsWords progBs.length ≤ workWords then
    JitWpEmitMetaRel progBs cap rc meta_ outBs'
  else
    (rc = emitStatusWorkTooSmall ∧ meta_ = ⟨0, 0, 0, false⟩) ∨
    JitWpEmitMetaRel progBs cap rc meta_ outBs'

/-! ## 4. Per-Function `Spec` Contracts (`14` Mode-V Backend Functions) -/

def jwaArmLenSpec : Spec [i64] [i64] :=
  fun (op, ()) m Q _ =>
    Q (BitVec.ofNat 64 (wpInstrArmLen { op := op.toNat, dst := 0, src1 := 0, src2 := 0, imm := 0 }),
      ()) m

def jwaBuildTablesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (modPtr, numFns, fnTblPtr, insTblPtr, ()) m Q _ =>
    ∃ (progBs : List UInt8) (m0 : FlatMod0) (fnTbl insTbl : List (BitVec 64))
      (R : Mem 64 → Prop),
      ValidModBytes progBs m0 ∧
      numFns.toNat = m0.fns.length ∧
      fnTbl.length = m0.fns.length ∧
      insTbl.length = totalInstrs m0.fns ∧
      (Eq (progBs.At modPtr) ⋆ array64 fnTblPtr fnTbl ⋆ array64 insTblPtr insTbl ⋆ R) m ∧
      ∀ (fnTbl' insTbl' : List (BitVec 64)) (m' : Mem 64),
        FnTblOk m0 fnTbl' →
        InsTblOk m0 insTbl' →
        (Eq (progBs.At modPtr) ⋆ array64 fnTblPtr fnTbl' ⋆ array64 insTblPtr insTbl' ⋆ R) m' →
        Q (BitVec.ofNat 64 (wpTotalArmInstrs m0), ()) m'

def jwaPutSpec : Spec [i64, i64, i64] [] :=
  fun (outPtr, idx, w, ()) m Q _ =>
    wpEmitPre outPtr idx.toNat [w.toNat] m Q

def jwaBwordSpec : Spec [i64, i64, i64] [i64] :=
  fun (base, fromIdx, toIdx, ()) m Q _ =>
    Q (base + BitVec.ofNat 64 (wpBDisp fromIdx.toNat toIdx.toNat), ()) m

def jwaEmitStubSpec : Spec [i64, i64] [] :=
  fun (outPtr, outLen, ()) m Q _ =>
    wpEmitPre outPtr 0 (wpRefStubWords outLen.toNat) m Q

def jwaEmitPrologueSpec : Spec [i64, i64, i64, i64] [] :=
  fun (outPtr, cur, na, nr, ()) m Q _ =>
    na.toNat ≤ nr.toNat ∧ nr.toNat < 256 ∧
    wpEmitPre outPtr cur.toNat (wpRefPrologueWords na.toNat nr.toNat) m Q

def jwaEmitBinopSpec : Spec [i64, i64, i64] [] :=
  fun (outPtr, cur, w, ()) m Q _ =>
    wpEmitPre outPtr cur.toNat (wpRefBinopWords (decodeInstr0 w.toNat)) m Q

def jwaEmitMemSpec : Spec [i64, i64, i64] [] :=
  fun (outPtr, cur, w, ()) m Q _ =>
    wpEmitPre outPtr cur.toNat (wpRefMemWords (decodeInstr0 w.toNat)) m Q

def jwaEmitCallSpec : Spec [i64, i64, i64, i64] [] :=
  fun (outPtr, cur, w, tgt, ()) m Q _ =>
    wpEmitPre outPtr cur.toNat (wpRefCallWords cur.toNat tgt.toNat (decodeInstr0 w.toNat)) m Q

def jwaEmitInstrSpec : Spec [i64, i64, i64, i64] [] :=
  fun (outPtr, cur, w, tgt, ()) m Q _ =>
    wpEmitPre outPtr cur.toNat (wpRefInstrWords cur.toNat tgt.toNat (decodeInstr0 w.toNat)) m Q

def jwaEmitFnsSpec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (modPtr, numFns, fnTblPtr, insTblPtr, outPtr, ()) m Q _ =>
    ∃ (progBs outBs : List UInt8) (X : List Nat) (fnTbl insTbl : List (BitVec 64))
      (m0 : FlatMod0) (R : Mem 64 → Prop),
      ValidModBytes progBs m0 ∧
      numFns.toNat = m0.fns.length ∧
      FnTblOk m0 fnTbl ∧
      InsTblOk m0 insTbl ∧
      wpTotalArmInstrs m0 < wpMaxInstrs ∧
      wpOutWords outBs X ∧
      X.length = wpEntryStubLen ∧
      4 * wpTotalArmInstrs m0 ≤ outBs.length ∧
      outBs.length ≤ 2 ^ 64 ∧
      (Eq (progBs.At modPtr) ⋆ array64 fnTblPtr fnTbl ⋆ array64 insTblPtr insTbl ⋆
        Eq (outBs.At outPtr) ⋆ R) m ∧
      ∀ (outBs' : List UInt8) (m' : Mem 64),
        outBs'.length = outBs.length →
        wpOutWords outBs' (X ++ wpRefFnsWords m0) →
        (Eq (progBs.At modPtr) ⋆ array64 fnTblPtr fnTbl ⋆ array64 insTblPtr insTbl ⋆
          Eq (outBs'.At outPtr) ⋆ R) m' →
        Q () m'

/-- Output relation of `jwa_finish` on validated module `m0` and output capacity `cap`. -/
def WpFinishRel (m0 : FlatMod0) (cap rc : Nat) (outBs' : List UInt8) : Prop :=
  if wpTotalArmInstrs m0 < wpMaxInstrs then
    if 4 * wpTotalArmInstrs m0 ≤ cap then
      rc = emitStatusOk ∧ wpOutWords outBs' (wpRefStubWords m0.outLen ++ wpRefFnsWords m0)
    else
      rc = emitStatusOutTooSmall
  else
    rc = emitStatusCodeTooLarge

def jwaFinishSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (modPtr, outPtr, outCap, workPtr, numFns, n, ()) m Q _ =>
    ∃ (progBs outBs : List UInt8) (fnTbl insTbl : List (BitVec 64))
      (m0 : FlatMod0) (R : Mem 64 → Prop),
      ValidModBytes progBs m0 ∧
      numFns.toNat = m0.fns.length ∧
      FnTblOk m0 fnTbl ∧
      InsTblOk m0 insTbl ∧
      n.toNat = wpTotalArmInstrs m0 ∧
      outBs.length = outCap.toNat ∧
      (Eq (progBs.At modPtr) ⋆ Eq (outBs.At outPtr) ⋆
        array64 workPtr fnTbl ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * m0.fns.length)) insTbl ⋆ R) m ∧
      ∀ (rc : BitVec 64) (outBs' : List UInt8) (m' : Mem 64),
        WpFinishRel m0 outCap.toNat rc.toNat outBs' →
        outBs'.length = outBs.length →
        (Eq (progBs.At modPtr) ⋆ Eq (outBs'.At outPtr) ⋆
          array64 workPtr fnTbl ⋆
          array64 (workPtr + BitVec.ofNat 64 (8 * m0.fns.length)) insTbl ⋆ R) m' →
        Q (rc, ()) m'

def jwaSetMetaSpec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (workPtr, a0, a1, a2, a3, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (R : Mem 64 → Prop),
      4 ≤ ws.length ∧
      (array64 workPtr ws ⋆ R) m ∧
      ∀ (ws' : List (BitVec 64)) (m' : Mem 64),
        ws'.length = ws.length →
        wpMetaOfWords ws' = ⟨a0.toNat, a1.toNat, a2.toNat, a3.toNat != 0⟩ →
        (array64 workPtr ws' ⋆ R) m' →
        Q () m'

/-- Top-level Stage-T2 6-arg `jitwpa64_emit(mod_ptr, mod_len, out_ptr, out_cap, work_ptr,
work_cap_bytes) -> status`. -/
def jitwpa64EmitSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (modPtr, modLen, outPtr, outCap, workPtr, workCapBytes, ()) m Q _ =>
    ∃ (progBs outBs : List UInt8) (ws : List (BitVec 64)) (R : Mem 64 → Prop),
      progBs.length = modLen.toNat ∧
      progBs.length < maxArenaLen ∧
      outBs.length = outCap.toNat ∧
      4 ≤ ws.length ∧
      workCapBytes.toNat = 8 * ws.length ∧
      8 * ws.length < 2 ^ 64 ∧
      (Eq (progBs.At modPtr) ⋆ Eq (outBs.At outPtr) ⋆ array64 workPtr ws ⋆ R) m ∧
      ∀ (rc : BitVec 64) (outBs' : List UInt8) (ws' : List (BitVec 64)) (m' : Mem 64),
        JitWpEmitWorkRel progBs outCap.toNat ws.length rc.toNat (wpMetaOfWords ws') outBs' →
        outBs'.length = outBs.length →
        ws'.length = ws.length →
        (Eq (progBs.At modPtr) ⋆ Eq (outBs'.At outPtr) ⋆ array64 workPtr ws' ⋆ R) m' →
        Q (rc, ()) m'

/-! ## 5. Canonical Composed Specification Table & Environment (`17` Functions) -/

def jitWpA64BackendSpecs : List SpecEntry :=
  [ ⟨"jwa_arm_len", [i64], [i64], jwaArmLenSpec, true⟩
  , ⟨"jwa_build_tables", [i64, i64, i64, i64], [i64], jwaBuildTablesSpec, true⟩
  , ⟨"jwa_put", [i64, i64, i64], [], jwaPutSpec, true⟩
  , ⟨"jwa_bword", [i64, i64, i64], [i64], jwaBwordSpec, true⟩
  , ⟨"jwa_emit_stub", [i64, i64], [], jwaEmitStubSpec, true⟩
  , ⟨"jwa_emit_prologue", [i64, i64, i64, i64], [], jwaEmitPrologueSpec, true⟩
  , ⟨"jwa_emit_binop", [i64, i64, i64], [], jwaEmitBinopSpec, true⟩
  , ⟨"jwa_emit_mem", [i64, i64, i64], [], jwaEmitMemSpec, true⟩
  , ⟨"jwa_emit_call", [i64, i64, i64, i64], [], jwaEmitCallSpec, true⟩
  , ⟨"jwa_emit_instr", [i64, i64, i64, i64], [], jwaEmitInstrSpec, true⟩
  , ⟨"jwa_emit_fns", [i64, i64, i64, i64, i64], [], jwaEmitFnsSpec, true⟩
  , ⟨"jwa_finish", [i64, i64, i64, i64, i64, i64], [i64], jwaFinishSpec, true⟩
  , ⟨"jwa_set_meta", [i64, i64, i64, i64, i64], [], jwaSetMetaSpec, true⟩
  , ⟨"jitwpa64_emit", [i64, i64, i64, i64, i64, i64], [i64], jitwpa64EmitSpec, true⟩ ]

def jitWpA64EmitSpecs : List SpecEntry :=
  [ ⟨"lqb0_load_le", [i64, i64, i64], [i64], lqb0LoadLeSpec, true⟩
  , ⟨"lqb0_store_le", [i64, i64, i64, i64], [], lqb0StoreLeSpec, true⟩
  , ⟨"lqb0_validate_mod", [i64, i64], [i64], lqb0ValidateModSpec, true⟩ ] ++
  jitWpA64BackendSpecs

abbrev jitWpA64EmitEnv : Env := Env.ofTable jitWpA64EmitSpecs

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64
