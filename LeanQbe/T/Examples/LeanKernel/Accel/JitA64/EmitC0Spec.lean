/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.SfiWrapC0.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.Lower

/-!
# Specifications & Word-Level Reference for the C0 AArch64 Emitter (`JitA64.EmitC0Spec`)

Zero proofs, zero ISA semantics:
1. **Output buffer model**: `wordLE` / `wordsLE` little-endian 32-bit word bytes, `OutWords`,
   and `EmitPre`.
2. **Word-level reference** (`refStubWords`, `refPrologueWords`, `refFuelPrefixWords`,
   `refInstrBodyWords`, `refInstrWords`, `refFnsWords`) mirroring `EmitC0` exactly.
3. **Stage T2 4-word metadata contract** (`decodeJitEmitMeta`, `JitEmitMetaRel`, `JitEmitWorkRel`)
   re-exporting `JitCommon.Spec` definitions.
4. Per-function `Spec` contracts for the 15 AArch64 backend functions composed with the 15 shared
   `SfiWrapC0.sfiWrapC0Specs` (`30` total entries in `jitA64EmitSpecs`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitA64

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.SfiWrapC0
open Kraken.AArch64

@[expose] public section

export LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
  (Instr0Fits ModFits JitModOk WsHolds emitMod requiredSfiWsWords wireHeaderOk
   JitEmitMeta emitStatusOk emitStatusCodeTooLarge emitStatusOutTooSmall emitStatusWorkTooSmall
   JitEmitMetaRelOf JitEmitRelOf)

/-! ## 1. Output Buffer Model -/

/-- Little-endian bytes of the low 32 bits of `w`. -/
def wordLE (w : Nat) : List Nat :=
  [w % 256, w / 256 % 256, w / 65536 % 256, w / 16777216 % 256]

/-- Little-endian bytes of a list of 32-bit instruction words. -/
def wordsLE : List Nat → List Nat
  | [] => []
  | w :: ws => wordLE w ++ wordsLE ws

/-- The first `4 * X.length` bytes of `outBs` hold the little-endian words `X`. -/
def OutWords (outBs : List UInt8) (X : List Nat) : Prop :=
  4 * X.length ≤ outBs.length ∧ (CoreVM.bytesToNats outBs).take (4 * X.length) = wordsLE X

/-- Generic emitter contract: with words `X` (`X.length = cur`) already emitted into
`outBs`, append `chunk` (requires `4 * (cur + chunk.length) ≤ outBs.length`). -/
def EmitPre (outPtr : BitVec 64) (cur : Nat) (chunk : List Nat) (m : Mem 64)
    (Q : Tup Val [] → Mem 64 → Prop) : Prop :=
  ∃ (outBs : List UInt8) (X : List Nat) (R : Mem 64 → Prop),
    OutWords outBs X ∧
    X.length = cur ∧
    4 * (cur + chunk.length) ≤ outBs.length ∧
    outBs.length ≤ 2 ^ 64 ∧
    (Eq (outBs.At outPtr) ⋆ R) m ∧
    ∀ (outBs' : List UInt8) (m' : Mem 64),
      outBs'.length = outBs.length →
      OutWords outBs' (X ++ chunk) →
      (Eq (outBs'.At outPtr) ⋆ R) m' →
      Q () m'

/-- Encoded 32-bit word of one lowered instruction (`0` on encoder failure). -/
def encWord (ins : Instr) : Nat :=
  match encodeJitInstr ins with
  | .ok w => w.toNat
  | .error _ => 0

/-- Encoded 32-bit words of a lowered instruction list. -/
def encWords (L : List Instr) : List Nat :=
  L.map encWord

/-! ## 2. Word-Level Reference Mirroring `EmitC0` -/

/-- 26-bit PC-relative word displacement field from instruction index `fromIdx` to `toIdx`. -/
def bDisp (fromIdx toIdx : Nat) : Nat :=
  (((toIdx : Int) - (fromIdx : Int)) % 67108864).toNat

/-- Words of the fixed 64-instruction entry stub (`lowerEntryStub`). -/
def refStubWords (outLen md : Nat) : List Nat :=
  [ 0xD10103FF, 0xA90053F3, 0xA9015BF5, 0xA90263F7, 0xA9037BF9,
    0xAA0203F3, 0xAA0303F4, 0xAA0403F5, 0x91004096,
    0xD2800017 + (md % 65536) * 32, 0xAA0503F8,
    0xAA0003E9, 0xAA1303EA, 0xAA0103EB,
    0xB40000EB, 0x3940012C, 0x3900014C, 0x91000529, 0x9100054A, 0xD100056B, 0x17FFFFFA,
    0xCB01028B, 0xD280000C, 0xB40000AB, 0x3900014C, 0x9100054A, 0xD100056B, 0x17FFFFFC,
    0xF90002DF, 0xF90006C1, 0xF9000AC1,
    0xD2800009 + (outLen % 65536) * 32,
    0xF2A00009 + ((outLen / 65536) % 65536) * 32,
    0xF9000EC9, 0x8B090029, 0xF90012C9, 0xCB09028A, 0xF90016CA,
    0x9400001A,
    0xF90002BF, 0xA94053F3, 0xA9415BF5, 0xA94263F7, 0xA9437BF9, 0x910103FF, 0xD65F03C0,
    0xD2800029, 0xF90002A9, 0xD2800000,
    0xA94053F3, 0xA9415BF5, 0xA94263F7, 0xA9437BF9, 0x910103FF, 0xD65F03C0,
    0xD2800049, 0xF90002A9, 0xD2800000,
    0xA94053F3, 0xA9415BF5, 0xA94263F7, 0xA9437BF9, 0x910103FF, 0xD65F03C0 ]

/-- Words of the fixed 8-instruction function prologue (`lowerFnPrologue`). -/
def refPrologueWords (na nr : Nat) : List Nat :=
  [ 0xF903FEDE, 0x910002CA + na * 8192, 0xD280000B + ((nr - na) % 65536) * 32, 0xB40000AB,
    0xF900015F, 0x9100214A, 0xD100056B, 0x17FFFFFC ]

/-- Words of the 3-instruction per-op runtime fuel check/decrement prefix (`lowerFuelPrefix`). -/
def refFuelPrefixWords (cur : Nat) : List Nat :=
  [0xB5000058, 0x14000000 + bDisp (cur + 1) jitOofIdx, 0xD1000718]

/-- `LDR X9, [X22, #8 * r]`. -/
def wLdrX9 (r : Nat) : Nat := 0xF94002C9 + r * 1024

/-- `LDR X10, [X22, #8 * r]`. -/
def wLdrX10 (r : Nat) : Nat := 0xF94002CA + r * 1024

/-- `STR X9, [X22, #8 * r]`. -/
def wStrX9 (r : Nat) : Nat := 0xF90002C9 + r * 1024

/-- Middle ALU word of a 4-instruction binary op (`lowerBinOp`). -/
def aluWord (op : Nat) : Nat :=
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

/-- `CSET X9, cc` word of the comparison ops `14..16`. -/
def csetWord (op : Nat) : Nat :=
  if op = 15 then 0x9A9F27E9
  else if op = 16 then 0x9A9FA7E9
  else 0x9A9F17E9

def refBinopWords (ins : Instr0) : List Nat :=
  if ins.op = 7 then
    [wLdrX9 ins.src1, wLdrX10 ins.src2, 0x9ACA092B, 0x9B0AA569, wStrX9 ins.dst]
  else if ins.op = 14 ∨ ins.op = 15 ∨ ins.op = 16 then
    [wLdrX9 ins.src1, wLdrX10 ins.src2, 0xEB0A013F, csetWord ins.op, wStrX9 ins.dst]
  else
    [wLdrX9 ins.src1, wLdrX10 ins.src2, aluWord ins.op, wStrX9 ins.dst]

def refMemWords (ins : Instr0) : List Nat :=
  if ins.op ≤ 19 then
    [ wLdrX9 ins.src1, 0x8B090269,
      if ins.op = 17 then 0x3940012A else if ins.op = 18 then 0xB940012A else 0xF940012A,
      0xF90002CA + ins.dst * 1024 ]
  else
    [ wLdrX9 ins.src1, wLdrX10 ins.src2, 0x8B090269,
      if ins.op = 20 then 0x3900012A else if ins.op = 21 then 0xB900012A else 0xF900012A ]

def refCallWords (cur tgt : Nat) (ins : Instr0) : List Nat :=
  [ 0x910002C9 + ins.src1 * 8192, 0x912002CA, 0xD280000B + ins.src2 * 32, 0xB40000EB,
    0xF940012C, 0xF900014C, 0x91002129, 0x9100214A, 0xD100056B, 0x17FFFFFA, 0x912002D6,
    0xD10006F7, 0x94000000 + bDisp (cur + 12) tgt, 0xD12002D6, 0x910006F7,
    0xF90002C0 + ins.dst * 1024 ]

def refCheckWords (cur : Nat) (ins : Instr0) : List Nat :=
  if ins.op = 27 then
    [ wLdrX9 ins.src1, 0xD280000A + (ins.imm % 65536) * 32,
      0xF2A0000A + (ins.imm / 65536) * 32, 0xEB0A028B, 0x54000042,
      0x14000000 + bDisp (cur + 5) jitTrapIdx, 0xEB09017F, 0x54000042,
      0x14000000 + bDisp (cur + 8) jitTrapIdx ]
  else
    [0xB5000057, 0x14000000 + bDisp (cur + 1) jitTrapIdx]

/-- Body words emitted for one `LQB0` instruction `ins` at AArch64 index `bcur`. -/
def refInstrBodyWords (bcur tgt : Nat) (ins : Instr0) : List Nat :=
  if ins.op = 0 then
    [ 0xD2800009 + (ins.imm % 65536) * 32, 0xF2A00009 + (ins.imm / 65536) * 32,
      wStrX9 ins.dst ]
  else if ins.op = 1 then
    [ wLdrX9 ins.dst, 0xF2C00009 + (ins.imm % 65536) * 32,
      0xF2E00009 + (ins.imm / 65536) * 32, wStrX9 ins.dst ]
  else if ins.op = 2 then [wLdrX9 ins.src1, wStrX9 ins.dst]
  else if ins.op ≤ 16 then refBinopWords ins
  else if ins.op ≤ 22 then refMemWords ins
  else if ins.op = 23 then [0x14000000 + bDisp bcur tgt]
  else if ins.op = 24 then [wLdrX9 ins.src1, 0xB4000049, 0x14000000 + bDisp (bcur + 2) tgt]
  else if ins.op = 25 then refCallWords bcur tgt ins
  else if ins.op = 26 then [0xF94002C0 + ins.src1 * 1024, 0xF943FEDE, 0xD65F03C0]
  else if ins.op = 27 ∨ ins.op = 28 then refCheckWords bcur ins
  else [0x14000000 + bDisp bcur jitTrapIdx]

/-- Full words emitted for one `LQB0` instruction `ins` at AArch64 index `cur` (3-instruction
fuel check/decrement prefix + opcode body at `cur + 3`). -/
def refInstrWords (cur tgt : Nat) (ins : Instr0) : List Nat :=
  refFuelPrefixWords cur ++ refInstrBodyWords (cur + jitFuelPrefixLen) tgt ins

/-- Branch target resolved by `jea_emit_fns` for `ins` inside function `fnIdx` of `M`. -/
def refTgt (M : FlatMod0) (fnIdx : Nat) (ins : Instr0) : Nat :=
  match opKind ins.op with
  | .jmp | .jnz => instrStartIdx M fnIdx ins.imm
  | .call => fnStartIdx M ins.imm
  | _ => 0

def refCodeWords (M : FlatMod0) (fnIdx : Nat) : Nat → List Instr0 → List Nat
  | _, [] => []
  | cur, ins :: rest =>
    refInstrWords cur (refTgt M fnIdx ins) ins ++ refCodeWords M fnIdx (cur + instrArmLen ins) rest

def refFnsWordsAux (M : FlatMod0) : Nat → Nat → List FlatFn0 → List Nat
  | _, _, [] => []
  | fnIdx, cur, fn :: rest =>
    refPrologueWords fn.numArgs fn.numRegs ++
      refCodeWords M fnIdx (cur + jitFnPrologueLen) fn.code ++
      refFnsWordsAux M (fnIdx + 1) (cur + fnArmLen fn) rest

/-- Words of all lowered functions of `M` (everything after the 64-instruction entry stub). -/
def refFnsWords (M : FlatMod0) : List Nat :=
  refFnsWordsAux M 0 jitEntryStubLen M.fns

/-! ## 3. Stage T2 4-Word Metadata & End-to-End Relations -/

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

/-- Stage T2 metadata contract specialized to `JitA64.Lower.jitCompileLqb0`. -/
abbrev JitEmitMetaRel (progBs : List UInt8) (cap rc : Nat)
    (meta_ : JitEmitMeta) (outBs' : List UInt8) : Prop :=
  JitEmitMetaRelOf jitCompileLqb0 progBs cap rc meta_ outBs'

/-- Total workspace-aware contract of `jita64_emit` for any `workWords ≥ 4`:
- when `requiredSfiWsWords progBs.length ≤ workWords`, unconditionally satisfies `JitEmitMetaRel`
  (`rc ∈ {0, 1, 2}`);
- when `workWords` is smaller, safely returns `rc = emitStatusWorkTooSmall` (`3`) with zeroed
  metadata (or `JitEmitMetaRel` for invalid wire streams that fit in 4-word `trapMod0`). -/
def JitEmitWorkRel (progBs : List UInt8) (cap workWords rc : Nat)
    (meta_ : JitEmitMeta) (outBs' : List UInt8) : Prop :=
  if requiredSfiWsWords progBs.length ≤ workWords then
    JitEmitMetaRel progBs cap rc meta_ outBs'
  else
    (rc = emitStatusWorkTooSmall ∧ meta_ = ⟨0, 0, 0, false⟩) ∨
    JitEmitMetaRel progBs cap rc meta_ outBs'

/-! ## 4. Per-Function `Spec` Contracts (15 AArch64 Backend Functions) -/

def jeaArmLenSpec : Spec [i64] [i64] :=
  fun (op, ()) m Q _ =>
    Q (BitVec.ofNat 64 (instrArmLen { op := op.toNat, dst := 0, src1 := 0, src2 := 0, imm := 0 }),
      ()) m

def jeaCodeArmLenSpec : Spec [i64, i64, i64] [i64] :=
  fun (wsPtr, start, n, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (M : FlatMod0) (fi : Nat) (fn : FlatFn0) (R : Mem 64 → Prop),
      WsHolds ws M ∧
      ModFits M ∧
      getFn? M.fns fi = some fn ∧
      start.toNat = fnWordOff M.fns fi + 1 ∧
      n.toNat ≤ fn.code.length ∧
      (array64 wsPtr ws ⋆ R) m ∧
      Q (BitVec.ofNat 64 (pcOffsetAux 0 fn.code n.toNat), ()) m

def jeaFnStartSpec : Spec [i64, i64] [i64] :=
  fun (wsPtr, fidx, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (M : FlatMod0) (R : Mem 64 → Prop),
      WsHolds ws M ∧
      ModFits M ∧
      fidx.toNat ≤ M.fns.length ∧
      (array64 wsPtr ws ⋆ R) m ∧
      Q (BitVec.ofNat 64 (fnStartIdx M fidx.toNat), ()) m

def jeaPutSpec : Spec [i64, i64, i64] [] :=
  fun (outPtr, idx, w, ()) m Q _ =>
    EmitPre outPtr idx.toNat [w.toNat] m Q

def jeaBwordSpec : Spec [i64, i64, i64] [i64] :=
  fun (base, fromIdx, toIdx, ()) m Q _ =>
    Q (base + BitVec.ofNat 64 (bDisp fromIdx.toNat toIdx.toNat), ()) m

def jeaEmitStubSpec : Spec [i64, i64, i64] [] :=
  fun (outPtr, outLen, md, ()) m Q _ =>
    EmitPre outPtr 0 (refStubWords outLen.toNat md.toNat) m Q

def jeaEmitPrologueSpec : Spec [i64, i64, i64, i64] [] :=
  fun (outPtr, cur, na, nr, ()) m Q _ =>
    na.toNat ≤ nr.toNat ∧ nr.toNat < 256 ∧
    EmitPre outPtr cur.toNat (refPrologueWords na.toNat nr.toNat) m Q

def jeaEmitBinopSpec : Spec [i64, i64, i64] [] :=
  fun (outPtr, cur, w, ()) m Q _ =>
    EmitPre outPtr cur.toNat (refBinopWords (decodeInstr0 w.toNat)) m Q

def jeaEmitMemSpec : Spec [i64, i64, i64] [] :=
  fun (outPtr, cur, w, ()) m Q _ =>
    EmitPre outPtr cur.toNat (refMemWords (decodeInstr0 w.toNat)) m Q

def jeaEmitCallSpec : Spec [i64, i64, i64, i64] [] :=
  fun (outPtr, cur, w, tgt, ()) m Q _ =>
    EmitPre outPtr cur.toNat (refCallWords cur.toNat tgt.toNat (decodeInstr0 w.toNat)) m Q

def jeaEmitCheckSpec : Spec [i64, i64, i64] [] :=
  fun (outPtr, cur, w, ()) m Q _ =>
    EmitPre outPtr cur.toNat (refCheckWords cur.toNat (decodeInstr0 w.toNat)) m Q

def jeaEmitInstrSpec : Spec [i64, i64, i64, i64] [] :=
  fun (outPtr, cur, w, tgt, ()) m Q _ =>
    EmitPre outPtr cur.toNat (refInstrWords cur.toNat tgt.toNat (decodeInstr0 w.toNat)) m Q

/-- `jea_emit_fns` appends `refFnsWords M` after the 64 entry-stub words. -/
def jeaEmitFnsSpec : Spec [i64, i64] [] :=
  fun (outPtr, wsPtr, ()) m Q _ =>
    ∃ (outBs : List UInt8) (X : List Nat) (ws : List (BitVec 64)) (M : FlatMod0)
      (R : Mem 64 → Prop),
      WsHolds ws M ∧
      JitModOk M ∧
      totalArmInstrs M < jitMaxInstrs ∧
      OutWords outBs X ∧
      X.length = jitEntryStubLen ∧
      4 * totalArmInstrs M ≤ outBs.length ∧
      outBs.length ≤ 2 ^ 64 ∧
      (Eq (outBs.At outPtr) ⋆ array64 wsPtr ws ⋆ R) m ∧
      ∀ (outBs' : List UInt8) (m' : Mem 64),
        outBs'.length = outBs.length →
        OutWords outBs' (X ++ refFnsWords M) →
        (Eq (outBs'.At outPtr) ⋆ array64 wsPtr ws ⋆ R) m' →
        Q () m'

/-- Output relation of `jea_finish` on a materialized module `M` and output capacity `cap`. -/
def FinishRel (M : FlatMod0) (cap rc : Nat) (outBs' : List UInt8) : Prop :=
  if totalArmInstrs M < jitMaxInstrs then
    if 4 * totalArmInstrs M ≤ cap then
      rc = emitStatusOk ∧ OutWords outBs' (refStubWords M.outLen M.maxDepth ++ refFnsWords M)
    else
      rc = emitStatusOutTooSmall
  else
    rc = emitStatusCodeTooLarge

/-- `jea_finish` lowers the materialized module `M` (given `n = totalArmInstrs M`) into `out`. -/
def jeaFinishSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (outPtr, outCap, wsPtr, n, ()) m Q _ =>
    ∃ (outBs : List UInt8) (ws : List (BitVec 64)) (M : FlatMod0) (R : Mem 64 → Prop),
      WsHolds ws M ∧
      JitModOk M ∧
      n.toNat = totalArmInstrs M ∧
      outBs.length = outCap.toNat ∧
      (Eq (outBs.At outPtr) ⋆ array64 wsPtr ws ⋆ R) m ∧
      ∀ (rc : BitVec 64) (outBs' : List UInt8) (m' : Mem 64),
        FinishRel M outCap.toNat rc.toNat outBs' →
        outBs'.length = outBs.length →
        (Eq (outBs'.At outPtr) ⋆ array64 wsPtr ws ⋆ R) m' →
        Q (rc, ()) m'

/-- Top-level Stage T2 6-arg `jita64_emit(mod_ptr, mod_len, out_ptr, out_cap, work_ptr,
work_cap_bytes) -> status`. -/
def jita64EmitSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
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
        JitEmitWorkRel progBs outCap.toNat ws.length rc.toNat (metaOfWords ws') outBs' →
        outBs'.length = outBs.length →
        ws'.length = ws.length →
        (Eq (progBs.At modPtr) ⋆ Eq (outBs'.At outPtr) ⋆ array64 workPtr ws' ⋆ R) m' →
        Q (rc, ()) m'

/-! ## 5. Canonical Composed Specification Table & Environment (`30` Functions) -/

def jitA64BackendSpecs : List SpecEntry :=
  [ ⟨"jea_arm_len", [i64], [i64], jeaArmLenSpec, true⟩
  , ⟨"jea_code_arm_len", [i64, i64, i64], [i64], jeaCodeArmLenSpec, true⟩
  , ⟨"jea_fn_start", [i64, i64], [i64], jeaFnStartSpec, true⟩
  , ⟨"jea_put", [i64, i64, i64], [], jeaPutSpec, true⟩
  , ⟨"jea_bword", [i64, i64, i64], [i64], jeaBwordSpec, true⟩
  , ⟨"jea_emit_stub", [i64, i64, i64], [], jeaEmitStubSpec, true⟩
  , ⟨"jea_emit_prologue", [i64, i64, i64, i64], [], jeaEmitPrologueSpec, true⟩
  , ⟨"jea_emit_binop", [i64, i64, i64], [], jeaEmitBinopSpec, true⟩
  , ⟨"jea_emit_mem", [i64, i64, i64], [], jeaEmitMemSpec, true⟩
  , ⟨"jea_emit_call", [i64, i64, i64, i64], [], jeaEmitCallSpec, true⟩
  , ⟨"jea_emit_check", [i64, i64, i64], [], jeaEmitCheckSpec, true⟩
  , ⟨"jea_emit_instr", [i64, i64, i64, i64], [], jeaEmitInstrSpec, true⟩
  , ⟨"jea_emit_fns", [i64, i64], [], jeaEmitFnsSpec, true⟩
  , ⟨"jea_finish", [i64, i64, i64, i64], [i64], jeaFinishSpec, true⟩
  , ⟨"jita64_emit", [i64, i64, i64, i64, i64, i64], [i64], jita64EmitSpec, true⟩ ]

def jitA64EmitSpecs : List SpecEntry :=
  sfiWrapC0Specs ++ jitA64BackendSpecs

abbrev jitA64EmitEnv : Env := Env.ofTable jitA64EmitSpecs

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitA64
