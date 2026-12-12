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

/-!
# Pure Mathematical & Separation-Logic Specifications for `CoreVM` (`CoreVM.Spec`)

Architecture-free (`0` ISA imports, `0` proof tactics, `0` `Program.lean` imports) specifications
for all 15 functions of the C0 `LQB0` bytecode interpreter (`coreVm_module`):
- Status codes (`0 = OK`, `1 = STUCK`, `2 = OUT_OF_FUEL`, `3 = WORK_TOO_SMALL`) and step codes
  (`0 = cont`, `1 = halt`, `2 = stuck`).
- Pure little-endian `u64` / config byte codecs (`encodeU64LE`, `decodeU64LE`, `encodeCoreVmCfg`,
  `requiredWorkLen`) and module wire-format function word offset (`fnWordOff`).
- Separation-logic VM machine-state invariant (`regBankOk`, `savedFrameOk`, `savedFramesOk`,
  `VmStateOk`) relating `(arena_ptr, vm_state)` memory to `InterpSpec.ExecState`.
- Per-function `Spec` contracts (`lqb0LoadLeSpec` .. `lqb0ExecSpec`), canonical table
  `coreVmSpecs`, and environment `coreVmEnv`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.CoreVM

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.LeanKernel.Accel

@[expose] public section

/-! ## 1. Status Constants, Layout Geometry, & Pure Byte Codecs -/

abbrev lqb0StatusOk : BitVec 64 := 0#64
abbrev lqb0StatusStuck : BitVec 64 := 1#64
abbrev lqb0StatusOutOfFuel : BitVec 64 := 2#64
abbrev lqb0StatusWorkTooSmall : BitVec 64 := 3#64

abbrev lqb0StepCont : BitVec 64 := 0#64
abbrev lqb0StepHalt : BitVec 64 := 1#64
abbrev lqb0StepStuck : BitVec 64 := 2#64

abbrev vmResultHdrBytes : Nat := 16
abbrev vmHeaderWords : Nat := 8
abbrev vmFrameWords : Nat := 260
abbrev vmFrameBytes : Nat := 2080

/-- Required workspace byte length for `lqb0_exec`: 16-byte result header + 8-byte-aligned
contiguous `[in | out | scr]` arena (so `vm_state` is always 8-byte aligned when `work_ptr` is
8-byte aligned) + 8-word VM control header + `(maxDepth + 1)` 260-word call frames. -/
def requiredWorkLen (arenaLen maxDepth : Nat) : Nat :=
  vmResultHdrBytes + ((arenaLen + 7) / 8) * 8 + 8 * vmHeaderWords + (maxDepth + 1) * vmFrameBytes

/-- Convert a `List UInt8` byte buffer to the pure `List Nat` representation used by `Lqb0`. -/
def bytesToNats (bs : List UInt8) : List Nat :=
  bs.map UInt8.toNat

/-- Encode a `List UInt8` byte buffer as a length-sentineled `Lqb0` `SizedBytes` `Nat`. -/
def encodeBytesU8 (bs : List UInt8) : Nat :=
  encodeBytesNat (bytesToNats bs)

/-- Encode a natural number modulo `2^64` as 8 little-endian bytes. -/
def encodeU64LE (v : Nat) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat ((v >>> (8 * i)) &&& 0xFF)

/-- Decode the first 8 little-endian bytes of `bs` as a natural number (`< 2^64`). -/
def decodeU64LE (bs : List UInt8) : Nat :=
  loadLE (bytesToNats bs) 0 8

/-- Encode the 24-byte `cfg_ptr` input buffer `(scrLen, fuel, workLen)` for `lqb0_exec`. -/
def encodeCoreVmCfg (scrLen fuel workLen : Nat) : List UInt8 :=
  encodeU64LE scrLen ++ encodeU64LE fuel ++ encodeU64LE workLen

/-- Starting 64-bit word offset of function `i`'s header word inside an `LQB0` binary module. -/
def fnWordOffAux : List FlatFn0 → Nat → Nat → Nat
  | [], acc, _ => acc
  | _, acc, 0 => acc
  | fn :: rest, acc, i + 1 => fnWordOffAux rest (acc + 1 + fn.code.length) i

/-- Starting 64-bit word offset of function `i`'s header word (function `0` starts at word `2`). -/
def fnWordOff (fns : List FlatFn0) (i : Nat) : Nat :=
  fnWordOffAux fns 2 i

/-- Validated decoded module predicate over raw byte buffer `progBs`. -/
def ValidModBytes (progBs : List UInt8) (m : FlatMod0) : Prop :=
  progBs.length < maxArenaLen ∧
  decodeMod0 (encodeBytesU8 progBs) = some m ∧
  headerOk m = true

/-! ## 2. Separation-Logic VM Machine-State Invariant -/

/-- Register-bank agreement for frame slot `slot` against `regs` (first `nr` slots match). -/
def regBankOk (vmWords : List (BitVec 64)) (slot nr : Nat) (regs : List Nat) : Prop :=
  regs.length = nr ∧
  nr ≤ maxRegs ∧
  ∀ r, r < nr →
    nthNat regs r < u64Mod ∧
    vmWords[vmHeaderWords + slot * vmFrameWords + r]?.getD 0#64 =
      BitVec.ofNat 64 (nthNat regs r)

/-- Saved caller frame agreement at frame slot `slot` against `InterpSpec.Frame`. -/
def savedFrameOk (m : FlatMod0) (vmWords : List (BitVec 64)) (slot : Nat) (fr : Frame) : Prop :=
  ∃ fn,
    getFn? m.fns fr.fnIdx = some fn ∧
    fr.dstReg < fn.numRegs ∧
    fr.pc < u64Mod ∧
    regBankOk vmWords slot fn.numRegs fr.regs ∧
    let base := vmHeaderWords + slot * vmFrameWords
    vmWords[base + 256]?.getD 0#64 = BitVec.ofNat 64 (fnWordOff m.fns fr.fnIdx + 1) ∧
    vmWords[base + 257]?.getD 0#64 = BitVec.ofNat 64 fn.code.length ∧
    vmWords[base + 258]?.getD 0#64 = BitVec.ofNat 64 fr.pc ∧
    vmWords[base + 259]?.getD 0#64 =
      (BitVec.ofNat 64 fr.dstReg ||| (BitVec.ofNat 64 fn.numRegs <<< 8))

/-- Call-stack agreement for `frames` of depth `d` (`frames[0]` is stored at slot `d - 1`). -/
def savedFramesOk (m : FlatMod0) (vmWords : List (BitVec 64)) : Nat → List Frame → Prop
  | 0, [] => True
  | d + 1, fr :: rest => savedFrameOk m vmWords d fr ∧ savedFramesOk m vmWords d rest
  | _, _ => False

/-- Full machine-state agreement between C0 `(vmWords, arenaBs)` and `InterpSpec.ExecState`. -/
def VmStateOk (m : FlatMod0) (vmWords : List (BitVec 64)) (arenaBs : List UInt8)
    (st : ExecState) : Prop :=
  vmWords.length = vmHeaderWords + (m.maxDepth + 1) * vmFrameWords ∧
  st.frames.length + st.remDepth = m.maxDepth ∧
  bytesToNats arenaBs = st.mem ∧
  ∃ fn,
    getFn? m.fns st.fnIdx = some fn ∧
    vmWords[0]?.getD 0#64 = BitVec.ofNat 64 (fnWordOff m.fns st.fnIdx + 1) ∧
    vmWords[1]?.getD 0#64 = BitVec.ofNat 64 fn.code.length ∧
    vmWords[2]?.getD 0#64 = BitVec.ofNat 64 fn.numRegs ∧
    vmWords[3]?.getD 0#64 = BitVec.ofNat 64 st.pc ∧
    vmWords[4]?.getD 0#64 = BitVec.ofNat 64 st.frames.length ∧
    st.pc < u64Mod ∧
    regBankOk vmWords st.frames.length fn.numRegs st.regs ∧
    savedFramesOk m vmWords st.frames.length st.frames

/-! ## 3. Per-Function `Spec` Contracts (`lqb0_load_le` .. `lqb0_exec`) -/

def lqb0LoadLeSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, addr, w, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      bs.length ≤ 2 ^ 64 ∧
      w.toNat ≤ 8 ∧
      addr.toNat + w.toNat ≤ bs.length ∧
      (Eq (bs.At bufPtr) ⋆ R) m ∧
      Q (BitVec.ofNat 64 (loadLE (bytesToNats bs) addr.toNat w.toNat), ()) m

def lqb0StoreLeSpec : Spec [i64, i64, i64, i64] [] :=
  fun (bufPtr, addr, val, w, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      bs.length ≤ 2 ^ 64 ∧
      w.toNat ≤ 8 ∧
      addr.toNat + w.toNat ≤ bs.length ∧
      (Eq (bs.At bufPtr) ⋆ R) m ∧
      ∀ (bs' : List UInt8) (m' : Mem 64),
        bs'.length = bs.length →
        bytesToNats bs' = storeLE (bytesToNats bs) addr.toNat val.toNat w.toNat →
        (Eq (bs'.At bufPtr) ⋆ R) m' →
        Q () m'

def lqb0CopyBytesSpec : Spec [i64, i64, i64] [] :=
  fun (dstPtr, srcPtr, len, ()) m Q _ =>
    ∃ (dstBs srcBs : List UInt8) (R : Mem 64 → Prop),
      dstBs.length = len.toNat ∧
      srcBs.length = len.toNat ∧
      (Eq (dstBs.At dstPtr) ⋆ Eq (srcBs.At srcPtr) ⋆ R) m ∧
      ∀ m', (Eq (srcBs.At dstPtr) ⋆ Eq (srcBs.At srcPtr) ⋆ R) m' → Q () m'

def lqb0ZeroBytesSpec : Spec [i64, i64] [] :=
  fun (dstPtr, len, ()) m Q _ =>
    ∃ (dstBs : List UInt8) (R : Mem 64 → Prop),
      dstBs.length = len.toNat ∧
      (Eq (dstBs.At dstPtr) ⋆ R) m ∧
      ∀ m', (Eq ((List.replicate len.toNat (0 : UInt8)).At dstPtr) ⋆ R) m' → Q () m'

def lqb0CopyU64sSpec : Spec [i64, i64, i64] [] :=
  fun (dstPtr, srcPtr, count, ()) m Q _ =>
    ∃ (dstWs srcWs : List (BitVec 64)) (R : Mem 64 → Prop),
      dstWs.length = count.toNat ∧
      srcWs.length = count.toNat ∧
      8 * count.toNat < 2 ^ 64 ∧
      (array64 dstPtr dstWs ⋆ array64 srcPtr srcWs ⋆ R) m ∧
      ∀ m', (array64 dstPtr srcWs ⋆ array64 srcPtr srcWs ⋆ R) m' → Q () m'

def lqb0ZeroU64sSpec : Spec [i64, i64] [] :=
  fun (dstPtr, count, ()) m Q _ =>
    ∃ (dstWs : List (BitVec 64)) (R : Mem 64 → Prop),
      dstWs.length = count.toNat ∧
      8 * count.toNat < 2 ^ 64 ∧
      (array64 dstPtr dstWs ⋆ R) m ∧
      ∀ m', (array64 dstPtr (List.replicate count.toNat 0#64) ⋆ R) m' → Q () m'

def lqb0EvalBinopSpec : Spec [i64, i64, i64] [i64] :=
  fun (op, a, b, ()) m Q _ =>
    Q (BitVec.ofNat 64 (evalBinOp op.toNat a.toNat b.toNat), ()) m

def lqb0MemWidthSpec : Spec [i64] [i64] :=
  fun (op, ()) m Q _ =>
    Q (BitVec.ofNat 64 (memOpWidth op.toNat), ()) m

def lqb0ValidateModSpec : Spec [i64, i64] [i64] :=
  fun (modPtr, modLen, ()) m Q _ =>
    ∃ (progBs : List UInt8) (R : Mem 64 → Prop),
      progBs.length = modLen.toNat ∧
      (Eq (progBs.At modPtr) ⋆ R) m ∧
      (∀ m0, ValidModBytes progBs m0 → Q (1#64, ()) m) ∧
      ((∀ m0, ¬ ValidModBytes progBs m0) → Q (0#64, ()) m)

def lqb0FindFnSpec : Spec [i64, i64] [i64] :=
  fun (modPtr, targetIdx, ()) m Q _ =>
    ∃ (progBs : List UInt8) (m0 : FlatMod0) (R : Mem 64 → Prop),
      ValidModBytes progBs m0 ∧
      targetIdx.toNat < m0.fns.length ∧
      (Eq (progBs.At modPtr) ⋆ R) m ∧
      Q (BitVec.ofNat 64 (fnWordOff m0.fns targetIdx.toNat), ()) m

def lqb0StepCallSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (modPtr, numFns, maxDepth, vmPtr, w, ()) m Q _ =>
    ∃ (progBs : List UInt8) (m0 : FlatMod0) (vmWords : List (BitVec 64))
      (arenaBs : List UInt8) (st : ExecState) (fn : FlatFn0) (ins : Instr0)
      (R : Mem 64 → Prop),
      ValidModBytes progBs m0 ∧
      numFns = BitVec.ofNat 64 m0.fns.length ∧
      maxDepth = BitVec.ofNat 64 m0.maxDepth ∧
      VmStateOk m0 vmWords arenaBs st ∧
      getFn? m0.fns st.fnIdx = some fn ∧
      getInstr? fn.code st.pc = some ins ∧
      opKind ins.op = .call ∧
      decodeInstr0 w.toNat = ins ∧
      (Eq (progBs.At modPtr) ⋆ array64 vmPtr vmWords ⋆ R) m ∧
      match stepInstr m0 fn st ins with
      | .cont st' =>
        ∀ vmWords' m',
          VmStateOk m0 vmWords' arenaBs st' →
          (Eq (progBs.At modPtr) ⋆ array64 vmPtr vmWords' ⋆ R) m' →
          Q (lqb0StepCont, ()) m'
      | .stuck =>
        ∀ vmWords' m',
          vmWords'.length = vmWords.length →
          (Eq (progBs.At modPtr) ⋆ array64 vmPtr vmWords' ⋆ R) m' →
          Q (lqb0StepStuck, ()) m'
      | .halt _ _ => True

def lqb0StepRetSpec : Spec [i64, i64] [i64] :=
  fun (vmPtr, src1, ()) m Q _ =>
    ∃ (m0 : FlatMod0) (vmWords : List (BitVec 64)) (arenaBs : List UInt8)
      (st : ExecState) (fn : FlatFn0) (ins : Instr0) (R : Mem 64 → Prop),
      headerOk m0 = true ∧
      VmStateOk m0 vmWords arenaBs st ∧
      getFn? m0.fns st.fnIdx = some fn ∧
      getInstr? fn.code st.pc = some ins ∧
      opKind ins.op = .ret ∧
      src1 = BitVec.ofNat 64 ins.src1 ∧
      ins.src1 < 256 ∧
      (array64 vmPtr vmWords ⋆ R) m ∧
      match stepInstr m0 fn st ins with
      | .cont st' =>
        ∀ vmWords' m',
          VmStateOk m0 vmWords' arenaBs st' →
          (array64 vmPtr vmWords' ⋆ R) m' →
          Q (lqb0StepCont, ()) m'
      | .halt rc mem' =>
        ∀ vmWords' m',
          vmWords'.length = vmWords.length →
          vmWords'[5]?.getD 0#64 = BitVec.ofNat 64 rc →
          bytesToNats arenaBs = mem' →
          (array64 vmPtr vmWords' ⋆ R) m' →
          Q (lqb0StepHalt, ()) m'
      | .stuck =>
        ∀ vmWords' m',
          vmWords'.length = vmWords.length →
          (array64 vmPtr vmWords' ⋆ R) m' →
          Q (lqb0StepStuck, ()) m'

def lqb0StepSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (modPtr, numFns, maxDepth, arenaPtr, arenaLen, vmPtr, ()) m Q _ =>
    ∃ (progBs : List UInt8) (m0 : FlatMod0) (vmWords : List (BitVec 64))
      (arenaBs : List UInt8) (st : ExecState) (R : Mem 64 → Prop),
      ValidModBytes progBs m0 ∧
      numFns = BitVec.ofNat 64 m0.fns.length ∧
      maxDepth = BitVec.ofNat 64 m0.maxDepth ∧
      arenaBs.length = arenaLen.toNat ∧
      arenaBs.length ≤ maxArenaLen ∧
      VmStateOk m0 vmWords arenaBs st ∧
      (Eq (progBs.At modPtr) ⋆ Eq (arenaBs.At arenaPtr) ⋆ array64 vmPtr vmWords ⋆ R) m ∧
      match stepMod0 m0 st with
      | .cont st' =>
        ∀ arenaBs' vmWords' m',
          arenaBs'.length = arenaBs.length →
          VmStateOk m0 vmWords' arenaBs' st' →
          (Eq (progBs.At modPtr) ⋆ Eq (arenaBs'.At arenaPtr) ⋆ array64 vmPtr vmWords' ⋆ R) m' →
          Q (lqb0StepCont, ()) m'
      | .halt rc mem' =>
        ∀ arenaBs' vmWords' m',
          arenaBs'.length = arenaBs.length →
          bytesToNats arenaBs' = mem' →
          vmWords'.length = vmWords.length →
          vmWords'[5]?.getD 0#64 = BitVec.ofNat 64 rc →
          (Eq (progBs.At modPtr) ⋆ Eq (arenaBs'.At arenaPtr) ⋆ array64 vmPtr vmWords' ⋆ R) m' →
          Q (lqb0StepHalt, ()) m'
      | .stuck =>
        ∀ (arenaBs' : List UInt8) (vmWords' : List (BitVec 64)) (m' : Mem 64),
          arenaBs'.length = arenaBs.length →
          vmWords'.length = vmWords.length →
          (Eq (progBs.At modPtr) ⋆ Eq (arenaBs'.At arenaPtr) ⋆ array64 vmPtr vmWords' ⋆ R) m' →
          Q (lqb0StepStuck, ()) m'

def lqb0RunSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (modPtr, numFns, maxDepth, arenaPtr, arenaLen, vmPtr, ()) m Q _ =>
    ∃ (progBs : List UInt8) (m0 : FlatMod0) (vmWords : List (BitVec 64))
      (arenaBs : List UInt8) (st : ExecState) (R : Mem 64 → Prop),
      ValidModBytes progBs m0 ∧
      numFns = BitVec.ofNat 64 m0.fns.length ∧
      maxDepth = BitVec.ofNat 64 m0.maxDepth ∧
      arenaBs.length = arenaLen.toNat ∧
      arenaBs.length ≤ maxArenaLen ∧
      VmStateOk m0 vmWords arenaBs st ∧
      (Eq (progBs.At modPtr) ⋆ Eq (arenaBs.At arenaPtr) ⋆ array64 vmPtr vmWords ⋆ R) m ∧
      match runSteps m0 (vmWords[6]?.getD 0#64).toNat st with
      | .ok (rc, mem') =>
        ∀ arenaBs' vmWords' m',
          arenaBs'.length = arenaBs.length →
          bytesToNats arenaBs' = mem' →
          vmWords'.length = vmWords.length →
          vmWords'[5]?.getD 0#64 = BitVec.ofNat 64 rc →
          (Eq (progBs.At modPtr) ⋆ Eq (arenaBs'.At arenaPtr) ⋆ array64 vmPtr vmWords' ⋆ R) m' →
          Q (lqb0StatusOk, ()) m'
      | .stuck =>
        ∀ (arenaBs' : List UInt8) (vmWords' : List (BitVec 64)) (m' : Mem 64),
          arenaBs'.length = arenaBs.length →
          vmWords'.length = vmWords.length →
          (Eq (progBs.At modPtr) ⋆ Eq (arenaBs'.At arenaPtr) ⋆ array64 vmPtr vmWords' ⋆ R) m' →
          Q (lqb0StatusStuck, ()) m'
      | .outOfFuel =>
        ∀ (arenaBs' : List UInt8) (vmWords' : List (BitVec 64)) (m' : Mem 64),
          arenaBs'.length = arenaBs.length →
          vmWords'.length = vmWords.length →
          (Eq (progBs.At modPtr) ⋆ Eq (arenaBs'.At arenaPtr) ⋆ array64 vmPtr vmWords' ⋆ R) m' →
          Q (lqb0StatusOutOfFuel, ()) m'

/-- Exact top-level postcondition relation between `lqb0_exec`'s status/workspace output and
`InterpSpec.runSafeLqb0`. -/
def CoreVmExecRel (progBs inBs : List UInt8) (scrLen fuel workLen : Nat)
    (st : BitVec 64) (workBs' : List UInt8) : Prop :=
  workBs'.length = workLen ∧
  match decodeMod0 (encodeBytesU8 progBs) with
  | none => st = lqb0StatusStuck
  | some m0 =>
    if progBs.length < maxArenaLen then
      match initState m0 (encodeBytesU8 inBs) scrLen with
      | none => st = lqb0StatusStuck
      | some _ =>
        if workLen < requiredWorkLen (inBs.length + m0.outLen + scrLen) m0.maxDepth then
          st = lqb0StatusWorkTooSmall
        else
          match runSafeLqb0 (encodeBytesU8 progBs) (encodeBytesU8 inBs) scrLen fuel with
          | .ok (rc, outBuf) =>
            st = lqb0StatusOk ∧
            decodeU64LE (workBs'.take 8) = rc ∧
            decodeU64LE ((workBs'.drop 8).take 8) = m0.outLen ∧
            encodeBytesU8 ((workBs'.drop (vmResultHdrBytes + inBs.length)).take m0.outLen) = outBuf
          | .stuck => st = lqb0StatusStuck
          | .outOfFuel => st = lqb0StatusOutOfFuel
    else
      st = lqb0StatusStuck

def lqb0ExecSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (modPtr, modLen, inPtr, inLen, workPtr, cfgPtr, ()) m Q _ =>
    ∃ (progBs inBs workBs cfgBs : List UInt8) (R : Mem 64 → Prop),
      progBs.length = modLen.toNat ∧
      inBs.length = inLen.toNat ∧
      cfgBs.length = 24 ∧
      workBs.length = decodeU64LE (cfgBs.drop 16) ∧
      workBs.length < 2 ^ 64 ∧
      (Eq (progBs.At modPtr) ⋆ Eq (inBs.At inPtr) ⋆
        Eq (workBs.At workPtr) ⋆ Eq (cfgBs.At cfgPtr) ⋆ R) m ∧
      ∀ (st : BitVec 64) (workBs' : List UInt8) (m' : Mem 64),
        CoreVmExecRel progBs inBs
          (decodeU64LE (cfgBs.take 8))
          (decodeU64LE ((cfgBs.drop 8).take 8))
          (decodeU64LE (cfgBs.drop 16))
          st workBs' →
        (Eq (progBs.At modPtr) ⋆ Eq (inBs.At inPtr) ⋆
          Eq (workBs'.At workPtr) ⋆ Eq (cfgBs.At cfgPtr) ⋆ R) m' →
        Q (st, ()) m'

/-! ## 4. Canonical Specification Table & Environment -/

def coreVmSpecs : List SpecEntry :=
  [ ⟨"lqb0_load_le", [i64, i64, i64], [i64], lqb0LoadLeSpec, true⟩
  , ⟨"lqb0_store_le", [i64, i64, i64, i64], [], lqb0StoreLeSpec, true⟩
  , ⟨"lqb0_copy_bytes", [i64, i64, i64], [], lqb0CopyBytesSpec, true⟩
  , ⟨"lqb0_zero_bytes", [i64, i64], [], lqb0ZeroBytesSpec, true⟩
  , ⟨"lqb0_copy_u64s", [i64, i64, i64], [], lqb0CopyU64sSpec, true⟩
  , ⟨"lqb0_zero_u64s", [i64, i64], [], lqb0ZeroU64sSpec, true⟩
  , ⟨"lqb0_eval_binop", [i64, i64, i64], [i64], lqb0EvalBinopSpec, true⟩
  , ⟨"lqb0_mem_width", [i64], [i64], lqb0MemWidthSpec, true⟩
  , ⟨"lqb0_validate_mod", [i64, i64], [i64], lqb0ValidateModSpec, true⟩
  , ⟨"lqb0_find_fn", [i64, i64], [i64], lqb0FindFnSpec, true⟩
  , ⟨"lqb0_step_call", [i64, i64, i64, i64, i64], [i64], lqb0StepCallSpec, true⟩
  , ⟨"lqb0_step_ret", [i64, i64], [i64], lqb0StepRetSpec, true⟩
  , ⟨"lqb0_step", [i64, i64, i64, i64, i64, i64], [i64], lqb0StepSpec, true⟩
  , ⟨"lqb0_run", [i64, i64, i64, i64, i64, i64], [i64], lqb0RunSpec, true⟩
  , ⟨"lqb0_exec", [i64, i64, i64, i64, i64, i64], [i64], lqb0ExecSpec, true⟩ ]

abbrev coreVmEnv : Env := Env.ofTable coreVmSpecs

end

end LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
