/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region

/-!
# Shared Bytecode Driver Codecs & Contracts (`Std/Containers/Spec/ExecCommon.lean`)

Shared pure little-endian `(opcode, arg)` byte-stream codecs, accumulator step, range shift
helper, and parametric `c0_*_exec` / `c0_*_fi6` weakest-precondition contracts reused across
`BitSet`, `RingBuf`, and `BinaryHeap`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Containers.Spec.ExecCommon

open LeanQbe.T
open LeanQbe.T.FC.RegionBytes

public section

/-- Shift identity splitting `List.range (n + 1)` at index `0`. -/
theorem list_range_succ_shift (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hL : List.range (n + 2) = 0 :: ((List.range n).map (· + 1) ++ [n + 1]) := by
      rw [List.range_succ (n := n + 1), ih]; rfl
    rw [hL, ← List.map_singleton (f := (· + 1)) (a := n), ← List.map_append,
      ← List.range_succ (n := n)]

/-- Decode little-endian `u64` from `8` bytes at `off`. -/
@[expose] def bytesToU64At (xs : List UInt8) (off : Nat) : BitVec 64 :=
  (List.range 8).foldl
    (fun acc i =>
      acc ||| (BitVec.ofNat 64 (xs.getD (off + i) 0).toNat <<< BitVec.ofNat 64 (8 * i)))
    0#64

/-- Encode a `BitVec 64` as 8 little-endian bytes (`[UInt8]`). -/
@[expose] def u64ToLeBytes (x : BitVec 64) : List UInt8 :=
  (List.range 8).map (fun i => UInt8.ofNat ((x >>> BitVec.ofNat 64 (8 * i)).toNat % 256))

/-- Decode 16-byte `(opcode, arg)` pairs from an input byte buffer. -/
@[expose] def decodeOpPairs (opsBytes : List UInt8) : List (BitVec 64 × BitVec 64) :=
  (List.range (opsBytes.length / 16)).map fun oi =>
    (bytesToU64At opsBytes (16 * oi), bytesToU64At opsBytes (16 * oi + 8))

/-- Standard 64-bit hash-accumulator step shared by `c0_{bitset,ring,bheap}_exec`. -/
@[expose] def execAccStep (acc res : BitVec 64) (oi : Nat) : BitVec 64 :=
  (acc * 1315423911#64) ^^^ (res + BitVec.ofNat 64 oi * 17#64 + 1#64)

/-- Parametric 4-argument `c0_*_exec(ops, ops_len, work, work_cap) -> acc` WP specification. -/
@[expose] def c0ContainerExecSpec (minCap : Nat)
    (model : List UInt8 → BitVec 64 × BitVec 64) : Spec [i64, i64, i64, i64] [i64] :=
  fun (pOps, opsLen, pWork, workCap, ()) m Q _ =>
    minCap ≤ workCap.toNat ∧
    workCap.toNat < 2 ^ 64 ∧
    ∃ (opsBytes : List UInt8) (workRem : Nat) (R : Mem 64 → Prop),
      opsBytes.length = opsLen.toNat ∧
      opsBytes.length < 2 ^ 64 ∧
      workRem = workCap.toNat - 16 ∧
      (byteArr pOps opsBytes ⋆ region pWork 16 ⋆
        region (pWork + 16#64) workRem ⋆ R) m ∧
      ∀ m',
        let (acc, out2) := model opsBytes
        (byteArr pOps opsBytes ⋆
          byteArr pWork (u64ToLeBytes acc ++ u64ToLeBytes out2) ⋆
          region (pWork + 16#64) workRem ⋆ R) m' →
        Q (acc, ()) m'

/-- Parametric 6-argument `c0_*_fi6(ops, ops_len, work, work_cap, out, out_len) -> acc` spec. -/
@[expose] def c0ContainerFi6Spec (minCap : Nat)
    (model : List UInt8 → BitVec 64 × BitVec 64) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (pOps, opsLen, pWork, workCap, pOut, outLen, ()) m Q _ =>
    minCap ≤ workCap.toNat ∧
    workCap.toNat < 2 ^ 64 ∧
    16 ≤ outLen.toNat ∧
    outLen.toNat < 2 ^ 64 ∧
    ∃ (opsBytes : List UInt8) (workRem : Nat) (outTail : Nat) (R : Mem 64 → Prop),
      opsBytes.length = opsLen.toNat ∧
      opsBytes.length < 2 ^ 64 ∧
      workRem = workCap.toNat - 16 ∧
      outTail = outLen.toNat - 16 ∧
      (byteArr pOps opsBytes ⋆
        region pWork 16 ⋆ region (pWork + 16#64) workRem ⋆
        region pOut 16 ⋆ region (pOut + 16#64) outTail ⋆ R) m ∧
      ∀ m',
        let (acc, out2) := model opsBytes
        let outBs := u64ToLeBytes acc ++ u64ToLeBytes out2
        (byteArr pOps opsBytes ⋆
          byteArr pWork outBs ⋆ region (pWork + 16#64) workRem ⋆
          byteArr pOut outBs ⋆ region (pOut + 16#64) outTail ⋆ R) m' →
        Q (acc, ()) m'

end

end LeanQbe.T.Std.Containers.Spec.ExecCommon
