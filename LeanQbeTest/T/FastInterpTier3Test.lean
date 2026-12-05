/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FlatInterp
import LeanQbe.T.Notation
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.FastInterp.LayoutLemmas
import LeanQbe.T.FastInterp.Tier3.Core
import LeanQbe.T.FastInterp.Tier3.CoreLemmas
import LeanQbe.T.FastInterp.Tier3.Elab
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Examples.BignumProg
meta import LeanQbe.T.Examples.Native.Collatz
meta import LeanQbe.T.Examples.BignumProg

/-!
# Tier-3 Compiled Hot-Function Emitter Tests (`LeanQbeTest.T.FastInterpTier3Test`)

Instantiates `tier3_fn!` (`<name>`, `<name>Step`, `<name>Go`, `<name>_refines`) on three
real workloads and verifies kernel-checked equivalence (`<= std3`, zero `sorry`) plus differential
`#guard` execution against `interpFn`:
1. `collatzCheckFn`: branchy register-only loop with overflow check.
2. `mul4x4Fn`: 256-bit Curve25519 schoolbook multiply (`load`/`store`/`umulw`/`addc`, 76 nodes).
3. `watchScanFn`: Kissat-shaped watch-list scan & in-place compaction loop (`i32`/`i8` loads,
   `i32` stores, blocker & clause literal scan, returning final write pointer).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpTier3Test

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.Tier3
open LeanQbe.T.Examples.Native.Collatz
open LeanQbe.T.Examples.Bignum

/-! ## 1. Kissat-Shaped Watch-List Scan & Update Kernel -/

/-- Kissat-shaped watch-list scan over packed 8-byte watch entries `(blocker : i32, cref : i32)`:
- `ws`, `endPtr`: byte offsets in linear memory `[ws, endPtr)` of 8-byte watch entries.
- `vals`: byte offset of `i8` assignment array (`1` = true, `0` = unassigned, `255` = false).
- `clauses`: byte offset of replacement literal array (`i32` per clause ref `cref`).
Scans entries, retains satisfied blockers (`vals[blocker] == 1`) or promotes satisfied
replacement literals (`vals[clauses[cref]] == 1` -> `store blocker`), drops falsified entries,
and returns the compacted end byte offset `q`. -/
private def watchScanFn : Fn :=
  tqbe $watch_scan(%ws:l, %endPtr:l, %vals:l, %clauses:l) -> l {
    loop @lp(%p:l = %ws, %q:l = %ws) {
      %atEnd:b = cultl %p, %endPtr
      jnz %atEnd, {
        %blk32:w = load %p
        %blk:l = zext %blk32
        %p4:l = add %p, 4
        %cref32:w = load %p4
        %p1:l = add %p, 8
        %va:l = add %vals, %blk
        %vb8:i8 = load %va
        %vb:l = zext %vb8
        %sat:b = ceql %vb, 1
        jnz %sat, {
          store %blk32, %q
          %q4:l = add %q, 4
          store %cref32, %q4
          %q1:l = add %q, 8
          continue @lp(%p1, %q1)
        }, {
          %cref:l = zext %cref32
          %coff:l = shl %cref, 2
          %ca:l = add %clauses, %coff
          %rep32:w = load %ca
          %rep:l = zext %rep32
          %rva:l = add %vals, %rep
          %rvb8:i8 = load %rva
          %rvb:l = zext %rvb8
          %rsat:b = ceql %rvb, 1
          jnz %rsat, {
            store %rep32, %q
            %q4:l = add %q, 4
            store %cref32, %q4
            %q1:l = add %q, 8
            continue @lp(%p1, %q1)
          }, {
            continue @lp(%p1, %q)
          }
        }
      }, {
        ret %q
      }
    }
  }

/-! ## 2. Elaborate Tier-3 Functions & Per-Function Equivalence Proofs -/

tier3_fn! collatzT3 := collatzCheckFn
tier3_fn! mul4x4T3 := mul4x4Fn
tier3_fn! watchScanT3 := watchScanFn

private def collatzSumFn : Fn :=
  tqbe $collatz_sum(%n:l, %fuel:l) -> l {
    loop @lp(%i:l = 1, %acc:l = 0) {
      %done:b = cultl %n, %i
      jnz %done, { ret %acc }, {
        %ok:l = call $collatz_check(%i, %fuel)
        %acc1:l = add %acc, %ok
        %i1:l = add %i, 1
        continue @lp(%i1, %acc1)
      }
    }
  }

tier3_fn! collatzSumT3 := collatzSumFn

/-! ## 3. Differential `#guard` Tests vs `interpFn` and Direct `T3Safe` Calls -/

private def emptyT3Mem : T3Mem 0 :=
  ⟨ByteArray.empty, rfl, Nat.lt_of_lt_of_le (by decide) USize.le_size, by decide⟩

private def withT3Mem {α : Type} (bs : ByteArray)
    (k : {sz : UInt64} → T3Mem sz → α) (fallback : α) : α :=
  if h : bs.size < USize.size then
    if h40 : bs.size < 2 ^ 40 then
      have h64 : bs.size < 2 ^ 64 := Nat.lt_of_lt_of_le h USize.size_le
      k (⟨bs, by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h64], h, h40⟩ :
        T3Mem (UInt64.ofNat bs.size))
    else fallback
  else fallback

private def packU32LE (xs : List UInt32) : ByteArray :=
  Id.run do
    let mut bs := ByteArray.empty
    for x in xs do
      let n := x.toNat
      bs := bs.push (UInt8.ofNat (n % 256))
      bs := bs.push (UInt8.ofNat ((n / 256) % 256))
      bs := bs.push (UInt8.ofNat ((n / 65536) % 256))
      bs := bs.push (UInt8.ofNat ((n / 16777216) % 256))
    return bs

private def readU64LE (bs : ByteArray) (off : Nat) : UInt64 :=
  if _ : off + 7 < bs.size then
    Id.run do
      let mut acc : UInt64 := 0
      for i in [:8] do
        acc := acc ||| ((bs.get! (off + i)).toUInt64 <<< UInt64.ofNat (8 * i))
      return acc
  else 0

private def writeU64LE (bs : ByteArray) (off : Nat) (v : UInt64) : ByteArray :=
  Id.run do
    let mut out := bs
    for i in [:8] do
      let byte := UInt8.ofNat ((v.toNat >>> (8 * i)) % 256)
      if off + i < out.size then out := out.set! (off + i) byte
    return out

private def diffCollatz (n f : Nat) : Bool :=
  let m0 : Mem 64 := ∅
  match interpFn ⟨[collatzCheckFn], [], []⟩ 2000 collatzCheckFn
      (BitVec.ofNat 64 n, BitVec.ofNat 64 f, ()) m0,
        collatzT3Go 0 0xFFFFFFFFFFFFFFFF 0 (UInt64.ofNat n) (UInt64.ofNat f) 0 0 emptyT3Mem with
  | .ok (rc, ()) _, .done [u] _ => u == UInt64.ofNat rc.toNat
  | _, _ => false

#guard [0, 1, 2, 3, 6, 27, 97].all fun n => diffCollatz n 200
#guard diffCollatz 27 50 == true

private theorem collatz1_safe :
    T3Safe (collatzT3Step 0) ⟨0, [1, 10, 0, 0], emptyT3Mem⟩ :=
  Acc.intro _ fun _ h => by
    dsimp only [T3ChunkStep, collatzT3Step] at h
    have hdone : collatzT3Go 0 0xFFFFFFFFFFFFFFFF 0 1 10 0 0 emptyT3Mem =
        .done [1] emptyT3Mem := by
      dsimp only [collatzT3Go]
      rw [accRec_t3Fuel_eq]; dsimp
      rw [accRec_t3Fuel_eq]; dsimp [cmpWord]
    rw [show ([1, 10, 0, 0] : List UInt64).getD 0 (UInt64.ofNat 0) = 1 from rfl,
      show ([1, 10, 0, 0] : List UInt64).getD 1 (UInt64.ofNat 0) = 10 from rfl,
      show ([1, 10, 0, 0] : List UInt64).getD 2 (UInt64.ofNat 0) = 0 from rfl,
      show ([1, 10, 0, 0] : List UInt64).getD 3 (UInt64.ofNat 0) = 0 from rfl, hdone] at h
    cases h

#guard match collatzT3 1 10 emptyT3Mem collatz1_safe with
  | .ok [1] _ => true | _ => false

private def testMul4x4Diff : Bool :=
  let bs0 :=
    let b0 := zeroBytes 128
    let b1 := writeU64LE b0 0 0x123456789abcdef0
    let b2 := writeU64LE b1 8 0xfedcba9876543210
    let b3 := writeU64LE b2 16 0x0011223344556677
    let b4 := writeU64LE b3 24 0x8899aabbccddeeff
    let b5 := writeU64LE b4 32 0x0f1e2d3c4b5a6978
    let b6 := writeU64LE b5 40 0x8796a5b4c3d2e1f0
    let b7 := writeU64LE b6 48 0x1111222233334444
    writeU64LE b7 56 0x5555666677778888
  let m0 : Mem 64 := bs0.data.toList.At 0#64
  withT3Mem bs0 (fun {sz} mem0 =>
    match interpFn ⟨[mul4x4Fn], [], []⟩ 1000 mul4x4Fn (64#64, 0#64, 32#64, ()) m0,
          mul4x4T3Go sz 0xFFFFFFFFFFFFFFFF 0 64 0 32 mem0 with
    | .ok () mSpec, .done [] memOut =>
      (List.range 8).all fun i =>
        let off := 64 + 8 * i
        let wT3 := readU64LE memOut.mem off
        match mSpec.loadInt (BitVec.ofNat 64 off) 8 with
        | some bits => UInt64.ofNat bits.toNat == wT3
        | none => false
    | _, _ => false) false

#guard testMul4x4Diff == true

private def testWatchScanDiff : Bool :=
  -- Memory layout (56 bytes):
  -- [0..32): 4 watch entries (blocker:u32, cref:u32):
  --   0: (0, 0) -> vals[0]=1 (keep at 0)
  --   1: (1, 1) -> vals[1]=0, rep=clauses[1]=3, vals[3]=1 (promote 3 at 8)
  --   2: (2, 2) -> vals[2]=255, rep=clauses[2]=4, vals[4]=0 (drop!)
  --   3: (3, 3) -> vals[3]=1 (keep at 16)
  -- [32..40): vals[0..7] = [1, 0, 255, 1, 0, 0, 0, 0]
  -- [40..56): clauses[0..3] = [0, 3, 4, 2]
  let watches := packU32LE [0, 0, 1, 1, 2, 2, 3, 3]
  let vals : ByteArray := ⟨#[1, 0, 255, 1, 0, 0, 0, 0]⟩
  let clauses := packU32LE [0, 3, 4, 2]
  let bs0 := watches ++ vals ++ clauses
  let m0 : Mem 64 := bs0.data.toList.At 0#64
  withT3Mem bs0 (fun {sz} mem0 =>
    match interpFn ⟨[watchScanFn], [], []⟩ 1000 watchScanFn
        (0#64, 32#64, 32#64, 40#64, ()) m0,
          watchScanT3Go sz 0xFFFFFFFFFFFFFFFF 0 0 32 32 40 0 0 mem0 with
    | .ok (qSpec, ()) mSpec, .done [qT3] memOut =>
      qT3 == 24 && UInt64.ofNat qSpec.toNat == qT3 &&
        (List.range 6).all fun i =>
          let off := 4 * i
          match mSpec.loadInt (BitVec.ofNat 64 off) 4 with
          | some bits => readU32LE memOut.mem off == UInt32.ofNat bits.toNat
          | none => false
    | _, _ => false) false
where
  readU32LE (bs : ByteArray) (off : Nat) : UInt32 :=
    (bs.get! off).toUInt32 ||| ((bs.get! (off + 1)).toUInt32 <<< 8) |||
      ((bs.get! (off + 2)).toUInt32 <<< 16) ||| ((bs.get! (off + 3)).toUInt32 <<< 24)

#guard testWatchScanDiff == true

private def runCollatzSumAux : Nat → T3YieldState 0 → T3Out 0
  | 0, _ => .trap
  | k + 1, s =>
    match collatzSumT3Step 0 0xFFFFFFFFFFFFFFFF s with
    | .done res mem' => .ok res mem'
    | .trap => .trap
    | .yield s' => runCollatzSumAux k s'
    | .call "collatz_check" [x, f] mem resume =>
      match collatzT3Go 0 0xFFFFFFFFFFFFFFFF 0 x f 0 0 mem with
      | .done res mem' => runCollatzSumAux k (resume res mem')
      | _ => .trap
    | .call _ _ _ _ => .trap

private def testCollatzSumDiff : Bool :=
  let m0 : Mem 64 := ∅
  match interpFn ⟨[collatzCheckFn, collatzSumFn], [], []⟩ 5000 collatzSumFn
      (10#64, 200#64, ()) m0,
        runCollatzSumAux 200 ⟨0, [10, 200, 0, 0, 0], emptyT3Mem⟩ with
  | .ok (sumSpec, ()) _, .ok [sumT3] _ =>
    sumT3 == 10 && UInt64.ofNat sumSpec.toNat == sumT3
  | _, _ => false

#guard testCollatzSumDiff == true

#print axioms collatzT3_refines
#print axioms mul4x4T3_refines
#print axioms watchScanT3_refines
#print axioms collatzSumT3_refines

end LeanQbeTest.T.FastInterpTier3Test
