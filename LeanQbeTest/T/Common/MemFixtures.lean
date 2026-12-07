module

public import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import Kraken.Mem

/-!
# Shared Concrete Initial Memory & `ByteArray` ↔ `Mem 64` Fixtures (`Common.MemFixtures`)

Parameterized single-word `bytes64 [v]` initial memory byte vectors, separation-logic framing
lemmas, empty/seeded `Mem 64` fixtures, and little-endian `ByteArray` ↔ `Mem 64` / frame helpers
shared across linking, certificate, copy-widening, and `FastInterp` kernel test suites.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Common.MemFixtures

open Std.ExtHashMap LeanQbe.T

/-- Empty `Mem 64` (`([] : List UInt8).At 0#64`). -/
@[expose] def emptyMem : Mem 64 := ([] : List UInt8).At 0#64

/-- Concrete single-64-bit-cell initial memory image at address `0x1000#64`. -/
@[expose] def initMemBytesOf (v : BitVec 64) : List UInt8 :=
  bytes64 [v]

/-- Length bound required by `TargetInit.run_ret1_sep` / `LinkedCert.eventually_ret1_sep_i64`. -/
theorem initMemBytesOf_len (v : BitVec 64) : (initMemBytesOf v).length ≤ 8192 := by
  simp [initMemBytesOf, bytes64_length]

/-- Separation-logic cell witness for `initMemBytesOf v` placed at `0x1000#64`. -/
theorem initMemBytesOf_cell (v : BitVec 64) :
    (cell64 0x1000#64 v ⋆ emp) ((initMemBytesOf v).At 0x1000#64) := by
  have h := array64_bytes 0x1000#64 [v] (by simp)
  simpa [initMemBytesOf, array64, array] using h

#assert_std3 initMemBytesOf_len

/-- info:
'LeanQbeTest.T.Common.MemFixtures.initMemBytesOf_cell'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms initMemBytesOf_cell

/-- Deterministically populate `n` bytes starting at `base` in `m` from `seed`. -/
@[expose] def seedMemRange (base : BitVec 64) (n seed : Nat) (m : Mem 64 := ∅) : Mem 64 :=
  (List.range n).foldl (fun acc j =>
    acc.insert (base + BitVec.ofNat 64 j) (UInt8.ofNat ((seed + j * 37 + 13) % 256))) m

/-- Read `n` consecutive optional bytes starting at `base` from `m`. -/
@[expose] def readMemRange (m : Mem 64) (base : BitVec 64) (n : Nat) : List (Option UInt8) :=
  (List.range n).map fun j => m.get? (base + BitVec.ofNat 64 j)

/-- Append a little-endian `UInt64` (`8` bytes) onto `ba`. -/
@[expose] def pushU64LE (ba : ByteArray) (v : UInt64) : ByteArray := Id.run do
  let mut out := ba
  for j in [:8] do
    out := out.push (UInt8.ofNat ((v >>> UInt64.ofNat (8 * j)).toNat % 256))
  return out

/-- Overwrite `8` bytes at `addr` in `ba` with little-endian `v`. -/
@[expose] def writeU64LEBA (ba : ByteArray) (addr : Nat) (v : UInt64) : ByteArray := Id.run do
  let mut out := ba
  for j in [:8] do
    out := out.set! (addr + j) (UInt8.ofNat ((v >>> UInt64.ofNat (8 * j)).toNat % 256))
  return out

/-- Read a little-endian `UInt64` (`8` bytes) at `addr` in `ba`. -/
@[expose] def readU64LEBA (ba : ByteArray) (addr : Nat) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for j in [:8] do
    let b : UInt64 := UInt64.ofNat (ba.get! (addr + j)).toNat
    acc := acc ||| (b <<< UInt64.ofNat (8 * j))
  return acc

/-- Overwrite bytes starting at `baseOff` in `ba` with `bs`. -/
@[expose] def writeBytesBA (ba : ByteArray) (baseOff : Nat) (bs : List UInt8) :
    ByteArray := Id.run do
  let mut out := ba
  let mut idx := 0
  for b in bs do
    out := out.set! (baseOff + idx) b
    idx := idx + 1
  return out

/-- Overwrite consecutive `UInt64` limbs starting at byte offset `baseOff` in `ba`. -/
@[expose] def writeLimbsBA (ba : ByteArray) (baseOff : Nat) (xs : List UInt64) :
    ByteArray := Id.run do
  let mut out := ba
  let mut idx := 0
  for v in xs do
    out := writeU64LEBA out (baseOff + idx * 8) v
    idx := idx + 1
  return out

/-- Read `n` consecutive little-endian `UInt64` limbs at byte offset `base.toNat` from `ba`. -/
@[expose] def readLimbsBA (ba : ByteArray) (base : UInt64) (n : Nat) : List UInt64 :=
  (List.range n).map fun k => readU64LEBA ba (base.toNat + k * 8)

/-- Convert `ba : ByteArray` into a `Mem 64` initialized at `0 .. ba.size - 1`. -/
@[expose] def baToMem64 (ba : ByteArray) : Mem 64 := Id.run do
  let mut m : Mem 64 := ∅
  for addr in [:ba.size] do
    m := m.insert (BitVec.ofNat 64 addr) (ba.get! addr)
  return m

/-- True iff `m` agrees byte-for-byte with `ba` at `0 .. ba.size - 1`. -/
@[expose] def mem64MatchesBA (m : Mem 64) (ba : ByteArray) : Bool := Id.run do
  for addr in [:ba.size] do
    match m.get? (BitVec.ofNat 64 addr) with
    | none => return false
    | some b => if b != ba.get! addr then return false
  return true

/-- Pack a `UInt64` slot list into a little-endian `ByteArray` high-frame image. -/
@[expose] def frameToHi (f : List UInt64) : ByteArray :=
  f.foldl pushU64LE (ByteArray.emptyWithCapacity (f.length * 8))

/-- Unpack `ns` little-endian `UInt64` slots from a `ByteArray` high-frame image. -/
@[expose] def hiToFrame (hi : ByteArray) (ns : Nat) : List UInt64 :=
  (List.range ns).map fun k => readU64LEBA hi (k * 8)

end LeanQbeTest.T.Common.MemFixtures
