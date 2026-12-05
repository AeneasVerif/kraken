/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.ByteArrayLE
meta import LeanQbe.T.FastInterp.ByteArrayLE

/-!
# Runtime & Interpreter Tests for `ByteArray` Little-Endian Polyfill

Verifies `ByteArray.ugetUInt32LE`, `ByteArray.usetUInt32LE`, `ByteArray.ugetUInt64LE`, and
`ByteArray.usetUInt64LE` under the Lean interpreter (`#guard` via `precompileLibrary = true`
`.so`) across aligned/unaligned offsets `0..8`, exact boundaries (`i + 4 = size`, `i + 8 = size`),
shared/COW aliasing preservation, byte-by-byte reference agreement, and `<= std3` axioms.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.ByteArrayLETest

private def refReadU32 (a : ByteArray) (off : Nat) : UInt32 :=
  a[off]!.toUInt32 |||
    (a[off + 1]!.toUInt32 <<< 8) |||
    (a[off + 2]!.toUInt32 <<< 16) |||
    (a[off + 3]!.toUInt32 <<< 24)

private def refReadU64 (a : ByteArray) (off : Nat) : UInt64 :=
  a[off]!.toUInt64 |||
    (a[off + 1]!.toUInt64 <<< 8) |||
    (a[off + 2]!.toUInt64 <<< 16) |||
    (a[off + 3]!.toUInt64 <<< 24) |||
    (a[off + 4]!.toUInt64 <<< 32) |||
    (a[off + 5]!.toUInt64 <<< 40) |||
    (a[off + 6]!.toUInt64 <<< 48) |||
    (a[off + 7]!.toUInt64 <<< 56)

private def refWriteU32 (a : ByteArray) (off : Nat) (v : UInt32) : ByteArray :=
  (((a.set! off v.toUInt8)
    |>.set! (off + 1) (v >>> 8).toUInt8)
    |>.set! (off + 2) (v >>> 16).toUInt8)
    |>.set! (off + 3) (v >>> 24).toUInt8

private def refWriteU64 (a : ByteArray) (off : Nat) (v : UInt64) : ByteArray :=
  (((((((a.set! off v.toUInt8)
    |>.set! (off + 1) (v >>> 8).toUInt8)
    |>.set! (off + 2) (v >>> 16).toUInt8)
    |>.set! (off + 3) (v >>> 24).toUInt8)
    |>.set! (off + 4) (v >>> 32).toUInt8)
    |>.set! (off + 5) (v >>> 40).toUInt8)
    |>.set! (off + 6) (v >>> 48).toUInt8)
    |>.set! (off + 7) (v >>> 56).toUInt8

private theorem usz_toNat_le (n : Nat) : (USize.ofNat n).toNat ≤ n := by
  simpa [USize.toNat_ofNat] using Nat.mod_le n USize.size

private def sampleBytes : ByteArray :=
  ByteArray.mk #[
    0x10, 0x21, 0x32, 0x43, 0x54, 0x65, 0x76, 0x87,
    0x98, 0xA9, 0xBA, 0xCB, 0xDC, 0xED, 0xFE, 0x0F,
    0xA5, 0x5A
  ]

private theorem check_bound_le {a : ByteArray} {n k : Nat} (h : n + k ≤ a.size) :
    (USize.ofNat n).toNat + k ≤ a.size :=
  Nat.le_trans (Nat.add_le_add_right (usz_toNat_le n) k) h

#guard (sampleBytes.ugetUInt32LE 0 (check_bound_le (n := 0) (by decide)) == 0x43322110 &&
  sampleBytes.ugetUInt32LE 1 (check_bound_le (n := 1) (by decide)) == 0x54433221 &&
  sampleBytes.ugetUInt32LE 14 (check_bound_le (n := 14) (by decide)) == 0x5AA50FFE)

#guard (sampleBytes.ugetUInt64LE 0 (check_bound_le (n := 0) (by decide)) == 0x8776655443322110 &&
  sampleBytes.ugetUInt64LE 1 (check_bound_le (n := 1) (by decide)) == 0x9887766554433221 &&
  sampleBytes.ugetUInt64LE 10 (check_bound_le (n := 10) (by decide)) == 0x5AA50FFEEDDCCBBA)

private def checkAllOffsets32 : Bool :=
  let v32 : UInt32 := 0xDEADBEEF
  (List.range 15).all fun off =>
    if h : off + 4 ≤ sampleBytes.size then
      let u := USize.ofNat off
      have hu : u.toNat + 4 ≤ sampleBytes.size := check_bound_le h
      let got := sampleBytes.usetUInt32LE u v32 hu
      let exp := refWriteU32 sampleBytes off v32
      got == exp &&
        got.ugetUInt32LE u (by rw [ByteArray.size_usetUInt32LE]; exact hu) == v32 &&
        sampleBytes.ugetUInt32LE u hu == refReadU32 sampleBytes off
    else false

private def checkAllOffsets64 : Bool :=
  let v64 : UInt64 := 0xFEDCBA9876543210
  (List.range 11).all fun off =>
    if h : off + 8 ≤ sampleBytes.size then
      let u := USize.ofNat off
      have hu : u.toNat + 8 ≤ sampleBytes.size := check_bound_le h
      let got := sampleBytes.usetUInt64LE u v64 hu
      let exp := refWriteU64 sampleBytes off v64
      got == exp &&
        got.ugetUInt64LE u (by rw [ByteArray.size_usetUInt64LE]; exact hu) == v64 &&
        sampleBytes.ugetUInt64LE u hu == refReadU64 sampleBytes off
    else false

#guard checkAllOffsets32
#guard checkAllOffsets64

private def checkBoundaryExact : Bool :=
  let a4 := ByteArray.mk #[1, 2, 3, 4]
  let b4 := a4.usetUInt32LE 0 0x89ABCDEF (check_bound_le (n := 0) (by decide))
  let a8 := ByteArray.mk #[1, 2, 3, 4, 5, 6, 7, 8]
  let b8 := a8.usetUInt64LE 0 0x0123456789ABCDEF (check_bound_le (n := 0) (by decide))
  b4.ugetUInt32LE 0 (check_bound_le (n := 0) (by decide)) == 0x89ABCDEF &&
    b4 == ByteArray.mk #[0xEF, 0xCD, 0xAB, 0x89] &&
    a4 == ByteArray.mk #[1, 2, 3, 4] &&
    b8.ugetUInt64LE 0 (check_bound_le (n := 0) (by decide)) == 0x0123456789ABCDEF &&
    b8 == ByteArray.mk #[0xEF, 0xCD, 0xAB, 0x89, 0x67, 0x45, 0x23, 0x01] &&
    a8 == ByteArray.mk #[1, 2, 3, 4, 5, 6, 7, 8]

#guard checkBoundaryExact

private def checkCowAliasing : Bool :=
  let base := ByteArray.mk #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  let aliasRef := base
  let updated32 := aliasRef.usetUInt32LE 3 0x11223344 (check_bound_le (n := 3) (by decide))
  let updated64 :=
    aliasRef.usetUInt64LE 2 0xAABBCCDDEEFF0011 (check_bound_le (n := 2) (by decide))
  base.ugetUInt64LE 0 (check_bound_le (n := 0) (by decide)) == 0x0706050403020100 &&
    aliasRef.ugetUInt32LE 8 (check_bound_le (n := 8) (by decide)) == 0x0B0A0908 &&
    updated32.ugetUInt32LE 3
      (check_bound_le (n := 3) (by rw [ByteArray.size_usetUInt32LE]; decide)) == 0x11223344 &&
    updated32.ugetUInt32LE 7
      (check_bound_le (n := 7) (by rw [ByteArray.size_usetUInt32LE]; decide)) == 0x0A090807 &&
    updated64.ugetUInt64LE 2
      (check_bound_le (n := 2) (by rw [ByteArray.size_usetUInt64LE]; decide)) ==
        0xAABBCCDDEEFF0011 &&
    updated64[0]! == 0 && updated64[11]! == 11

#guard checkCowAliasing

/-- info: 'ByteArray.ugetUInt32LE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ByteArray.ugetUInt32LE
/-- info: 'ByteArray.usetUInt32LE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ByteArray.usetUInt32LE
/-- info: 'ByteArray.ugetUInt64LE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ByteArray.ugetUInt64LE
/-- info: 'ByteArray.usetUInt64LE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ByteArray.usetUInt64LE

/--
info: 'ByteArray.size_usetUInt32LE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ByteArray.size_usetUInt32LE
/--
info: 'ByteArray.size_usetUInt64LE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ByteArray.size_usetUInt64LE
/--
info: 'ByteArray.getElem_usetUInt32LE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ByteArray.getElem_usetUInt32LE
/--
info: 'ByteArray.getElem_usetUInt64LE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ByteArray.getElem_usetUInt64LE

/--
info: 'ByteArray.ugetUInt32LE_eq_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ByteArray.ugetUInt32LE_eq_bytes
/--
info: 'ByteArray.ugetUInt64LE_eq_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ByteArray.ugetUInt64LE_eq_bytes
/--
info: 'ByteArray.ugetUInt32LE_usetUInt32LE_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ByteArray.ugetUInt32LE_usetUInt32LE_self
/--
info: 'ByteArray.ugetUInt64LE_usetUInt64LE_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ByteArray.ugetUInt64LE_usetUInt64LE_self

end LeanQbeTest.T.ByteArrayLETest
