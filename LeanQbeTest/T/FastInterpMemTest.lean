/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.FastInterp.MemLemmas
import LeanQbe.T.FastInterp.LayoutLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Linear Memory & Deterministic Layout Tests (`LeanQbeTest.T.FastInterpMemTest`)

Executable `#guard` round-trip, boundary, little-endian ordering, `ld1`/`st1` boolean values, and
`base = 0` `initMem` / `extractOut` tests for `LeanQbe.T.FastInterp.Mem`, plus `#print axioms`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpMemTest

open LeanQbe.T.FastInterp

private theorem usize_lit_eq {j : Nat} (hj : j < 2 ^ 32) :
    (OfNat.ofNat j : USize).toNat = j := by
  have hj_sz : j < USize.size := Nat.lt_of_lt_of_le hj USize.le_size
  rw [USize.toNat_ofNat, Nat.mod_eq_of_lt hj_sz]

private theorem usize_ofNat_lt {j sz : Nat} (hj : j < sz) (hsz : sz < 2 ^ 32) :
    (USize.ofNat j).toNat < sz := by
  have hj_sz : j < USize.size := Nat.lt_of_lt_of_le (by omega) USize.le_size
  rw [USize.toNat_ofNat', Nat.mod_eq_of_lt hj_sz]
  exact hj

private theorem mkHsz {mem : ByteArray} (h : mem.size < 2 ^ 32) : mem.size < USize.size :=
  Nat.lt_of_lt_of_le h USize.le_size

private def rt1 (mem : ByteArray) (j : Nat) (hj : j < mem.size) (hsz : mem.size < 2 ^ 32)
    (v : UInt64) : UInt64 :=
  have ho : (USize.ofNat j).toNat < mem.size := usize_ofNat_lt hj hsz
  let mem' := st1 mem (USize.ofNat j) v ho
  ld1 mem' (USize.ofNat j) (by rw [st1_size]; exact ho)

private def rt2 (mem : ByteArray) (j : Nat) (hj : j + 1 < mem.size) (hsz : mem.size < 2 ^ 32)
    (v : UInt64) : UInt64 :=
  have ho : (USize.ofNat j).toNat + 1 < mem.size := by
    have := usize_ofNat_lt (by omega : j < mem.size) hsz
    have hj_sz : j < USize.size := Nat.lt_of_lt_of_le (by omega) USize.le_size
    rw [USize.toNat_ofNat', Nat.mod_eq_of_lt hj_sz]; exact hj
  have hlt := mkHsz hsz
  let mem' := st2 mem (USize.ofNat j) v ho hlt
  have hmsz : mem'.size = mem.size := st2_size ..
  ld2 mem' (USize.ofNat j) (hmsz ▸ ho) (hmsz ▸ hlt)

private def rt4 (mem : ByteArray) (j : Nat) (hj : j + 3 < mem.size) (hsz : mem.size < 2 ^ 32)
    (v : UInt64) : UInt64 :=
  have ho : (USize.ofNat j).toNat + 3 < mem.size := by
    have hj_sz : j < USize.size := Nat.lt_of_lt_of_le (by omega) USize.le_size
    rw [USize.toNat_ofNat', Nat.mod_eq_of_lt hj_sz]; exact hj
  have hlt := mkHsz hsz
  let mem' := st4 mem (USize.ofNat j) v ho hlt
  have hmsz : mem'.size = mem.size := st4_size ..
  ld4 mem' (USize.ofNat j) (hmsz ▸ ho) (hmsz ▸ hlt)

private def rt8 (mem : ByteArray) (j : Nat) (hj : j + 7 < mem.size) (hsz : mem.size < 2 ^ 32)
    (v : UInt64) : UInt64 :=
  have ho : (USize.ofNat j).toNat + 7 < mem.size := by
    have hj_sz : j < USize.size := Nat.lt_of_lt_of_le (by omega) USize.le_size
    rw [USize.toNat_ofNat', Nat.mod_eq_of_lt hj_sz]; exact hj
  have hlt := mkHsz hsz
  let mem' := st8 mem (USize.ofNat j) v ho hlt
  have hmsz : mem'.size = mem.size := st8_size ..
  ld8 mem' (USize.ofNat j) (hmsz ▸ ho) (hmsz ▸ hlt)

private def buf16 : ByteArray := zeroBytes 16
private theorem buf16_lt : buf16.size < 2 ^ 32 := by decide

-- 1. Round-trips at offset `0` and last valid offset `size - k`
#guard rt1 buf16 0 (by decide) buf16_lt 0xab == 0xab
#guard rt1 buf16 15 (by decide) buf16_lt 0xcd == 0xcd
#guard rt1 buf16 0 (by decide) buf16_lt 0x1234 == 0x34
#guard rt1 buf16 0 (by decide) buf16_lt 0 == 0
#guard rt1 buf16 15 (by decide) buf16_lt 1 == 1

#guard rt2 buf16 0 (by decide) buf16_lt 0x1234 == 0x1234
#guard rt2 buf16 14 (by decide) buf16_lt 0xbeef == 0xbeef
#guard rt2 buf16 0 (by decide) buf16_lt 0x123456 == 0x3456

#guard rt4 buf16 0 (by decide) buf16_lt 0xdeadbeef == 0xdeadbeef
#guard rt4 buf16 12 (by decide) buf16_lt 0xcafebabe == 0xcafebabe
#guard rt4 buf16 0 (by decide) buf16_lt 0x123456789abcdef0 == 0x9abcdef0

#guard rt8 buf16 0 (by decide) buf16_lt 0x0123456789abcdef == 0x0123456789abcdef
#guard rt8 buf16 8 (by decide) buf16_lt 0xfedcba9876543210 == 0xfedcba9876543210

-- 2. Minimal-size buffer boundary checks (`size = 1, 2, 4, 8`)
private def buf1 : ByteArray := zeroBytes 1
private theorem buf1_lt : buf1.size < 2 ^ 32 := by decide
#guard rt1 buf1 0 (by decide) buf1_lt 0x5a == 0x5a

private def buf2 : ByteArray := zeroBytes 2
private theorem buf2_lt : buf2.size < 2 ^ 32 := by decide
#guard rt2 buf2 0 (by decide) buf2_lt 0xa55a == 0xa55a

private def buf4 : ByteArray := zeroBytes 4
private theorem buf4_lt : buf4.size < 2 ^ 32 := by decide
#guard rt4 buf4 0 (by decide) buf4_lt 0x13572468 == 0x13572468

private def buf8 : ByteArray := zeroBytes 8
private theorem buf8_lt : buf8.size < 2 ^ 32 := by decide
#guard rt8 buf8 0 (by decide) buf8_lt 0x0f1e2d3c4b5a6978 == 0x0f1e2d3c4b5a6978

-- 3. Little-endian byte ordering & untouched-byte preservation
private def leCheck : Bool :=
  let mem := zeroBytes 10
  have hsz : mem.size < 2 ^ 32 := by decide
  have hlt := mkHsz hsz
  have ho0 : (0 : USize).toNat < mem.size := by rw [usize_lit_eq (by decide)]; decide
  let m1 := st1 mem 0 0xaa ho0
  have hm1 : m1.size = mem.size := st1_size ..
  have ho1_8 : (1 : USize).toNat + 7 < m1.size := by
    rw [hm1, usize_lit_eq (by decide)]; decide
  let m2 := st8 m1 1 0x0102030405060708 ho1_8 (hm1 ▸ hlt)
  have hm2 : m2.size = 10 := (st8_size ..).trans hm1
  have hlt2 : m2.size < USize.size := Nat.lt_of_lt_of_le (by omega) USize.le_size
  have b1 := fun (j : Nat) (hj : j < 10) =>
    ld1 m2 (USize.ofNat j) (hm2 ▸ usize_ofNat_lt hj (by decide))
  have b2 := ld2 m2 1
    (by rw [hm2, usize_lit_eq (by decide)]; decide) hlt2
  have b4 := ld4 m2 1
    (by rw [hm2, usize_lit_eq (by decide)]; decide) hlt2
  b1 0 (by decide) == 0xaa &&
  b1 1 (by decide) == 0x08 &&
  b1 2 (by decide) == 0x07 &&
  b1 8 (by decide) == 0x01 &&
  b1 9 (by decide) == 0x00 &&
  b2 == 0x0708 &&
  b4 == 0x05060708

#guard leCheck == true

-- 4. All-empty `initMem` / `extractOut` and contiguous `base = 0` 3-buffer layout
#guard match initMem ByteArray.empty ByteArray.empty 0 with
  | none => false
  | some mem => mem.size == 0 && extractOut 0 0 0 mem == ByteArray.empty

#guard p1 == 0#64
#guard p2 5 == 5#64
#guard po 5 3 == 8#64
#guard p1U64 == 0
#guard p2U64 5 == 5
#guard poU64 5 3 == 8

private def layoutRoundTrip : Bool :=
  let bs1 := ByteArray.mk #[0x10, 0x20, 0x30]
  let bs2 := ByteArray.mk #[0x40, 0x50]
  let outlen := 4
  match hinit : initMem bs1 bs2 outlen with
  | none => false
  | some mem =>
    let hmsz : mem.size = 9 := initMem_size hinit
    let hlt : mem.size < USize.size := initMem_lt_usize hinit
    let off0 : USize := 0
    let off1 : USize := (p2U64 bs1.size).toUSize
    let offO : USize := (poU64 bs1.size bs2.size).toUSize
    have ho0 : off0.toNat < mem.size := by
      dsimp only [off0]; rw [hmsz, usize_lit_eq (by decide)]; decide
    have ho1 : off1.toNat < mem.size := by
      have h1 : (p2U64 bs1.size).toNat < mem.size := by rw [hmsz]; decide
      have hsz1 : (p2U64 bs1.size).toNat < USize.size := Nat.lt_trans h1 hlt
      dsimp only [off1]; rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt hsz1]; exact h1
    have hoO : offO.toNat + 3 < mem.size := by
      have ho : (poU64 bs1.size bs2.size).toNat + 3 < mem.size := by rw [hmsz]; decide
      have hszO : (poU64 bs1.size bs2.size).toNat < USize.size := Nat.lt_trans (by omega) hlt
      dsimp only [offO]; rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt hszO]; exact ho
    let preOk :=
      mem.size == 9 &&
      ld1 mem off0 ho0 == 0x10 &&
      ld1 mem off1 ho1 == 0x40 &&
      ld4 mem offO hoO hlt == 0 &&
      extractOut bs1.size bs2.size outlen mem == zeroBytes 4
    let mem' := st4 mem offO 0x04030201 hoO hlt
    have hm' : mem'.size = mem.size := st4_size ..
    have ho4 : (4 : USize).toNat < mem'.size := by
      rw [hm', hmsz, usize_lit_eq (by decide)]; decide
    preOk &&
    ld1 mem' off0 (hm' ▸ ho0) == 0x10 &&
    ld1 mem' 4 ho4 == 0x50 &&
    extractOut bs1.size bs2.size outlen mem' == ByteArray.mk #[0x01, 0x02, 0x03, 0x04]

#guard layoutRoundTrip == true

-- 5. Axiom footprint checks (`<= std3`)
#assert_std3 LeanQbe.T.FastInterp.ld1_eq_spec
#assert_std3 LeanQbe.T.FastInterp.ld2_eq_spec
#assert_std3 LeanQbe.T.FastInterp.ld4_eq_spec
#assert_std3 LeanQbe.T.FastInterp.ld8_eq_spec
#assert_std3 LeanQbe.T.FastInterp.st1_eq_spec
#assert_std3 LeanQbe.T.FastInterp.st2_eq_spec
#assert_std3 LeanQbe.T.FastInterp.st4_eq_spec
#assert_std3 LeanQbe.T.FastInterp.st8_eq_spec
#assert_std3 LeanQbe.T.FastInterp.ld1_of_loadVal
#assert_std3 LeanQbe.T.FastInterp.ld2_of_loadVal
#assert_std3 LeanQbe.T.FastInterp.ld4_of_loadVal
#assert_std3 LeanQbe.T.FastInterp.ld8_of_loadVal
#assert_std3 LeanQbe.T.FastInterp.ldK_of_loadVal_bits
#assert_std3 LeanQbe.T.FastInterp.ldBool_of_loadVal
#assert_std3 LeanQbe.T.FastInterp.st1_of_storeMem
#assert_std3 LeanQbe.T.FastInterp.st2_of_storeMem
#assert_std3 LeanQbe.T.FastInterp.st4_of_storeMem
#assert_std3 LeanQbe.T.FastInterp.st8_of_storeMem
#assert_std3 LeanQbe.T.FastInterp.layout_sep
#assert_std3 LeanQbe.T.FastInterp.initMem_refines
#assert_std3 LeanQbe.T.FastInterp.extractOut_of_loadBytes

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``LeanQbe.T.FastInterp.memRefines_loadBytes, ``LeanQbe.T.FastInterp.memRefines_loadVal_bounds,
  ``LeanQbe.T.FastInterp.memRefines_storeMem_bounds]
end LeanQbeTest.T.FastInterpMemTest
