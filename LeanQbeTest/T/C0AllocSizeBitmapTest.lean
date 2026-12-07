/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Std.Alloc.Spec.SizeClass
import LeanQbe.T.Std.Alloc.Proofs.Lib.Bitmap256
meta import LeanQbe.T.Std.Alloc.Spec.SizeClass
meta import LeanQbe.T.Std.Alloc.Proofs.Lib.Bitmap256

/-!
# Unit, Exhaustive `#guard`, and `<= std3` Axiom Tests for `C0Alloc` Phase 1b Math

Covers:
1. All 23 `mallocng` single-page size classes (`16..2048 B`), exhaustive `sizeToClass` over
   `0..2100`, exact table values, alignment, page packing density, fragmentation bounds, and
   division-free `classRecip` slot recovery across every valid `(c, s)` pair.
2. `Bitmap256` (`Vector (BitVec 64) 4`) across all word boundaries
   `{0, 63, 64, 127, 128, 191, 192, 255}` and all 256 bits: membership, non-interference,
   `bmPopcount`, `bmFindFirstFree`, `bmFindFirstSet`, 0-word fast-skip, `c0SlabPickSlot`,
   full alloc/free lifecycle on 256-slot & 85-slot slabs, and `BitVec 256` roundtrip.
3. `#assert_std3` + `#print axioms` verification (`<= std3`, `0` sorry, `0` unsafe).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.C0AllocSizeBitmapTest

open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Proofs.Lib

/-! ## 1. Exhaustive `#guard` Checks for All 23 Size Classes -/

#guard (List.finRange 23).map classSlotSize ==
  [16, 32, 48, 64, 80, 96, 112, 128, 160, 192, 224, 256,
   288, 336, 400, 448, 512, 576, 672, 816, 1024, 1360, 2048]

#guard (List.finRange 23).map classSlotsPerPage ==
  [256, 128, 85, 64, 51, 42, 36, 32, 25, 21, 18, 16,
   14, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2]

#guard (List.finRange 23).map classRecip ==
  [65536, 32768, 21846, 16384, 13108, 10923, 9363, 8192,
   6554, 5462, 4682, 4096, 3641, 3121, 2622, 2341,
   2048, 1821, 1561, 1286, 1024, 772, 512]

#guard (List.finRange 23).all fun c =>
  classPageOrder c == 0 &&
  classSlotSize c % 16 == 0 &&
  classSlotsPerPage c <= 256 &&
  classSlotsPerPage c == 4096 / classSlotSize c &&
  classSlotsPerPage c * classSlotSize c <= 4096 * 2 ^ (classPageOrder c) &&
  4000 <= classSlotsPerPage c * classSlotSize c &&
  sizeToClass (classSlotSize c) == some c

-- Boundary checks for `sizeToClass`
#guard sizeToClass 0 == none
#guard sizeToClass 1 == some ⟨0, by decide⟩
#guard sizeToClass 16 == some ⟨0, by decide⟩
#guard sizeToClass 17 == some ⟨1, by decide⟩
#guard sizeToClass 64 == some ⟨3, by decide⟩
#guard sizeToClass 65 == some ⟨4, by decide⟩
#guard sizeToClass 128 == some ⟨7, by decide⟩
#guard sizeToClass 129 == some ⟨8, by decide⟩
#guard sizeToClass 1360 == some ⟨21, by decide⟩
#guard sizeToClass 1361 == some ⟨22, by decide⟩
#guard sizeToClass 2048 == some ⟨22, by decide⟩
#guard sizeToClass 2049 == none
#guard sizeToClass 4096 == none

-- Exhaustive check over every `n ∈ [1..2048]`
#guard (List.range 2048).all fun k =>
  let n := k + 1
  match sizeToClass n with
  | some c =>
    c.val == c0SizeToClass n &&
    classMinSize c <= n &&
    n <= classSlotSize c &&
    (n > 128 || classSlotSize c - n < 16) &&
    (n < 64 || n > 1360 || 4 * (classSlotSize c - n) < classSlotSize c) &&
    (n < 64 || n > 816 ||
      (5 * (classSlotSize c - n) < classSlotSize c && 4 * (classSlotSize c - n) < n))
  | none => false

-- Exhaustive reciprocal slot recovery across all 23 classes & every valid slot (plus bad offsets)
#guard (List.finRange 23).all fun c =>
  let slots := classSlotsPerPage c
  let stride := classSlotSize c
  (List.range slots).all fun s =>
    let po := s * stride
    po < 4096 && po % 16 == 0 && recipSlotOfOffset c po == s &&
    -- Interior byte `+1` and `+8` must fail the `(po % 16 == 0)` check
    ((po + 1) % 16 != 0) && ((po + 8) % 16 != 0)

/-! ## 2. Exhaustive `#guard` Checks for `Bitmap256` & Word Boundaries -/

meta def boundaryBits : List Nat := [0, 63, 64, 127, 128, 191, 192, 255]

-- Single-bit set/clear/membership/popcount/findFirstSet/c0SlabPickSlot at all 8 word boundaries
#guard boundaryBits.all fun b =>
  let bm1 := bmSet bmZero b
  let bm0 := bmClear bm1 b
  bmIsSet bmZero b == false &&
  bmIsSet bm1 b == true &&
  bmPopcount bm1 == 1 &&
  bmFindFirstSet bm1 256 == some b &&
  c0SlabPickSlot bm1 == b &&
  bmFindFirstSet bm1 256 == bmScanFirstSet bm1 256 &&
  bmIsSet bm0 b == false &&
  bmPopcount bm0 == 0 &&
  bm0 == bmZero &&
  ofBitVec256 (toBitVec256 bm1) == bm1 &&
  (toBitVec256 bm1).getLsbD b == true

-- Single-bit free in `bmAllOnes` at all 8 word boundaries: tests full-word fast-skip!
#guard boundaryBits.all fun b =>
  let bm := bmClear bmAllOnes b
  !bmIsSet bm b &&
  bmPopcount bm == 255 &&
  bmFindFirstFree bm 256 == some b &&
  bmFindFirstFree bm 256 == bmScanFirstFree bm 256 &&
  bmFindFirstFree bm b == none &&
  bmFindFirstFree bm (b + 1) == some b &&
  bmSet bm b == bmAllOnes &&
  bmPopcount (bmSet bm b) == 256

-- Exhaustive single-bit check across ALL 256 bit positions `0..255`
#guard (List.range 256).all fun b =>
  let s1 := bmSet bmZero b
  let f1 := bmClear bmAllOnes b
  bmIsSet s1 b == true &&
  bmPopcount s1 == 1 &&
  bmFindFirstSet s1 256 == some b &&
  c0SlabPickSlot s1 == b &&
  bmFindFirstFree f1 256 == some b &&
  bmPopcount f1 == 255

-- Non-interference across all distinct pairs of boundary bits
#guard boundaryBits.all fun b1 =>
  boundaryBits.all fun b2 =>
    if b1 == b2 then true
    else
      let bm := bmSet bmZero b1
      let bm2 := bmSet bm b2
      let bm3 := bmClear bm2 b1
      bmIsSet bm b2 == false &&
      bmIsSet bm2 b1 == true &&
      bmIsSet bm2 b2 == true &&
      bmPopcount bm2 == 2 &&
      bmIsSet bm3 b1 == false &&
      bmIsSet bm3 b2 == true &&
      bmPopcount bm3 == 1 &&
      bmSet (bmSet bmZero b1) b2 == bmSet (bmSet bmZero b2) b1 &&
      bmSet (bmClear bmAllOnes b1) b2 == bmClear (bmSet bmAllOnes b2) b1

-- Out-of-bounds indices (`>= 256`) are safe no-ops
#guard bmIsSet bmAllOnes 256 == false
#guard bmIsSet bmAllOnes 300 == false
#guard bmSet bmZero 256 == bmZero
#guard bmClear bmAllOnes 256 == bmAllOnes

-- `bmInitLow` matches every class slot count `classSlotsPerPage c` and all boundary counts
#guard (List.finRange 23).all fun c =>
  let slots := classSlotsPerPage c
  let bm := bmInitLow slots
  bmPopcount bm == slots &&
  bmFindFirstSet bm slots == some 0 &&
  (List.range 256).all (fun i => bmIsSet bm i == decide (i < slots))

-- Explicit 0-word fast-skip across words 0, 1, 2, 3
#guard bmFindFirstSetRaw (Bitmap256.ofWords 0#64 0#64 0#64 0#64) == none
#guard bmFindFirstSetRaw (Bitmap256.ofWords 0#64 (1#64 <<< 0) 0#64 0#64) == some 64
#guard bmFindFirstSetRaw (Bitmap256.ofWords 0#64 0#64 (1#64 <<< 63) 0#64) == some 191
#guard bmFindFirstSetRaw (Bitmap256.ofWords 0#64 0#64 0#64 (1#64 <<< 0)) == some 192
#guard bmFindFirstSetRaw (Bitmap256.ofWords 0#64 0#64 0#64 (1#64 <<< 63)) == some 255

-- Full occupancy-mode alloc/free lifecycle on an 85-slot slab (straddling bit 63/64)
meta def runOccupancyLifecycle (slots : Nat) : Bool :=
  let (bmFull, allocOk) :=
    (List.range slots).foldl (fun (bm, ok) expected =>
      match bmFindFirstFree bm slots with
      | some idx =>
        let bm' := bmSet bm idx
        (bm', ok && idx == expected && bmPopcount bm' == expected + 1)
      | none => (bm, false)) (bmZero, true)
  let fullExhausted :=
    bmFindFirstFree bmFull slots == none && bmPopcount bmFull == slots
  -- Free out-of-order at boundary indices 64, 63, 0, slots - 1 and re-allocate in ascending order
  let bmAfterFrees := bmClear (bmClear (bmClear (bmClear bmFull 64) 63) 0) (slots - 1)
  let reallocOk :=
    bmPopcount bmAfterFrees == slots - 4 &&
    bmFindFirstFree bmAfterFrees slots == some 0 &&
    bmFindFirstFree (bmSet bmAfterFrees 0) slots == some 63 &&
    bmFindFirstFree (bmSet (bmSet bmAfterFrees 0) 63) slots == some 64 &&
    bmFindFirstFree (bmSet (bmSet (bmSet bmAfterFrees 0) 63) 64) slots == some (slots - 1)
  allocOk && fullExhausted && reallocOk

#guard runOccupancyLifecycle 85
#guard runOccupancyLifecycle 256

-- Full free-mask (`c0_slab_alloc`) lifecycle on a 256-slot slab
meta def runFreeMaskLifecycle (slots : Nat) : Bool :=
  let init := bmInitLow slots
  let (bmEmpty, allocOk) :=
    (List.range slots).foldl (fun (bm, ok) expected =>
      match bmFindFirstSet bm slots with
      | some idx =>
        let picked := c0SlabPickSlot bm
        let bm' := bmClear bm idx
        (bm', ok && idx == expected && picked == idx &&
          bmPopcount bm' == slots - expected - 1)
      | none => (bm, false)) (init, true)
  allocOk && bmEmpty == bmZero && bmFindFirstSet bmEmpty slots == none

#guard runFreeMaskLifecycle 85
#guard runFreeMaskLifecycle 256

/-! ## 3. Compile-Time `<= std3` Axiom Audit (`#assert_std3` & `#print axioms`) -/

#assert_std3 LeanQbe.T.Std.Alloc.Spec.classSlotSize_aligned16
#assert_std3 LeanQbe.T.Std.Alloc.Spec.classSlotsPerPage_le_256
#assert_std3 LeanQbe.T.Std.Alloc.Spec.classSlotsPerPage_mul_le_page
#assert_std3 LeanQbe.T.Std.Alloc.Spec.classPageUtil_ge_976_permille
#assert_std3 LeanQbe.T.Std.Alloc.Spec.sizeToClass_of_range
#assert_std3 LeanQbe.T.Std.Alloc.Spec.sizeToClass_eq_some_iff
#assert_std3 LeanQbe.T.Std.Alloc.Spec.sizeToClass_minimal
#assert_std3 LeanQbe.T.Std.Alloc.Spec.sizeToClass_classSlotSize
#assert_std3 LeanQbe.T.Std.Alloc.Spec.sizeToClass_frag_lt_25pct_le_1360
#assert_std3 LeanQbe.T.Std.Alloc.Spec.sizeToClass_frag_lt_20pct_le_816
#assert_std3 LeanQbe.T.Std.Alloc.Spec.sizeToClass_frag_le_34pct_ge_64
#assert_std3 LeanQbe.T.Std.Alloc.Spec.classAvgFrag_lt_12_5pct
#assert_std3 LeanQbe.T.Std.Alloc.Spec.classesAvgFrag_64_1360_lt_12_5pct
#assert_std3 LeanQbe.T.Std.Alloc.Spec.classesAvgFrag_64_2048_lt_14pct
#assert_std3 LeanQbe.T.Std.Alloc.Spec.classRecip_exact
#assert_std3 LeanQbe.T.Std.Alloc.Spec.classRecip_slot_iff

#assert_std3 LeanQbe.T.Std.Alloc.Proofs.Lib.bmIsSet_bmSet_self
#assert_std3 LeanQbe.T.Std.Alloc.Proofs.Lib.bmIsSet_bmSet_ne
#assert_std3 LeanQbe.T.Std.Alloc.Proofs.Lib.bmIsSet_bmClear_self
#assert_std3 LeanQbe.T.Std.Alloc.Proofs.Lib.bmIsSet_bmClear_ne
#assert_std3 LeanQbe.T.Std.Alloc.Proofs.Lib.bmSet_bmClear_comm
#assert_std3 LeanQbe.T.Std.Alloc.Proofs.Lib.bmPopcount_bmSet_of_false
#assert_std3 LeanQbe.T.Std.Alloc.Proofs.Lib.bmPopcount_bmClear_of_true
#assert_std3 LeanQbe.T.Std.Alloc.Proofs.Lib.bmPopcount_bmInitLow
#assert_std3 LeanQbe.T.Std.Alloc.Proofs.Lib.bmFindFirstSet_eq_scan
#assert_std3 LeanQbe.T.Std.Alloc.Proofs.Lib.bmFindFirstFree_eq_scan
#assert_std3 LeanQbe.T.Std.Alloc.Proofs.Lib.bmFindFirstFree_eq_some_iff
#assert_std3 LeanQbe.T.Std.Alloc.Proofs.Lib.bmFindFirstFree_isSome_iff
#assert_std3 LeanQbe.T.Std.Alloc.Proofs.Lib.c0SlabPickSlot_eq_bmFindFirstSetRaw
#assert_std3 LeanQbe.T.Std.Alloc.Proofs.Lib.ofBitVec256_toBitVec256
#assert_std3 LeanQbe.T.Std.Alloc.Proofs.Lib.toBitVec256_ofBitVec256
#assert_std3 LeanQbe.T.Std.Alloc.Proofs.Lib.toBitVec256_bmSet
#assert_std3 LeanQbe.T.Std.Alloc.Proofs.Lib.toBitVec256_bmClear

#print axioms LeanQbe.T.Std.Alloc.Spec.sizeToClass_eq_some_iff
#print axioms LeanQbe.T.Std.Alloc.Spec.classRecip_slot_iff
#print axioms LeanQbe.T.Std.Alloc.Spec.sizeToClass_frag_lt_25pct_le_1360
#print axioms LeanQbe.T.Std.Alloc.Spec.classesAvgFrag_64_1360_lt_12_5pct
#print axioms LeanQbe.T.Std.Alloc.Proofs.Lib.bmFindFirstFree_eq_some_iff
#print axioms LeanQbe.T.Std.Alloc.Proofs.Lib.bmFindFirstSet_eq_scan
#print axioms LeanQbe.T.Std.Alloc.Proofs.Lib.bmPopcount_bmSet_of_false
#print axioms LeanQbe.T.Std.Alloc.Proofs.Lib.bmPopcount_bmClear_of_true
#print axioms LeanQbe.T.Std.Alloc.Proofs.Lib.c0SlabPickSlot_eq_bmFindFirstSetRaw

end LeanQbeTest.T.C0AllocSizeBitmapTest
