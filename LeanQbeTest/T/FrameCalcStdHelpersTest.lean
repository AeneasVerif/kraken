/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.Std.SliceCarve
import LeanQbe.T.Wasm.ContractFrame
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Unit & `#assert_std3` Tests for `FrameCalc/Std/*` and `Wasm.ContractFrame`

Verifies:
1. `Index64`: native `BitVec 64` stride-8/4/2 cancellations, `bv64_slot_idx_*`, raw `C0Step`
   modulo-div cancellations, alignment/shift bridges (`scoped grind` in `LeanQbe.T.FC`), and
   polymorphic `List.getD` ↔ `List.getElem` / `List.set` / `List.take` normalization.
2. `BytesU32`: 1-byte/4-byte LE `u32` load/pack (`ofInt8_ofBytes_take1`, `u32OfBytesLE_pack`,
   `ofInt32_ofBytes_take4`), `bytes_store_u32_chain` / `bytes_store_u32_i32cell`, and
   `u32AtBytes_write_self` / `u32AtBytes_write_ne`.
3. `SliceCarve` & `Wasm.ContractFrame`: generic N-slice `array32Slices` / `array64Slices` carve &
   collapse, 7-slice / 6-slice+tail workspace combinators, and `WasmMemInv` `bytes` / `array32` /
   `array64` split & merge round-trips.
4. `#assert_std3` kernel purity verification (`<= std3`, `0` unsafe, `0` sorry) on every exported
   helper theorem.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.FrameCalcStdHelpersTest

open Std Std.ExtHashMap LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Index64
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.SliceCarve
open LeanQbe.T.Wasm
open LeanQbe.T.Native.Std3Guard

/-! ## 1. `Index64`: Native `BitVec 64` Stride-8/4/2 & `scoped grind` Tests -/

private theorem test_bv64_stride_cancellations (a b c : BitVec 64) (k : Nat)
    (h8 : a.toNat + b.toNat + c.toNat < 2 ^ 61)
    (hk8 : a.toNat + k < 2 ^ 61) :
    ((a + b) * 8#64).toNat / 8 = a.toNat + b.toNat ∧
    ((a + b) * 4#64).toNat / 4 = a.toNat + b.toNat ∧
    ((a + b) * 2#64).toNat / 2 = a.toNat + b.toNat ∧
    ((a + b + c) * 8#64).toNat / 8 = a.toNat + b.toNat + c.toNat ∧
    ((a + BitVec.ofNat 64 k) * 8#64).toNat / 8 = a.toNat + k ∧
    ((a + BitVec.ofNat 64 k) * 4#64).toNat / 4 = a.toNat + k ∧
    ((a + BitVec.ofNat 64 k) * 2#64).toNat / 2 = a.toNat + k := by
  have hab : a.toNat + b.toNat < 2 ^ 61 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h8
  refine ⟨bv64_add_mul8_div8 hab,
    bv64_add_mul4_div4 (Nat.lt_trans hab (by decide)),
    bv64_add_mul2_div2 (Nat.lt_trans hab (by decide)),
    bv64_add3_mul8_div8 h8,
    bv64_add_ofNat_mul8_div8 hk8,
    bv64_add_ofNat_mul4_div4 (Nat.lt_trans hk8 (by decide)),
    bv64_add_ofNat_mul2_div2 (Nat.lt_trans hk8 (by decide))⟩

private theorem test_bv64_slot_indices (sp : BitVec 64)
    (hlo : 1 ≤ sp.toNat) (hhi : 128 + sp.toNat < 2 ^ 61) :
    ((128#64 + sp - 1#64) * 8#64).toNat / 8 = 128 + (sp.toNat - 1) ∧
    ((64#64 + sp - 1#64) * 4#64).toNat / 4 = 64 + (sp.toNat - 1) ∧
    ((32#64 + sp - 1#64) * 2#64).toNat / 2 = 32 + (sp.toNat - 1) := by
  refine ⟨bv64_slot_idx_8 128 1 sp hlo hhi,
    bv64_slot_idx_4 64 1 sp hlo (Nat.lt_trans
      (Nat.lt_of_le_of_lt (Nat.add_le_add_right (by decide : 64 ≤ 128) _) hhi) (by decide)),
    bv64_slot_idx_2 32 1 sp hlo (Nat.lt_trans
      (Nat.lt_of_le_of_lt (Nat.add_le_add_right (by decide : 32 ≤ 128) _) hhi) (by decide))⟩

private theorem test_fc_scoped_grind_index64 (x : BitVec 64) (w : BitVec 32) (n k : Nat)
    (hx : x.toNat < 2 ^ 61) (hnk : n + k < 2 ^ 61) :
    (x * 8#64).toNat / 8 = x.toNat ∧
    (x * 4#64).toNat / 4 = x.toNat ∧
    (x <<< 1#64).toNat / 2 = x.toNat ∧
    (n + k) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = n + k ∧
    (n + k) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = n + k ∧
    (x >>> 2#64).toNat = x.toNat / 4 ∧
    (w >>> 2#32).toNat = w.toNat / 4 ∧
    (BitVec.setWidth 64 w * 48#64).toNat = 48 * w.toNat := by
  grind

private theorem test_list_getD_chained_set (os : List (BitVec 64)) (a b c d : BitVec 64)
    (hlen : 4 ≤ os.length) :
    let os' := ((os.set 0 a).set 1 b).set 2 c
    os'.getD 0 d = a ∧ os'.getD 1 d = b ∧ os'.getD 2 d = c ∧
    os'.getD 3 d = os[3] ∧ os'.take 2 = ((os.set 0 a).set 1 b).take 2 := by
  refine ⟨by grind, by grind, by grind, by grind, ?_⟩
  exact list_take_set_of_le _ _ (by decide)

/-! ## 2. `BytesU32`: 4-Byte Store Chain, Direct `i32` Store & Pack/Unpack Round-Trip -/

private theorem test_bytes_u32_chain_and_roundtrip (bs : List UInt8) (wordIdx j : Nat)
    (v : BitVec 32) (hbnd : 4 * wordIdx + 4 ≤ bs.length) (hne : j ≠ wordIdx) :
    let off := 4 * wordIdx
    let pk1 := bs.take off ++
      Int.toBytes 1 (BitVec.setWidth 8 (v &&& 255#32)).toInt ++ bs.drop (off + 1)
    let pk2 := pk1.take (off + 1) ++
      Int.toBytes 1 (BitVec.setWidth 8 ((v >>> (8 : Nat)) &&& 255#32)).toInt ++ pk1.drop (off + 2)
    let pk3 := pk2.take (off + 2) ++
      Int.toBytes 1 (BitVec.setWidth 8 ((v >>> (16 : Nat)) &&& 255#32)).toInt ++ pk2.drop (off + 3)
    let pk4 := pk3.take (off + 3) ++
      Int.toBytes 1 (BitVec.setWidth 8 ((v >>> (24 : Nat)) &&& 255#32)).toInt ++ pk3.drop (off + 4)
    pk4 = writeU32Bytes bs wordIdx v ∧
    pk4.length = bs.length ∧
    u32AtBytes pk4 wordIdx = v.toNat ∧
    u32AtBytes pk4 j = u32AtBytes bs j ∧
    BitVec.ofInt 32 (Int.ofBytes ((pk4.drop off).take 4)) = v := by
  intro off pk1 pk2 pk3 pk4
  have hchain : pk4 = writeU32Bytes bs wordIdx v :=
    bytes_store_u32_chain (wordIdx := wordIdx) rfl hbnd rfl rfl rfl rfl
  refine ⟨hchain, ?_, ?_, ?_, ?_⟩
  · rw [hchain, writeU32Bytes_length]
  · rw [hchain, u32AtBytes_write_self bs wordIdx v hbnd]
  · rw [hchain, u32AtBytes_write_ne bs v hne]
  · rw [hchain, ofInt32_ofBytes_take4 (writeU32Bytes bs wordIdx v) wordIdx (by simp [hbnd]),
      u32AtBytes_write_self bs wordIdx v hbnd, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem test_u32_load_pack_bytes (bs : List UInt8) (wordIdx : Nat)
    (hbnd : 4 * wordIdx + 4 ≤ bs.length) :
    let b0 := BitVec.ofInt 8 (Int.ofBytes ((bs.drop (4 * wordIdx)).take 1))
    let b1 := BitVec.ofInt 8 (Int.ofBytes ((bs.drop (4 * wordIdx + 1)).take 1))
    let b2 := BitVec.ofInt 8 (Int.ofBytes ((bs.drop (4 * wordIdx + 2)).take 1))
    let b3 := BitVec.ofInt 8 (Int.ofBytes ((bs.drop (4 * wordIdx + 3)).take 1))
    (b0.setWidth 32 ||| (b1.setWidth 32 <<< (8 : Nat)) |||
      (b2.setWidth 32 <<< (16 : Nat)) ||| (b3.setWidth 32 <<< (24 : Nat))) =
      BitVec.ofNat 32 (u32AtBytes bs wordIdx) := by
  have h0 : 4 * wordIdx < bs.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hbnd
  have h1 : 4 * wordIdx + 1 < bs.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 4) _) hbnd
  have h2 : 4 * wordIdx + 2 < bs.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 4) _) hbnd
  have h3 : 4 * wordIdx + 3 < bs.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) _) hbnd
  dsimp only
  rw [ofInt8_ofBytes_take1 bs (4 * wordIdx) h0,
    ofInt8_ofBytes_take1 bs (4 * wordIdx + 1) h1,
    ofInt8_ofBytes_take1 bs (4 * wordIdx + 2) h2,
    ofInt8_ofBytes_take1 bs (4 * wordIdx + 3) h3,
    u32OfBytesLE_pack]
  unfold u32AtBytes
  rw [list_getD_eq_getElem bs 0 h0, list_getD_eq_getElem bs 0 h1,
    list_getD_eq_getElem bs 0 h2, list_getD_eq_getElem bs 0 h3]

/-! ## 3. `SliceCarve`: N-Slice Carve/Collapse & `WasmMemInv` Split/Merge Round-Trips -/

private theorem test_nslice_carve_and_collapse {p : BitVec 64} {k cnt rem : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : k * (4 * cnt) ≤ rem) (hrem : rem ≤ 2 ^ 64)
    (hm : (region p rem ⋆ R) m) :
    (region p rem ⋆ R) m := by
  obtain ⟨wss, hlen, hlens, hmS⟩ := region_carve_array32_n h hrem hm
  rw [← hlen] at hmS
  have hfit : wss.length * (4 * cnt) + (rem - wss.length * (4 * cnt)) ≤ 2 ^ 64 := by
    rw [hlen, Nat.add_sub_of_le h]; exact hrem
  have hcol := array32Slices_collapse_region hlens hfit hmS
  rwa [hlen, Nat.add_sub_of_le h] at hcol

private theorem test_nslice64_carve_and_collapse {p : BitVec 64} {k cnt rem : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : k * (8 * cnt) ≤ rem) (hrem : rem ≤ 2 ^ 64)
    (hm : (region p rem ⋆ R) m) :
    (region p rem ⋆ R) m := by
  obtain ⟨wss, hlen, hlens, hmS⟩ := region_carve_array64_n h hrem hm
  rw [← hlen] at hmS
  have hfit : wss.length * (8 * cnt) + (rem - wss.length * (8 * cnt)) ≤ 2 ^ 64 := by
    rw [hlen, Nat.add_sub_of_le h]; exact hrem
  have hcol := array64Slices_collapse_region hlens hfit hmS
  rwa [hlen, Nat.add_sub_of_le h] at hcol

private theorem test_carve7_keep0_collapse6 {p : BitVec 64} {cnt rem : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : 7 * (4 * cnt) ≤ rem) (hrem : rem ≤ 2 ^ 64)
    (hm : (region p rem ⋆ R) m) :
    ∃ w0 : List (BitVec 32), w0.length = cnt ∧
      (array (t := i32) p w0 ⋆
        region (p + BitVec.ofNat 64 (4 * cnt)) (rem - 4 * cnt) ⋆ R) m := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, h0, h1, h2, h3, h4, h5, h6, hm7⟩ :=
    region_carve_array32_7 h hrem hm
  have hm7' : (array (t := i32) (p + BitVec.ofNat 64 (4 * cnt)) w1 ⋆
      array (t := i32) (p + BitVec.ofNat 64 (2 * (4 * cnt))) w2 ⋆
      array (t := i32) (p + BitVec.ofNat 64 (3 * (4 * cnt))) w3 ⋆
      array (t := i32) (p + BitVec.ofNat 64 (4 * (4 * cnt))) w4 ⋆
      array (t := i32) (p + BitVec.ofNat 64 (5 * (4 * cnt))) w5 ⋆
      array (t := i32) (p + BitVec.ofNat 64 (6 * (4 * cnt))) w6 ⋆
      region (p + BitVec.ofNat 64 (7 * (4 * cnt))) (rem - 7 * (4 * cnt)) ⋆
      (array (t := i32) p w0 ⋆ R)) m := fperm% hm7
  have hlenEq : 6 * (4 * cnt) + (rem - 7 * (4 * cnt)) = rem - 4 * cnt := by
    have h7 : 7 * (4 * cnt) = 4 * cnt + 6 * (4 * cnt) := by
      rw [Nat.succ_mul 6, Nat.add_comm]
    rw [h7, ← Nat.sub_sub, Nat.add_sub_of_le (Nat.le_sub_of_add_le' (h7 ▸ h))]
  have hfit6 : 6 * (4 * cnt) + (rem - 7 * (4 * cnt)) ≤ 2 ^ 64 :=
    hlenEq.symm ▸ Nat.le_trans (Nat.sub_le rem (4 * cnt)) hrem
  have hm6 := region_collapse_array32_6_tail h1 h2 h3 h4 h5 h6 hfit6 hm7'
  rw [hlenEq] at hm6
  exact ⟨w0, h0, fperm% hm6⟩

private theorem test_wasmMemInv_bytes_and_array32_roundtrip
    {vmCtx memBase memLen memCap : BitVec 64} {off words : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : off + 8 * words ≤ memCap.toNat)
    (hm : WasmMemInv true vmCtx memBase memLen memCap R m) :
    WasmMemInv true vmCtx memBase memLen memCap R m := by
  have hfit32 : off + 4 * words ≤ memCap.toNat :=
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right words (by decide : 4 ≤ 8)) off) hfit
  obtain ⟨hLenCap, bs, hbs, hmBs⟩ := wasmMemInv_carve_bytes (len := 4 * words) hfit32 hm
  have hm1 := wasmMemInv_merge_bytes hLenCap hfit32 hbs hmBs
  obtain ⟨_, ws, hws, hmArr⟩ := wasmMemInv_carve_array32 hfit32 hm1
  have hm2 := wasmMemInv_merge_array32 hLenCap hfit32 hws hmArr
  obtain ⟨_, ws64, hws64, hmArr64⟩ := wasmMemInv_carve_array64 hfit hm2
  exact wasmMemInv_merge_array64 hLenCap hfit hws64 hmArr64

/-! ## 4. Exhaustive `#assert_std3` Purity Audits (`<= std3`, `0` unsafe, `0` sorry) -/

-- Index64
#assert_std3 LeanQbe.T.FC.Index64.bv64_add_toNat
#assert_std3 LeanQbe.T.FC.Index64.bv64_add1_toNat
#assert_std3 LeanQbe.T.FC.Index64.bv64_sub_toNat
#eval LeanQbeTest.T.Common.AxiomAudit.checkDeclsStd3 [
  ``LeanQbe.T.FC.Index64.bv64_ofNat_toNat_of_lt, ``LeanQbe.T.FC.Index64.bv64_mul2_toNat_of_lt,
  ``LeanQbe.T.FC.Index64.bv64_mul4_toNat_of_lt, ``LeanQbe.T.FC.Index64.bv64_mul8_toNat_of_lt,
  ``LeanQbe.T.FC.Index64.bv64_mul2_div2, ``LeanQbe.T.FC.Index64.bv64_mul4_div4,
  ``LeanQbe.T.FC.Index64.bv64_mul8_div8, ``LeanQbe.T.FC.Index64.bv64_add_mul2_div2,
  ``LeanQbe.T.FC.Index64.bv64_add_mul4_div4, ``LeanQbe.T.FC.Index64.bv64_add_mul8_div8,
  ``LeanQbe.T.FC.Index64.bv64_add3_mul4_div4, ``LeanQbe.T.FC.Index64.bv64_add3_mul8_div8,
  ``LeanQbe.T.FC.Index64.bv64_add_ofNat_mul8_div8,
  ``LeanQbe.T.FC.Index64.bv64_add_ofNat_mul4_div4,
  ``LeanQbe.T.FC.Index64.bv64_add_ofNat_mul2_div2, ``LeanQbe.T.FC.Index64.bv64_slot_idx_8,
  ``LeanQbe.T.FC.Index64.bv64_slot_idx_4, ``LeanQbe.T.FC.Index64.bv64_slot_idx_2,
  ``LeanQbe.T.FC.Index64.raw_mul8_div8, ``LeanQbe.T.FC.Index64.raw_add_mul8_div8,
  ``LeanQbe.T.FC.Index64.raw_mul4_div4, ``LeanQbe.T.FC.Index64.raw_add_mul4_div4,
  ``LeanQbe.T.FC.Index64.raw_mul2_div2, ``LeanQbe.T.FC.Index64.raw_add_mul2_div2,
  ``LeanQbe.T.FC.Index64.mul8_mod64_div8, ``LeanQbe.T.FC.Index64.mul4_mod64_div4,
  ``LeanQbe.T.FC.Index64.mul2_mod64_div2, ``LeanQbe.T.FC.Index64.bv64_mod4_of_and3,
  ``LeanQbe.T.FC.Index64.bv32_mod4_of_and3, ``LeanQbe.T.FC.Index64.bv64_shr2_nat_toNat,
  ``LeanQbe.T.FC.Index64.bv64_shr2_toNat, ``LeanQbe.T.FC.Index64.bv64_shr3_nat_toNat,
  ``LeanQbe.T.FC.Index64.bv64_shr3_toNat, ``LeanQbe.T.FC.Index64.bv32_shr2_nat_toNat,
  ``LeanQbe.T.FC.Index64.bv32_shr2_toNat, ``LeanQbe.T.FC.Index64.bv32_sw64_mul48_toNat,
  ``LeanQbe.T.FC.Index64.bv32_sw64_mul48_eq, ``LeanQbe.T.FC.Index64.list_getD_eq_getElem,
  ``LeanQbe.T.FC.Index64.list_getElem_eq_getD, ``LeanQbe.T.FC.Index64.list_getD_set_self,
  ``LeanQbe.T.FC.Index64.list_getD_set_ne, ``LeanQbe.T.FC.Index64.list_take_set_of_le,
  ``LeanQbe.T.FC.Index64.list_getD_of_take_eq,
  ``LeanQbe.T.FC.Index64.list_take_cons_drop_eq_set, ``LeanQbe.T.FC.Index64.list_set_congr]

-- BytesU32
#assert_std3 LeanQbe.T.FC.BytesU32.u32OfBytesLE_lt
#assert_std3 LeanQbe.T.FC.BytesU32.u32AtBytes_lt
#assert_std3 LeanQbe.T.FC.BytesU32.ofInt8_ofBytes_take1
#assert_std3 LeanQbe.T.FC.BytesU32.u32OfBytesLE_pack
#assert_std3 LeanQbe.T.FC.BytesU32.u32OfBytesLE_pack_bv
#assert_std3 LeanQbe.T.FC.BytesU32.ofInt32_ofBytes_take4
#assert_std3 LeanQbe.T.FC.BytesU32.toBytes1_bv8_u32_shift
#assert_std3 LeanQbe.T.FC.BytesU32.toBytes1_bv8_u32_mask
#assert_std3 LeanQbe.T.FC.BytesU32.toBytes4_bv32
#assert_std3 LeanQbe.T.FC.BytesU32.writeU32Bytes_length
#assert_std3 LeanQbe.T.FC.BytesU32.u32AtBytes_write_self
#assert_std3 LeanQbe.T.FC.BytesU32.u32AtBytes_write_ne
#assert_std3 LeanQbe.T.FC.BytesU32.bytes_store_u32_chain
#assert_std3 LeanQbe.T.FC.BytesU32.bytes_store_u32_chain_bv
#assert_std3 LeanQbe.T.FC.BytesU32.bytes_store_u32_i32cell

-- SliceCarve
#assert_std3 LeanQbe.T.FC.SliceCarve.array32Slices_nil
#assert_std3 LeanQbe.T.FC.SliceCarve.array32Slices_cons
#assert_std3 LeanQbe.T.FC.SliceCarve.region_carve_array32_n
#assert_std3 LeanQbe.T.FC.SliceCarve.array32Slices_collapse_region
#assert_std3 LeanQbe.T.FC.SliceCarve.array64Slices_nil
#assert_std3 LeanQbe.T.FC.SliceCarve.array64Slices_cons
#assert_std3 LeanQbe.T.FC.SliceCarve.region_carve_array64_n
#assert_std3 LeanQbe.T.FC.SliceCarve.array64Slices_collapse_region
#assert_std3 LeanQbe.T.FC.SliceCarve.region_carve_array32_7
#assert_std3 LeanQbe.T.FC.SliceCarve.region_collapse_array32_6_tail
#assert_std3 LeanQbe.T.FC.SliceCarve.region_collapse_array32_7
#assert_std3 LeanQbe.T.FC.SliceCarve.region_carve_window
#assert_std3 LeanQbe.T.FC.SliceCarve.region_merge_window

-- Wasm.ContractFrame
#assert_std3 LeanQbe.T.Wasm.wasmMemInv_carve_bytes
#assert_std3 LeanQbe.T.Wasm.wasmMemInv_carve_array32
#assert_std3 LeanQbe.T.Wasm.wasmMemInv_carve_array64
#assert_std3 LeanQbe.T.Wasm.wasmMemInv_merge_bytes
#assert_std3 LeanQbe.T.Wasm.wasmMemInv_merge_array32
#assert_std3 LeanQbe.T.Wasm.wasmMemInv_merge_array64

-- Test compositions
#assert_std3 test_bv64_stride_cancellations
#assert_std3 test_bv64_slot_indices
#assert_std3 test_fc_scoped_grind_index64
#assert_std3 test_list_getD_chained_set
#assert_std3 test_bytes_u32_chain_and_roundtrip
#assert_std3 test_u32_load_pack_bytes
#assert_std3 test_nslice_carve_and_collapse
#assert_std3 test_nslice64_carve_and_collapse
#assert_std3 test_carve7_keep0_collapse6
#assert_std3 test_wasmMemInv_bytes_and_array32_roundtrip

end LeanQbeTest.T.FrameCalcStdHelpersTest
