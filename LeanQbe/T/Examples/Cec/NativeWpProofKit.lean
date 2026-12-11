/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Native.Portable
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.FlatLemmas

/-!
# Shared WP, BitVec, Byte-Buffer & Read-Only `QbeCallSpec` Kit (`Cec.NativeWpProofKit`)

Arch-free (`0` ISA imports, `<= std3`) proof kit consolidated across
`Cec.{ElabAigNative,VerilogSpanNative,ShardCoverNative}`:
- `BitVec 64` no-overflow arithmetic, shift, multiply, and unsigned comparison helpers.
- Unaligned `u8` / `u32` byte-buffer load/store lemmas over `(Eq (bs.At buf) ⋆ R) m`.
- Generic `wp_call_env` call-framing combinator.
- Portable read-only `QbeCallSpec` & `nativeArenaDom` builders (`qbeCallSpec_ro1`,
  `qbeCallSpec_ro3`, `qbeCallSpec_ro1_scr1`, `nativeArenaDom_ro1`, `nativeArenaDom_ro3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NativeWpProofKit

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.Native

public section

/-! ## 1. `BitVec 64` Arithmetic, Comparison & `UInt32` Helpers -/

theorem bv64_shl_toNat (x : BitVec 64) {k : Nat} (hk : k < 64)
    (hBound : x.toNat * 2 ^ k < 2 ^ 64) :
    (x <<< BitVec.ofNat 64 k).toNat = x.toNat * 2 ^ k := by
  have hk64 : k < 2 ^ 64 := Nat.lt_trans hk (by decide)
  change (x <<< (BitVec.ofNat 64 k).toNat).toNat = x.toNat * 2 ^ k
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt hBound]

theorem bv64_add_toNat (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem bv64_add_c (a : BitVec 64) (c : Nat) (h : a.toNat + c < 2 ^ 64) :
    (a + BitVec.ofNat 64 c).toNat = a.toNat + c := by
  have hc : c < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt h]

theorem bv64_mul_c (a : BitVec 64) (c : Nat) (h : a.toNat * c < 2 ^ 64) (hc : c < 2 ^ 64) :
    (a * BitVec.ofNat 64 c).toNat = a.toNat * c := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt h]

theorem bv64_shl1 (x : BitVec 64) (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

theorem bv64_shl2 (x : BitVec 64) (h : 4 * x.toNat < 2 ^ 64) :
    (x <<< (2 : Nat)).toNat = 4 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

theorem bv64_add1 (a : BitVec 64) (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1).toNat = a.toNat + 1 := bv64_add_c a 1 h

theorem bv64_add2 (a : BitVec 64) (h : a.toNat + 2 < 2 ^ 64) :
    (a + 2).toNat = a.toNat + 2 := bv64_add_c a 2 h

theorem bv64_add3 (a : BitVec 64) (h : a.toNat + 3 < 2 ^ 64) :
    (a + 3).toNat = a.toNat + 3 := bv64_add_c a 3 h

theorem bv64_add4 (a : BitVec 64) (h : a.toNat + 4 < 2 ^ 64) :
    (a + 4).toNat = a.toNat + 4 := bv64_add_c a 4 h

theorem bv64_add5 (a : BitVec 64) (h : a.toNat + 5 < 2 ^ 64) :
    (a + 5).toNat = a.toNat + 5 := bv64_add_c a 5 h

theorem bv64_add6 (a : BitVec 64) (h : a.toNat + 6 < 2 ^ 64) :
    (a + 6).toNat = a.toNat + 6 := bv64_add_c a 6 h

theorem bv64_add8 (a : BitVec 64) (h : a.toNat + 8 < 2 ^ 64) :
    (a + 8).toNat = a.toNat + 8 := bv64_add_c a 8 h

theorem bv64_add10 (a : BitVec 64) (h : a.toNat + 10 < 2 ^ 64) :
    (a + 10).toNat = a.toNat + 10 := bv64_add_c a 10 h

theorem bv64_mul3 (a : BitVec 64) (h : 3 * a.toNat < 2 ^ 64) :
    (a * 3).toNat = 3 * a.toNat := by
  have hm := bv64_mul_c a 3 (by omega) (by decide)
  change (a * 3).toNat = a.toNat * 3 at hm; omega

theorem bv64_mul6 (a : BitVec 64) (h : 6 * a.toNat < 2 ^ 64) :
    (a * 6).toNat = 6 * a.toNat := by
  have hm := bv64_mul_c a 6 (by omega) (by decide)
  change (a * 6).toNat = a.toNat * 6 at hm; omega

theorem bv64_sub_c1 (a : BitVec 64) (h : 1 ≤ a.toNat) :
    (a - 1).toNat = a.toNat - 1 :=
  BitVec.toNat_sub_of_le (show (1 : BitVec 64).toNat ≤ a.toNat from h)

theorem bv64_xor_toNat (a b : BitVec 64) :
    (a ^^^ b).toNat = a.toNat ^^^ b.toNat :=
  BitVec.toNat_xor a b

theorem sel_ne0 {P : Prop} [Decidable P] (h : (if P then 1#64 else 0#64) ≠ 0#64) : P := by
  by_cases hP : P
  · exact hP
  · simp [hP] at h

theorem bv64_ult_true_iff {a b : BitVec 64} :
    (a.ult b = true) ↔ a.toNat < b.toNat := by
  simp [BitVec.ult]

theorem bv64_ult_false_iff {a b : BitVec 64} :
    (a.ult b = false) ↔ b.toNat ≤ a.toNat := by
  simp [BitVec.ult]

theorem bv64_ule_true_iff {a b : BitVec 64} :
    (a.ule b = true) ↔ a.toNat ≤ b.toNat := by
  simp [BitVec.ule]

theorem bv64_ule_false_iff {a b : BitVec 64} :
    (a.ule b = false) ↔ b.toNat < a.toNat := by
  simp [BitVec.ule]

theorem bv64_add_ofNat (a : BitVec 64) {x y : Nat} (hxy : x + y < 2 ^ 64) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : x < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : y < 2 ^ 64),
    Nat.mod_eq_of_lt hxy]

theorem bv64_shl_nat {n s : Nat} (hn : n * 2 ^ s < 2 ^ 64) :
    (BitVec.ofNat 64 n <<< s) = BitVec.ofNat 64 (n * 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h1 : n < 2 ^ 64 := by
    have hp : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    have : n ≤ n * 2 ^ s := Nat.le_mul_of_pos_right n (by omega)
    omega
  rw [Nat.mod_eq_of_lt h1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hn]

theorem extuw_toBitVec (w : UInt32) :
    BitVec.setWidth 64 w.toBitVec = BitVec.ofNat 64 w.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt32.toNat_toBitVec]

theorem bv32_ushr1_eq (w : UInt32) :
    (w.toBitVec >>> 1) = (w >>> 1).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, UInt32.toNat_toBitVec, UInt32.toNat_toBitVec,
    UInt32.toNat_shiftRight]
  rfl

theorem bv64_ofNat_add {x y : Nat} (hxy : x + y < 2 ^ 64) :
    BitVec.ofNat 64 x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x + y) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : x < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : y < 2 ^ 64),
    Nat.mod_eq_of_lt hxy]

theorem bv64_add_lit (a : BitVec 64) (x y : Nat) (hxy : x + y < 2 ^ 64) :
    a + BitVec.ofNat 64 x + OfNat.ofNat y = a + BitVec.ofNat 64 (x + y) :=
  bv64_add_ofNat a hxy

theorem bv64_lit_add (a : BitVec 64) (x y : Nat) (hxy : x + y < 2 ^ 64) :
    a + OfNat.ofNat x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) :=
  bv64_add_ofNat a hxy

theorem bv64_ofNat_add_lit (x y : Nat) (hxy : x + y < 2 ^ 64) :
    BitVec.ofNat 64 x + OfNat.ofNat y = BitVec.ofNat 64 (x + y) :=
  bv64_ofNat_add hxy

theorem bv64_lit_add_ofNat (x y : Nat) (hxy : x + y < 2 ^ 64) :
    OfNat.ofNat x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x + y) :=
  bv64_ofNat_add hxy

theorem bv64_ult_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ult (BitVec.ofNat 64 y) = decide (x < y) := by
  simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem bv64_ult_lit {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ult (OfNat.ofNat y) = decide (x < y) :=
  bv64_ult_ofNat hx hy

theorem bv64_ule_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ule (BitVec.ofNat 64 y) = decide (x ≤ y) := by
  simp [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem bv64_ule_lit {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ule (OfNat.ofNat y) = decide (x ≤ y) :=
  bv64_ule_ofNat hx hy

theorem bv64_lit_ule {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (OfNat.ofNat x : BitVec 64).ule (BitVec.ofNat 64 y) = decide (x ≤ y) :=
  bv64_ule_ofNat hx hy

theorem bv32_ofUInt8_eq (b : UInt8) :
    b.toUInt32.toBitVec = BitVec.ofNat 32 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt32.toNat_toBitVec, UInt8.toNat_toUInt32, BitVec.toNat_ofNat]
  have hb := b.toNat_lt; omega

theorem u32LE_toBitVec_eq (b0 b1 b2 b3 : UInt8) :
    (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
      (b3.toUInt32 <<< 24)).toBitVec =
    BitVec.ofNat 32 b0.toNat |||
      (BitVec.ofNat 32 b1.toNat <<< 8) |||
      (BitVec.ofNat 32 b2.toNat <<< 16) |||
      (BitVec.ofNat 32 b3.toNat <<< 24) := by
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, bv32_ofUInt8_eq]
  rfl

/-! ## 2. Unaligned Byte & `u32` Load/Store Helpers over `Eq (bs.At buf) ⋆ R` -/

theorem take1_drop_eq (bs : List UInt8) {off : Nat} (h : off < bs.length) :
    (bs.drop off).take 1 = [bs[off]] := by
  have hlen1 : 1 ≤ (bs.drop off).length := by simp; omega
  rcases hd0 : bs.drop off with _ | ⟨x0, tl0⟩
  · simp [hd0] at hlen1
  have hx0 : x0 = bs[off] := by
    have := congrArg (·[0]?) hd0; simpa [List.getElem?_drop, h] using this.symm
  simp [hx0]

theorem take4_drop_eq (bs : List UInt8) {off : Nat} (h : off + 4 ≤ bs.length) :
    (bs.drop off).take 4 = [bs[off], bs[off + 1], bs[off + 2], bs[off + 3]] := by
  have h0 : off < bs.length := by omega
  have h1 : off + 1 < bs.length := by omega
  have h2 : off + 2 < bs.length := by omega
  have h3 : off + 3 < bs.length := by omega
  have hlen4 : 4 ≤ (bs.drop off).length := by simp; omega
  rcases hd0 : bs.drop off with _ | ⟨x0, tl0⟩
  · simp [hd0] at hlen4
  rcases hd1 : tl0 with _ | ⟨x1, tl1⟩
  · simp [hd0, hd1] at hlen4
  rcases hd2 : tl1 with _ | ⟨x2, tl2⟩
  · simp [hd0, hd1, hd2] at hlen4
  rcases hd3 : tl2 with _ | ⟨x3, tl3⟩
  · simp [hd0, hd1, hd2, hd3] at hlen4
  have hx0 : x0 = bs[off] := by
    have := congrArg (·[0]?) hd0; simpa [List.getElem?_drop, h0] using this.symm
  have hx1 : x1 = bs[off + 1] := by
    have := congrArg (·[1]?) hd0; simpa [hd1, List.getElem?_drop, h1] using this.symm
  have hx2 : x2 = bs[off + 2] := by
    have := congrArg (·[2]?) hd0; simpa [hd1, hd2, List.getElem?_drop, h2] using this.symm
  have hx3 : x3 = bs[off + 3] := by
    have := congrArg (·[3]?) hd0; simpa [hd1, hd2, hd3, List.getElem?_drop, h3] using this.symm
  simp [hx0, hx1, hx2, hx3]

/-- Load `n` little-endian bytes (`n ≤ 8`) at `buf + off` from `(Eq (bs.At buf) ⋆ R) m`. -/
theorem loadInt_slice_at {buf : BitVec 64} {bs : List UInt8} {off n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hNoWrap : buf.toNat + bs.length < 2 ^ 64)
    (hIn : off + n ≤ bs.length) (hn : n ≤ 8)
    (hm : (Eq (bs.At buf) ⋆ R) m) :
    m.loadInt (buf + BitVec.ofNat 64 off) n = some (Int.ofBytes ((bs.drop off).take n)) := by
  let pfx := bs.take off
  let mid := (bs.drop off).take n
  let sfx := bs.drop (off + n)
  have hPfxLen : pfx.length = off := by simp [pfx, Nat.min_eq_left (by omega : off ≤ bs.length)]
  have hMidLen : mid.length = n := by
    simp [mid, Nat.min_eq_left (by omega : n ≤ bs.length - off)]
  have hSplit1 : bs = pfx ++ bs.drop off := (List.take_append_drop off bs).symm
  have hSplit2 : bs.drop off = mid ++ sfx := by
    have h := (List.take_append_drop n (bs.drop off)).symm
    simpa [mid, sfx, List.drop_drop, Nat.add_comm] using h
  have hSep1 : Eq (bs.At buf) =
      (Eq (pfx.At buf) ⋆ Eq ((bs.drop off).At (buf + BitVec.ofNat 64 off))) := by
    conv => lhs; rw [hSplit1]
    have ha := Mem.At_append_sep pfx (bs.drop off) buf (by simp [pfx]; omega)
    simpa [hPfxLen] using ha
  have hSep2 : Eq ((bs.drop off).At (buf + BitVec.ofNat 64 off)) =
      (Eq (mid.At (buf + BitVec.ofNat 64 off)) ⋆
        Eq (sfx.At (buf + BitVec.ofNat 64 off + BitVec.ofNat 64 n))) := by
    conv => lhs; rw [hSplit2]
    have ha := Mem.At_append_sep mid sfx (buf + BitVec.ofNat 64 off)
      (by simp [mid, sfx]; omega)
    simpa [hMidLen] using ha
  have hmMid : (Eq (mid.At (buf + BitVec.ofNat 64 off)) ⋆
      (Eq (pfx.At buf) ⋆ Eq (sfx.At (buf + BitVec.ofNat 64 off + BitVec.ofNat 64 n)) ⋆ R)) m := by
    rw [hSep1, hSep2] at hm
    exact sep_cast hm (by ac_rfl)
  exact Mem.loadInt_sep mid (buf + BitVec.ofNat 64 off) n _ m hmMid hMidLen
    (Nat.le_trans hn (by decide))

theorem loadVal_rd8_at {buf pos : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hNoWrap : buf.toNat + bs.length < 2 ^ 64)
    (hIn : pos.toNat < bs.length)
    (hm : (Eq (bs.At buf) ⋆ R) m) :
    loadVal m (.bits 8) (buf + pos) = some (bs.getD pos.toNat 0).toBitVec := by
  let off := pos.toNat
  have hPosEq : pos = BitVec.ofNat 64 off := by apply BitVec.eq_of_toNat_eq; simp [off]
  rw [hPosEq]
  have hLoadInt := loadInt_slice_at (off := off) (n := 1) hNoWrap (by omega) (by decide) hm
  simp only [loadVal, Ty.bytes, Ty.size, hLoadInt, Option.bind_some, ofBits, Option.some.injEq]
  have hGet : bs.getD off 0 = bs[off] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIn]; rfl
  have hOffNat : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [take1_drop_eq bs hIn, hOffNat, hGet]
  apply BitVec.eq_of_toNat_eq
  simp [Int.ofBytes, off]

/-- Reading a 32-bit little-endian word at `buf + (idx <<< 2#64)` from `(Eq (bs.At buf) ⋆ R) m`. -/
theorem loadVal_u32_shl2_at {buf idx : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hNoWrap : buf.toNat + bs.length < 2 ^ 64)
    (hIn : 4 * idx.toNat + 4 ≤ bs.length)
    (hm : (Eq (bs.At buf) ⋆ R) m) :
    loadVal m (.bits 32) (buf + (idx <<< 2#64)) =
      some (BitVec.ofInt 32 (Int.ofBytes ((bs.drop (4 * idx.toNat)).take 4))) := by
  have hShift : idx <<< 2#64 = BitVec.ofNat 64 (4 * idx.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_shl_toNat idx (by decide) (by omega), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hShift]
  have hLoadInt := loadInt_slice_at (off := 4 * idx.toNat) (n := 4) hNoWrap hIn (by decide) hm
  simp only [loadVal, Ty.bytes, Ty.size, hLoadInt, Option.bind_some, ofBits]

/-! ## 3. Generic WP Call Combinator -/

theorem wp_call_env {env : Env} {f : Sym} {as rs : List Ty} {Q : Post [i64]} {X : XPost}
    {args : Tup (Arg Val) as} {k : Tup Val rs → Expr Val Cont [i64]} {m : Mem 64}
    (h : env f as rs (vals args) m (fun r m' => wp env Q X (k r) m') X) :
    wp env Q X (.call f args k) m := by
  simp only [wp]
  exact ⟨_, X, h, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

/-! ## 4. Read-Only & 1-Scratch `NativeAbi` / `QbeCallSpec` Cert Kit -/

private theorem mem_le_sum : ∀ {x : Nat} {l : List Nat}, x ∈ l → x ≤ l.sum
  | _, [], h => by cases h
  | _, _ :: _, h => by
    rcases List.mem_cons.mp h with rfl | htl
    · simp
    · have := mem_le_sum htl; simp; omega

/-- Any single byte buffer of length `≤ maxNativeArenaBytes` is admitted by the 1-buffer RO ABI. -/
theorem nativeArenaDom_ro1 (bs : List UInt8) (hlen : bs.length ≤ maxNativeArenaBytes) :
    nativeArenaDom (NativeAbi.ofArgs #[.ptr 0, .len 0]) maxNativeArenaBytes #[bs] = true := by
  simp only [nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, NativeAbi.ofArgs], ?_⟩
  simp only [NativeAbi.ofArgs, List.toList_toArray, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

/-- Any 3 byte buffers with total length `≤ maxNativeArenaBytes` are admitted by the 3-buffer ABI.
-/
theorem nativeArenaDom_ro3 (b0 b1 b2 : List UInt8)
    (hlen : b0.length + b1.length + b2.length ≤ maxNativeArenaBytes) :
    nativeArenaDom (NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2])
      maxNativeArenaBytes #[b0, b1, b2] = true := by
  simp only [nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, NativeAbi.ofArgs], ?_⟩
  simp only [NativeAbi.ofArgs, List.toList_toArray, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

private theorem modOk_wp_of_mem {unit : QbeUnit} {f : Fn} (hmem : f ∈ unit.mod.fns) :
    ∀ args m Q X, unit.env f.name f.as f.rs args m Q X → Func.wp unit.env f.body args m Q X := by
  obtain ⟨pre, suf, hsplit⟩ := List.mem_iff_append.mp hmem
  exact (unit.modOk.fnsOk pre f suf hsplit).2.2

/-- Portable `QbeCallSpec` builder for a 1-buffer read-only `(ptr 0, len 0) -> i64` entry point. -/
theorem qbeCallSpec_ro1 {unit : QbeUnit} {fn : Sym} {body : Func [i64, i64] [i64]}
    {post : NativePost}
    (hmem : ⟨fn, [i64, i64], [i64], body⟩ ∈ unit.mod.fns)
    (hwp : ∀ (ins : NativeInputs) (p0 : BitVec 64) (b0 : List UInt8)
        (inRest : List (BitVec 64 × List UInt8)) (m : Mem 64)
        (Q : Post [i64]) (hins : 1 ≤ ins.size),
        b0 = ins[0]'(by omega) →
        b0.length ≤ maxNativeArenaBytes →
        p0.toNat + b0.length < 2 ^ 64 →
        (BitVec.ofNat 64 b0.length).toNat = b0.length →
        (Eq (b0.At p0) ⋆ arenaMem inRest) m →
        (∀ r m', post ins ⟨r, #[]⟩ → Q (r, ()) m') →
        unit.env fn [i64, i64] [i64] (p0, BitVec.ofNat 64 b0.length, ()) m Q
          (fun _ _ _ _ => False)) :
    QbeCallSpec unit fn (NativeAbi.ofArgs #[.ptr 0, .len 0])
      (nativeArenaDom (NativeAbi.ofArgs #[.ptr 0, .len 0]) maxNativeArenaBytes) post := by
  refine ⟨body, hmem, rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr hnwi _hnws m hm
  let abi := NativeAbi.ofArgs #[.ptr 0, .len 0]
  have hdom' : abi.guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + abi.scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hwfAbi : abi.wellFormed ins.size = true := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 1 ≤ ins.size := by
    simp [abi, NativeAbi.wellFormed, NativeAbi.ofArgs] at hwfAbi; omega
  have hSumLe : (ins.toList.map List.length).sum ≤ maxNativeArenaBytes := by
    simp only [NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq] at hdom'
    omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, _⟩
  have hinLen1 : 1 ≤ inBufs.length := by omega
  have hscrLen0 : scrBufs.length = 0 := by simpa [NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, inRest⟩
  · simp at hinLen1
  rcases scrBufs with _ | ⟨_, _⟩
  · have hnw0 : p0.toNat + b0.length < 2 ^ 64 := hnwi (p0, b0) (by simp)
    have hb0 : b0 = ins[0]'(by omega) := hinEq 0 (by omega)
    have hb0Le : b0.length ≤ maxNativeArenaBytes := by
      have hMem : b0.length ∈ ins.toList.map List.length := by
        rw [hb0]
        exact List.mem_map.mpr ⟨ins[0]'(by omega), Array.getElem_mem_toList (by omega), rfl⟩
      exact Nat.le_trans (mem_le_sum hMem) hSumLe
    have hLen0 : (BitVec.ofNat 64 b0.length).toNat = b0.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hm' : (Eq (b0.At p0) ⋆ arenaMem inRest) m := by
      dsimp only [arenaMem] at hm; rw [Std.ExtHashMap.sep_emp] at hm; exact hm
    have hMod := modOk_wp_of_mem hmem
    dsimp only [NativeAbi.ofArgs, nativeArgs, evalNativeArg,
      List.getD, List.getElem?_cons_zero, Option.getD_some] at hMod ⊢
    exact hMod _ m _ _ (hwp ins p0 b0 inRest m _ hinsLen hb0 hb0Le hnw0 hLen0 hm'
      fun _ _ hp => ⟨#[], ArenaReadsOuts.empty, hp⟩)
  · simp at hscrLen0

/-- Portable `QbeCallSpec` builder for a 3-buffer read-only `(p0, l0, p1, l1, p2, l2) -> i64`
entry point. -/
theorem qbeCallSpec_ro3 {unit : QbeUnit} {fn : Sym}
    {body : Func [i64, i64, i64, i64, i64, i64] [i64]}
    {post : NativePost}
    (hmem : ⟨fn, [i64, i64, i64, i64, i64, i64], [i64], body⟩ ∈ unit.mod.fns)
    (hwp : ∀ (ins : NativeInputs) (p0 p1 p2 : BitVec 64) (b0 b1 b2 : List UInt8)
        (inRest : List (BitVec 64 × List UInt8)) (m : Mem 64)
        (Q : Post [i64]) (hins : 3 ≤ ins.size),
        b0 = ins[0]'(by omega) →
        b1 = ins[1]'(by omega) →
        b2 = ins[2]'(by omega) →
        b0.length ≤ maxNativeArenaBytes →
        p0.toNat + b0.length < 2 ^ 64 →
        p1.toNat + b1.length < 2 ^ 64 →
        p2.toNat + b2.length < 2 ^ 64 →
        (BitVec.ofNat 64 b0.length).toNat = b0.length →
        (BitVec.ofNat 64 b1.length).toNat = b1.length →
        (BitVec.ofNat 64 b2.length).toNat = b2.length →
        (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest) m →
        (∀ r m', post ins ⟨r, #[]⟩ → Q (r, ()) m') →
        unit.env fn [i64, i64, i64, i64, i64, i64] [i64]
          (p0, BitVec.ofNat 64 b0.length, p1, BitVec.ofNat 64 b1.length,
            p2, BitVec.ofNat 64 b2.length, ()) m Q (fun _ _ _ _ => False)) :
    QbeCallSpec unit fn
      (NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2])
      (nativeArenaDom (NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2])
        maxNativeArenaBytes) post := by
  refine ⟨body, hmem, rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr hnwi _hnws m hm
  let abi := NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2]
  have hdom' : abi.guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + abi.scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hwfAbi : abi.wellFormed ins.size = true := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 3 ≤ ins.size := by
    simp [abi, NativeAbi.wellFormed, NativeAbi.ofArgs] at hwfAbi; omega
  have hSumLe : (ins.toList.map List.length).sum ≤ maxNativeArenaBytes := by
    simp only [NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq] at hdom'
    omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, _⟩
  have hinLen3 : 3 ≤ inBufs.length := by omega
  have hscrLen0 : scrBufs.length = 0 := by simpa [NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, _ | ⟨⟨p2, b2⟩, inRest⟩⟩⟩
  · simp at hinLen3
  · simp at hinLen3
  · simp at hinLen3
  rcases scrBufs with _ | ⟨_, _⟩
  · have hnw0 : p0.toNat + b0.length < 2 ^ 64 := hnwi (p0, b0) (by simp)
    have hnw1 : p1.toNat + b1.length < 2 ^ 64 := hnwi (p1, b1) (by simp)
    have hnw2 : p2.toNat + b2.length < 2 ^ 64 := hnwi (p2, b2) (by simp)
    have hb0 : b0 = ins[0]'(by omega) := hinEq 0 (by omega)
    have hb1 : b1 = ins[1]'(by omega) := hinEq 1 (by omega)
    have hb2 : b2 = ins[2]'(by omega) := hinEq 2 (by omega)
    have hb0Le : b0.length ≤ maxNativeArenaBytes := by
      have hMem : b0.length ∈ ins.toList.map List.length := by
        rw [hb0]
        exact List.mem_map.mpr ⟨ins[0]'(by omega), Array.getElem_mem_toList (by omega), rfl⟩
      exact Nat.le_trans (mem_le_sum hMem) hSumLe
    have hLen0 : (BitVec.ofNat 64 b0.length).toNat = b0.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hLen1 : (BitVec.ofNat 64 b1.length).toNat = b1.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hLen2 : (BitVec.ofNat 64 b2.length).toNat = b2.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hm' : (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest) m := by
      dsimp only [arenaMem] at hm; rw [Std.ExtHashMap.sep_emp] at hm
      exact sep_cast hm (by ac_rfl)
    have hMod := modOk_wp_of_mem hmem
    dsimp only [NativeAbi.ofArgs, nativeArgs, evalNativeArg,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hMod ⊢
    exact hMod _ m _ _ (hwp ins p0 p1 p2 b0 b1 b2 inRest m _ hinsLen hb0 hb1 hb2 hb0Le
      hnw0 hnw1 hnw2 hLen0 hLen1 hLen2 hm' fun _ _ hp => ⟨#[], ArenaReadsOuts.empty, hp⟩)
  · simp at hscrLen0

/-- Portable `QbeCallSpec` builder for a 1-input + 1-scratch `(p0, l0, s0, sl0) -> i64` entry
point (zero outputs). -/
theorem qbeCallSpec_ro1_scr1 {unit : QbeUnit} {fn : Sym} {body : Func [i64, i64, i64, i64] [i64]}
    {cap : Nat} {post : NativePost}
    (hmem : ⟨fn, [i64, i64, i64, i64], [i64], body⟩ ∈ unit.mod.fns)
    (hwp : ∀ (ins : NativeInputs) (p0 p1 : BitVec 64) (b0 b1 : List UInt8)
        (inRest : List (BitVec 64 × List UInt8)) (m : Mem 64)
        (Q : Post [i64]) (hins : 1 ≤ ins.size),
        b0 = ins[0]'(by omega) →
        p0.toNat + b0.length < 2 ^ 64 →
        p1.toNat + b1.length < 2 ^ 64 →
        (BitVec.ofNat 64 b0.length).toNat = b0.length →
        (BitVec.ofNat 64 b1.length).toNat = b1.length →
        (Eq (b0.At p0) ⋆ region p1 (BitVec.ofNat 64 b1.length).toNat ⋆ arenaMem inRest) m →
        (∀ r m', post ins ⟨r, #[]⟩ → Q (r, ()) m') →
        unit.env fn [i64, i64, i64, i64] [i64]
          (p0, BitVec.ofNat 64 b0.length, p1, BitVec.ofNat 64 b1.length, ()) m Q
          (fun _ _ _ _ => False)) :
    QbeCallSpec unit fn
      (NativeAbi.ofArgs #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0] #[cap])
      (nativeArenaDom
        (NativeAbi.ofArgs #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0] #[cap])
        maxNativeArenaBytes) post := by
  refine ⟨body, hmem, rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  let abi := NativeAbi.ofArgs #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0] #[cap]
  have hwfAbi : abi.wellFormed ins.size = true := NativeAbi.wellFormed_of_guardDom hdom
  have hinsLen : 1 ≤ ins.size := by
    simp [abi, NativeAbi.wellFormed, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, _⟩
  have hinLen1 : 1 ≤ inBufs.length := by omega
  have hscrLen1 : scrBufs.length = 1 := by simpa [NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, inRest⟩
  · simp at hinLen1
  rcases scrBufs with _ | ⟨⟨p1, b1⟩, scrRest⟩
  · simp at hscrLen1
  rcases scrRest with _ | ⟨_, _⟩
  · have hnw0 : p0.toNat + b0.length < 2 ^ 64 := hnwi (p0, b0) (by simp)
    have hnw1 : p1.toNat + b1.length < 2 ^ 64 := hnws (p1, b1) (by simp)
    have hb0 : b0 = ins[0]'(by omega) := hinEq 0 (by omega)
    have hLen0 : (BitVec.ofNat 64 b0.length).toNat = b0.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hLen1 : (BitVec.ofNat 64 b1.length).toNat = b1.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hm' : (Eq (b0.At p0) ⋆ region p1 (BitVec.ofNat 64 b1.length).toNat ⋆
        arenaMem inRest) m := by
      dsimp only [arenaMem] at hm; rw [Std.ExtHashMap.sep_emp] at hm
      have hreg : ((Eq (b0.At p0) ⋆ arenaMem inRest) ⋆ region p1 b1.length) m :=
        sep_mono_r (fun _ hf => ⟨b1, rfl, hf.symm⟩) hm
      have hassoc : ((Eq (b0.At p0) ⋆ arenaMem inRest) ⋆ region p1 b1.length) =
          (Eq (b0.At p0) ⋆ region p1 b1.length ⋆ arenaMem inRest) := by
        rw [sep_assoc (Eq (b0.At p0)), sep_comm (arenaMem inRest) (region p1 b1.length),
            ← sep_assoc (Eq (b0.At p0))]
      rw [hLen1]; exact sep_cast hreg hassoc
    have hMod := modOk_wp_of_mem hmem
    dsimp only [NativeAbi.ofArgs, nativeArgs, evalNativeArg,
      List.getD, List.getElem?_cons_zero, Option.getD_some] at hMod ⊢
    exact hMod _ m _ _ (hwp ins p0 p1 b0 b1 inRest m _ hinsLen hb0 hnw0 hnw1 hLen0 hLen1 hm'
      fun _ _ hp => ⟨#[], ArenaReadsOuts.empty, hp⟩)
  · simp at hscrLen1

end

end LeanQbe.T.Examples.Cec.NativeWpProofKit
