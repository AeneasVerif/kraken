/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FastInterp.Kit
public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.Det.Frame
public import LeanQbe.T.Det.ClaimTypes
public import LeanQbe.T.FastInterp.MemLemmas
public import LeanQbe.T.ModuleLink
public import LeanQbe.T.Logic.Bytes
public import Kraken.Mem
public import Kraken.Separation
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# FastInterp Base-0 Adapter Kit Proofs (`LeanQbe.T.Examples.FastInterp.KitLemmas`)

Proofs for `FastInterp.Kit` (`0` definitions, `<= std3` axioms, re-exports `Det.Frame`):
1. `FiHdr` encode/decode round-trip and little-endian `u64` memory load lemmas.
2. `fiAlign64` / `fiAlign64Bv` / `fiAlign64Nat` alignment, no-wrap dichotomy, and non-null lemmas.
3. Base-0 memory splitting (`bytes 0 (hdr ++ xs)`, `region po n` alignment-gap split,
   `fiInitBytes` canonical buffer decomposition).
4. `ModuleOk.link` specialization for `linkEntry` / `linkEntryEnv`.
5. `DetBuffersOk` + disjointness of `(16#64, fiInnerWorkPtr len1 len2)` for Theorem B composition.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open Kraken.Bedrock2.Test

/-! ## 1. `FiHdr` Encode/Decode Round-Trip & `u64` Memory Loads -/

public theorem fiEncodeU64LE_length (v : UInt64) : (fiEncodeU64LE v).length = 8 := rfl
public theorem FiHdr.encode_length (h : FiHdr) : h.encode.length = 16 := by
  simp [FiHdr.encode, fiEncodeU64LE_length]
public theorem mkFiInput1List_length (p0 p1 : UInt64) (xs : List UInt8) :
    (mkFiInput1List p0 p1 xs).length = 16 + xs.length := by
  simp [mkFiInput1List, FiHdr.encode_length]
public theorem fiDecodeU64LE_toBitVec (bs : List UInt8) (off : Nat) :
    (fiDecodeU64LE bs off).toBitVec = readU64LE bs off := rfl

private theorem getLsbD_byteLane64 (v : BitVec 64) (k i : Nat) (hi : i < 64) :
    (BitVec.ofNat 64 (UInt8.ofBitVec ((v >>> (8 * k)).setWidth 8)).toNat <<< (8 * k)).getLsbD i =
      (decide (i / 8 = k) && v.getLsbD i) := by
  rw [BitVec.getLsbD_shiftLeft]; simp only [hi, decide_true, Bool.true_and]
  by_cases hdiv : i / 8 = k
  · have hnot : ¬ i < 8 * k := by omega
    simp only [hnot, decide_false, Bool.not_false, Bool.true_and, hdiv, decide_true,
      BitVec.getLsbD_ofNat, show i - 8 * k < 64 by omega, decide_true]
    change ((v >>> (8 * k)).setWidth 8).getLsbD (i - 8 * k) = v.getLsbD i
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    simp [show i - 8 * k < 8 by omega, show 8 * k + (i - 8 * k) = i by omega]
  · by_cases hlt : i < 8 * k
    · simp [hlt, hdiv]
    · have hnot : ¬ i - 8 * k < 8 := by omega
      simp only [hlt, decide_false, Bool.not_false, Bool.true_and, hdiv, Bool.false_and,
        BitVec.getLsbD_ofNat, show i - 8 * k < 64 by omega, decide_true]
      change ((v >>> (8 * k)).setWidth 8).getLsbD (i - 8 * k) = false
      rw [BitVec.getLsbD_setWidth]; simp [hnot]

private theorem readU64LE_eq_bv_or (bs : List UInt8) (off : Nat) :
    readU64LE bs off =
      BitVec.ofNat 64 (bs[off]?.getD 0).toNat |||
      (BitVec.ofNat 64 (bs[off + 1]?.getD 0).toNat <<< 8) |||
      (BitVec.ofNat 64 (bs[off + 2]?.getD 0).toNat <<< 16) |||
      (BitVec.ofNat 64 (bs[off + 3]?.getD 0).toNat <<< 24) |||
      (BitVec.ofNat 64 (bs[off + 4]?.getD 0).toNat <<< 32) |||
      (BitVec.ofNat 64 (bs[off + 5]?.getD 0).toNat <<< 40) |||
      (BitVec.ofNat 64 (bs[off + 6]?.getD 0).toNat <<< 48) |||
      (BitVec.ofNat 64 (bs[off + 7]?.getD 0).toNat <<< 56) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hsh : ∀ (n k : Nat),
      (BitVec.ofNat 64 n <<< k).getLsbD i = (decide (k ≤ i) && n.testBit (i - k)) := by
    intro n k; rw [BitVec.getLsbD_shiftLeft]
    by_cases hk : i < k
    · simp [hk, show ¬ k ≤ i by omega]
    · simp only [hi, hk, show k ≤ i by omega, decide_true, decide_false, Bool.not_false,
        Bool.true_and, BitVec.getLsbD_ofNat, show i - k < 64 by omega]
  simp only [readU64LE, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, BitVec.getLsbD_or,
    Nat.testBit_or, Nat.testBit_shiftLeft, Nat.add_zero, hsh]

public theorem readU64LE_fiEncodeU64LE_append (v : UInt64) (pfx sfx : List UInt8) :
    readU64LE (pfx ++ fiEncodeU64LE v ++ sfx) pfx.length = v.toBitVec := by
  have hw := fiEncodeU64LE_length v
  have hget : ∀ k (hk : k < 8),
      (pfx ++ fiEncodeU64LE v ++ sfx)[pfx.length + k]?.getD 0 = (fiEncodeU64LE v)[k]'hk := by
    intro k hk
    have hlt : pfx.length + k < (pfx ++ fiEncodeU64LE v ++ sfx).length := by
      simp [List.length_append, hw]; omega
    rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    have hr : (pfx ++ (fiEncodeU64LE v ++ sfx))[pfx.length + k]'(by
        simp [List.length_append, hw]; omega) = (fiEncodeU64LE v)[k]'hk := by
      simp [List.getElem_append_right, List.getElem_append_left, hw, hk]; rfl
    simpa only [List.append_assoc] using hr
  rw [readU64LE_eq_bv_or]
  have h0 := hget 0 (by decide); simp only [Nat.add_zero] at h0
  rw [h0, hget 1 (by decide), hget 2 (by decide), hget 3 (by decide),
    hget 4 (by decide), hget 5 (by decide), hget 6 (by decide), hget 7 (by decide)]
  dsimp only [fiEncodeU64LE, List.getElem_cons_zero, List.getElem_cons_succ]
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_or]
  have l0 := getLsbD_byteLane64 v.toBitVec 0 i hi
  have l1 := getLsbD_byteLane64 v.toBitVec 1 i hi
  have l2 := getLsbD_byteLane64 v.toBitVec 2 i hi
  have l3 := getLsbD_byteLane64 v.toBitVec 3 i hi
  have l4 := getLsbD_byteLane64 v.toBitVec 4 i hi
  have l5 := getLsbD_byteLane64 v.toBitVec 5 i hi
  have l6 := getLsbD_byteLane64 v.toBitVec 6 i hi
  have l7 := getLsbD_byteLane64 v.toBitVec 7 i hi
  simp only [Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.shiftLeft_zero] at l0
  simp only [Nat.reduceMul] at l1 l2 l3 l4 l5 l6 l7
  rw [l0, l1, l2, l3, l4, l5, l6, l7]
  match hq : i / 8 with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp | _ + 8 => omega

public theorem fiDecodeU64LE_encode (v : UInt64) (pfx sfx : List UInt8) :
    fiDecodeU64LE (pfx ++ fiEncodeU64LE v ++ sfx) pfx.length = v := by
  apply UInt64.toBitVec_inj.mp
  exact readU64LE_fiEncodeU64LE_append v pfx sfx

public theorem FiHdr.decode?_encode (h : FiHdr) (xs : List UInt8) :
    FiHdr.decode? (h.encode ++ xs) = some h := by
  have hp0 : fiDecodeU64LE (h.encode ++ xs) 0 = h.p0 := by
    simpa [FiHdr.encode, List.append_assoc] using
      fiDecodeU64LE_encode h.p0 [] (fiEncodeU64LE h.p1 ++ xs)
  have hp1 : fiDecodeU64LE (h.encode ++ xs) 8 = h.p1 := by
    simpa [FiHdr.encode, fiEncodeU64LE_length, List.append_assoc] using
      fiDecodeU64LE_encode h.p1 (fiEncodeU64LE h.p0) xs
  have hge : ¬ (h.encode ++ xs).length < fiHdrSize := by
    simp only [List.length_append, FiHdr.encode_length, fiHdrSize]; omega
  simp only [FiHdr.decode?, hge, ↓reduceIte, hp0, hp1]

public theorem FiHdr.payload_encode (h : FiHdr) (xs : List UInt8) :
    FiHdr.payload (h.encode ++ xs) = xs := by simp [FiHdr.payload, fiHdrSize, FiHdr.encode_length]
public theorem FiHdr.decode?_mkFiInput1List (p0 p1 : UInt64) (xs : List UInt8) :
    FiHdr.decode? (mkFiInput1List p0 p1 xs) = some ⟨p0, p1⟩ := FiHdr.decode?_encode ⟨p0, p1⟩ xs
public theorem FiHdr.payload_mkFiInput1List (p0 p1 : UInt64) (xs : List UInt8) :
    FiHdr.payload (mkFiInput1List p0 p1 xs) = xs := FiHdr.payload_encode ⟨p0, p1⟩ xs

/-- Unaligned little-endian `u64` load from `bytes base bs` returns `readU64LE bs off`. -/
public theorem loadVal_bytes_u64_readU64LE {base : BitVec 64} {bs : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off + 8 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    loadVal m i64 (base + BitVec.ofNat 64 off) = some (readU64LE bs off) := by
  rw [loadVal_bytes_u64 hoff hlen hm, readU64LE_eq_bv_or]
  have hget : ∀ k (hk : off + k < bs.length), bs[off + k]?.getD 0 = bs[off + k]'hk :=
    fun k hk => by simp [List.getElem?_eq_getElem hk]
  have h0 : bs[off]?.getD 0 = bs[off]'(by omega) := by simpa using hget 0 (by omega)
  rw [h0, hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
    hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega)]

/-- Loading the `u64` at `base` from `bytes base bs` returns `readU64LE bs 0`. -/
public theorem loadVal_bytes_u64_zero_readU64LE {base : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h8 : 8 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    loadVal m i64 base = some (readU64LE bs 0) := by
  simpa using loadVal_bytes_u64_readU64LE (off := 0) h8 hlen hm

/-- Loading `*(u64 *)base` from `bytes base (h.encode ++ xs)` yields `h.p0.toBitVec`. -/
public theorem loadVal_fiHdr_p0 {base : BitVec 64} {h : FiHdr} {xs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : (h.encode ++ xs).length ≤ 2 ^ 64)
    (hm : (bytes base (h.encode ++ xs) ⋆ R) m) :
    loadVal m i64 base = some h.p0.toBitVec := by
  rw [loadVal_bytes_u64_zero_readU64LE (by simp [FiHdr.encode_length]; omega) hlen hm]
  congr 1
  simpa [FiHdr.encode, List.append_assoc] using
    readU64LE_fiEncodeU64LE_append h.p0 [] (fiEncodeU64LE h.p1 ++ xs)

/-- Loading `*(u64 *)(base + 8)` from `bytes base (h.encode ++ xs)` yields `h.p1.toBitVec`. -/
public theorem loadVal_fiHdr_p1 {base : BitVec 64} {h : FiHdr} {xs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : (h.encode ++ xs).length ≤ 2 ^ 64)
    (hm : (bytes base (h.encode ++ xs) ⋆ R) m) :
    loadVal m i64 (base + 8#64) = some h.p1.toBitVec := by
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    loadVal_bytes_u64_readU64LE (by simp [FiHdr.encode_length]) hlen hm]
  congr 1
  simpa [FiHdr.encode, fiEncodeU64LE_length, List.append_assoc] using
    readU64LE_fiEncodeU64LE_append h.p1 (fiEncodeU64LE h.p0) xs

/-! ## 2. 64-Byte Alignment & No-Wrap Arithmetic -/

public theorem fiAlign64Nat_ge (n : Nat) : n ≤ fiAlign64Nat n := by unfold fiAlign64Nat; omega
public theorem fiAlign64Nat_le (n : Nat) : fiAlign64Nat n ≤ n + 63 := by unfold fiAlign64Nat; omega
public theorem fiAlign64Nat_mod64 (n : Nat) : fiAlign64Nat n % 64 = 0 := by
  unfold fiAlign64Nat; omega
public theorem fiAlign64PadNat_lt64 (n : Nat) : fiAlign64PadNat n < 64 := by
  unfold fiAlign64PadNat fiAlign64Nat; omega
public theorem fiAlign64Nat_eq_add_pad (n : Nat) : fiAlign64Nat n = n + fiAlign64PadNat n := by
  unfold fiAlign64PadNat; have := fiAlign64Nat_ge n; omega
public theorem fiAlign64Nat_ge64_of_pos {n : Nat} (h : 0 < n) : 64 ≤ fiAlign64Nat n := by
  unfold fiAlign64Nat; omega

public theorem bv64_and_not63_shift (a : BitVec 64) :
    a &&& ~~~63#64 = (a >>> (6 : Nat)) <<< (6 : Nat) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, hi]
  by_cases h6 : i < 6
  · have htb : Nat.testBit 63 i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    simp [BitVec.getLsbD, show (63#64 : BitVec 64).toNat = 63 from rfl, htb, h6]
  · have hnot : (63#64 : BitVec 64).getLsbD i = false := by
      have hlt2 : 63 < 2 ^ i := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 6 ≤ i); omega
      simp [BitVec.getLsbD, show (63#64 : BitVec 64).toNat = 63 from rfl,
        Nat.testBit_lt_two_pow hlt2]
    simp only [hnot, h6, decide_true, Bool.not_false, Bool.and_true, Bool.true_and, decide_false]
    congr 1; omega

public theorem bv64_and_not63_eq (a : BitVec 64) :
    (a &&& ~~~63#64).toNat = (a.toNat / 64) * 64 := by
  rw [bv64_and_not63_shift, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 6 = 64 from rfl,
    Nat.mod_eq_of_lt (by have := a.isLt; omega)]

public theorem fiAlign64Bv_mod64 (x : BitVec 64) : (fiAlign64Bv x).toNat % 64 = 0 := by
  unfold fiAlign64Bv; rw [bv64_and_not63_eq]; omega

public theorem fiAlign64Bv_toNat (x : BitVec 64) (hx : x.toNat + 63 < 2 ^ 64) :
    (fiAlign64Bv x).toNat = fiAlign64Nat x.toNat := by
  unfold fiAlign64Bv fiAlign64Nat
  rw [bv64_and_not63_eq, BitVec.toNat_add, show (63#64 : BitVec 64).toNat = 63 from rfl,
    Nat.mod_eq_of_lt hx]

public theorem fiAlign64Bv_ofNat {n : Nat} (hn : n + 63 < 2 ^ 64) :
    fiAlign64Bv (BitVec.ofNat 64 n) = BitVec.ofNat 64 (fiAlign64Nat n) := by
  apply BitVec.eq_of_toNat_eq
  have htonat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ha : fiAlign64Nat n < 2 ^ 64 := by unfold fiAlign64Nat; omega
  rw [fiAlign64Bv_toNat _ (by rw [htonat]; exact hn), htonat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha]

public theorem fiAlign64_toBitVec (po : UInt64) :
    (fiAlign64 po).toBitVec = fiAlign64Bv po.toBitVec := rfl

/-- Whenever `po + n < 2^64`, passing `(fiAlign64Bv po - po) ≤ n` rules out `po + 63` wrap. -/
public theorem fiAlign64Bv_no_wrap_of_sub_le {po n : BitVec 64}
    (hfit : po.toNat + n.toNat < 2 ^ 64) (hle : (fiAlign64Bv po - po).toNat ≤ n.toNat) :
    po.toNat + 63 < 2 ^ 64 := by
  by_cases hok : po.toNat + 63 < 2 ^ 64
  · exact hok
  · have hpo := po.isLt
    have hadd : (po + 63#64).toNat = po.toNat + 63 - 2 ^ 64 := by
      rw [BitVec.toNat_add, show (63#64 : BitVec 64).toNat = 63 from rfl,
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hw0 : (fiAlign64Bv po).toNat = 0 := by
      unfold fiAlign64Bv; rw [bv64_and_not63_eq, hadd]; omega
    have hsub : (fiAlign64Bv po - po).toNat = 2 ^ 64 - po.toNat := by
      rw [BitVec.toNat_sub, hw0]
      simpa using Nat.mod_eq_of_lt (show 2 ^ 64 - po.toNat + 0 < 2 ^ 64 by omega)
    omega

/-- Equivalence between unsigned `w - po ≤ n` and `fiAlign64PadNat po.toNat ≤ n.toNat`. -/
public theorem fiAlign64Bv_sub_le_iff {po n : BitVec 64} (hfit : po.toNat + n.toNat < 2 ^ 64) :
    (fiAlign64Bv po - po).toNat ≤ n.toNat ↔ fiAlign64PadNat po.toNat ≤ n.toNat := by
  constructor
  · intro hle
    have hw := fiAlign64Bv_toNat po (fiAlign64Bv_no_wrap_of_sub_le hfit hle)
    have hle_bv : po ≤ fiAlign64Bv po := BitVec.le_def.mpr (by rw [hw]; exact fiAlign64Nat_ge _)
    have hsub : (fiAlign64Bv po - po).toNat = fiAlign64PadNat po.toNat := by
      rw [BitVec.toNat_sub_of_le hle_bv, hw]; rfl
    omega
  · intro hpad
    have hpad_eq := fiAlign64Nat_eq_add_pad po.toNat
    have hnw : po.toNat + 63 < 2 ^ 64 := by unfold fiAlign64Nat at hpad_eq; omega
    have hw := fiAlign64Bv_toNat po hnw
    have hle_bv : po ≤ fiAlign64Bv po := BitVec.le_def.mpr (by rw [hw]; exact fiAlign64Nat_ge _)
    rw [BitVec.toNat_sub_of_le hle_bv, hw]; exact hpad

public theorem fiAlign64Bv_sub_toNat_of_le {po n : BitVec 64}
    (hfit : po.toNat + n.toNat < 2 ^ 64) (hle : (fiAlign64Bv po - po).toNat ≤ n.toNat) :
    (fiAlign64Bv po - po).toNat = fiAlign64PadNat po.toNat := by
  have hw := fiAlign64Bv_toNat po (fiAlign64Bv_no_wrap_of_sub_le hfit hle)
  have hle_bv : po ≤ fiAlign64Bv po := BitVec.le_def.mpr (by rw [hw]; exact fiAlign64Nat_ge _)
  rw [BitVec.toNat_sub_of_le hle_bv, hw]; rfl

public theorem fiAlign64Bv_eq_add_pad_of_le {po n : BitVec 64}
    (hfit : po.toNat + n.toNat < 2 ^ 64) (hle : (fiAlign64Bv po - po).toNat ≤ n.toNat) :
    fiAlign64Bv po = po + BitVec.ofNat 64 (fiAlign64PadNat po.toNat) := by
  have hw := fiAlign64Bv_toNat po (fiAlign64Bv_no_wrap_of_sub_le hfit hle)
  have heq := fiAlign64Nat_eq_add_pad po.toNat
  have hpad_lt := fiAlign64PadNat_lt64 po.toNat
  apply BitVec.eq_of_toNat_eq
  rw [hw, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), heq]

public theorem fiAlign64Bv_work_fit_of_le {po n : BitVec 64}
    (hfit : po.toNat + n.toNat < 2 ^ 64) (hle : (fiAlign64Bv po - po).toNat ≤ n.toNat) :
    (fiAlign64Bv po).toNat + (n.toNat - fiAlign64PadNat po.toNat) = po.toNat + n.toNat := by
  have hnw := fiAlign64Bv_no_wrap_of_sub_le hfit hle
  have hpad := (fiAlign64Bv_sub_le_iff hfit).mp hle
  rw [fiAlign64Bv_toNat po hnw, fiAlign64Nat_eq_add_pad po.toNat]; omega

public theorem fiAlign64Bv_ne_zero_of_pos_le {po n : BitVec 64}
    (hpos : 0 < po.toNat) (hfit : po.toNat + n.toNat < 2 ^ 64)
    (hle : (fiAlign64Bv po - po).toNat ≤ n.toNat) : fiAlign64Bv po ≠ 0#64 := by
  have hnw := fiAlign64Bv_no_wrap_of_sub_le hfit hle
  have hge64 := fiAlign64Nat_ge64_of_pos hpos
  intro h0; have := congrArg BitVec.toNat h0; rw [fiAlign64Bv_toNat po hnw] at this
  change fiAlign64Nat po.toNat = 0 at this; omega

/-! ## 3. Base-0 Memory & Alignment-Gap Splitting -/

/-- Base-0 `bytes 0 (hdr ++ xs)` splits into `bytes 0 hdr ⋆ bytes 16 xs` (`inPtr = 16 ≠ 0`). -/
public theorem bytes_zero_hdr_split {hdr xs : List UInt8}
    (hh : hdr.length = 16) (hlen : 16 + xs.length ≤ 2 ^ 64) :
    bytes 0#64 (hdr ++ xs) = (bytes 0#64 hdr ⋆ bytes 16#64 xs) := by
  unfold bytes; rw [eq_append_At 0#64 hdr xs (by omega), hh, BitVec.zero_add]

/-- Split any base-0 primary buffer `bs1` (`16 ≤ bs1.length`) into header and payload at `16`. -/
public theorem bytes_zero_split16 {bs1 : List UInt8}
    (h16 : 16 ≤ bs1.length) (hlen : bs1.length ≤ 2 ^ 64) :
    bytes 0#64 bs1 = (bytes 0#64 (bs1.take 16) ⋆ bytes 16#64 (FiHdr.payload bs1)) := by
  have hcat : bs1.take 16 ++ FiHdr.payload bs1 = bs1 := List.take_append_drop 16 bs1
  have htake : (bs1.take 16).length = 16 := by simp [List.length_take, h16]
  have hdrop : (FiHdr.payload bs1).length = bs1.length - 16 := by simp [FiHdr.payload, fiHdrSize]
  conv => lhs; rw [← hcat]
  exact bytes_zero_hdr_split htake (by omega)

private theorem fiAlign64Bv_eq_add_pad_nat {po : BitVec 64} {n : Nat}
    (hfit : po.toNat + n < 2 ^ 64) (hpad : fiAlign64PadNat po.toNat ≤ n) :
    fiAlign64Bv po = po + BitVec.ofNat 64 (fiAlign64PadNat po.toNat) := by
  have hn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hle := (fiAlign64Bv_sub_le_iff (po := po) (n := BitVec.ofNat 64 n)
    (by rw [hn]; exact hfit)).mpr (by rw [hn]; exact hpad)
  exact fiAlign64Bv_eq_add_pad_of_le (po := po) (n := BitVec.ofNat 64 n)
    (by rw [hn]; exact hfit) hle

/-- Split `region po n` into its alignment gap and `64`-byte-aligned inner workspace. -/
public theorem region_align64_split {po : BitVec 64} {n : Nat}
    (hfit : po.toNat + n < 2 ^ 64) (hpad : fiAlign64PadNat po.toNat ≤ n) :
    region po n =
      (region po (fiAlign64PadNat po.toNat) ⋆
        region (fiAlign64Bv po) (n - fiAlign64PadNat po.toNat)) := by
  have hn_eq : n = fiAlign64PadNat po.toNat + (n - fiAlign64PadNat po.toNat) := by omega
  conv => lhs; rw [hn_eq]
  rw [region_split (by omega), ← fiAlign64Bv_eq_add_pad_nat hfit hpad]

private theorem replicate_add (a b : Nat) (x : UInt8) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ _ ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

/-- Concrete zero-byte counterpart of `region_align64_split` for Theorem B composition. -/
public theorem bytes_zeros_align64_split {po : BitVec 64} {n : Nat}
    (hfit : po.toNat + n < 2 ^ 64) (hpad : fiAlign64PadNat po.toNat ≤ n) :
    bytes po (List.replicate n 0) =
      (bytes po (List.replicate (fiAlign64PadNat po.toNat) 0) ⋆
        bytes (fiAlign64Bv po) (List.replicate (n - fiAlign64PadNat po.toNat) 0)) := by
  have hrep : List.replicate n (0 : UInt8) =
      List.replicate (fiAlign64PadNat po.toNat) 0 ++
        List.replicate (n - fiAlign64PadNat po.toNat) 0 := by
    rw [← replicate_add]; congr 1; omega
  unfold bytes
  rw [hrep, eq_append_At po _ _ (by simp; omega), List.length_replicate,
    ← fiAlign64Bv_eq_add_pad_nat hfit hpad]

/-- Decompose base-0 `(bs1 ++ bs2 ++ zeros(n)).At 0` into buffers at `0`, `len1`, `len1+len2`. -/
public theorem fiInitMem_split {bs1 bs2 : List UInt8} {n : Nat}
    (hfit : bs1.length + bs2.length + n ≤ 2 ^ 64) :
    Eq ((fiInitBytes bs1 bs2 n).At 0#64) =
      (bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
        bytes (fiPtrOut bs1.length bs2.length) (List.replicate n 0)) := by
  unfold fiInitBytes bytes fiPtr2 fiPtrOut
  rw [eq_append_At 0#64 (bs1 ++ bs2) (List.replicate n 0) (by simp; omega),
    eq_append_At 0#64 bs1 bs2 (by omega)]
  simp only [List.length_append, BitVec.zero_add]

/-- Convert base-0 `(fiInitBytes bs1 bs2 n).At 0` to `bytes ⋆ bytes ⋆ region`. -/
public theorem fiInitMem_to_regions {bs1 bs2 : List UInt8} {n : Nat}
    (hfit : bs1.length + bs2.length + n ≤ 2 ^ 64) :
    (bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
      region (fiPtrOut bs1.length bs2.length) n) ((fiInitBytes bs1 bs2 n).At 0#64) := by
  have hm : (bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
      bytes (fiPtrOut bs1.length bs2.length) (List.replicate n 0))
      ((fiInitBytes bs1 bs2 n).At 0#64) := by rw [← fiInitMem_split hfit]
  exact sep_mono_r (fun _ hb => by
    have hr := bytes_to_region hb; simpa [List.length_replicate] using hr) hm

/-! ## 4. `ModuleOk.link` Specialization for `linkEntry` -/

public theorem linkEntry_fns (M : Module) (entry : Fn) (ext : Extern) :
    (linkEntry M entry ext).fns = M.fns ++ [entry] := rfl
public theorem linkEntry_externs (M : Module) (entry : Fn) (ext : Extern) :
    (linkEntry M entry ext).externs = M.externs := rfl
public theorem linkEntry_exits (M : Module) (entry : Fn) (ext : Extern) :
    (linkEntry M entry ext).exits = [] := rfl
public theorem entry_mem_linkEntry (M : Module) (entry : Fn) (ext : Extern) :
    entry ∈ (linkEntry M entry ext).fns := List.mem_append_right _ List.mem_cons_self

private theorem fiEntryWrapMod_moduleOk {entry : Fn} {ext : Extern}
    {entrySpec : Spec entry.as entry.rs} {extSpec : Spec ext.as ext.rs}
    (hne : entry.name ≠ ext.name) (hWf : entry.Wf) (hCalls : entry.callsOk [ext.sig] [])
    (hWp : ∀ xs m Q X, entrySpec xs m Q X →
      Func.wp (fiEntryWrapEnv entry ext entrySpec extSpec) entry.body xs m Q X) :
    ModuleOk (fiEntryWrapEnv entry ext entrySpec extSpec) (fiEntryWrapMod entry ext) := by
  refine ⟨by change [entry.name, ext.name].Nodup; simp [hne], fun pre fn post hsplit => ?_⟩
  change [entry] = pre ++ fn :: post at hsplit
  cases pre with
  | cons _ _ =>
    have := congrArg List.length hsplit
    simp only [List.length_cons, List.length_append, List.length_nil] at this; omega
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at hsplit
    rcases hsplit with ⟨rfl, rfl⟩
    refine ⟨hWf, hCalls, fun xs m Q X h => ?_⟩
    rcases h with ⟨has, hrs, _, hsp⟩ | ⟨_, _, hnm, _⟩
    · cases has; cases hrs; exact hWp xs m Q X hsp
    · exact absurd hnm hne

/-- Specialize `ModuleOk.link` to linking a single wrapper entry `entry` on top of `M`. -/
public theorem moduleOk_linkEntry {Γ : Env} {M : Module} {entry : Fn} {ext : Extern}
    {entrySpec : Spec entry.as entry.rs}
    (hM : ModuleOk Γ M) (hEx : M.exits = [])
    (hDisj : entry.name ∉ M.names) (hExtMem : ext.sig ∈ M.sigs)
    (hWf : entry.Wf) (hCalls : entry.callsOk [ext.sig] [])
    (hWp : ∀ xs m Q X, entrySpec xs m Q X →
      Func.wp (fiEntryWrapEnv entry ext entrySpec (Γ ext.name ext.as ext.rs))
        entry.body xs m Q X) :
    ModuleOk (linkEntryEnv M Γ entry ext entrySpec) (linkEntry M entry ext) := by
  have hExtName : ext.name ∈ M.names := by
    rw [← sigs_map_fst M]; exact List.mem_map.mpr ⟨ext.sig, hExtMem, rfl⟩
  have hne : entry.name ≠ ext.name := fun heq => hDisj (heq ▸ hExtName)
  refine ModuleOk.link hM (fiEntryWrapMod_moduleOk hne hWf hCalls hWp) hEx rfl ?_ ?_ ?_
  · intro s hs; simp only [fiEntryWrapMod, List.map_cons, List.map_nil, List.mem_singleton] at hs
    exact hs ▸ hDisj
  · intro s hs; simp only [fiEntryWrapMod, List.map_cons, List.map_nil, List.mem_singleton] at hs
    exact hs ▸ hExtMem
  · intro e he xs m Q X hG
    simp only [fiEntryWrapMod, List.mem_singleton] at he; subst he
    rcases hG with ⟨_, _, hnm, _⟩ | ⟨has, hrs, _, hsp⟩
    · exact absurd hnm.symm hne
    · cases has; cases hrs; exact hsp

/-- Extract the wrapper entry contract from `linkEntryEnv`. -/
public theorem linkEntryEnv_entry {M : Module} {Γ : Env} {entry : Fn} {ext : Extern}
    {entrySpec : Spec entry.as entry.rs} {xs : Tup Val entry.as} {m : Mem 64}
    {Q : Post entry.rs} {X : XPost} (h : entrySpec xs m Q X) :
    linkEntryEnv M Γ entry ext entrySpec entry.name entry.as entry.rs xs m Q X :=
  Env.linkUnion_inr List.mem_cons_self (Or.inl ⟨rfl, rfl, rfl, h⟩)

/-- Helper: `fiEntryWrapEnv` satisfies `Γ.Has ext.name extSpec`. -/
public theorem fiEntryWrapEnv_has_ext (entry : Fn) (ext : Extern)
    (entrySpec : Spec entry.as entry.rs) (extSpec : Spec ext.as ext.rs) :
    ∀ xs m Q X, extSpec xs m Q X →
      fiEntryWrapEnv entry ext entrySpec extSpec ext.name ext.as ext.rs xs m Q X :=
  fun _ _ _ _ h => Or.inr ⟨rfl, rfl, rfl, h⟩

/-! ## 5. Parametric `DetPlacementOk` Validity of Inner Base-0 Placement -/

/-- Under `len1 + len2 + outlen < 2^56`, the wrapper's inner placement
`(16#64, fiInnerWorkPtr len1 len2)` satisfies `DetPlacementOk (DetPlacementSpec.twoBuf 64 mask)`
for any workspace scalar mask `mask`. -/
public theorem fiInnerPlacement_twoBuf64_ok {mask : DetScalarMask} {len1 len2 outlen : Nat}
    (h16 : 16 ≤ len1) (hpad : fiInnerWorkPad len1 len2 ≤ outlen)
    (h56 : len1 + len2 + outlen < 2 ^ 56) :
    DetPlacementOk (DetPlacementSpec.twoBuf 64 mask)
      [(fiInnerInPtr, len1 - 16),
       (fiInnerWorkPtr len1 len2, fiInnerWorkCap len1 len2 outlen)] := by
  have hpo : (fiPtrOut len1 len2).toNat = len1 + len2 := by
    unfold fiPtrOut; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hw_nat : (fiInnerWorkPtr len1 len2).toNat = fiAlign64Nat (len1 + len2) := by
    unfold fiInnerWorkPtr; rw [fiAlign64Bv_toNat _ (by rw [hpo]; omega), hpo]
  have hge64 := fiAlign64Nat_ge64_of_pos (show 0 < len1 + len2 by omega)
  have hpad_eq : fiAlign64Nat (len1 + len2) = len1 + len2 + fiInnerWorkPad len1 len2 :=
    fiAlign64Nat_eq_add_pad (len1 + len2)
  have hin16 : fiInnerInPtr.toNat = 16 := rfl
  refine DetPlacementOk.twoBuf64_iff.mpr ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0; have := congrArg BitVec.toNat h0; rw [hw_nat] at this
    change fiAlign64Nat (len1 + len2) = 0 at this; omega
  · rw [hw_nat]; exact fiAlign64Nat_mod64 _
  · unfold fiInnerWorkCap; rw [hin16]; omega
  · unfold fiInnerWorkCap; rw [hw_nat, hpad_eq]; omega
  · unfold fiInnerWorkCap; omega

/-- Inner `[16, len1)` is strictly disjoint from inner aligned `[fiInnerWorkPtr len1 len2, …)`. -/
public theorem fiInnerPlacement_disjoint {len1 len2 outlen : Nat}
    (h16 : 16 ≤ len1) (h56 : len1 + len2 + outlen < 2 ^ 56) :
    fiInnerInPtr.toNat + (len1 - 16) ≤ (fiInnerWorkPtr len1 len2).toNat := by
  have hpo : (fiPtrOut len1 len2).toNat = len1 + len2 := by
    unfold fiPtrOut; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hw_nat : (fiInnerWorkPtr len1 len2).toNat = fiAlign64Nat (len1 + len2) := by
    unfold fiInnerWorkPtr; rw [fiAlign64Bv_toNat _ (by rw [hpo]; omega), hpo]
  have hge := fiAlign64Nat_ge (len1 + len2)
  have hin16 : fiInnerInPtr.toNat = 16 := rfl
  rw [hin16, hw_nat]; omega

/-- `DetDisjointPair` corollary for `(fiInnerInPtr, fiInnerWorkPtr len1 len2)`. -/
public theorem fiInnerPlacement_detDisjointPair {len1 len2 outlen : Nat}
    (h16 : 16 ≤ len1) (h56 : len1 + len2 + outlen < 2 ^ 56) :
    DetDisjointPair (fiInnerInPtr, len1 - 16)
      (fiInnerWorkPtr len1 len2, fiInnerWorkCap len1 len2 outlen) :=
  .inr (.inr (.inl (fiInnerPlacement_disjoint h16 h56)))

/-- Canonical base-0 memory `(bs1 ++ bs2 ++ zeros n).At 0` decomposes into the inner two-buffer
heap `((FiHdr.payload bs1).At 16).union ((zeros cap).At w)` separated from the outer
`FiHdr` + `bs2` + alignment-gap frame (solver-agnostic). -/
public theorem fiInnerPlacement_twoBuf_frame_split {bs1 bs2 : List UInt8} {n : Nat}
    (h16 : 16 ≤ bs1.length) (hpad : fiInnerWorkPad bs1.length bs2.length ≤ n)
    (h56 : bs1.length + bs2.length + n < 2 ^ 56) :
    let payload := FiHdr.payload bs1
    let pad := fiInnerWorkPad bs1.length bs2.length
    let w := fiInnerWorkPtr bs1.length bs2.length
    let cap := fiInnerWorkCap bs1.length bs2.length n
    let m_sub := (payload.At fiInnerInPtr).union ((List.replicate cap 0).At w)
    let F_outer : Mem 64 → Prop :=
      bytes 0#64 (bs1.take 16) ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
        bytes (fiPtrOut bs1.length bs2.length) (List.replicate pad 0)
    (Eq m_sub ⋆ F_outer) ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) := by
  intro payload pad w cap m_sub F_outer
  have hpo : (fiPtrOut bs1.length bs2.length).toNat = bs1.length + bs2.length := by
    unfold fiPtrOut; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm0 : (bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
      bytes (fiPtrOut bs1.length bs2.length) (List.replicate n 0))
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) := by
    have hs := fiInitMem_split (bs1 := bs1) (bs2 := bs2) (n := n) (by omega)
    exact (congrFun hs ((fiInitBytes bs1 bs2 n).At 0#64)).mp rfl
  have hbz := bytes_zeros_align64_split (po := fiPtrOut bs1.length bs2.length) (n := n)
    (by rw [hpo]; omega) (by rw [hpo]; exact hpad)
  rw [hpo] at hbz
  have hm1 : ((bytes fiInnerInPtr payload ⋆ bytes w (List.replicate cap 0)) ⋆ F_outer)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) := by
    rw [bytes_zero_split16 h16 (by omega), hbz] at hm0
    exact sep_cast hm0 (by dsimp only [F_outer, payload, pad, w, cap, fiInnerInPtr,
      fiInnerWorkPtr, fiInnerWorkPad, fiInnerWorkCap]; ac_rfl)
  refine sep_mono (fun x hx => ?_) hm1
  obtain ⟨a, b, rfl, _, ha, hb⟩ := sep_iff.mp hx
  rw [ha.symm, hb.symm]

/-- Double-workspace wrap headroom `w + 2 * cap + 2^40 < 2^64` under `len1 + len2 + n < 2^56`. -/
public theorem fiInnerWorkPtr_twice_cap_fit {len1 len2 n : Nat}
    (h56 : len1 + len2 + n < 2 ^ 56) :
    (fiInnerWorkPtr len1 len2).toNat + 2 * fiInnerWorkCap len1 len2 n + 2 ^ 40 < 2 ^ 64 := by
  have hpo : (fiPtrOut len1 len2).toNat = len1 + len2 := by
    unfold fiPtrOut; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hw_nat : (fiInnerWorkPtr len1 len2).toNat = fiAlign64Nat (len1 + len2) := by
    unfold fiInnerWorkPtr; rw [fiAlign64Bv_toNat _ (by rw [hpo]; omega), hpo]
  have ha := fiAlign64Nat_eq_add_pad (len1 + len2)
  have hpad_lt : fiAlign64PadNat (len1 + len2) < 64 := fiAlign64PadNat_lt64 _
  rw [hw_nat]; unfold fiInnerWorkCap; omega

/-! ## 6. Shared Wrapper-Proof & Determinism-Bridge Helpers -/

/-- `BitVec.ofNat 64 n - 16#64 = BitVec.ofNat 64 (n - 16)` whenever `16 ≤ n < 2^64`. -/
public theorem bv64_sub16_ofNat {n : Nat} (h16 : 16 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 16#64 = BitVec.ofNat 64 (n - 16) :=
  LeanQbe.T.DetGrind.bv64_sub16_ofNat_lt h16 hlt

/-- Alignment-pad subtraction `n - (fiAlign64Bv po - po)` as `BitVec.ofNat 64`. -/
public theorem bv64_sub_pad_of_le {po n : BitVec 64}
    (hfit : po.toNat + n.toNat < 2 ^ 64) (hle : (fiAlign64Bv po - po).toNat ≤ n.toNat) :
    n - (fiAlign64Bv po - po) = BitVec.ofNat 64 (n.toNat - fiAlign64PadNat po.toNat) := by
  have hsub := fiAlign64Bv_sub_toNat_of_le hfit hle
  have hle_bv : fiAlign64Bv po - po ≤ n := BitVec.le_def.mpr hle
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le hle_bv, hsub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := n.isLt; omega)]

/-- Canonical `(0, len1, len1, len2, len1+len2, n)` no-wrap bound for `fiPtrOut len1 len2`. -/
public theorem fiCanon_po_n_fit {len1 len2 n : Nat} (hfit : len1 + len2 + n < 2 ^ 64) :
    (fiPtrOut len1 len2).toNat + (BitVec.ofNat 64 n).toNat < 2 ^ 64 := by
  unfold fiPtrOut
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  exact hfit

public theorem fiPtrOut_n_fit {len1 len2 n : Nat} (hfit : len1 + len2 + n < 2 ^ 64) :
    (fiPtrOut len1 len2).toNat + (BitVec.ofNat 64 n).toNat < 2 ^ 64 :=
  fiCanon_po_n_fit hfit

/-- Boolean `!xs.elem s` implies list non-membership `s ∉ xs`. -/
public theorem not_mem_of_elem_false {xs : List String} {s : String} (h : !xs.elem s = true) :
    s ∉ xs := by
  intro hm; rw [List.elem_eq_true_of_mem hm] at h; cases h

public theorem not_mem_of_elem_eq_false {xs : List String} {s : String} (h : !xs.elem s = true) :
    s ∉ xs :=
  not_mem_of_elem_false h

/-- Carve a prefix sub-region `wcap.toNat ≤ avail` out of `region w avail`. -/
public theorem region_carve_split {w wcap : BitVec 64} {avail : Nat}
    (hle : wcap.toNat ≤ avail) (havail : avail ≤ 2 ^ 64) :
    region w avail = (region w wcap.toNat ⋆ region (w + wcap) (avail - wcap.toNat)) := by
  have heq : avail = wcap.toNat + (avail - wcap.toNat) := by omega
  conv => lhs; rw [heq]
  rw [region_split (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Coerce `x.toBitVec = y` (`UInt64`, `BitVec 64`) into `x = UInt64.ofBitVec y`. -/
public theorem u64_eq_of_bv64 {x : UInt64} {y : BitVec 64} (h : x.toBitVec = y) :
    x = UInt64.ofBitVec y :=
  congrArg UInt64.ofBitVec h

/-- Recover function-name equality `K.fns.map Fn.name = M.fns.map Fn.name` from `Fn.sig` eq. -/
public theorem names_eq_of_fnSigs_eq {K M : Module}
    (hSigs : K.fns.map Fn.sig = M.fns.map Fn.sig) :
    K.fns.map Fn.name = M.fns.map Fn.name := by
  have := congrArg (List.map Prod.fst) hSigs
  simpa [List.map_map, Function.comp_def, Fn.sig] using this

private theorem fiReadU64LEBA_byte_toNat (bs : ByteArray) (off k : Nat) :
    (if h : off + k < bs.size then (bs[off + k]'h).toUInt64 else 0).toNat =
      (bs.data.toList[off + k]?.getD 0).toNat := by
  have hlen : bs.data.toList.length = bs.size := Array.length_toList
  by_cases h : off + k < bs.size
  · have hlt : off + k < bs.data.toList.length := by omega
    simp only [h, ↓reduceDIte, List.getElem?_eq_getElem hlt, Option.getD_some]
    change (bs[off + k]'h).toNat = (bs.data.toList[off + k]'hlt).toNat
    rfl
  · have hge : bs.data.toList.length ≤ off + k := by omega
    simp only [h, ↓reduceDIte, List.getElem?_eq_none hge, Option.getD_none]
    rfl

private theorem u64_shl_getLsbD_byte (b : UInt64) (s i : Nat) (hs : s < 64) (hi : i < 64) :
    (b <<< UInt64.ofNat s).toBitVec.getLsbD i =
      (decide (s ≤ i) && b.toNat.testBit (i - s)) := by
  have hs64 : s < 2 ^ 64 := by omega
  have hto : (UInt64.ofNat s).toNat = s := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hs64]
  change (b <<< UInt64.ofNat s).toNat.testBit i = _
  rw [UInt64.toNat_shiftLeft, hto, Nat.mod_eq_of_lt hs,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  simp only [hi, decide_true, Bool.true_and]

/-- `fiReadU64LEBA` on a `ByteArray` agrees bit-for-bit with `readU64LE` on `bs.data.toList`. -/
public theorem fiReadU64LEBA_toBitVec (bs : ByteArray) (off : Nat) :
    (fiReadU64LEBA bs off).toBitVec = readU64LE bs.data.toList off := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  dsimp only [fiReadU64LEBA, readU64LE]
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
  have h0 : (if h : off + 0 < bs.size then (bs[off + 0]'h).toUInt64 else 0).toBitVec.getLsbD i =
      (bs.data.toList[off + 0]?.getD 0).toNat.testBit i :=
    congrArg (fun n => n.testBit i) (fiReadU64LEBA_byte_toNat bs off 0)
  have hsh : ∀ (k s : Nat), s < 64 →
      ((if h : off + k < bs.size then (bs[off + k]'h).toUInt64 else 0) <<<
        UInt64.ofNat s).toBitVec.getLsbD i =
      (decide (s ≤ i) && (bs.data.toList[off + k]?.getD 0).toNat.testBit (i - s)) := by
    intro k s hs
    rw [u64_shl_getLsbD_byte _ s i hs hi, fiReadU64LEBA_byte_toNat]
  rw [h0,
    show (8 : UInt64) = UInt64.ofNat 8 from rfl, hsh 1 8 (by decide),
    show (16 : UInt64) = UInt64.ofNat 16 from rfl, hsh 2 16 (by decide),
    show (24 : UInt64) = UInt64.ofNat 24 from rfl, hsh 3 24 (by decide),
    show (32 : UInt64) = UInt64.ofNat 32 from rfl, hsh 4 32 (by decide),
    show (40 : UInt64) = UInt64.ofNat 40 from rfl, hsh 5 40 (by decide),
    show (48 : UInt64) = UInt64.ofNat 48 from rfl, hsh 6 48 (by decide),
    show (56 : UInt64) = UInt64.ofNat 56 from rfl, hsh 7 56 (by decide)]

public theorem readU64LE_drop_eq (xs : List UInt8) (pad off : Nat) :
    readU64LE (xs.drop pad) off = readU64LE xs (pad + off) := by
  unfold readU64LE
  simp only [List.getElem?_drop, Nat.add_assoc]

/-- Lookup byte `i < bs.length` under `(bytes p bs ⋆ R) m`. -/
public theorem bytesAt_get?_of_sep {p : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes p bs ⋆ R) m) {i : Nat} (hi : i < bs.length) :
    m.get? (p + BitVec.ofNat 64 i) = some bs[i] :=
  LeanQbe.T.DetGrind.bytesAt_get?_of_sep hlen hm hi

/-- Extract `bs` out of `mem'` via `MemRefines mem' m'` and `(bytes p bs ⋆ R) m'`. -/
public theorem memRefines_extract_of_bytes {mem' : ByteArray} {m' : Mem 64}
    {p : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    (href : _root_.LeanQbe.T.FastInterp.MemRefines mem' m') (hsz : mem'.size < USize.size)
    (hfit : p.toNat + bs.length ≤ mem'.size)
    (hm : (bytes p bs ⋆ R) m') :
    (mem'.extract p.toNat (p.toNat + bs.length)).data.toList = bs := by
  have husize : USize.size ≤ 2 ^ 64 := USize.size_le
  have hlen64 : bs.length ≤ 2 ^ 64 := by omega
  have hex_eq : (mem'.extract p.toNat (p.toNat + bs.length)).data.toList =
      (mem'.data.toList.drop p.toNat).take bs.length := by
    rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
      Nat.add_sub_cancel_left]
  rw [hex_eq]
  have hlen_ex : ((mem'.data.toList.drop p.toNat).take bs.length).length = bs.length := by
    rw [List.length_take, List.length_drop, Array.length_toList]
    change min bs.length (mem'.size - p.toNat) = bs.length
    omega
  apply List.ext_getElem hlen_ex
  intro i hi1 hi2
  rw [List.getElem_take, List.getElem_drop]
  have hget : m'.get? (p + BitVec.ofNat 64 i) = some (bs[i]'hi2) :=
    bytesAt_get?_of_sep hlen64 hm hi2
  obtain ⟨hlt, hbyte⟩ := href (p + BitVec.ofNat 64 i) (bs[i]'hi2) hget
  have htoNat : (p + BitVec.ofNat 64 i).toNat = p.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hlt1 : p.toNat + i < mem'.data.size := by change p.toNat + i < mem'.size; omega
  have hidx : mem'.data.toList[p.toNat + i]'(by rw [Array.length_toList]; exact hlt1) =
      mem'[((p + BitVec.ofNat 64 i).toNat)]'hlt := by
    change mem'.data[p.toNat + i]'hlt1 = mem'.data[(p + BitVec.ofNat 64 i).toNat]'hlt
    congr 1; exact htoNat.symm
  exact hidx.trans hbyte

/-- Concatenate adjacent separated byte blocks `(bytes p xs ⋆ bytes (p + xs.length) ys ⋆ R)`. -/
public theorem bytes_join_sep {p : BitVec 64} {xs ys : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : xs.length + ys.length ≤ 2 ^ 64)
    (hm : (bytes p xs ⋆ bytes (p + BitVec.ofNat 64 xs.length) ys ⋆ R) m) :
    (bytes p (xs ++ ys) ⋆ R) m := by
  have happ : Eq ((xs ++ ys).At p) = Eq (xs.At p) ⋆ Eq (ys.At (p + BitVec.ofNat 64 xs.length)) :=
    Mem.At_append_sep xs ys p hlen
  unfold bytes at hm ⊢
  rw [happ]
  exact sep_cast hm (by ac_rfl)

/-! ## 7. Parametric `wrap5Fuel` & `wrap6` WP, `ModuleOk`, and `Spec6At` Combinators -/

/-- Transfer `Func.wp` from `g` to any function `f` satisfying `f = Func.renorm f` and
`reifyFunc f = reifyFunc g` (both `rfl` on unpacked tuples for C0-elaborated wrappers). -/
public theorem wp_of_reifyFunc_eq {as rs : List Ty} {Γ : Env} {f g : Func as rs}
    (hren : f = Func.renorm f) (hg : g.Wf) (hreify : reifyFunc f = reifyFunc g)
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (hwp : Func.wp Γ g xs m Q X) :
    Func.wp Γ f xs m Q X := by
  have hren_eq : Func.renorm f = Func.renorm g := congrArg denoteFunc hreify
  rw [hren, hren_eq]
  exact Func.renorm_spec hg hwp

public theorem fiWrap5FuelBody_wf (callee : Sym) : (fiWrap5FuelBody callee).Wf := by
  apply Func.wf_of_reify
  funext _ _ ⟨_, _, _, _, _, _, ⟨⟩⟩
  rfl

public theorem fiWrap5FuelFn_wf (entry callee : Sym) : (fiWrap5FuelFn entry callee).Wf :=
  fiWrap5FuelBody_wf callee

public theorem fiWrap5FuelFn_callsOk (entry callee : Sym) :
    (fiWrap5FuelFn entry callee).callsOk [(fiWrap5FuelExtern callee).sig] [] := by
  simp [Fn.callsOk, fiWrap5FuelFn, fiWrap5FuelBody, Expr.callsOk, fiWrap5FuelExtern, Extern.sig]

public theorem fiWrap6Body_wf (callee : Sym) : (fiWrap6Body callee).Wf := by
  apply Func.wf_of_reify
  funext _ _ ⟨_, _, _, _, _, _, ⟨⟩⟩
  rfl

public theorem fiWrap6Fn_wf (entry callee : Sym) : (fiWrap6Fn entry callee).Wf :=
  fiWrap6Body_wf callee

public theorem fiWrap6Fn_callsOk (entry callee : Sym) :
    (fiWrap6Fn entry callee).callsOk [(fiWrap6Extern callee).sig] [] := by
  simp [Fn.callsOk, fiWrap6Fn, fiWrap6Body, Expr.callsOk, fiWrap6Extern, Extern.sig]

/-- Generic pass-through WP for `fiWrap5FuelBody callee`: steps through `len1 < 16`, 64-byte
alignment `w = (po + 63) & ~63`, `w - po > n`, and `fuel = *(u64 *)p1`, forwarding directly to
`Γ callee [i64×5] [i64]`. -/
public theorem fiWrap5FuelBody_wp_pass {callee : Sym} (Γ : Env)
    (bs1 : List UInt8) (p2 len2 po n : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hbs_lt : bs1.length < 2 ^ 64) (hpo_fit : po.toNat + n.toNat < 2 ^ 64)
    (hm : (bytes 0#64 bs1 ⋆ region po n.toNat ⋆ R) m)
    (hEarly : (bs1.length < 16 ∨ n.toNat < fiAlign64PadNat po.toNat) → Q (0#64, ()) m)
    (hInner : 16 ≤ bs1.length → fiAlign64PadNat po.toNat ≤ n.toNat →
      Γ callee [i64, i64, i64, i64, i64] [i64]
        (fiInnerInPtr, BitVec.ofNat 64 (bs1.length - 16), fiAlign64Bv po,
          BitVec.ofNat 64 (n.toNat - fiAlign64PadNat po.toNat), readU64LE bs1 0, ()) m Q X) :
    Func.wp Γ (fiWrap5FuelBody callee)
      (0#64, BitVec.ofNat 64 bs1.length, p2, len2, po, n, ()) m Q X := by
  have hlen1 : (BitVec.ofNat 64 bs1.length).toNat = bs1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt]
  unfold Func.wp fiWrap5FuelBody
  c0_hstraight
  refine wp_jnz_iff (bs1.length < 16)
    (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq, hlen1]; rfl)
    (fun hlt => by c0_hstraight; exact hEarly (Or.inl hlt)) ?_
  intro hge16
  have h16 : 16 ≤ bs1.length := by omega
  c0_hstraight
  refine wp_jnz_iff (n.toNat < (fiAlign64Bv po - po).toNat)
    (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq]; rfl)
    (fun hgt => by
      c0_hstraight
      have hbad : n.toNat < fiAlign64PadNat po.toNat := by
        have hiff := fiAlign64Bv_sub_le_iff hpo_fit; omega
      exact hEarly (Or.inr hbad)) ?_
  intro hle_raw
  have hle : (fiAlign64Bv po - po).toNat ≤ n.toNat := by omega
  have hpad : fiAlign64PadNat po.toNat ≤ n.toNat := (fiAlign64Bv_sub_le_iff hpo_fit).mp hle
  have hm_top : (bytes 0#64 bs1 ⋆ (region po n.toNat ⋆ R)) m := sep_cast hm (by ac_rfl)
  have hld := loadVal_bytes_u64_zero_readU64LE (by omega) (by omega) hm_top
  refine ⟨readU64LE bs1 0, hld, ?_⟩
  c0_hstraight
  have harg_in : (0#64 : BitVec 64) + 16#64 = fiInnerInPtr := rfl
  have harg_len : BitVec.ofNat 64 bs1.length - 16#64 = BitVec.ofNat 64 (bs1.length - 16) :=
    bv64_sub16_ofNat h16 hbs_lt
  have harg_cap : n - (fiAlign64Bv po - po) =
      BitVec.ofNat 64 (n.toNat - fiAlign64PadNat po.toNat) :=
    bv64_sub_pad_of_le hpo_fit hle
  refine ⟨Q, X, ?_, fun ⟨r, ⟨⟩⟩ m' hq => by c0_hstraight; exact hq, fun _ _ _ _ h => h⟩
  dsimp only [Arg.val]
  change Γ callee [i64, i64, i64, i64, i64] [i64]
    ((0#64 : BitVec 64) + 16#64, BitVec.ofNat 64 bs1.length - 16#64,
      fiAlign64Bv po, n - (fiAlign64Bv po - po), readU64LE bs1 0, ()) m Q X
  rw [harg_in, harg_len, harg_cap]
  exact hInner h16 hpad

/-- Frame-splitting WP combinator for any C0-elaborated 5-argument fuel-reading wrapper `f` whose
`reifyFunc` matches `fiWrap5FuelBody callee` (`by rfl`). -/
public theorem wrap5Fuel_wp_of_reify {callee : Sym}
    {f : Func [i64, i64, i64, i64, i64, i64] [i64]}
    (hren : f = Func.renorm f := by funext _ _ ⟨_, _, _, _, _, _, ⟨⟩⟩; rfl)
    (hreify : reifyFunc f = reifyFunc (fiWrap5FuelBody callee) := by rfl)
    (Γ : Env)
    (PostPred : List UInt8 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (hZero : ∀ bs1 po n,
      (bs1.length < 16 ∨ n.toNat < fiAlign64PadNat po.toNat) → PostPred bs1 po n 0#64)
    (hCall : ∀ (bs1 : List UInt8) (po n : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
      (Q : Post [i64]) (X : XPost),
      16 ≤ bs1.length → bs1.length < 2 ^ 64 →
      po.toNat + n.toNat < 2 ^ 64 → fiAlign64PadNat po.toNat ≤ n.toNat →
      (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆
        region (fiAlign64Bv po) (n.toNat - fiAlign64PadNat po.toNat) ⋆ R) m →
      (∀ r m', PostPred bs1 po n r →
        (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆
          region (fiAlign64Bv po) (n.toNat - fiAlign64PadNat po.toNat) ⋆ R) m' → Q (r, ()) m') →
      Γ callee [i64, i64, i64, i64, i64] [i64]
        (fiInnerInPtr, BitVec.ofNat 64 (bs1.length - 16), fiAlign64Bv po,
          BitVec.ofNat 64 (n.toNat - fiAlign64PadNat po.toNat), readU64LE bs1 0, ()) m Q X) :
    ∀ (bs1 : List UInt8) (p2 len2 po n : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
      (Q : Post [i64]) (X : XPost),
      bs1.length < 2 ^ 64 → po.toNat + n.toNat < 2 ^ 64 →
      (bytes 0#64 bs1 ⋆ region po n.toNat ⋆ R) m →
      (∀ r m', PostPred bs1 po n r → (bytes 0#64 bs1 ⋆ region po n.toNat ⋆ R) m' → Q (r, ()) m') →
      Func.wp Γ f (0#64, BitVec.ofNat 64 bs1.length, p2, len2, po, n, ()) m Q X := by
  intro bs1 p2 len2 po n R m Q X hbs_lt hpo_fit hm hQ
  refine wp_of_reifyFunc_eq hren (fiWrap5FuelBody_wf callee) hreify ?_
  refine fiWrap5FuelBody_wp_pass Γ bs1 p2 len2 po n R m Q X hbs_lt hpo_fit hm
    (fun hbad => hQ 0#64 m (hZero bs1 po n hbad) hm) ?_
  intro h16 hpad
  let Rframe : Mem 64 → Prop :=
    bytes 0#64 (bs1.take 16) ⋆ region po (fiAlign64PadNat po.toNat) ⋆ R
  have hmem_eq :
      (bytes 0#64 bs1 ⋆ region po n.toNat ⋆ R) =
      (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆
        region (fiAlign64Bv po) (n.toNat - fiAlign64PadNat po.toNat) ⋆ Rframe) := by
    rw [bytes_zero_split16 h16 (by omega), region_align64_split hpo_fit hpad]
    dsimp only [Rframe, fiInnerInPtr]; ac_rfl
  exact hCall bs1 po n Rframe m Q X h16 hbs_lt hpo_fit hpad (hmem_eq ▸ hm)
    (fun r m' hpost hm' => hQ r m' hpost (hmem_eq.symm ▸ hm'))

/-- One-shot `ModuleOk` + `Spec6At` combinator for any 5-argument fuel-reading base-0 wrapper
`entry` linked onto `M` via `linkEntry`: discharges `entry.Wf`, `callsOk`, `len1 < 16`,
`fiAlign64`, `loadVal_bytes_u64_zero_readU64LE`, `ModuleOk.link`, and `Spec6At` in one theorem. -/
public theorem wrap5Fuel_spec6At_of_wp {Γ : Env} {M : Module}
    {entryNm callee : Sym}
    {f : Func [i64, i64, i64, i64, i64, i64] [i64]}
    (hM : ModuleOk Γ M) (hEx : M.exits = [])
    (hFresh : entryNm ∉ M.names)
    (hExtMem : (fiWrap5FuelExtern callee).sig ∈ M.sigs)
    (hCalls : (⟨entryNm, [i64, i64, i64, i64, i64, i64], [i64], f⟩ : Fn).callsOk
      [(fiWrap5FuelExtern callee).sig] [])
    (hren : f = Func.renorm f := by funext _ _ ⟨_, _, _, _, _, _, ⟨⟩⟩; rfl)
    (hreify : reifyFunc f = reifyFunc (fiWrap5FuelBody callee) := by rfl)
    (Pre : List UInt8 → List UInt8 → Nat → Prop)
    (PostPred : List UInt8 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (hZero : ∀ bs1 po n,
      (bs1.length < 16 ∨ n.toNat < fiAlign64PadNat po.toNat) → PostPred bs1 po n 0#64)
    (hCall : ∀ (bs1 : List UInt8) (po n : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
      (Q : Post [i64]) (X : XPost),
      16 ≤ bs1.length → bs1.length < 2 ^ 64 →
      po.toNat + n.toNat < 2 ^ 64 → fiAlign64PadNat po.toNat ≤ n.toNat →
      (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆
        region (fiAlign64Bv po) (n.toNat - fiAlign64PadNat po.toNat) ⋆ R) m →
      (∀ r m', PostPred bs1 po n r →
        (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆
          region (fiAlign64Bv po) (n.toNat - fiAlign64PadNat po.toNat) ⋆ R) m' → Q (r, ()) m') →
      Γ callee [i64, i64, i64, i64, i64] [i64]
        (fiInnerInPtr, BitVec.ofNat 64 (bs1.length - 16), fiAlign64Bv po,
          BitVec.ofNat 64 (n.toNat - fiAlign64PadNat po.toNat), readU64LE bs1 0, ()) m Q X) :
    let entry : Fn := ⟨entryNm, [i64, i64, i64, i64, i64, i64], [i64], f⟩
    let ext := fiWrap5FuelExtern callee
    ∃ Γ' : Env,
      ModuleOk Γ' (linkEntry M entry ext) ∧
      Spec6At Γ' (linkEntry M entry ext) entry Pre
        (fun bs1 bs2 n rc m' =>
          PostPred bs1 (fiPtrOut bs1.length bs2.length) (BitVec.ofNat 64 n) rc ∧
          (bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
            region (fiPtrOut bs1.length bs2.length) n) m') := by
  intro entry ext
  have hf : f.Wf := hren ▸ Func.renorm_wf f
  let entrySpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
    fun (p1, len1, _p2, _len2, po, n, ()) m Q _ =>
      ∃ (bs1 : List UInt8) (R : Mem 64 → Prop),
        p1 = 0#64 ∧ len1 = BitVec.ofNat 64 bs1.length ∧
        bs1.length < 2 ^ 64 ∧ po.toNat + n.toNat < 2 ^ 64 ∧
        (bytes 0#64 bs1 ⋆ region po n.toNat ⋆ R) m ∧
        ∀ r m', PostPred bs1 po n r →
          (bytes 0#64 bs1 ⋆ region po n.toNat ⋆ R) m' → Q (r, ()) m'
  let Γ' := linkEntryEnv M Γ entry ext entrySpec
  have hOk : ModuleOk Γ' (linkEntry M entry ext) := by
    refine moduleOk_linkEntry hM hEx hFresh hExtMem hf hCalls ?_
    rintro ⟨p1, len1, p2, len2, po, n, ⟨⟩⟩ m Q X ⟨bs1, R, rfl, rfl, hbs_lt, hpo_fit, hm, hQ⟩
    exact wrap5Fuel_wp_of_reify hren hreify _ PostPred hZero
      (fun bs1' po' n' R' m' Q' X' h16 hbs' hpo' hpad' hm' hQ' =>
        fiEntryWrapEnv_has_ext entry ext entrySpec _ _ m' Q' X'
          (hCall bs1' po' n' R' m' Q' X' h16 hbs' hpo' hpad' hm' hQ'))
      bs1 p2 len2 po n R m Q X hbs_lt hpo_fit hm hQ
  refine ⟨Γ', hOk, ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩⟩
  have hMem : entry ∈ (linkEntry M entry ext).fns := entry_mem_linkEntry M entry ext
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm := fiInitMem_to_regions (bs1 := bs1) (bs2 := bs2) (n := n) (by omega)
  refine hOk.ofModule.wp_mem hMem ⟨List.mem_append_left _ (List.mem_map_of_mem hMem),
    linkEntryEnv_entry ⟨bs1, bytes (fiPtr2 bs1.length) bs2, rfl, rfl, by omega,
      fiPtrOut_n_fit hfit, ?_, ?_⟩⟩
  · rw [hn]; exact sep_cast hm (by ac_rfl)
  · intro r m' hpost hm'
    rw [hn] at hm'
    exact ⟨hpost, sep_cast hm' (by ac_rfl)⟩

/-- Generic pass-through WP for `fiWrap6Body callee`: steps through `len1 < 16`, 64-byte alignment
`w = (po + 63) & ~63`, and `w - po > n`, forwarding `(16, len1 - 16, p2, len2, w, n - (w - po))`
to `Γ callee [i64×6] [i64]`. -/
public theorem fiWrap6Body_wp_pass {callee : Sym} (Γ : Env)
    (bs1 : List UInt8) (p2 len2 po n : BitVec 64)
    (hbs_lt : bs1.length < 2 ^ 64) (hpo_fit : po.toNat + n.toNat < 2 ^ 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hEarly : (bs1.length < 16 ∨ n.toNat < fiAlign64PadNat po.toNat) → Q (0#64, ()) m)
    (hInner : 16 ≤ bs1.length → fiAlign64PadNat po.toNat ≤ n.toNat →
      Γ callee [i64, i64, i64, i64, i64, i64] [i64]
        (fiInnerInPtr, BitVec.ofNat 64 (bs1.length - 16), p2, len2,
          fiAlign64Bv po, BitVec.ofNat 64 (n.toNat - fiAlign64PadNat po.toNat), ()) m Q X) :
    Func.wp Γ (fiWrap6Body callee)
      (0#64, BitVec.ofNat 64 bs1.length, p2, len2, po, n, ()) m Q X := by
  have hlen1 : (BitVec.ofNat 64 bs1.length).toNat = bs1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt]
  unfold Func.wp fiWrap6Body
  c0_hstraight
  refine wp_jnz_iff (bs1.length < 16)
    (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq, hlen1]; rfl)
    (fun hlt => by c0_hstraight; exact hEarly (Or.inl hlt)) ?_
  intro hge16
  have h16 : 16 ≤ bs1.length := by omega
  c0_hstraight
  refine wp_jnz_iff (n.toNat < (fiAlign64Bv po - po).toNat)
    (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq]; rfl)
    (fun hgt => by
      c0_hstraight
      have hbad : n.toNat < fiAlign64PadNat po.toNat := by
        have hiff := fiAlign64Bv_sub_le_iff hpo_fit; omega
      exact hEarly (Or.inr hbad)) ?_
  intro hle_raw
  have hle : (fiAlign64Bv po - po).toNat ≤ n.toNat := by omega
  have hpad : fiAlign64PadNat po.toNat ≤ n.toNat := (fiAlign64Bv_sub_le_iff hpo_fit).mp hle
  have harg_in : (0#64 : BitVec 64) + 16#64 = fiInnerInPtr := rfl
  have harg_len : BitVec.ofNat 64 bs1.length - 16#64 = BitVec.ofNat 64 (bs1.length - 16) :=
    bv64_sub16_ofNat h16 hbs_lt
  have harg_cap : n - (fiAlign64Bv po - po) =
      BitVec.ofNat 64 (n.toNat - fiAlign64PadNat po.toNat) :=
    bv64_sub_pad_of_le hpo_fit hle
  refine ⟨Q, X, ?_, fun ⟨r, ⟨⟩⟩ m' hq => by c0_hstraight; exact hq, fun _ _ _ _ h => h⟩
  dsimp only [Arg.val]
  change Γ callee [i64, i64, i64, i64, i64, i64] [i64]
    ((0#64 : BitVec 64) + 16#64, BitVec.ofNat 64 bs1.length - 16#64, p2, len2,
      fiAlign64Bv po, n - (fiAlign64Bv po - po), ()) m Q X
  rw [harg_in, harg_len, harg_cap]
  exact hInner h16 hpad

/-- Frame-splitting WP combinator for any C0-elaborated 6-argument base-0 wrapper `f` whose
`reifyFunc` matches `fiWrap6Body callee` (`by rfl`). -/
public theorem wrap6_wp_of_reify {callee : Sym}
    {f : Func [i64, i64, i64, i64, i64, i64] [i64]}
    (hren : f = Func.renorm f := by funext _ _ ⟨_, _, _, _, _, _, ⟨⟩⟩; rfl)
    (hreify : reifyFunc f = reifyFunc (fiWrap6Body callee) := by rfl)
    (Γ : Env)
    (PostPred : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (hZero : ∀ bs1 bs2 p2 po n,
      (bs1.length < 16 ∨ n.toNat < fiAlign64PadNat po.toNat) → PostPred bs1 bs2 p2 po n 0#64)
    (hCall : ∀ (bs1 bs2 : List UInt8) (p2 po n : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
      (Q : Post [i64]) (X : XPost),
      16 ≤ bs1.length → bs1.length < 2 ^ 64 → bs2.length < 2 ^ 64 →
      po.toNat + n.toNat < 2 ^ 64 → fiAlign64PadNat po.toNat ≤ n.toNat →
      (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆ bytes p2 bs2 ⋆
        region (fiAlign64Bv po) (n.toNat - fiAlign64PadNat po.toNat) ⋆ R) m →
      (∀ r m', PostPred bs1 bs2 p2 po n r →
        (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆ bytes p2 bs2 ⋆
          region (fiAlign64Bv po) (n.toNat - fiAlign64PadNat po.toNat) ⋆ R) m' → Q (r, ()) m') →
      Γ callee [i64, i64, i64, i64, i64, i64] [i64]
        (fiInnerInPtr, BitVec.ofNat 64 (bs1.length - 16), p2, BitVec.ofNat 64 bs2.length,
          fiAlign64Bv po, BitVec.ofNat 64 (n.toNat - fiAlign64PadNat po.toNat), ()) m Q X) :
    ∀ (bs1 bs2 : List UInt8) (p2 po n : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
      (Q : Post [i64]) (X : XPost),
      bs1.length < 2 ^ 64 → bs2.length < 2 ^ 64 → po.toNat + n.toNat < 2 ^ 64 →
      (bytes 0#64 bs1 ⋆ bytes p2 bs2 ⋆ region po n.toNat ⋆ R) m →
      (∀ r m', PostPred bs1 bs2 p2 po n r →
        (bytes 0#64 bs1 ⋆ bytes p2 bs2 ⋆ region po n.toNat ⋆ R) m' → Q (r, ()) m') →
      Func.wp Γ f
        (0#64, BitVec.ofNat 64 bs1.length, p2, BitVec.ofNat 64 bs2.length, po, n, ()) m Q X := by
  intro bs1 bs2 p2 po n R m Q X hbs1_lt hbs2_lt hpo_fit hm hQ
  refine wp_of_reifyFunc_eq hren (fiWrap6Body_wf callee) hreify ?_
  refine fiWrap6Body_wp_pass Γ bs1 p2 (BitVec.ofNat 64 bs2.length) po n hbs1_lt hpo_fit m Q X
    (fun hbad => hQ 0#64 m (hZero bs1 bs2 p2 po n hbad) hm) ?_
  intro h16 hpad
  let Rframe : Mem 64 → Prop :=
    bytes 0#64 (bs1.take 16) ⋆ region po (fiAlign64PadNat po.toNat) ⋆ R
  have hmem_eq :
      (bytes 0#64 bs1 ⋆ bytes p2 bs2 ⋆ region po n.toNat ⋆ R) =
      (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆ bytes p2 bs2 ⋆
        region (fiAlign64Bv po) (n.toNat - fiAlign64PadNat po.toNat) ⋆ Rframe) := by
    rw [bytes_zero_split16 h16 (by omega), region_align64_split hpo_fit hpad]
    dsimp only [Rframe, fiInnerInPtr]; ac_rfl
  exact hCall bs1 bs2 p2 po n Rframe m Q X h16 hbs1_lt hbs2_lt hpo_fit hpad (hmem_eq ▸ hm)
    (fun r m' hpost hm' => hQ r m' hpost (hmem_eq.symm ▸ hm'))

/-- One-shot `ModuleOk` + `Spec6At` combinator for any 6-argument base-0 wrapper `entry` linked
onto `M` via `linkEntry`. -/
public theorem wrap6_spec6At_of_wp {Γ : Env} {M : Module}
    {entryNm callee : Sym}
    {f : Func [i64, i64, i64, i64, i64, i64] [i64]}
    (hM : ModuleOk Γ M) (hEx : M.exits = [])
    (hFresh : entryNm ∉ M.names)
    (hExtMem : (fiWrap6Extern callee).sig ∈ M.sigs)
    (hCalls : (⟨entryNm, [i64, i64, i64, i64, i64, i64], [i64], f⟩ : Fn).callsOk
      [(fiWrap6Extern callee).sig] [])
    (hren : f = Func.renorm f := by funext _ _ ⟨_, _, _, _, _, _, ⟨⟩⟩; rfl)
    (hreify : reifyFunc f = reifyFunc (fiWrap6Body callee) := by rfl)
    (Pre : List UInt8 → List UInt8 → Nat → Prop)
    (PostPred : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (hZero : ∀ bs1 bs2 p2 po n,
      (bs1.length < 16 ∨ n.toNat < fiAlign64PadNat po.toNat) → PostPred bs1 bs2 p2 po n 0#64)
    (hCall : ∀ (bs1 bs2 : List UInt8) (p2 po n : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
      (Q : Post [i64]) (X : XPost),
      16 ≤ bs1.length → bs1.length < 2 ^ 64 → bs2.length < 2 ^ 64 →
      po.toNat + n.toNat < 2 ^ 64 → fiAlign64PadNat po.toNat ≤ n.toNat →
      (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆ bytes p2 bs2 ⋆
        region (fiAlign64Bv po) (n.toNat - fiAlign64PadNat po.toNat) ⋆ R) m →
      (∀ r m', PostPred bs1 bs2 p2 po n r →
        (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆ bytes p2 bs2 ⋆
          region (fiAlign64Bv po) (n.toNat - fiAlign64PadNat po.toNat) ⋆ R) m' → Q (r, ()) m') →
      Γ callee [i64, i64, i64, i64, i64, i64] [i64]
        (fiInnerInPtr, BitVec.ofNat 64 (bs1.length - 16), p2, BitVec.ofNat 64 bs2.length,
          fiAlign64Bv po, BitVec.ofNat 64 (n.toNat - fiAlign64PadNat po.toNat), ()) m Q X) :
    let entry : Fn := ⟨entryNm, [i64, i64, i64, i64, i64, i64], [i64], f⟩
    let ext := fiWrap6Extern callee
    ∃ Γ' : Env,
      ModuleOk Γ' (linkEntry M entry ext) ∧
      Spec6At Γ' (linkEntry M entry ext) entry Pre
        (fun bs1 bs2 n rc m' =>
          PostPred bs1 bs2 (fiPtr2 bs1.length) (fiPtrOut bs1.length bs2.length)
            (BitVec.ofNat 64 n) rc ∧
          (bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
            region (fiPtrOut bs1.length bs2.length) n) m') := by
  intro entry ext
  have hf : f.Wf := hren ▸ Func.renorm_wf f
  let entrySpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
    fun (p1, len1, p2, len2, po, n, ()) m Q _ =>
      ∃ (bs1 bs2 : List UInt8) (R : Mem 64 → Prop),
        p1 = 0#64 ∧ len1 = BitVec.ofNat 64 bs1.length ∧ len2 = BitVec.ofNat 64 bs2.length ∧
        bs1.length < 2 ^ 64 ∧ bs2.length < 2 ^ 64 ∧ po.toNat + n.toNat < 2 ^ 64 ∧
        (bytes 0#64 bs1 ⋆ bytes p2 bs2 ⋆ region po n.toNat ⋆ R) m ∧
        ∀ r m', PostPred bs1 bs2 p2 po n r →
          (bytes 0#64 bs1 ⋆ bytes p2 bs2 ⋆ region po n.toNat ⋆ R) m' → Q (r, ()) m'
  let Γ' := linkEntryEnv M Γ entry ext entrySpec
  have hOk : ModuleOk Γ' (linkEntry M entry ext) := by
    refine moduleOk_linkEntry hM hEx hFresh hExtMem hf hCalls ?_
    rintro ⟨p1, len1, p2, len2, po, n, ⟨⟩⟩ m Q X
      ⟨bs1, bs2, R, rfl, rfl, rfl, hbs1, hbs2, hpo_fit, hm, hQ⟩
    exact wrap6_wp_of_reify hren hreify _ PostPred hZero
      (fun bs1' bs2' p2' po' n' R' m' Q' X' h16 hb1 hb2 hpo' hpad' hm' hQ' =>
        fiEntryWrapEnv_has_ext entry ext entrySpec _ _ m' Q' X'
          (hCall bs1' bs2' p2' po' n' R' m' Q' X' h16 hb1 hb2 hpo' hpad' hm' hQ'))
      bs1 bs2 p2 po n R m Q X hbs1 hbs2 hpo_fit hm hQ
  refine ⟨Γ', hOk, ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩⟩
  have hMem : entry ∈ (linkEntry M entry ext).fns := entry_mem_linkEntry M entry ext
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm := fiInitMem_to_regions (bs1 := bs1) (bs2 := bs2) (n := n) (by omega)
  refine hOk.ofModule.wp_mem hMem ⟨List.mem_append_left _ (List.mem_map_of_mem hMem),
    linkEntryEnv_entry ⟨bs1, bs2, emp, rfl, rfl, rfl, by omega, by omega,
      fiPtrOut_n_fit hfit, ?_, ?_⟩⟩
  · rw [hn, Std.ExtHashMap.sep_emp]; exact hm
  · intro r m' hpost hm'
    rw [hn, Std.ExtHashMap.sep_emp] at hm'
    exact ⟨hpost, hm'⟩

/-- `Module.link` preserves `ModuleNoStackAlloc`. -/
public theorem module_link_noStackAlloc {M1 M2 : Module}
    [h1 : ModuleNoStackAlloc M1] [h2 : ModuleNoStackAlloc M2] :
    ModuleNoStackAlloc (M1.link M2) := by
  refine ⟨?_⟩
  simp only [Module.link, Module.noStackAlloc, List.all_append, Bool.and_eq_true]
  exact ⟨h1.noStackAlloc, h2.noStackAlloc⟩

/-- `linkEntry` preserves `ModuleNoStackAlloc` whenever the wrapper body has no `stackalloc`. -/
public theorem linkEntry_noStackAlloc {M : Module} [hM : ModuleNoStackAlloc M]
    (entry : Fn) (ext : Extern) (hEntry : (reifyFunc entry.body).noStackAlloc = true) :
    ModuleNoStackAlloc (linkEntry M entry ext) := by
  refine ⟨?_⟩
  simp only [linkEntry, fiEntryWrapMod, Module.link, Module.noStackAlloc,
    List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨hM.noStackAlloc, hEntry⟩

end LeanQbe.T.Examples.FastInterp
