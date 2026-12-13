/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Native.Portable
import LeanQbe.T.Logic.BytesWord
import LeanQbe.T.Logic.BvBits
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.FlatLemmas

/-!
# Unified QBE Native Byte, Stride-Index & Zero-Congruence WP Proof Kit (`Cec.NativeWpProofKit`)

Arch-free (`0` ISA imports, `0` `public meta import`, `<= std3`) proof kit consolidated across
`Cec.{MulCutNative,ElabAigNative,ShardCoverNative,VerilogSpanNative}` and backed by
`LeanQbe.T.Logic.{BytesWord,BvBits}` + `LeanQbe.T.FC.Index64`:
1. **`BitVec 64` / `UInt32` Index Arithmetic, Bit-Packing & Stride-Bound Extractors**:
   overflow-free shifts, multiplies, stride `1..6` offset/byte-bound lemmas, and loop-step helpers.
2. **Unaligned `u8` / `u32` Load, Store, Slice & Separation-Focus Combinators**:
   `BytesWord.readU32LE`-backed loads, 1-byte stores, contiguous `bytes_slice_at`, and `O(1)`
   `sep_rot*` buffer focus lemmas (zero per-site `ac_rfl`).
3. **Zero-Congruence Straight-Line WP Stepper (`qbe_dsimp`, `qbe_bool_hyp`) & `Rd32Bound` Cursor**:
   definitional (`rfl`) `.let_`/`.jnz`/`.jump`/`.ret` unfolding plus multi-word `rd32`/`rd8` call
   steppers (`step`, `imm`, `pair`, `triple`, `quad`, `quint`, `sextet`, `hdr*`).
4. **Portable Read-Only & 1-Scratch `QbeCallSpec` Builders**:
   `qbeCallSpec_ro1`, `qbeCallSpec_ro3`, `qbeCallSpec_ro3_allLe`, `qbeCallSpec_ro1_scr1`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NativeWpProofKit

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.Native

public section

/-! ## 1. `BitVec 64` / `UInt32` Arithmetic, Packing, Comparison & Stride Helpers -/

theorem bv64_ofNat_toNat_lt {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n :=
  FC.Index64.bv64_ofNat_toNat_of_lt hn

theorem bv64_shl_toNat (x : BitVec 64) {k : Nat} (hk : k < 64)
    (hBound : x.toNat * 2 ^ k < 2 ^ 64) :
    (x <<< BitVec.ofNat 64 k).toNat = x.toNat * 2 ^ k := by
  have hk64 : k < 2 ^ 64 := Nat.lt_trans hk (by decide)
  change (x <<< (BitVec.ofNat 64 k).toNat).toNat = x.toNat * 2 ^ k
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt hBound]

theorem bv64_shl_nat_toNat {a : BitVec 64} {k : Nat} (h : a.toNat * 2 ^ k < 2 ^ 64) :
    (a <<< k).toNat = a.toNat * 2 ^ k := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

theorem bv64_lshr_toNat (a : BitVec 64) (k : Nat) :
    (a >>> k).toNat = a.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem bv64_lshr1_toNat (x : BitVec 64) : (x >>> (1 : Nat)).toNat = x.toNat / 2 :=
  bv64_lshr_toNat x 1

theorem bv64_lshr1_bv_toNat (x : BitVec 64) : (x >>> 1#64).toNat = x.toNat / 2 :=
  bv64_lshr_toNat x 1

theorem bv64_add_toNat (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat :=
  FC.Index64.bv64_add_toNat h

theorem bv64_sub_toNat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  FC.Index64.bv64_sub_toNat h

theorem bv64_add_c (a : BitVec 64) (c : Nat) (h : a.toNat + c < 2 ^ 64) :
    (a + BitVec.ofNat 64 c).toNat = a.toNat + c := by
  rw [BitVec.toNat_add, bv64_ofNat_toNat_lt (by omega), Nat.mod_eq_of_lt h]

theorem bv64_mul_c (a : BitVec 64) (c : Nat) (h : a.toNat * c < 2 ^ 64) (hc : c < 2 ^ 64) :
    (a * BitVec.ofNat 64 c).toNat = a.toNat * c := by
  rw [BitVec.toNat_mul, bv64_ofNat_toNat_lt hc, Nat.mod_eq_of_lt h]

theorem bv64_shl1 (x : BitVec 64) (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [bv64_shl_nat_toNat (by omega)]; omega

theorem bv64_shl2 (x : BitVec 64) (h : 4 * x.toNat < 2 ^ 64) :
    (x <<< (2 : Nat)).toNat = 4 * x.toNat := by
  rw [bv64_shl_nat_toNat (by omega)]; omega

theorem bv64_shl1_eq {x : BitVec 64} (hx : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)) = BitVec.ofNat 64 (2 * x.toNat) :=
  BitVec.eq_of_toNat_eq (by rw [bv64_shl1 x hx, bv64_ofNat_toNat_lt hx])

theorem bv64_shl2_eq {x : BitVec 64} (hx : 4 * x.toNat < 2 ^ 64) :
    (x <<< (2 : Nat)) = BitVec.ofNat 64 (4 * x.toNat) :=
  BitVec.eq_of_toNat_eq (by rw [bv64_shl2 x hx, bv64_ofNat_toNat_lt hx])

theorem bv64_shl1_bv_eq {x : BitVec 64} (hx : 2 * x.toNat < 2 ^ 64) :
    (x <<< 1#64) = BitVec.ofNat 64 (2 * x.toNat) := bv64_shl1_eq hx

theorem bv64_shl2_bv_eq {x : BitVec 64} (hx : 4 * x.toNat < 2 ^ 64) :
    (x <<< 2#64) = BitVec.ofNat 64 (4 * x.toNat) := bv64_shl2_eq hx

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

theorem bv64_mul5_toNat {x : BitVec 64} (h : 5 * x.toNat < 2 ^ 64) :
    ((x <<< (2 : Nat)) + x).toNat = 5 * x.toNat := by
  have h4 := bv64_shl2 x (by omega)
  rw [bv64_add_toNat _ _ (by rw [h4]; omega), h4]; omega

theorem bv64_mul5_bv_toNat {x : BitVec 64} (h : 5 * x.toNat < 2 ^ 64) :
    ((x <<< 2#64) + x).toNat = 5 * x.toNat := bv64_mul5_toNat h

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

theorem bv64_and1_toNat (a : BitVec 64) : (a &&& 1).toNat = a.toNat % 2 :=
  BvBits.bv_mask_low_bits_toNat (k := 1) a (by decide)

theorem bv64_and3_toNat (a : BitVec 64) : (a &&& 3).toNat = a.toNat % 4 :=
  BvBits.bv_mask_low_bits_toNat (k := 2) a (by decide)

theorem bv64_and32767_toNat (a : BitVec 64) : (a &&& 32767).toNat = a.toNat % 32768 :=
  BvBits.bv_mask_low_bits_toNat (k := 15) a (by decide)

theorem bv64_and65535_toNat (a : BitVec 64) : (a &&& 65535).toNat = a.toNat % 65536 :=
  BvBits.bv_mask_low_bits_toNat (k := 16) a (by decide)

theorem sel_ne0 {P : Prop} [Decidable P] (h : (if P then 1#64 else 0#64) ≠ 0#64) : P := by
  by_cases hP : P
  · exact hP
  · simp [hP] at h

theorem sel_eq1 {b : Bool} (h : (if b = true then (1#64 : BitVec 64) else 0#64) = 1#64) :
    b = true := by
  cases b
  · cases h
  · rfl

theorem eq_of_ne_false {α : Type} [DecidableEq α] {a b : α} (h : decide (a ≠ b) = false) :
    a = b :=
  Decidable.of_not_not (of_decide_eq_false h)

theorem decide_true_eq {p : Prop} {inst : Decidable p} : (@decide p inst = true) = p :=
  propext (@decide_eq_true_iff p inst)

theorem decide_false_eq {p : Prop} {inst : Decidable p} : (@decide p inst = false) = ¬ p :=
  propext (@decide_eq_false_iff_not p inst)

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
  rw [BitVec.toNat_add, bv64_ofNat_toNat_lt (by omega), bv64_ofNat_toNat_lt (by omega),
      Nat.mod_eq_of_lt hxy, bv64_ofNat_toNat_lt hxy]

theorem bv64_shl_nat {n s : Nat} (hn : n * 2 ^ s < 2 ^ 64) :
    (BitVec.ofNat 64 n <<< s) = BitVec.ofNat 64 (n * 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : n < 2 ^ 64 := by
    have : n ≤ n * 2 ^ s := Nat.le_mul_of_pos_right n (Nat.two_pow_pos s)
    omega
  rw [BitVec.toNat_shiftLeft, bv64_ofNat_toNat_lt h1, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt hn, bv64_ofNat_toNat_lt hn]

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

theorem u32_lsr1_toNat (w : UInt32) : (w >>> 1).toNat = w.toNat / 2 := by
  rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by decide : 1 < 32), Nat.shiftRight_eq_div_pow]

theorem u32_and1_toNat (w : UInt32) : (w &&& 1).toNat = w.toNat % 2 := by
  rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]

theorem u32_ofNat_toNat_lt {n : Nat} (hn : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n := by
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hn]

theorem u32_ofNat_eq_self (w : UInt32) : UInt32.ofNat w.toNat = w := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp

theorem bv64_u32_toNat (w : UInt32) : (BitVec.ofNat 64 w.toNat).toNat = w.toNat :=
  bv64_ofNat_toNat_lt (Nat.lt_trans w.toNat_lt (by decide))

theorem bv64_lshr1_u32_toNat (w : UInt32) :
    (BitVec.ofNat 64 w.toNat >>> (1 : Nat)).toNat = (w >>> 1).toNat := by
  rw [bv64_lshr_toNat, bv64_u32_toNat, u32_lsr1_toNat]

theorem u32_eq_of_bv64_eq {w1 w2 : UInt32}
    (h : BitVec.ofNat 64 w1.toNat = BitVec.ofNat 64 w2.toNat) : w1 = w2 := by
  have ht := congrArg BitVec.toNat h
  rw [bv64_u32_toNat, bv64_u32_toNat] at ht
  exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq ht)

theorem u32_toNat_eq_of_bv64_eq {w : UInt32} {v : Nat} (hv : v < 2 ^ 64)
    (h : BitVec.ofNat 64 w.toNat = BitVec.ofNat 64 v) : w.toNat = v := by
  have ht := congrArg BitVec.toNat h
  rwa [bv64_u32_toNat, bv64_ofNat_toNat_lt hv] at ht

theorem u32_ofNat_xor_and1_bv64 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 64 a ^^^ (BitVec.ofNat 64 b &&& 1)) =
      BitVec.ofNat 64 ((UInt32.ofNat a ^^^ (UInt32.ofNat b &&& 1)).toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hlt : a ^^^ (b % 2) < 2 ^ 32 := Nat.xor_lt_two_pow ha (by omega)
  rw [BitVec.toNat_xor, bv64_and1_toNat, bv64_ofNat_toNat_lt (by omega),
      bv64_ofNat_toNat_lt (by omega), UInt32.toNat_xor, u32_ofNat_toNat_lt ha,
      u32_and1_toNat, u32_ofNat_toNat_lt hb, bv64_ofNat_toNat_lt (by omega)]

theorem u32_beq_eq_bv64_beq {a b : BitVec 64} (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    (UInt32.ofNat a.toNat == UInt32.ofNat b.toNat) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : a.toNat ≠ b.toNat := fun he => h (BitVec.eq_of_toNat_eq he)
    have hu : UInt32.ofNat a.toNat ≠ UInt32.ofNat b.toNat := fun he => by
      have ht := congrArg UInt32.toNat he
      rw [u32_ofNat_toNat_lt ha, u32_ofNat_toNat_lt hb] at ht
      exact hne ht
    rw [beq_eq_false_iff_ne.mpr hu, beq_eq_false_iff_ne.mpr h]

theorem u32_beq_eq_bv64_decide {a b : BitVec 64} (ha : a.toNat < 2 ^ 32)
    (hb : b.toNat < 2 ^ 32) :
    (UInt32.ofNat a.toNat == UInt32.ofNat b.toNat) = decide (a = b) := by
  rw [u32_beq_eq_bv64_beq ha hb]
  by_cases h : a = b <;> simp [h]

theorem u32_beq_zero_eq_bv64_decide {a : BitVec 64} (ha : a.toNat < 2 ^ 32) :
    (UInt32.ofNat a.toNat == 0) = decide (a = 0) :=
  u32_beq_eq_bv64_decide (b := 0) ha (by decide)

theorem u32_beq_one_eq_bv64_decide {a : BitVec 64} (ha : a.toNat < 2 ^ 32) :
    (UInt32.ofNat a.toNat == 1) = decide (a = 1) :=
  u32_beq_eq_bv64_decide (b := 1) ha (by decide)

theorem bv64_pack_or_shl {hi lo k : Nat} (hlo : lo < 2 ^ k) (hfit : hi * 2 ^ k + lo < 2 ^ 64) :
    ((BitVec.ofNat 64 hi <<< k) ||| BitVec.ofNat 64 lo) = BitVec.ofNat 64 (hi * 2 ^ k + lo) := by
  have hhi : hi < 2 ^ 64 := by
    have : hi ≤ hi * 2 ^ k := Nat.le_mul_of_pos_right hi (Nat.two_pow_pos k)
    omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  simp only [BitVec.getLsbD_ofNat, hi64, decide_true, Bool.true_and]
  rw [Nat.add_comm, Nat.mul_comm hi (2 ^ k)]
  have h2k : 0 < 2 ^ k := Nat.two_pow_pos k
  have h2i : 0 < 2 ^ i := Nat.two_pow_pos i
  have htb : ∀ x j, x.testBit j = decide ((x / 2 ^ j) % 2 = 1) := fun x j => by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    rcases (by omega : (x / 2 ^ j) % 2 = 0 ∨ (x / 2 ^ j) % 2 = 1) with h0 | h1
    · simp [h0]
    · simp [h1]
  by_cases hik : i < k
  · have hk_eq : k = i + (1 + (k - i - 1)) := by omega
    have hpow : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
      conv => lhs; rw [hk_eq]
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
    have hmul : 2 ^ k * hi = (2 * (2 ^ (k - i - 1) * hi)) * 2 ^ i := by rw [hpow]; ac_rfl
    simp only [hik, decide_true, Bool.not_true, Bool.false_and, Bool.false_or,
      htb (lo + 2 ^ k * hi) i, htb lo i]
    rw [hmul, Nat.add_mul_div_right _ _ h2i, Nat.add_mul_mod_self_left]
  · have hsi : k ≤ i := by omega
    have hdiv0 : lo / 2 ^ i = 0 :=
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) hsi))
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le hsi]
    have hdiv1 : (lo + 2 ^ k * hi) / 2 ^ i = hi / 2 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ k) hi,
          Nat.add_mul_div_right _ _ h2k, Nat.div_eq_of_lt hlo, Nat.zero_add]
    have hloF : lo.testBit i = false := by rw [htb, hdiv0]; rfl
    simp only [hik, decide_false, Bool.not_false, show i - k < 64 by omega, decide_true,
      Bool.true_and, hloF, Bool.or_false, htb (lo + 2 ^ k * hi) i, htb hi (i - k), hdiv1]

theorem bv64_even_or_one {n : Nat} (h : 2 * n + 1 < 2 ^ 64) :
    (BitVec.ofNat 64 (2 * n) ||| 1#64) = BitVec.ofNat 64 (2 * n + 1) := by
  simpa [Nat.mul_comm] using
    (bv64_pack_or_shl (hi := n) (lo := 1) (k := 1) (by decide) (by omega) |>.symm ▸
      congrArg (· ||| 1#64) (bv64_shl_nat (n := n) (s := 1) (by omega))).symm

theorem bv64_ofNat_add {x y : Nat} (hxy : x + y < 2 ^ 64) :
    BitVec.ofNat 64 x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x + y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv64_ofNat_toNat_lt (by omega), bv64_ofNat_toNat_lt (by omega),
      Nat.mod_eq_of_lt hxy, bv64_ofNat_toNat_lt hxy]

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
  simp [BitVec.ult, bv64_ofNat_toNat_lt hx, bv64_ofNat_toNat_lt hy]

theorem bv64_ult_lit {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ult (OfNat.ofNat y) = decide (x < y) :=
  bv64_ult_ofNat hx hy

theorem bv64_ule_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ule (BitVec.ofNat 64 y) = decide (x ≤ y) := by
  simp [BitVec.ule, bv64_ofNat_toNat_lt hx, bv64_ofNat_toNat_lt hy]

theorem bv64_ule_lit {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ule (OfNat.ofNat y) = decide (x ≤ y) :=
  bv64_ule_ofNat hx hy

theorem bv64_lit_ule {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (OfNat.ofNat x : BitVec 64).ule (BitVec.ofNat 64 y) = decide (x ≤ y) :=
  bv64_ule_ofNat hx hy

theorem bv64_word_toNat {w : Nat} (hw : w < 2 ^ 32) :
    (BitVec.ofNat 64 w).toNat = w :=
  bv64_ofNat_toNat_lt (Nat.lt_trans hw (by decide))

theorem bv64_word_eq_word {w1 w2 : Nat} (h1 : w1 < 2 ^ 32) (h2 : w2 < 2 ^ 32)
    (h : BitVec.ofNat 64 w1 = BitVec.ofNat 64 w2) : w1 = w2 := by
  have ht := congrArg BitVec.toNat h
  rwa [bv64_word_toNat h1, bv64_word_toNat h2] at ht

theorem bv64_word_eq_nat {w v : Nat} (hw : w < 2 ^ 32) (hv : v < 2 ^ 64)
    (h : BitVec.ofNat 64 w = BitVec.ofNat 64 v) : w = v := by
  have ht := congrArg BitVec.toNat h
  rwa [bv64_word_toNat hw, bv64_ofNat_toNat_lt hv] at ht

theorem bv64_word_eq_lit {w v : Nat} (hw : w < 2 ^ 32) (hv : v < 2 ^ 64)
    (h : BitVec.ofNat 64 w = OfNat.ofNat v) : w = v :=
  bv64_word_eq_nat hw hv h

theorem bv64_word_ne_lit {w v : Nat} (hw : w < 2 ^ 32) (hv : v < 2 ^ 64)
    (h : BitVec.ofNat 64 w ≠ OfNat.ofNat v) : w ≠ v := fun he => by
  subst he
  exact h (BitVec.eq_of_toNat_eq (by rw [bv64_word_toNat hw]; exact (Nat.mod_eq_of_lt hv).symm))

theorem bv64_cuge_done {i : Nat} {n : BitVec 64} (hi : i ≤ n.toNat)
    (h : n.ule (BitVec.ofNat 64 i) = true) : i = n.toNat := by
  rw [BitVec.ule, bv64_ofNat_toNat_lt (Nat.lt_of_le_of_lt hi n.isLt)] at h
  exact Nat.le_antisymm hi (of_decide_eq_true h)

theorem bv64_cuge_more {i : Nat} {n : BitVec 64} (hi : i ≤ n.toNat)
    (h : n.ule (BitVec.ofNat 64 i) = false) : i < n.toNat := by
  rw [BitVec.ule, bv64_ofNat_toNat_lt (Nat.lt_of_le_of_lt hi n.isLt)] at h
  exact Nat.lt_of_not_ge (of_decide_eq_false h)

theorem bv64_loop_step {i : Nat} {n : BitVec 64} (hi : i < n.toNat) :
    i + 1 ≤ n.toNat ∧ n.toNat - (i + 1) < n.toNat - i ∧
    BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) ∧
    (BitVec.ofNat 64 i + 1).toNat = i + 1 := by
  have hn := n.isLt
  have h1 : (BitVec.ofNat 64 i + 1).toNat = i + 1 := by
    rw [bv64_add1 _ (by rw [bv64_ofNat_toNat_lt (by omega)]; omega),
        bv64_ofNat_toNat_lt (by omega)]
  refine ⟨by omega, by omega, BitVec.eq_of_toNat_eq ?_, h1⟩
  rw [h1, bv64_ofNat_toNat_lt (by omega)]

theorem extend_lt_succ {P : Nat → Prop} {i : Nat}
    (hPrev : ∀ k < i, P k) (hCur : P i) : ∀ k < i + 1, P k := fun k hk =>
  match Nat.lt_succ_iff_lt_or_eq.mp hk with
  | Or.inl h => hPrev k h
  | Or.inr rfl => hCur

theorem extend_range_from1 {P : Nat → Prop} {i : Nat}
    (hPrev : ∀ k, 1 ≤ k → k < i → P k) (hCur : P i) :
    ∀ k, 1 ≤ k → k < i + 1 → P k := fun k h1 hk =>
  match Nat.lt_succ_iff_lt_or_eq.mp hk with
  | Or.inl h => hPrev k h1 h
  | Or.inr rfl => hCur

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

/-! ## 2. `BytesWord`-Backed Byte & `u32` Load, Store, Slice & Separation-Focus Helpers -/

theorem take1_drop_eq (bs : List UInt8) {off : Nat} (h : off < bs.length) :
    (bs.drop off).take 1 = [bs[off]] := by
  rw [List.drop_eq_getElem_cons h, List.take_succ_cons, List.take_zero]

theorem take4_drop_eq (bs : List UInt8) {off : Nat} (h : off + 4 ≤ bs.length) :
    (bs.drop off).take 4 = [bs[off], bs[off + 1], bs[off + 2], bs[off + 3]] := by
  rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
    List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
    List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
    List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]

/-- Load `n` little-endian bytes (`n ≤ 8`) at `buf + off` from `(Eq (bs.At buf) ⋆ R) m`. -/
theorem loadInt_slice_at {buf : BitVec 64} {bs : List UInt8} {off n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hNoWrap : buf.toNat + bs.length < 2 ^ 64)
    (hIn : off + n ≤ bs.length) (hn : n ≤ 8)
    (hm : (Eq (bs.At buf) ⋆ R) m) :
    m.loadInt (buf + BitVec.ofNat 64 off) n = some (Int.ofBytes ((bs.drop off).take n)) := by
  have hMidLen : ((bs.drop off).take n).length = n :=
    List.length_take_of_le (by simp only [List.length_drop]; omega)
  have hm' : (Eq (((bs.drop off).take n).At (buf + BitVec.ofNat 64 off)) ⋆
      ((bytes buf (bs.take off) ⋆
        bytes (buf + BitVec.ofNat 64 (off + n)) (bs.drop (off + n))) ⋆ R)) m := by
    change (bytes buf bs ⋆ R) m at hm
    rw [FC.bytes_slice buf bs off n hIn (by omega), sep_assoc] at hm
    exact hm
  exact Mem.loadInt_sep _ (buf + BitVec.ofNat 64 off) n _ m hm' hMidLen
    (Nat.le_trans hn (by decide))

theorem loadVal_rd8_at {buf pos : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hNoWrap : buf.toNat + bs.length < 2 ^ 64)
    (hIn : pos.toNat < bs.length)
    (hm : (Eq (bs.At buf) ⋆ R) m) :
    loadVal m (.bits 8) (buf + pos) = some (bs.getD pos.toNat 0).toBitVec := by
  have h1 := loadu8_At (i := pos.toNat) hIn (by omega) hm
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h1
  rw [h1, FC.Index64.list_getD_eq_getElem bs 0 hIn]
  congr 1; apply BitVec.eq_of_toNat_eq
  have := bs[pos.toNat].toNat_lt
  simp only [BitVec.toNat_ofNat, UInt8.toNat_toBitVec]; omega

/-- Reading a 32-bit little-endian word at `base + BitVec.ofNat 64 off` as packed `getD` bytes. -/
theorem loadVal_u32_getD_at {base : BitVec 64} {bs : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off + 4 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (Eq (bs.At base) ⋆ R) m) :
    loadVal m i32 (base + BitVec.ofNat 64 off) =
      some (BitVec.ofNat 32 (bs.getD off 0).toNat |||
        (BitVec.ofNat 32 (bs.getD (off + 1) 0).toNat <<< 8) |||
        (BitVec.ofNat 32 (bs.getD (off + 2) 0).toNat <<< 16) |||
        (BitVec.ofNat 32 (bs.getD (off + 3) 0).toNat <<< 24)) := by
  rw [loadVal_bytes_u32 hoff hlen hm,
      FC.Index64.list_getD_eq_getElem bs 0 (by omega),
      FC.Index64.list_getD_eq_getElem bs 0 (by omega),
      FC.Index64.list_getD_eq_getElem bs 0 (by omega),
      FC.Index64.list_getD_eq_getElem bs 0 (by omega)]

/-- Reading a 32-bit little-endian word at `buf + (idx <<< 2#64)` from `(Eq (bs.At buf) ⋆ R) m`. -/
theorem loadVal_u32_shl2_at {buf idx : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hNoWrap : buf.toNat + bs.length < 2 ^ 64)
    (hIn : 4 * idx.toNat + 4 ≤ bs.length)
    (hm : (Eq (bs.At buf) ⋆ R) m) :
    loadVal m (.bits 32) (buf + (idx <<< 2#64)) =
      some (BitVec.ofInt 32 (Int.ofBytes ((bs.drop (4 * idx.toNat)).take 4))) := by
  rw [bv64_shl2_bv_eq (by omega), loadVal_bytes_u32 hIn (by omega) hm,
      take4_drop_eq bs hIn, bv32_ofInt_ofBytes]

/-- 1-byte store into `(Eq (bs.At base) ⋆ R) m` at `base + BitVec.ofNat 64 i`, backed by
`FC.bytes_slice` / `FC.bytes_slice_replace` + `FC.Index64.list_take_cons_drop_eq_set`. -/
theorem store_u8_At {base : BitVec 64} {bs : List UInt8} {i : Nat} (v : BitVec 8)
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (Eq (bs.At base) ⋆ R) m) :
    storeOk m i8 (base + BitVec.ofNat 64 i) ∧
    (Eq ((bs.set i (UInt8.ofBitVec v)).At base) ⋆ R)
      (storeMem m i8 (base + BitVec.ofNat 64 i) v) := by
  have hm1 : (Eq ((Int.toBytes 1 (bs[i].toNat : Int)).At (base + BitVec.ofNat 64 i)) ⋆
      ((bytes base (bs.take i) ⋆ bytes (base + BitVec.ofNat 64 (i + 1)) (bs.drop (i + 1))) ⋆ R))
      m := by
    change (bytes base bs ⋆ R) m at hm
    rw [FC.bytes_slice base bs i 1 (by omega) hlen, take1_drop_eq bs hi, ← toBytes_u8 bs[i],
        sep_assoc] at hm
    exact hm
  obtain ⟨hok, hst⟩ := store_toBytes_bits (n := 8) v (by decide) (by decide) hm1
  refine ⟨hok, ?_⟩
  change (Eq ((Int.toBytes 1 (v.toNat : Int)).At (base + BitVec.ofNat 64 i)) ⋆ _) _ at hst
  have hvb : Int.toBytes 1 (v.toNat : Int) = [UInt8.ofBitVec v] := by
    simpa [UInt8.toNat_ofBitVec] using toBytes_u8 (UInt8.ofBitVec v)
  rw [hvb] at hst
  change (bytes base (bs.set i (UInt8.ofBitVec v)) ⋆ R) _
  rw [← FC.Index64.list_take_cons_drop_eq_set bs i (UInt8.ofBitVec v) hi,
      FC.bytes_slice_replace base bs [UInt8.ofBitVec v] i 1 (by omega) rfl hlen, sep_assoc]
  exact hst

/-- Slice a contiguous sub-buffer `(bs.drop off).take len` out of `(bytes base bs ⋆ R) m`. -/
theorem bytes_slice_at {base : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes base bs ⋆ R) m) (h64 : bs.length ≤ 2 ^ 64) {off len : Nat}
    (hle : off + len ≤ bs.length) :
    ∃ R' : Mem 64 → Prop,
      (bytes (base + BitVec.ofNat 64 off) ((bs.drop off).take len) ⋆ R') m := by
  rw [FC.bytes_slice base bs off len hle h64, sep_assoc] at hm
  exact ⟨_, hm⟩

theorem sep_rot2 {A B R : Mem 64 → Prop} {m : Mem 64} (hm : (A ⋆ B ⋆ R) m) :
    (B ⋆ (A ⋆ R)) m := by
  rw [sep_comm A B, sep_assoc] at hm; exact hm

theorem sep_rot3_1 {A B C R : Mem 64 → Prop} {m : Mem 64} (hm : (A ⋆ B ⋆ C ⋆ R) m) :
    (A ⋆ (B ⋆ C ⋆ R)) m := by
  rw [sep_assoc, sep_assoc, ← sep_assoc B C R] at hm; exact hm

theorem sep_rot3_2 {A B C R : Mem 64 → Prop} {m : Mem 64} (hm : (A ⋆ B ⋆ C ⋆ R) m) :
    (B ⋆ (A ⋆ C ⋆ R)) m := by
  rw [sep_comm A B, sep_assoc B A C, sep_assoc] at hm; exact hm

theorem sep_rot3_3 {A B C R : Mem 64 → Prop} {m : Mem 64} (hm : (A ⋆ B ⋆ C ⋆ R) m) :
    (C ⋆ (A ⋆ B ⋆ R)) m := by
  rw [sep_comm (A ⋆ B) C, sep_assoc] at hm; exact hm

/-! ## 3. Zero-Congruence QBE WP Stepper (`qbe_dsimp`, `qbe_bool_hyp`) & `Rd32Bound` Cursor -/

theorem wp_let_eq {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {op : Op Val ts} {k : Tup Val ts → Expr Val Cont rs} {m : Mem 64} :
    wp Γ Q X (.let_ op k) m = op.wp (fun r => wp Γ Q X (k r) m) := rfl

theorem wp_jnz_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} {m : Mem 64} :
    wp Γ Q X (.jnz c t e) m =
      ((c.val = true → wp Γ Q X t m) ∧ (c.val = false → wp Γ Q X e m)) := rfl

theorem wp_jump_eq {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {j : Cont ts} {args : Tup (Arg Val) ts} {m : Mem 64} :
    wp Γ Q X (.jump j args) m = j (vals args) m := rfl

theorem wp_ret_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vs : Tup (Arg Val) rs} {m : Mem 64} :
    wp Γ Q X (.ret vs) m = Q (vals vs) m := rfl

theorem bv64_shl_imm1 (x : BitVec 64) : x <<< ((1 : BitVec 64).toNat % 64) = x <<< (1 : Nat) := rfl
theorem bv64_shl_imm2 (x : BitVec 64) : x <<< ((2 : BitVec 64).toNat % 64) = x <<< (2 : Nat) := rfl
theorem bv64_shl_imm3 (x : BitVec 64) : x <<< ((3 : BitVec 64).toNat % 64) = x <<< (3 : Nat) := rfl
theorem bv64_shl_imm15 (x : BitVec 64) :
    x <<< ((15 : BitVec 64).toNat % 64) = x <<< (15 : Nat) := rfl
theorem bv64_shl_imm16 (x : BitVec 64) :
    x <<< ((16 : BitVec 64).toNat % 64) = x <<< (16 : Nat) := rfl
theorem bv64_shl_imm17 (x : BitVec 64) :
    x <<< ((17 : BitVec 64).toNat % 64) = x <<< (17 : Nat) := rfl
theorem bv64_shl_imm32 (x : BitVec 64) :
    x <<< ((32 : BitVec 64).toNat % 64) = x <<< (32 : Nat) := rfl
theorem bv64_shl_imm33 (x : BitVec 64) :
    x <<< ((33 : BitVec 64).toNat % 64) = x <<< (33 : Nat) := rfl
theorem bv64_shl_imm48 (x : BitVec 64) :
    x <<< ((48 : BitVec 64).toNat % 64) = x <<< (48 : Nat) := rfl
theorem bv64_shr_imm1 (x : BitVec 64) : x >>> ((1 : BitVec 64).toNat % 64) = x >>> (1 : Nat) := rfl
theorem bv64_shr_imm2 (x : BitVec 64) : x >>> ((2 : BitVec 64).toNat % 64) = x >>> (2 : Nat) := rfl
theorem bv64_shr_imm15 (x : BitVec 64) :
    x >>> ((15 : BitVec 64).toNat % 64) = x >>> (15 : Nat) := rfl
theorem bv64_shr_imm16 (x : BitVec 64) :
    x >>> ((16 : BitVec 64).toNat % 64) = x >>> (16 : Nat) := rfl
theorem bv64_shr_imm17 (x : BitVec 64) :
    x >>> ((17 : BitVec 64).toNat % 64) = x >>> (17 : Nat) := rfl
theorem bv64_shr_imm32 (x : BitVec 64) :
    x >>> ((32 : BitVec 64).toNat % 64) = x >>> (32 : Nat) := rfl
theorem bv64_shr_imm33 (x : BitVec 64) :
    x >>> ((33 : BitVec 64).toNat % 64) = x >>> (33 : Nat) := rfl
theorem bv64_shr_imm48 (x : BitVec 64) :
    x >>> ((48 : BitVec 64).toNat % 64) = x >>> (48 : Nat) := rfl
theorem bv32_shr_imm1 (x : BitVec 32) : x >>> ((1 : BitVec 32).toNat % 32) = x >>> (1 : Nat) := rfl

theorem wp_load_val {Γ : Env} {ty : Ty} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ptr : Arg Val i64} {k : Val ty → Expr Val Cont rs} {m : Mem 64} {v : Val ty}
    (hld : loadVal m ty ptr.val = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load ty ptr k) m :=
  ⟨v, hld, hk⟩

theorem wp_store_val {Γ : Env} {ty : Ty} {rs : List Ty} {Q : Post rs} {X : XPost}
    {val : Arg Val ty} {ptr : Arg Val i64} {k : Expr Val Cont rs} {m : Mem 64}
    (hok : storeOk m ty ptr.val) (hk : wp Γ Q X k (storeMem m ty ptr.val val.val)) :
    wp Γ Q X (.store val ptr k) m :=
  ⟨hok, hk⟩

/-- Unfold straight-line QBE `.let_`, `.jnz`, `.jump`, and `.ret` purely by definitional reduction
(`0` congruence proof objects over the tail continuation!), stopping at `.call`, `.load`, `.store`,
and `.group`. -/
syntax "qbe_dsimp" : tactic

/-- Normalize a single QBE `.bool` branch hypothesis `h` (`cond = true` or `cond = false`) into
pure `Prop` conjunctions, disjunctions, equalities, and `<`/`≤` bounds without touching the goal. -/
syntax "qbe_bool_hyp" ident : tactic

theorem wp_call_env {env : Env} {f : Sym} {as rs : List Ty} {Q : Post [i64]} {X : XPost}
    {args : Tup (Arg Val) as} {k : Tup Val rs → Expr Val Cont [i64]} {m : Mem 64}
    (h : env f as rs (vals args) m (fun r m' => wp env Q X (k r) m') X) :
    wp env Q X (.call f args k) m :=
  ⟨_, X, h, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

theorem stepCall {Γ : Env} {as bs rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {f : Sym} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} (P : Post bs)
    (hcall : Γ f as bs (vals args) m P X) (hk : ∀ r m', P r m' → wp Γ Q X (k r) m') :
    wp Γ Q X (.call f (as := as) (bs := bs) args k) m :=
  ⟨P, X, hcall, hk, fun _ _ _ _ hx => hx⟩

theorem wp_jnz_ret0 {Γ : Env} {c : Arg Val .bool} {t : Expr Val Cont [i64]}
    {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (ht : c.val = true → wp Γ Q X t m) (hf : c.val = false → Q (0#64, ()) m) :
    wp Γ Q X (.jnz c t (.ret (.imm 0#64, ()))) m :=
  ⟨ht, hf⟩

/-- Unified bound-cursor capability for any 2-arg `[i64, i64] → [i64]` little-endian `u32` reader
function `fn` in `Γ` returning `BitVec.ofNat 64 (rdW bs n)` whenever `4 * n + 4 ≤ bs.length`.
Captures `(Γ, fn, buf, bs, m)` + framing/bounds hypotheses once per theorem! -/
structure Rd32Bound (Γ : Env) (fn : Sym) (rdW : List UInt8 → Nat → Nat)
    (buf : BitVec 64) (bs : List UInt8) (m : Mem 64) : Prop where
  run : ∀ {idx : Arg Val i64} {n : Nat}, idx.val.toNat = n → 4 * n + 4 ≤ bs.length →
    ∀ {rs : List Ty} {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs},
      wp Γ Q X (k (BitVec.ofNat 64 (rdW bs n), ())) m →
      wp Γ Q X (.call fn (as := [i64, i64]) (bs := [i64]) (.var buf, idx, ()) k) m

theorem Rd32Bound.step {Γ : Env} {fn : Sym} {rdW : List UInt8 → Nat → Nat}
    {buf : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (hRd : Rd32Bound Γ fn rdW buf bs m)
    {idx : Arg Val i64} {n : Nat} (hIdx : idx.val.toNat = n) (hBnd : 4 * n + 4 ≤ bs.length)
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (rdW bs n), ())) m) :
    wp Γ Q X (.call fn (as := [i64, i64]) (bs := [i64]) (.var buf, idx, ()) k) m :=
  hRd.run hIdx hBnd hk

theorem Rd32Bound.varEq {Γ : Env} {fn : Sym} {rdW : List UInt8 → Nat → Nat}
    {buf : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (hRd : Rd32Bound Γ fn rdW buf bs m)
    {idx : Arg Val i64} {n : Nat} (hIdx : idx.val.toNat = n) (hBnd : 4 * n + 4 ≤ bs.length)
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ v : BitVec 64, v = BitVec.ofNat 64 (rdW bs n) → wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.call fn (as := [i64, i64]) (bs := [i64]) (.var buf, idx, ()) k) m :=
  hRd.run hIdx hBnd (hk _ rfl)

theorem Rd32Bound.imm {Γ : Env} {fn : Sym} {rdW : List UInt8 → Nat → Nat}
    {buf : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (hRd : Rd32Bound Γ fn rdW buf bs m)
    (n : Nat) (hn : n < 2 ^ 64 := by decide) (hBnd : 4 * n + 4 ≤ bs.length)
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (rdW bs n), ())) m) :
    wp Γ Q X (.call fn (as := [i64, i64]) (bs := [i64])
      (.var buf, .imm (OfNat.ofNat n), ()) k) m :=
  hRd.run (idx := .imm (OfNat.ofNat n)) (bv64_ofNat_toNat_lt hn) hBnd hk

theorem Rd32Bound.pair {Γ : Env} {fn : Sym} {rdW : List UInt8 → Nat → Nat}
    {buf baseExpr : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (hRd : Rd32Bound Γ fn rdW buf bs m) (hL64 : bs.length ≤ 2 ^ 64)
    {base : Nat} (hBase : baseExpr.toNat = base) (hBnd : 4 * (base + 2) ≤ bs.length)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (rdW bs base), ())
                      (BitVec.ofNat 64 (rdW bs (base + 1)), ())) m) :
    wp Γ Q X
      (.call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .var baseExpr, ()) fun r0 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .var (baseExpr + 1), ()) fun r1 =>
       k r0 r1) m := by
  have h1 : (baseExpr + 1).toNat = base + 1 := by
    rw [bv64_add1 baseExpr (by omega), hBase]
  exact hRd.run (idx := .var baseExpr) hBase (by omega)
    (hRd.run (idx := .var (baseExpr + 1)) h1 (by omega) hk)

theorem Rd32Bound.triple {Γ : Env} {fn : Sym} {rdW : List UInt8 → Nat → Nat}
    {buf baseExpr : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (hRd : Rd32Bound Γ fn rdW buf bs m) (hL64 : bs.length ≤ 2 ^ 64)
    {base : Nat} (hBase : baseExpr.toNat = base) (hBnd : 4 * (base + 3) ≤ bs.length)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (rdW bs base), ())
                      (BitVec.ofNat 64 (rdW bs (base + 1)), ())
                      (BitVec.ofNat 64 (rdW bs (base + 2)), ())) m) :
    wp Γ Q X
      (.call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .var baseExpr, ()) fun r0 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .var (baseExpr + 1), ()) fun r1 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .var (baseExpr + 2), ()) fun r2 =>
       k r0 r1 r2) m := by
  have h2 : (baseExpr + 2).toNat = base + 2 := by
    rw [bv64_add2 baseExpr (by omega), hBase]
  exact hRd.pair hL64 hBase (by omega) (hRd.run (idx := .var (baseExpr + 2)) h2 (by omega) hk)

theorem Rd32Bound.quad {Γ : Env} {fn : Sym} {rdW : List UInt8 → Nat → Nat}
    {buf baseExpr : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (hRd : Rd32Bound Γ fn rdW buf bs m) (hL64 : bs.length ≤ 2 ^ 64)
    {base : Nat} (hBase : baseExpr.toNat = base) (hBnd : 4 * (base + 4) ≤ bs.length)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (rdW bs base), ())
                      (BitVec.ofNat 64 (rdW bs (base + 1)), ())
                      (BitVec.ofNat 64 (rdW bs (base + 2)), ())
                      (BitVec.ofNat 64 (rdW bs (base + 3)), ())) m) :
    wp Γ Q X
      (.call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .var baseExpr, ()) fun r0 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .var (baseExpr + 1), ()) fun r1 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .var (baseExpr + 2), ()) fun r2 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .var (baseExpr + 3), ()) fun r3 =>
       k r0 r1 r2 r3) m := by
  have h3 : (baseExpr + 3).toNat = base + 3 := by
    rw [bv64_add3 baseExpr (by omega), hBase]
  exact hRd.triple hL64 hBase (by omega) (hRd.run (idx := .var (baseExpr + 3)) h3 (by omega) hk)

theorem Rd32Bound.quint {Γ : Env} {fn : Sym} {rdW : List UInt8 → Nat → Nat}
    {buf baseExpr : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (hRd : Rd32Bound Γ fn rdW buf bs m) (hL64 : bs.length ≤ 2 ^ 64)
    {base : Nat} (hBase : baseExpr.toNat = base) (hBnd : 4 * (base + 5) ≤ bs.length)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] →
      Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (rdW bs base), ())
                      (BitVec.ofNat 64 (rdW bs (base + 1)), ())
                      (BitVec.ofNat 64 (rdW bs (base + 2)), ())
                      (BitVec.ofNat 64 (rdW bs (base + 3)), ())
                      (BitVec.ofNat 64 (rdW bs (base + 4)), ())) m) :
    wp Γ Q X
      (.call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .var baseExpr, ()) fun r0 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .var (baseExpr + 1), ()) fun r1 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .var (baseExpr + 2), ()) fun r2 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .var (baseExpr + 3), ()) fun r3 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .var (baseExpr + 4), ()) fun r4 =>
       k r0 r1 r2 r3 r4) m := by
  have h4 : (baseExpr + 4).toNat = base + 4 := by
    rw [bv64_add4 baseExpr (by omega), hBase]
  exact hRd.quad hL64 hBase (by omega) (hRd.run (idx := .var (baseExpr + 4)) h4 (by omega) hk)

theorem Rd32Bound.sextet {Γ : Env} {fn : Sym} {rdW : List UInt8 → Nat → Nat}
    {buf baseExpr : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (hRd : Rd32Bound Γ fn rdW buf bs m) (hL64 : bs.length ≤ 2 ^ 64)
    {base : Nat} (hBase : baseExpr.toNat = base) (hBnd : 4 * (base + 6) ≤ bs.length)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] →
      Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (rdW bs base), ())
                      (BitVec.ofNat 64 (rdW bs (base + 1)), ())
                      (BitVec.ofNat 64 (rdW bs (base + 2)), ())
                      (BitVec.ofNat 64 (rdW bs (base + 3)), ())
                      (BitVec.ofNat 64 (rdW bs (base + 4)), ())
                      (BitVec.ofNat 64 (rdW bs (base + 5)), ())) m) :
    wp Γ Q X
      (.call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .var baseExpr, ()) fun r0 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .var (baseExpr + 1), ()) fun r1 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .var (baseExpr + 2), ()) fun r2 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .var (baseExpr + 3), ()) fun r3 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .var (baseExpr + 4), ()) fun r4 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .var (baseExpr + 5), ()) fun r5 =>
       k r0 r1 r2 r3 r4 r5) m := by
  have h5 : (baseExpr + 5).toNat = base + 5 := by
    rw [bv64_add5 baseExpr (by omega), hBase]
  exact hRd.quint hL64 hBase (by omega) (hRd.run (idx := .var (baseExpr + 5)) h5 (by omega) hk)

theorem Rd32Bound.hdr4_from2 {Γ : Env} {fn : Sym} {rdW : List UInt8 → Nat → Nat}
    {buf : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (hRd : Rd32Bound Γ fn rdW buf bs m) (h24 : 24 ≤ bs.length)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (rdW bs 2), ())
                      (BitVec.ofNat 64 (rdW bs 3), ())
                      (BitVec.ofNat 64 (rdW bs 4), ())
                      (BitVec.ofNat 64 (rdW bs 5), ())) m) :
    wp Γ Q X
      (.call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .imm 2, ()) fun r2 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .imm 3, ()) fun r3 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .imm 4, ()) fun r4 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .imm 5, ()) fun r5 =>
       k r2 r3 r4 r5) m :=
  hRd.imm 2 (by decide) (by omega) <|
    hRd.imm 3 (by decide) (by omega) <|
      hRd.imm 4 (by decide) (by omega) <|
        hRd.imm 5 (by decide) (by omega) hk

theorem Rd32Bound.hdr6 {Γ : Env} {fn : Sym} {rdW : List UInt8 → Nat → Nat}
    {buf : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (hRd : Rd32Bound Γ fn rdW buf bs m) (h24 : 24 ≤ bs.length)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] →
      Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (rdW bs 0), ())
                      (BitVec.ofNat 64 (rdW bs 1), ())
                      (BitVec.ofNat 64 (rdW bs 2), ())
                      (BitVec.ofNat 64 (rdW bs 3), ())
                      (BitVec.ofNat 64 (rdW bs 4), ())
                      (BitVec.ofNat 64 (rdW bs 5), ())) m) :
    wp Γ Q X
      (.call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .imm 0, ()) fun r0 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .imm 1, ()) fun r1 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .imm 2, ()) fun r2 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .imm 3, ()) fun r3 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .imm 4, ()) fun r4 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .imm 5, ()) fun r5 =>
       k r0 r1 r2 r3 r4 r5) m :=
  hRd.imm 0 (by decide) (by omega) <|
    hRd.imm 1 (by decide) (by omega) <|
      hRd.hdr4_from2 h24 hk

theorem Rd32Bound.hdr6_from2 {Γ : Env} {fn : Sym} {rdW : List UInt8 → Nat → Nat}
    {buf : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (hRd : Rd32Bound Γ fn rdW buf bs m) (h32 : 32 ≤ bs.length)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] →
      Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (rdW bs 2), ())
                      (BitVec.ofNat 64 (rdW bs 3), ())
                      (BitVec.ofNat 64 (rdW bs 4), ())
                      (BitVec.ofNat 64 (rdW bs 5), ())
                      (BitVec.ofNat 64 (rdW bs 6), ())
                      (BitVec.ofNat 64 (rdW bs 7), ())) m) :
    wp Γ Q X
      (.call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .imm 2, ()) fun r2 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .imm 3, ()) fun r3 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .imm 4, ()) fun r4 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .imm 5, ()) fun r5 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .imm 6, ()) fun r6 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .imm 7, ()) fun r7 =>
       k r2 r3 r4 r5 r6 r7) m :=
  hRd.hdr4_from2 (by omega) <|
    hRd.imm 6 (by decide) (by omega) <|
      hRd.imm 7 (by decide) (by omega) hk

theorem Rd32Bound.hdr8 {Γ : Env} {fn : Sym} {rdW : List UInt8 → Nat → Nat}
    {buf : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (hRd : Rd32Bound Γ fn rdW buf bs m) (h32 : 32 ≤ bs.length)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] →
      Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (rdW bs 0), ())
                      (BitVec.ofNat 64 (rdW bs 1), ())
                      (BitVec.ofNat 64 (rdW bs 2), ())
                      (BitVec.ofNat 64 (rdW bs 3), ())
                      (BitVec.ofNat 64 (rdW bs 4), ())
                      (BitVec.ofNat 64 (rdW bs 5), ())
                      (BitVec.ofNat 64 (rdW bs 6), ())
                      (BitVec.ofNat 64 (rdW bs 7), ())) m) :
    wp Γ Q X
      (.call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .imm 0, ()) fun r0 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .imm 1, ()) fun r1 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .imm 2, ()) fun r2 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .imm 3, ()) fun r3 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .imm 4, ()) fun r4 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .imm 5, ()) fun r5 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .imm 6, ()) fun r6 =>
       .call fn (as := [i64, i64]) (bs := [i64]) (.var buf, .imm 7, ()) fun r7 =>
       k r0 r1 r2 r3 r4 r5 r6 r7) m :=
  hRd.imm 0 (by decide) (by omega) <|
    hRd.imm 1 (by decide) (by omega) <|
      hRd.hdr6_from2 h32 hk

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
entry point providing individual arena bounds `b0, b1, b2 ≤ maxNativeArenaBytes`. -/
theorem qbeCallSpec_ro3_allLe {unit : QbeUnit} {fn : Sym}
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
        b1.length ≤ maxNativeArenaBytes →
        b2.length ≤ maxNativeArenaBytes →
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
    have hLeOf (k : Nat) (hk : k < ins.size) : ins[k].length ≤ maxNativeArenaBytes :=
      Nat.le_trans (mem_le_sum (List.mem_map.mpr ⟨ins[k], Array.getElem_mem_toList hk, rfl⟩))
        hSumLe
    have hb0Le : b0.length ≤ maxNativeArenaBytes := hb0 ▸ hLeOf 0 (by omega)
    have hb1Le : b1.length ≤ maxNativeArenaBytes := hb1 ▸ hLeOf 1 (by omega)
    have hb2Le : b2.length ≤ maxNativeArenaBytes := hb2 ▸ hLeOf 2 (by omega)
    have hLen0 : (BitVec.ofNat 64 b0.length).toNat = b0.length :=
      bv64_ofNat_toNat_lt (by omega)
    have hLen1 : (BitVec.ofNat 64 b1.length).toNat = b1.length :=
      bv64_ofNat_toNat_lt (by omega)
    have hLen2 : (BitVec.ofNat 64 b2.length).toNat = b2.length :=
      bv64_ofNat_toNat_lt (by omega)
    have hm' : (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest) m := by
      dsimp only [arenaMem] at hm; rw [Std.ExtHashMap.sep_emp] at hm
      rwa [← sep_assoc, ← sep_assoc] at hm
    have hMod := modOk_wp_of_mem hmem
    dsimp only [NativeAbi.ofArgs, nativeArgs, evalNativeArg,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hMod ⊢
    exact hMod _ m _ _ (hwp ins p0 p1 p2 b0 b1 b2 inRest m _ hinsLen hb0 hb1 hb2
      hb0Le hb1Le hb2Le hnw0 hnw1 hnw2 hLen0 hLen1 hLen2 hm'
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
        maxNativeArenaBytes) post :=
  qbeCallSpec_ro3_allLe hmem fun ins p0 p1 p2 b0 b1 b2 inRest m Q hins
      hb0 hb1 hb2 hb0Le _ _ =>
    hwp ins p0 p1 p2 b0 b1 b2 inRest m Q hins hb0 hb1 hb2 hb0Le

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
    have hLen0 : (BitVec.ofNat 64 b0.length).toNat = b0.length :=
      bv64_ofNat_toNat_lt (by omega)
    have hLen1 : (BitVec.ofNat 64 b1.length).toNat = b1.length :=
      bv64_ofNat_toNat_lt (by omega)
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

public meta section

private def mkSimpIds (ns : Array Lean.Name) :
    Lean.MacroM (Array (Lean.TSyntax `Lean.Parser.Tactic.simpLemma)) :=
  ns.mapM fun n => let id := Lean.mkCIdent n; `(Lean.Parser.Tactic.simpLemma| $id:ident)

macro_rules
  | `(tactic| qbe_dsimp) => do
    let ls ← mkSimpIds #[
      ``LeanQbe.T.Func.wp, ``wp_let_eq, ``wp_jnz_eq, ``wp_jump_eq, ``wp_ret_eq,
      ``LeanQbe.T.Op.wp, ``LeanQbe.T.OpCode.wp,
      ``LeanQbe.T.OpCode.eq, ``LeanQbe.T.OpCode.ne,
      ``LeanQbe.T.OpCode.ult, ``LeanQbe.T.OpCode.ule,
      ``LeanQbe.T.OpCode.ugt, ``LeanQbe.T.OpCode.uge,
      ``LeanQbe.T.OpCode.slt, ``LeanQbe.T.OpCode.sle,
      ``LeanQbe.T.OpCode.sgt, ``LeanQbe.T.OpCode.sge,
      ``LeanQbe.T.CmpOp.evalBits, ``LeanQbe.T.CmpOp.evalBool,
      ``LeanQbe.T.i8, ``LeanQbe.T.i16, ``LeanQbe.T.i32, ``LeanQbe.T.i64,
      ``LeanQbe.T.op1, ``LeanQbe.T.op2, ``LeanQbe.T.op3,
      ``LeanQbe.T.vals, ``LeanQbe.T.Arg.val, ``LeanQbe.T.Tup.map,
      ``LeanQbe.T.Blocks.get, ``LeanQbe.T.Blocks.get_here, ``LeanQbe.T.Blocks.get_there,
      ``LeanQbe.T.Ty.hasFloat, ``LeanQbe.T.Ty.isFloatTree, ``LeanQbe.T.Ty.mask,
      ``LeanQbe.T.lift1, ``LeanQbe.T.lift2, ``LeanQbe.T.lift3, ``LeanQbe.T.liftCmp,
      ``LeanQbe.T.blendV,
      ``bv64_shl_imm1, ``bv64_shl_imm2, ``bv64_shl_imm3,
      ``bv64_shl_imm15, ``bv64_shl_imm16, ``bv64_shl_imm17,
      ``bv64_shl_imm32, ``bv64_shl_imm33, ``bv64_shl_imm48,
      ``bv64_shr_imm1, ``bv64_shr_imm2,
      ``bv64_shr_imm15, ``bv64_shr_imm16, ``bv64_shr_imm17,
      ``bv64_shr_imm32, ``bv64_shr_imm33, ``bv64_shr_imm48,
      ``bv32_shr_imm1]
    `(tactic| dsimp (config := { failIfUnchanged := false }) only [$ls,*])
  | `(tactic| qbe_bool_hyp $h:ident) => do
    let ls ← mkSimpIds #[
      ``LeanQbe.T.Arg.val_var, ``LeanQbe.T.Arg.val_imm,
      ``LeanQbe.T.lift1, ``LeanQbe.T.lift2, ``LeanQbe.T.liftCmp,
      ``LeanQbe.T.evalBits_eq_beq, ``LeanQbe.T.evalBits_ne_bne,
      ``LeanQbe.T.evalBits_ult_eq, ``LeanQbe.T.evalBits_ule_eq,
      ``LeanQbe.T.evalBits_ugt_eq, ``LeanQbe.T.evalBits_uge_eq,
      ``LeanQbe.T.evalBool_eq_beq, ``LeanQbe.T.evalBool_ne_bne,
      ``Bool.and_eq_true, ``Bool.or_eq_true, ``Bool.and_eq_false_iff, ``Bool.or_eq_false_iff,
      ``Bool.not_eq_true', ``Bool.not_eq_false,
      ``beq_iff_eq, ``bne_iff_ne, ``beq_eq_false_iff_ne, ``bne_eq_false_iff_eq,
      ``BitVec.ult, ``BitVec.ule, ``decide_true_eq, ``decide_false_eq,
      ``bv64_u32_toNat, ``bv64_lshr1_u32_toNat]
    `(tactic| simp (config := { failIfUnchanged := false }) only [$ls,*] at $h:ident)

end

end LeanQbe.T.Examples.Cec.NativeWpProofKit
