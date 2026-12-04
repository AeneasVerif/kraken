module

public import LeanQbe.T.FastInterp.Word
public import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.BitVec
import LeanQbe.T.Logic.Arith

/-!
# Lemmas for `LeanQbe.T.FastInterp.Word`

Proves encoding bounds and injectivity (`enc_lt`, `enc_inj`, `encWordTup_inj`), mask and
sign-extension identities (`and_mask64_toNat`, `sextWord_eq_enc`, `sextWord_64_toInt`),
wide multiplication (`mulHi64_toNat`, `umulHiWord_eq`, `smulHiWord_eq`), shifts/rotates,
bit/byte operations (`bswapWord_eq`, `clzAux_eq`, `ctzAux_eq`, `popcntAux_eq`),
comparisons (`cmpWord_eq`), carries (`addcWord_eq`, `subbWord_eq`), and division (`sdivWord_eq`,
`sremWord_eq`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## Supported Fragment & Encoding -/

theorem Ty.wordSupported_iff {t : Ty} :
    t.wordSupported = true ↔ t = .bool ∨ ∃ n, n ≤ 64 ∧ t = .bits n := by
  cases t with
  | bool => simp [Ty.wordSupported]
  | bits n => simp [Ty.wordSupported]
  | float _ => simp [Ty.wordSupported]
  | pair _ _ => simp [Ty.wordSupported]

theorem Ty.wordWidth_le64 {t : Ty} (ht : t.wordSupported = true) : t.wordWidth ≤ 64 := by
  cases t with
  | bool => decide
  | bits n => simp [Ty.wordSupported, Ty.wordWidth] at ht ⊢; exact ht
  | float _ => simp [Ty.wordSupported] at ht
  | pair _ _ => simp [Ty.wordSupported] at ht

theorem Ty.hasFloat_eq_false_of_wordSupported {t : Ty} (ht : t.wordSupported = true) :
    t.hasFloat = false := by
  cases t with
  | bool => rfl
  | bits _ => rfl
  | float _ => simp [Ty.wordSupported] at ht
  | pair _ _ => simp [Ty.wordSupported] at ht

theorem Ty.wordWidth_eq_size {t : Ty} (ht : t.wordSupported = true) : t.wordWidth = t.size := by
  cases t with
  | bool => rfl
  | bits _ => rfl
  | float _ => simp [Ty.wordSupported] at ht
  | pair _ _ => simp [Ty.wordSupported] at ht

theorem enc_bool (b : Bool) : enc .bool b = if b then 1 else 0 := rfl

theorem enc_bool_toNat (b : Bool) : (enc .bool b).toNat = b.toNat := by
  cases b <;> decide

theorem enc_bits {n : Nat} (x : BitVec n) : enc (.bits n) x = UInt64.ofNat x.toNat := rfl

theorem enc_bits_toNat {n : Nat} (hn : n ≤ 64) (x : BitVec n) :
    (enc (.bits n) x).toNat = x.toNat := by
  rw [enc_bits, UInt64.toNat_ofNat']
  have hpow : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hn
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt hpow)

theorem enc_lt {t : Ty} (ht : t.wordSupported = true) (x : Val t) :
    (enc t x).toNat < 2 ^ t.wordWidth := by
  cases t with
  | bool =>
    rw [enc_bool_toNat]
    cases x <;> decide
  | bits n =>
    simp only [Ty.wordSupported, decide_eq_true_eq] at ht
    rw [enc_bits_toNat ht]
    exact x.isLt
  | float _ => simp [Ty.wordSupported] at ht
  | pair _ _ => simp [Ty.wordSupported] at ht

theorem enc_lt_pow64 {t : Ty} (ht : t.wordSupported = true) (x : Val t) :
    (enc t x).toNat < 2 ^ 64 := by
  have h := enc_lt ht x
  have hw := Ty.wordWidth_le64 ht
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hw)

theorem enc_inj {t : Ty} (ht : t.wordSupported = true) {x y : Val t}
    (h : enc t x = enc t y) : x = y := by
  cases t with
  | bool =>
    have hnat := congrArg UInt64.toNat h
    rw [enc_bool_toNat, enc_bool_toNat] at hnat
    cases x <;> cases y <;> simp_all
  | bits n =>
    simp only [Ty.wordSupported, decide_eq_true_eq] at ht
    have hnat := congrArg UInt64.toNat h
    rw [enc_bits_toNat ht, enc_bits_toNat ht] at hnat
    exact BitVec.eq_of_toNat_eq hnat
  | float _ => simp [Ty.wordSupported] at ht
  | pair _ _ => simp [Ty.wordSupported] at ht

theorem encWordTup_inj : {ts : List Ty} → (hts : ∀ t ∈ ts, t.wordSupported = true) →
    {xs ys : Tup Val ts} → encWordTup xs = encWordTup ys → xs = ys
  | [], _, (), (), _ => rfl
  | t :: ts, hts, (x, xs), (y, ys), h => by
    simp only [encWordTup, Prod.mk.injEq] at h
    have hx := enc_inj (hts t (by simp)) h.1
    have hxs := encWordTup_inj (fun u hu => hts u (by simp [hu])) h.2
    exact Prod.ext hx hxs

/-! ## Mask & Sign-Extension Lemmas -/

theorem mask64_toNat {n : Nat} (hn : n ≤ 64) : (mask64 n).toNat = 2 ^ n - 1 := by
  dsimp only [mask64]
  by_cases h64 : n ≥ 64
  · have hn64 : n = 64 := by omega
    subst hn64
    decide
  · have hlt : n < 64 := by omega
    simp only [h64, ↓reduceIte]
    have hpow : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hn
    have hpow1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
    have hsh : ((1 : UInt64) <<< UInt64.ofNat n).toNat = 2 ^ n := by
      rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat']
      have hnmod : n % 2 ^ 64 % 64 = n := by omega
      simp only [UInt64.toNat_one, hnmod, Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hlt)
    rw [UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le, hsh, UInt64.toNat_one]; omega),
      hsh, UInt64.toNat_one]

theorem and_mask64_toNat {n : Nat} (hn : n ≤ 64) (x : UInt64) :
    (x &&& mask64 n).toNat = x.toNat % 2 ^ n := by
  rw [UInt64.toNat_and, mask64_toNat hn, Nat.and_two_pow_sub_one_eq_mod]

theorem and_mask64_eq_of_lt {n : Nat} (hn : n ≤ 64) {x : UInt64} (hx : x.toNat < 2 ^ n) :
    x &&& mask64 n = x := by
  apply UInt64.toNat.inj
  rw [and_mask64_toNat hn, Nat.mod_eq_of_lt hx]

theorem and_mask64_ofNat {n : Nat} (hn : n ≤ 64) (k : Nat) :
    UInt64.ofNat k &&& mask64 n = UInt64.ofNat (k % 2 ^ n) := by
  apply UInt64.toNat.inj
  rw [and_mask64_toNat hn, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
  have hdvd : 2 ^ n ∣ 2 ^ 64 := ⟨2 ^ (64 - n), by rw [← Nat.pow_add, Nat.add_sub_cancel' hn]⟩
  rw [Nat.mod_mod_of_dvd _ hdvd]
  have hpow : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hn
  exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) hpow)).symm

theorem u64_ofNat_mod_64 {k : Nat} (hk : k < 64) :
    (UInt64.ofNat k).toBitVec % (64 : BitVec 64) = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, UInt64.toNat_toBitVec, UInt64.toNat_ofNat']
  have hk64 : k < 2 ^ 64 := by omega
  have h64 : (64 : BitVec 64).toNat = 64 := by decide
  rw [h64, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]

theorem u64_ofNat_smod_64 {k : Nat} (hk : k < 64) :
    (UInt64.ofNat k).toInt64.toBitVec.smod (64 : BitVec 64) = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_smod, UInt64.toBitVec_toInt64]
  have h1 : (UInt64.ofNat k).toBitVec.toInt = (k : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, UInt64.toNat_toBitVec, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega)]
    simp [show 2 * k < 2 ^ 64 by omega]
  have h2 : (64 : BitVec 64).toInt = 64 := by decide
  rw [h1, h2, Int.fmod_eq_emod_of_nonneg _ (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp [show 2 * k < 2 ^ 64 by omega]

theorem sextWord_64_toBitVec {m : Nat} (hm0 : 0 < m) (hm : m ≤ 64) (a : BitVec m) :
    (sextWord m 64 (enc (.bits m) a)).toBitVec = a.signExtend 64 := by
  dsimp only [sextWord]
  have hmne : (m == 0) = false := beq_false_of_ne (by omega)
  simp only [hmne, Bool.false_eq_true, ↓reduceIte]
  rw [and_mask64_eq_of_lt (by decide) (UInt64.toNat_lt_size _)]
  have hsh_lt : 64 - m < 64 := by omega
  rw [Int64.toBitVec_toUInt64, Int64.toBitVec_shiftRight, UInt64.toBitVec_toInt64,
    UInt64.toBitVec_shiftLeft, u64_ofNat_smod_64 hsh_lt, u64_ofNat_mod_64 hsh_lt]
  have ha_bv : (enc (.bits m) a).toBitVec = a.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [UInt64.toNat_toBitVec, enc_bits_toNat hm, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hm))]
  rw [ha_bv]
  have hlsb : (a.setWidth 64 <<< (64 - m)).msb = a.msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
    simp only [Nat.reduceSub, BitVec.getLsbD_shiftLeft, show (63 : Nat) < 64 by decide,
      decide_true, Bool.true_and, show ¬ (63 < 64 - m) by omega,
      BitVec.getLsbD_setWidth, show 63 - (64 - m) < 64 by omega]
    simp [show 63 - (64 - m) = m - 1 by omega]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight', BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 64 - m < 2 ^ 64), BitVec.getLsbD_signExtend]
  have hbv : a.setWidth 64 <<< BitVec.ofNat 64 (64 - m) = a.setWidth 64 <<< (64 - m) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : 64 - m < 2 ^ 64)]
  rw [hbv, hlsb]
  simp only [show ¬ (64 ≤ i) by omega, decide_false, Bool.not_false, Bool.true_and,
    BitVec.getLsbD_shiftLeft, hi, decide_true]
  by_cases hlt : 64 - m + i < 64
  · have him : i < m := by omega
    have hnot : ¬ (64 - m + i < 64 - m) := by omega
    simp only [hlt, ↓reduceIte, hnot, decide_false, Bool.not_false, Bool.true_and,
      BitVec.getLsbD_setWidth, show 64 - m + i - (64 - m) = i by omega, hi, decide_true, him]
  · have him : ¬ i < m := by omega
    simp only [hlt, ↓reduceIte, him]

theorem sextWord_64_toInt {m : Nat} (hm0 : 0 < m) (hm : m ≤ 64) (a : BitVec m) :
    (sextWord m 64 (enc (.bits m) a)).toInt64.toInt = a.toInt := by
  rw [← Int64.toInt_toBitVec, UInt64.toBitVec_toInt64, sextWord_64_toBitVec hm0 hm a,
    BitVec.toInt_signExtend_of_le hm]

theorem sextWord_eq_enc {m n : Nat} (hm : m ≤ 64) (hn : n ≤ 64) (hmn : m ≤ n)
    (a : BitVec m) :
    sextWord m n (enc (.bits m) a) = enc (.bits n) (a.signExtend n) := by
  by_cases hm0 : m = 0
  · subst hm0
    have ha : a = 0#0 := Subsingleton.elim a 0#0
    subst ha
    dsimp only [sextWord]
    simp only [beq_self_eq_true, ↓reduceIte]
    apply UInt64.toNat.inj
    rw [UInt64.toNat_zero, enc_bits_toNat hn, BitVec.signExtend_eq_setWidth_of_msb_false (by rfl)]
    simp
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    have h64 : sextWord m n (enc (.bits m) a) = sextWord m 64 (enc (.bits m) a) &&& mask64 n := by
      dsimp only [sextWord]
      have hmne : (m == 0) = false := beq_false_of_ne hm0
      simp only [hmne, Bool.false_eq_true, ↓reduceIte]
      rw [and_mask64_eq_of_lt (Nat.le_refl 64) (UInt64.toNat_lt_size _)]
    rw [h64]
    apply UInt64.toNat.inj
    rw [and_mask64_toNat hn, enc_bits_toNat hn, ← UInt64.toNat_toBitVec,
      sextWord_64_toBitVec hmpos hm a]
    have hsw : (a.signExtend 64).setWidth n = a.signExtend n := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, BitVec.getLsbD_signExtend]
      simp only [hi, decide_true, Bool.true_and, show i < 64 by omega]
    rw [← hsw, BitVec.toNat_setWidth]

/-! ## Wide Multiplication (`mulHi64`, `smulHi64`, `umulHiWord`, `smulHiWord`) -/

private theorem u64_and_fff_toNat (x : UInt64) : (x &&& 0xFFFFFFFF).toNat = x.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from by decide,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem u64_shr32_toNat (x : UInt64) : (x >>> 32).toNat = x.toNat / 2 ^ 32 := by
  rw [UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 from by decide,
    Nat.shiftRight_eq_div_pow]

theorem mulHi64_toNat (a b : UInt64) :
    (mulHi64 a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  dsimp only [mulHi64]
  have ha : a.toNat < 2 ^ 64 := a.toNat_lt_size
  have hb : b.toNat < 2 ^ 64 := b.toNat_lt_size
  have h32_64 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
  let a0 := a.toNat % 2 ^ 32
  let a1 := a.toNat / 2 ^ 32
  let b0 := b.toNat % 2 ^ 32
  let b1 := b.toNat / 2 ^ 32
  have ha0 : a0 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have ha1 : a1 < 2 ^ 32 := by omega
  have hb0 : b0 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hb1 : b1 < 2 ^ 32 := by omega
  have ha_eq : a.toNat = a1 * 2 ^ 32 + a0 := by omega
  have hb_eq : b.toNat = b1 * 2 ^ 32 + b0 := by omega
  have hp00_lt : a0 * b0 < 2 ^ 64 := h32_64 ▸ Nat.mul_lt_mul_of_lt_of_lt ha0 hb0
  have hp01_lt : a0 * b1 < 2 ^ 64 := h32_64 ▸ Nat.mul_lt_mul_of_lt_of_lt ha0 hb1
  have hp10_lt : a1 * b0 < 2 ^ 64 := h32_64 ▸ Nat.mul_lt_mul_of_lt_of_lt ha1 hb0
  have hp11_lt : a1 * b1 < 2 ^ 64 := h32_64 ▸ Nat.mul_lt_mul_of_lt_of_lt ha1 hb1
  have hp00 : ((a &&& (0xFFFFFFFF : UInt64)) * (b &&& (0xFFFFFFFF : UInt64))).toNat = a0 * b0 := by
    rw [UInt64.toNat_mul, u64_and_fff_toNat, u64_and_fff_toNat, Nat.mod_eq_of_lt hp00_lt]
  have hp01 : ((a &&& (0xFFFFFFFF : UInt64)) * (b >>> 32)).toNat = a0 * b1 := by
    rw [UInt64.toNat_mul, u64_and_fff_toNat, u64_shr32_toNat, Nat.mod_eq_of_lt hp01_lt]
  have hp10 : ((a >>> 32) * (b &&& (0xFFFFFFFF : UInt64))).toNat = a1 * b0 := by
    rw [UInt64.toNat_mul, u64_shr32_toNat, u64_and_fff_toNat, Nat.mod_eq_of_lt hp10_lt]
  have hp11 : ((a >>> 32) * (b >>> 32)).toNat = a1 * b1 := by
    rw [UInt64.toNat_mul, u64_shr32_toNat, u64_shr32_toNat, Nat.mod_eq_of_lt hp11_lt]
  have hmid_val :
      ((((a &&& (0xFFFFFFFF : UInt64)) * (b &&& (0xFFFFFFFF : UInt64))) >>> 32) +
        (((a &&& (0xFFFFFFFF : UInt64)) * (b >>> 32)) &&& (0xFFFFFFFF : UInt64)) +
        (((a >>> 32) * (b &&& (0xFFFFFFFF : UInt64))) &&& (0xFFFFFFFF : UInt64))).toNat =
      a0 * b0 / 2 ^ 32 + (a0 * b1) % 2 ^ 32 + (a1 * b0) % 2 ^ 32 := by
    rw [UInt64.toNat_add, UInt64.toNat_add, u64_shr32_toNat, u64_and_fff_toNat,
      u64_and_fff_toNat, hp00, hp01, hp10]
    have h1 : a0 * b0 / 2 ^ 32 < 2 ^ 32 := by omega
    have h2 : a0 * b1 % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have h3 : a1 * b0 % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    rw [Nat.mod_eq_of_lt (by omega : a0 * b0 / 2 ^ 32 + a0 * b1 % 2 ^ 32 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  let midN := a0 * b0 / 2 ^ 32 + (a0 * b1) % 2 ^ 32 + (a1 * b0) % 2 ^ 32
  have hprod : a.toNat * b.toNat =
      (a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32 + midN / 2 ^ 32) * 2 ^ 64 +
      ((midN % 2 ^ 32) * 2 ^ 32 + (a0 * b0) % 2 ^ 32) := by
    have h00 : a0 * b0 = (a0 * b0 / 2 ^ 32) * 2 ^ 32 + (a0 * b0) % 2 ^ 32 := by omega
    have h01 : a0 * b1 = (a0 * b1 / 2 ^ 32) * 2 ^ 32 + (a0 * b1) % 2 ^ 32 := by omega
    have h10 : a1 * b0 = (a1 * b0 / 2 ^ 32) * 2 ^ 32 + (a1 * b0) % 2 ^ 32 := by omega
    have hmid : midN = (midN / 2 ^ 32) * 2 ^ 32 + midN % 2 ^ 32 := by omega
    have h64 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    have hstep1 : a.toNat * b.toNat =
        a1 * b1 * 2 ^ 64 + (a0 * b1 + a1 * b0) * 2 ^ 32 + a0 * b0 := by
      rw [ha_eq, hb_eq]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
      rw [h64]; ac_rfl
    have hstep2 : a0 * b1 + a1 * b0 =
        (a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32) * 2 ^ 32 +
          (a0 * b1 % 2 ^ 32 + a1 * b0 % 2 ^ 32) := by omega
    have hstep3 :
        a1 * b1 * 2 ^ 64 +
            ((a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32) * 2 ^ 32 +
              (a0 * b1 % 2 ^ 32 + a1 * b0 % 2 ^ 32)) * 2 ^ 32 +
            ((a0 * b0 / 2 ^ 32) * 2 ^ 32 + a0 * b0 % 2 ^ 32) =
        (a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32) * 2 ^ 64 +
          midN * 2 ^ 32 + a0 * b0 % 2 ^ 32 := by
      simp only [midN, Nat.add_mul, Nat.mul_assoc, ← h64]; ac_rfl
    have hstep4 :
        (a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32) * 2 ^ 64 +
          ((midN / 2 ^ 32) * 2 ^ 32 + midN % 2 ^ 32) * 2 ^ 32 + a0 * b0 % 2 ^ 32 =
        (a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32 + midN / 2 ^ 32) * 2 ^ 64 +
          ((midN % 2 ^ 32) * 2 ^ 32 + a0 * b0 % 2 ^ 32) := by
      simp only [Nat.add_mul, Nat.mul_assoc, ← h64]; ac_rfl
    calc a.toNat * b.toNat
        = a1 * b1 * 2 ^ 64 + (a0 * b1 + a1 * b0) * 2 ^ 32 + a0 * b0 := hstep1
      _ = a1 * b1 * 2 ^ 64 +
            ((a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32) * 2 ^ 32 +
              (a0 * b1 % 2 ^ 32 + a1 * b0 % 2 ^ 32)) * 2 ^ 32 +
            ((a0 * b0 / 2 ^ 32) * 2 ^ 32 + a0 * b0 % 2 ^ 32) := by rw [hstep2, ← h00]
      _ = (a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32) * 2 ^ 64 +
            midN * 2 ^ 32 + a0 * b0 % 2 ^ 32 := hstep3
      _ = (a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32) * 2 ^ 64 +
            ((midN / 2 ^ 32) * 2 ^ 32 + midN % 2 ^ 32) * 2 ^ 32 + a0 * b0 % 2 ^ 32 := by
          rw [← hmid]
      _ = (a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32 + midN / 2 ^ 32) * 2 ^ 64 +
            ((midN % 2 ^ 32) * 2 ^ 32 + (a0 * b0) % 2 ^ 32) := hstep4
  have hrem_lt : (midN % 2 ^ 32) * 2 ^ 32 + (a0 * b0) % 2 ^ 32 < 2 ^ 64 := by
    have h1 : midN % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have h2 : (a0 * b0) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  have hq : (a.toNat * b.toNat) / 2 ^ 64 =
      a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32 + midN / 2 ^ 32 := by
    rw [hprod, Nat.mul_comm _ (2 ^ 64), Nat.mul_add_div (by decide : 0 < 2 ^ 64),
      Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
  have hq_lt : a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32 + midN / 2 ^ 32 < 2 ^ 64 := by
    rw [← hq]
    exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt ha hb)
  rw [hq, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, hp11,
    u64_shr32_toNat, hp01, u64_shr32_toNat, hp10, u64_shr32_toNat, hmid_val]
  rw [Nat.mod_eq_of_lt (by omega : a1 * b1 + a0 * b1 / 2 ^ 32 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32 < 2 ^ 64),
    Nat.mod_eq_of_lt hq_lt]

theorem umulHiWord_eq {n : Nat} (hn : n ≤ 64) (a b : BitVec n) :
    umulHiWord n (enc (.bits n) a) (enc (.bits n) b) =
      enc (.bits n) (BitVec.ofNat n (a.toNat * b.toNat / 2 ^ n)) := by
  by_cases hn0 : n = 0
  · subst hn0
    dsimp only [umulHiWord]
    simp only [beq_self_eq_true, ↓reduceIte]
    apply UInt64.toNat.inj
    simp [enc_bits_toNat (by decide : 0 ≤ 64), Nat.mod_one]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    by_cases hn64 : n = 64
    · subst hn64
      dsimp only [umulHiWord]
      simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte,
        show (64 : Nat) ≥ 64 by decide]
      apply UInt64.toNat.inj
      rw [mulHi64_toNat, enc_bits_toNat (Nat.le_refl 64), enc_bits_toNat (Nat.le_refl 64),
        enc_bits_toNat (Nat.le_refl 64), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt a.isLt b.isLt))]
    · have hnlt : n < 64 := by omega
      dsimp only [umulHiWord]
      simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte,
        show ¬ (n ≥ 64) by omega]
      apply UInt64.toNat.inj
      rw [and_mask64_toNat hn, UInt64.toNat_or, UInt64.toNat_shiftRight,
        UInt64.toNat_shiftLeft, UInt64.toNat_mul, mulHi64_toNat,
        enc_bits_toNat hn, enc_bits_toNat hn, enc_bits_toNat hn, BitVec.toNat_ofNat]
      have hmodn : (UInt64.ofNat n).toNat % 64 = n := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
      have hmod64n : (UInt64.ofNat (64 - n)).toNat % 64 = 64 - n := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
      have hp_lt0 : a.toNat * b.toNat < 2 ^ n * 2 ^ n := Nat.mul_lt_mul_of_lt_of_lt a.isLt b.isLt
      rw [hmodn, hmod64n, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      generalize a.toNat * b.toNat = p at *
      have h64 : 2 ^ 64 = 2 ^ n * 2 ^ (64 - n) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' hn]
      have hdiv_eq : p / 2 ^ n = (p / 2 ^ 64) * 2 ^ (64 - n) + (p % 2 ^ 64) / 2 ^ n := by
        have hmul64 : (p / 2 ^ 64) * 2 ^ 64 = 2 ^ n * ((p / 2 ^ 64) * 2 ^ (64 - n)) := by
          rw [h64]; ac_rfl
        have hp1 : p = 2 ^ n * ((p / 2 ^ 64) * 2 ^ (64 - n)) + p % 2 ^ 64 := by
          rw [← hmul64]; omega
        calc p / 2 ^ n
            = (2 ^ n * ((p / 2 ^ 64) * 2 ^ (64 - n)) + p % 2 ^ 64) / 2 ^ n :=
                congrArg (· / 2 ^ n) hp1
          _ = (p / 2 ^ 64) * 2 ^ (64 - n) + (p % 2 ^ 64) / 2 ^ n :=
                Nat.mul_add_div (Nat.pow_pos (by decide)) _ _
      have hlo_lt : (p % 2 ^ 64) / 2 ^ n < 2 ^ (64 - n) := by
        have h1 : p % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), Nat.mul_comm, ← h64]
        exact h1
      have hsum_lt : (p / 2 ^ 64) * 2 ^ (64 - n) + (p % 2 ^ 64) / 2 ^ n < 2 ^ n := by
        rw [← hdiv_eq]; exact Nat.div_lt_of_lt_mul hp_lt0
      have hhi_lt : (p / 2 ^ 64) * 2 ^ (64 - n) < 2 ^ n :=
        Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hsum_lt
      have hhi_lt64 : (p / 2 ^ 64) * 2 ^ (64 - n) < 2 ^ 64 :=
        Nat.lt_of_lt_of_le hhi_lt (Nat.pow_le_pow_right (by decide) hn)
      rw [Nat.mod_eq_of_lt hhi_lt64, Nat.or_comm, ← Nat.shiftLeft_eq (p / 2 ^ 64) (64 - n),
        ← Nat.shiftLeft_add_eq_or_of_lt hlo_lt, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt hsum_lt, ← hdiv_eq,
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hp_lt0)]

private theorem ui64_lt_zero_iff_msb (x : UInt64) : (x.toInt64 < 0) ↔ x.toBitVec.msb = true := by
  show x.toBitVec.slt 0#64 ↔ x.toBitVec.msb = true
  rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_zero, BitVec.toInt_eq_msb_cond]
  have hlt : x.toNat < 2 ^ 64 := x.toNat_lt_size
  cases x.toBitVec.msb <;> simp [UInt64.toNat_toBitVec] <;> omega

private theorem bv64_toNat_eq_toInt_emod (x : BitVec 64) :
    (x.toNat : Int) = x.toInt % (2 ^ 64 : Int) := by
  rw [BitVec.toInt_eq_msb_cond]
  have hlt : (x.toNat : Int) < (2 ^ 64 : Int) := by exact_mod_cast x.isLt
  have hnn : 0 ≤ (x.toNat : Int) := Int.natCast_nonneg _
  cases x.msb <;> simp <;> omega

theorem smulHi64_toBitVec (a b : UInt64) :
    (smulHi64 a b).toBitVec =
      (BitVec.ofInt 128 (a.toInt64.toInt * b.toInt64.toInt)).extractLsb' 64 64 := by
  dsimp only [smulHi64]
  have h128 := smulw_toInt a.toBitVec b.toBitVec
  rw [show (64 + 64 : Nat) = 128 from rfl] at h128
  have ha_int : a.toInt64.toInt =
      (a.toNat : Int) - if a.toBitVec.msb then (2 ^ 64 : Int) else 0 := by
    rw [← Int64.toInt_toBitVec, UInt64.toBitVec_toInt64, BitVec.toInt_eq_msb_cond]
    cases a.toBitVec.msb <;> simp [UInt64.toNat_toBitVec]
  have hb_int : b.toInt64.toInt =
      (b.toNat : Int) - if b.toBitVec.msb then (2 ^ 64 : Int) else 0 := by
    rw [← Int64.toInt_toBitVec, UInt64.toBitVec_toInt64, BitVec.toInt_eq_msb_cond]
    cases b.toBitVec.msb <;> simp [UInt64.toNat_toBitVec]
  have hhi_nat : (mulHi64 a b).toNat = a.toNat * b.toNat / 2 ^ 64 := mulHi64_toNat a b
  have hdiv : ((mulHi64 a b).toNat : Int) * (2 ^ 64 : Int) + ((a * b).toNat : Int) =
      (a.toNat : Int) * (b.toNat : Int) := by
    have hnat : (mulHi64 a b).toNat * 2 ^ 64 + (a * b).toNat = a.toNat * b.toNat := by
      rw [hhi_nat, UInt64.toNat_mul]
      omega
    exact_mod_cast hnat
  let sa : Int := if a.toBitVec.msb then 1 else 0
  let sb : Int := if b.toBitVec.msb then 1 else 0
  have ha_s : a.toInt64.toInt = (a.toNat : Int) - sa * (2 ^ 64 : Int) := by
    rw [ha_int]; dsimp only [sa]; cases a.toBitVec.msb <;> simp
  have hb_s : b.toInt64.toInt = (b.toNat : Int) - sb * (2 ^ 64 : Int) := by
    rw [hb_int]; dsimp only [sb]; cases b.toBitVec.msb <;> simp
  have hext_int :
      (BitVec.extractLsb' 64 64
        (BitVec.ofInt 128 (a.toInt64.toInt * b.toInt64.toInt))).toInt =
      ((mulHi64 a b).toNat : Int) - sa * (b.toNat : Int) - sb * (a.toNat : Int) +
        sa * sb * (2 ^ 64 : Int) := by
    have h128' :
        (BitVec.extractLsb' 64 64
          (BitVec.ofInt 128 (a.toInt64.toInt * b.toInt64.toInt))).toInt * (2 ^ 64 : Int) =
        (((mulHi64 a b).toNat : Int) - sa * (b.toNat : Int) - sb * (a.toNat : Int) +
          sa * sb * (2 ^ 64 : Int)) * (2 ^ 64 : Int) := by
      have hlo : ((a.toBitVec * b.toBitVec).toNat : Int) = ((a * b).toNat : Int) := rfl
      have hexp : a.toInt64.toInt * b.toInt64.toInt =
          (a.toNat : Int) * (b.toNat : Int) -
            (sa * (b.toNat : Int) + sb * (a.toNat : Int)) * (2 ^ 64 : Int) +
            sa * sb * (2 ^ 64 : Int) * (2 ^ 64 : Int) := by
        rw [ha_s, hb_s, Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have hmul1 : sa * (2 ^ 64 : Int) * (sb * (2 ^ 64 : Int)) =
            sa * sb * (2 ^ 64 : Int) * (2 ^ 64 : Int) := by ac_rfl
        have hmul2 : sa * (2 ^ 64 : Int) * (b.toNat : Int) +
            (a.toNat : Int) * (sb * (2 ^ 64 : Int)) =
            (sa * (b.toNat : Int) + sb * (a.toNat : Int)) * (2 ^ 64 : Int) := by
          rw [Int.add_mul]; ac_rfl
        omega
      have h128_eq : (BitVec.extractLsb' 64 64
            (BitVec.ofInt 128 (a.toInt64.toInt * b.toInt64.toInt))).toInt * (2 ^ 64 : Int) +
          ((a * b).toNat : Int) =
          a.toInt64.toInt * b.toInt64.toInt := h128
      have hmul_rhs :
          (((mulHi64 a b).toNat : Int) - sa * (b.toNat : Int) - sb * (a.toNat : Int) +
            sa * sb * (2 ^ 64 : Int)) * (2 ^ 64 : Int) =
          a.toInt64.toInt * b.toInt64.toInt - ((a * b).toNat : Int) := by
        rw [hexp, ← hdiv]
        simp only [Int.add_mul, Int.sub_mul]
        omega
      have hmul_lhs :
          (BitVec.extractLsb' 64 64
            (BitVec.ofInt 128 (a.toInt64.toInt * b.toInt64.toInt))).toInt * (2 ^ 64 : Int) =
          a.toInt64.toInt * b.toInt64.toInt - ((a * b).toNat : Int) := by
        omega
      rw [hmul_lhs, hmul_rhs]
    exact Int.mul_eq_mul_right_iff (by decide : (2 ^ 64 : Int) ≠ 0) |>.mp h128'
  apply BitVec.eq_of_toNat_eq
  have hmod_sub : ∀ (x y : UInt64),
      ((x - y).toNat : Int) = ((x.toNat : Int) - (y.toNat : Int)) % (2 ^ 64 : Int) := by
    intro x y
    rw [UInt64.toNat_sub]
    have hx : x.toNat < 2 ^ 64 := x.toNat_lt_size
    have hy : y.toNat < 2 ^ 64 := y.toNat_lt_size
    have h1 : (((2 ^ 64 - y.toNat + x.toNat) % 2 ^ 64 : Nat) : Int) =
        (((2 ^ 64 - y.toNat + x.toNat : Nat) : Int)) % (2 ^ 64 : Int) :=
      Int.natCast_emod _ _
    rw [h1]
    have h2 : ((2 ^ 64 - y.toNat + x.toNat : Nat) : Int) =
        (2 ^ 64 : Int) + ((x.toNat : Int) - (y.toNat : Int)) := by omega
    rw [h2, Int.add_emod_left]
  have hmod_lhs : ((smulHi64 a b).toBitVec.toNat : Int) =
      (((mulHi64 a b).toNat : Int) - sa * (b.toNat : Int) - sb * (a.toNat : Int)) %
        (2 ^ 64 : Int) := by
    dsimp only [smulHi64]
    rw [UInt64.toNat_toBitVec]
    have hhi_lt : ((mulHi64 a b).toNat : Int) < (2 ^ 64 : Int) := by
      exact_mod_cast (mulHi64 a b).toNat_lt_size
    have hhi_nn : 0 ≤ ((mulHi64 a b).toNat : Int) := Int.natCast_nonneg _
    by_cases ha : a.toInt64 < 0 <;> by_cases hb : b.toInt64 < 0
    · have ha' : a.toBitVec.msb = true := (ui64_lt_zero_iff_msb a).mp ha
      have hb' : b.toBitVec.msb = true := (ui64_lt_zero_iff_msb b).mp hb
      simp only [ha, ↓reduceIte, hb, sa, sb, ha', hb', Int.one_mul, hmod_sub,
        Int.emod_sub_emod]
    · have ha' : a.toBitVec.msb = true := (ui64_lt_zero_iff_msb a).mp ha
      have hb' : b.toBitVec.msb = false := by
        cases h : b.toBitVec.msb
        · rfl
        · exact absurd ((ui64_lt_zero_iff_msb b).mpr h) hb
      simp only [ha, ↓reduceIte, hb, sa, sb, ha', hb', Int.one_mul, Int.zero_mul,
        Int.sub_zero, hmod_sub, Bool.false_eq_true]
    · have ha' : a.toBitVec.msb = false := by
        cases h : a.toBitVec.msb
        · rfl
        · exact absurd ((ui64_lt_zero_iff_msb a).mpr h) ha
      have hb' : b.toBitVec.msb = true := (ui64_lt_zero_iff_msb b).mp hb
      simp only [ha, ↓reduceIte, hb, sa, sb, ha', hb', Int.one_mul, Int.zero_mul,
        Int.sub_zero, hmod_sub, Bool.false_eq_true]
    · have ha' : a.toBitVec.msb = false := by
        cases h : a.toBitVec.msb
        · rfl
        · exact absurd ((ui64_lt_zero_iff_msb a).mpr h) ha
      have hb' : b.toBitVec.msb = false := by
        cases h : b.toBitVec.msb
        · rfl
        · exact absurd ((ui64_lt_zero_iff_msb b).mpr h) hb
      simp only [ha, ↓reduceIte, hb, sa, sb, ha', hb', Int.zero_mul, Int.sub_zero,
        Bool.false_eq_true]
      exact (Int.emod_eq_of_lt hhi_nn hhi_lt).symm
  have hmod_rhs :
      (((BitVec.extractLsb' 64 64
        (BitVec.ofInt 128 (a.toInt64.toInt * b.toInt64.toInt))).toNat : Int)) =
      (((mulHi64 a b).toNat : Int) - sa * (b.toNat : Int) - sb * (a.toNat : Int)) %
        (2 ^ 64 : Int) := by
    rw [bv64_toNat_eq_toInt_emod, hext_int]
    have hmul64 : sa * sb * (2 ^ 64 : Int) = (sa * sb) * (2 ^ 64 : Int) := rfl
    rw [Int.add_emod, hmul64, Int.mul_emod_left, Int.add_zero, Int.emod_emod]
  exact Int.ofNat.inj (hmod_lhs.trans hmod_rhs.symm)

private theorem combine_hi_toNat {n p : Nat} (hn0 : 0 < n) (hn64 : n < 64)
    (lo hi : UInt64) (hlo : lo.toNat = p % 2 ^ 64) (hhi : hi.toNat = p / 2 ^ 64) :
    (((lo >>> UInt64.ofNat n) ||| (hi <<< UInt64.ofNat (64 - n))) &&& mask64 n).toNat =
      (p / 2 ^ n) % 2 ^ n := by
  have hn : n ≤ 64 := Nat.le_of_lt hn64
  rw [and_mask64_toNat hn, UInt64.toNat_or, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft,
    hlo, hhi]
  have hmodn : (UInt64.ofNat n).toNat % 64 = n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
  have hmod64n : (UInt64.ofNat (64 - n)).toNat % 64 = 64 - n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
  rw [hmodn, hmod64n, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have h64 : 2 ^ 64 = 2 ^ n * 2 ^ (64 - n) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hn]
  have hdiv_eq : p / 2 ^ n = (p / 2 ^ 64) * 2 ^ (64 - n) + (p % 2 ^ 64) / 2 ^ n := by
    have hmul64 : (p / 2 ^ 64) * 2 ^ 64 = 2 ^ n * ((p / 2 ^ 64) * 2 ^ (64 - n)) := by
      rw [h64]; ac_rfl
    have hp1 : p = 2 ^ n * ((p / 2 ^ 64) * 2 ^ (64 - n)) + p % 2 ^ 64 := by
      rw [← hmul64]; omega
    calc p / 2 ^ n
        = (2 ^ n * ((p / 2 ^ 64) * 2 ^ (64 - n)) + p % 2 ^ 64) / 2 ^ n :=
            congrArg (· / 2 ^ n) hp1
      _ = (p / 2 ^ 64) * 2 ^ (64 - n) + (p % 2 ^ 64) / 2 ^ n :=
            Nat.mul_add_div (Nat.pow_pos (by decide)) _ _
  have hlo_lt : (p % 2 ^ 64) / 2 ^ n < 2 ^ (64 - n) := by
    have h1 : p % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), Nat.mul_comm, ← h64]
    exact h1
  have hhi_mod : ((p / 2 ^ 64) * 2 ^ (64 - n)) % 2 ^ 64 =
      ((p / 2 ^ 64) % 2 ^ n) * 2 ^ (64 - n) := by
    calc ((p / 2 ^ 64) * 2 ^ (64 - n)) % 2 ^ 64
        = ((p / 2 ^ 64) * 2 ^ (64 - n)) % (2 ^ n * 2 ^ (64 - n)) := by rw [h64]
      _ = ((p / 2 ^ 64) % 2 ^ n) * 2 ^ (64 - n) := Nat.mul_mod_mul_right _ _ _
  rw [hhi_mod, Nat.or_comm, ← Nat.shiftLeft_eq ((p / 2 ^ 64) % 2 ^ n) (64 - n),
    ← Nat.shiftLeft_add_eq_or_of_lt hlo_lt, Nat.shiftLeft_eq, ← hhi_mod]
  have hdvd : 2 ^ n ∣ 2 ^ 64 := ⟨2 ^ (64 - n), h64⟩
  rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hdvd, ← Nat.add_mod, ← hdiv_eq]

theorem smulHiWord_eq {n : Nat} (hn : n ≤ 64) (a b : BitVec n) :
    smulHiWord n (enc (.bits n) a) (enc (.bits n) b) =
      enc (.bits n) ((BitVec.ofInt (n + n) (a.toInt * b.toInt)).extractLsb' n n) := by
  by_cases hn0 : n = 0
  · subst hn0
    dsimp only [smulHiWord]
    simp only [beq_self_eq_true, ↓reduceIte]
    apply UInt64.toNat.inj
    simp [enc_bits_toNat (by decide : 0 ≤ 64), Subsingleton.elim _ (0#0)]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    by_cases hn64 : n = 64
    · subst hn64
      dsimp only [smulHiWord]
      simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte,
        show (64 : Nat) ≥ 64 by decide]
      apply UInt64.toNat.inj
      rw [← UInt64.toNat_toBitVec, smulHi64_toBitVec, UInt64.toNat_toBitVec,
        enc_bits_toNat (Nat.le_refl 64)]
      have ha64 : (enc (.bits 64) a).toInt64.toInt = a.toInt := by
        rw [← Int64.toInt_toBitVec, UInt64.toBitVec_toInt64]
        have henc : (enc (.bits 64) a).toBitVec = a := by
          apply BitVec.eq_of_toNat_eq
          rw [UInt64.toNat_toBitVec, enc_bits_toNat (Nat.le_refl 64)]
        rw [henc]
      have hb64 : (enc (.bits 64) b).toInt64.toInt = b.toInt := by
        rw [← Int64.toInt_toBitVec, UInt64.toBitVec_toInt64]
        have henc : (enc (.bits 64) b).toBitVec = b := by
          apply BitVec.eq_of_toNat_eq
          rw [UInt64.toNat_toBitVec, enc_bits_toNat (Nat.le_refl 64)]
        rw [henc]
      rw [ha64, hb64]
      rfl
    · have hnlt : n < 64 := by omega
      dsimp only [smulHiWord]
      simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte,
        show ¬ (n ≥ 64) by omega]
      let sa := sextWord n 64 (enc (.bits n) a)
      let sb := sextWord n 64 (enc (.bits n) b)
      let p128 : Nat := (BitVec.ofInt 128 (a.toInt * b.toInt)).toNat
      have hsa : sa.toInt64.toInt = a.toInt := sextWord_64_toInt hnpos hn a
      have hsb : sb.toInt64.toInt = b.toInt := sextWord_64_toInt hnpos hn b
      have hlo : (sa * sb).toNat = p128 % 2 ^ 64 := by
        rw [UInt64.toNat_mul]
        have ha_mod : (sa.toNat : Int) % (2 ^ 64 : Int) = a.toInt % (2 ^ 64 : Int) := by
          have := bv64_toNat_eq_toInt_emod sa.toBitVec
          rw [UInt64.toNat_toBitVec] at this
          rw [← hsa, ← Int64.toInt_toBitVec, UInt64.toBitVec_toInt64, this, Int.emod_emod]
        have hb_mod : (sb.toNat : Int) % (2 ^ 64 : Int) = b.toInt % (2 ^ 64 : Int) := by
          have := bv64_toNat_eq_toInt_emod sb.toBitVec
          rw [UInt64.toNat_toBitVec] at this
          rw [← hsb, ← Int64.toInt_toBitVec, UInt64.toBitVec_toInt64, this, Int.emod_emod]
        have heq_int : (((sa.toNat * sb.toNat) % 2 ^ 64 : Nat) : Int) = (p128 % 2 ^ 64 : Nat) := by
          have hp_int : (p128 : Int) = (a.toInt * b.toInt) % (2 ^ 128 : Int) := by
            dsimp only [p128]
            rw [BitVec.toNat_ofInt]
            exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
          have h64c : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := by decide
          rw [Int.natCast_emod, Int.natCast_emod, hp_int, Int.natCast_mul, h64c]
          have hdvd64 : (2 ^ 64 : Int) ∣ (2 ^ 128 : Int) := by decide
          rw [Int.emod_emod_of_dvd (a.toInt * b.toInt) hdvd64,
            Int.mul_emod, ha_mod, hb_mod, ← Int.mul_emod]
        exact Int.ofNat.inj heq_int
      have hhi : (smulHi64 sa sb).toNat = p128 / 2 ^ 64 := by
        rw [← UInt64.toNat_toBitVec, smulHi64_toBitVec, hsa, hsb,
          BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
        have heq : (BitVec.ofInt 128 (a.toInt * b.toInt)).toNat / 2 ^ 64 < 2 ^ 64 := by
          have hlt := (BitVec.ofInt 128 (a.toInt * b.toInt)).isLt
          have h128 : (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 := by decide
          rw [Nat.div_lt_iff_lt_mul (by decide), ← h128]
          exact hlt
        exact Nat.mod_eq_of_lt heq
      apply UInt64.toNat.inj
      rw [combine_hi_toNat hnpos hnlt (sa * sb) (smulHi64 sa sb) hlo hhi, enc_bits_toNat hn,
        BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      have h2n_lt : n + n ≤ 128 := by omega
      have hdvd2n : 2 ^ (n + n) ∣ 2 ^ 128 :=
        ⟨2 ^ (128 - (n + n)), by rw [← Nat.pow_add, Nat.add_sub_cancel' h2n_lt]⟩
      have hmod2n : (BitVec.ofInt (n + n) (a.toInt * b.toInt)).toNat = p128 % 2 ^ (n + n) := by
        have h1 : ((BitVec.ofInt (n + n) (a.toInt * b.toInt)).toNat : Int) =
            (p128 % 2 ^ (n + n) : Nat) := by
          have hp_int : (p128 : Int) = (a.toInt * b.toInt) % (2 ^ 128 : Int) := by
            dsimp only [p128]
            rw [BitVec.toNat_ofInt]
            exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
          have h2n_int : ((BitVec.ofInt (n + n) (a.toInt * b.toInt)).toNat : Int) =
              (a.toInt * b.toInt) % ((2 ^ (n + n) : Nat) : Int) := by
            rw [BitVec.toNat_ofInt]
            exact Int.toNat_of_nonneg (Int.emod_nonneg _
              (Int.ne_of_gt (Int.natCast_pos.mpr (Nat.pow_pos (by decide)))))
          have hdvd_int : ((2 ^ (n + n) : Nat) : Int) ∣ (2 ^ 128 : Int) := by
            exact_mod_cast hdvd2n
          rw [h2n_int, Int.natCast_emod, hp_int, Int.emod_emod_of_dvd _ hdvd_int]
        exact Int.ofNat.inj h1
      have hdiv_eq : p128 / 2 ^ n =
          (p128 / 2 ^ (n + n)) * 2 ^ n + (p128 % 2 ^ (n + n)) / 2 ^ n := by
        have hmul2n : (p128 / 2 ^ (n + n)) * 2 ^ (n + n) =
            2 ^ n * ((p128 / 2 ^ (n + n)) * 2 ^ n) := by
          rw [Nat.pow_add]; ac_rfl
        have hp1 : p128 = 2 ^ n * ((p128 / 2 ^ (n + n)) * 2 ^ n) + p128 % 2 ^ (n + n) := by
          rw [← hmul2n, Nat.mul_comm, Nat.div_add_mod]
        calc p128 / 2 ^ n
            = (2 ^ n * ((p128 / 2 ^ (n + n)) * 2 ^ n) + p128 % 2 ^ (n + n)) / 2 ^ n :=
                congrArg (· / 2 ^ n) hp1
          _ = (p128 / 2 ^ (n + n)) * 2 ^ n + (p128 % 2 ^ (n + n)) / 2 ^ n :=
                Nat.mul_add_div (Nat.pow_pos (by decide)) _ _
      rw [hmod2n, hdiv_eq, Nat.add_comm ((p128 / 2 ^ (n + n)) * 2 ^ n), Nat.add_mul_mod_self_right]

/-! ## Shift and Rotate Word Lemmas -/

private theorem and_mask64_eq_enc_of_setWidth {n : Nat} (hn : n ≤ 64) (w : UInt64)
    (x : BitVec n) (h : w.toBitVec.setWidth n = x) :
    w &&& mask64 n = enc (.bits n) x := by
  apply UInt64.toNat.inj
  rw [and_mask64_toNat hn, enc_bits_toNat hn, ← h, BitVec.toNat_setWidth, UInt64.toNat_toBitVec]

theorem shlWord_bits {n : Nat} (hn : n ≤ 64) (a b : BitVec n) :
    shlWord n (enc (.bits n) a) (enc (.bits n) b) =
      enc (.bits n) (a <<< (b.toNat % n)) := by
  by_cases hn0 : n = 0
  · subst hn0
    dsimp only [shlWord]
    simp only [beq_self_eq_true, ↓reduceIte]
    apply UInt64.toNat.inj
    simp [enc_bits_toNat (by decide : 0 ≤ 64), Subsingleton.elim _ (0#0)]
  · dsimp only [shlWord]
    simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte]
    apply UInt64.toNat.inj
    have hn_lt64 : n < 2 ^ 64 := Nat.lt_of_le_of_lt hn (by decide)
    have hbn_lt : b.toNat % n < n := Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)
    have hsh_lt64 : b.toNat % n < 64 := by omega
    have hmod : (enc (.bits n) b % UInt64.ofNat n).toNat = b.toNat % n := by
      rw [UInt64.toNat_mod, enc_bits_toNat hn, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn_lt64]
    rw [and_mask64_toNat hn, UInt64.toNat_shiftLeft, enc_bits_toNat hn, enc_bits_toNat hn,
      hmod, Nat.mod_eq_of_lt hsh_lt64, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hdvd : 2 ^ n ∣ 2 ^ 64 := ⟨2 ^ (64 - n), by rw [← Nat.pow_add, Nat.add_sub_cancel' hn]⟩
    rw [Nat.mod_mod_of_dvd _ hdvd]

theorem shlWord_bool (a b : Bool) :
    shlWord 1 (enc .bool a) (enc .bool b) = enc .bool a := by
  cases a <;> cases b <;> decide

theorem lshrWord_bits {n : Nat} (hn : n ≤ 64) (a b : BitVec n) :
    lshrWord n (enc (.bits n) a) (enc (.bits n) b) =
      enc (.bits n) (a >>> (b.toNat % n)) := by
  by_cases hn0 : n = 0
  · subst hn0
    dsimp only [lshrWord]
    simp only [beq_self_eq_true, ↓reduceIte]
    apply UInt64.toNat.inj
    simp [enc_bits_toNat (by decide : 0 ≤ 64), Subsingleton.elim _ (0#0)]
  · dsimp only [lshrWord]
    simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte]
    apply UInt64.toNat.inj
    have hn_lt64 : n < 2 ^ 64 := Nat.lt_of_le_of_lt hn (by decide)
    have hbn_lt : b.toNat % n < n := Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)
    have hsh_lt64 : b.toNat % n < 64 := by omega
    have hmod : (enc (.bits n) b % UInt64.ofNat n).toNat = b.toNat % n := by
      rw [UInt64.toNat_mod, enc_bits_toNat hn, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn_lt64]
    rw [UInt64.toNat_shiftRight, enc_bits_toNat hn, enc_bits_toNat hn, hmod,
      Nat.mod_eq_of_lt hsh_lt64, BitVec.toNat_ushiftRight]

theorem lshrWord_bool (a b : Bool) :
    lshrWord 1 (enc .bool a) (enc .bool b) = enc .bool a := by
  cases a <;> cases b <;> decide

theorem ashrWord_bits {n : Nat} (hn : n ≤ 64) (a b : BitVec n) :
    ashrWord n (enc (.bits n) a) (enc (.bits n) b) =
      enc (.bits n) (a.sshiftRight (b.toNat % n)) := by
  by_cases hn0 : n = 0
  · subst hn0
    dsimp only [ashrWord]
    simp only [beq_self_eq_true, ↓reduceIte]
    apply UInt64.toNat.inj
    simp [enc_bits_toNat (by decide : 0 ≤ 64), Subsingleton.elim _ (0#0)]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    dsimp only [ashrWord]
    simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte]
    have hn_lt64 : n < 2 ^ 64 := Nat.lt_of_le_of_lt hn (by decide)
    have hbn_lt : b.toNat % n < n := Nat.mod_lt _ hnpos
    have hsh_lt64 : b.toNat % n < 64 := by omega
    have hsh_eq : enc (.bits n) b % UInt64.ofNat n = UInt64.ofNat (b.toNat % n) := by
      apply UInt64.toNat.inj
      rw [UInt64.toNat_mod, enc_bits_toNat hn, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt hn_lt64, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hsh_lt64 (by decide))]
    rw [hsh_eq]
    apply and_mask64_eq_enc_of_setWidth hn
    rw [Int64.toBitVec_toUInt64, Int64.toBitVec_shiftRight, UInt64.toBitVec_toInt64,
      sextWord_64_toBitVec hnpos hn a, u64_ofNat_smod_64 hsh_lt64]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight', BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : b.toNat % n < 2 ^ 64), BitVec.getLsbD_sshiftRight]
    simp only [hi, decide_true, Bool.true_and, show ¬ (64 ≤ i) by omega, decide_false,
      Bool.not_false]
    have hmsb : (a.signExtend 64).msb = a.msb := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend]
      simp only [Nat.reduceSub, show (63 : Nat) < 64 by decide, decide_true, Bool.true_and]
      by_cases h63 : 63 < n
      · have hn64 : n = 64 := by omega
        subst hn64
        rw [BitVec.msb_eq_getLsbD_last]
        simp
      · simp [h63]
    by_cases hlt64 : b.toNat % n + i < 64
    · rw [BitVec.getLsbD_signExtend]
      simp [hlt64, show ¬ (n ≤ i) by omega]
    · simp [hlt64, hmsb, show ¬ (b.toNat % n + i < n) by omega, show ¬ (n ≤ i) by omega]

theorem ashrWord_bool (a b : Bool) :
    ashrWord 1 (enc .bool a) (enc .bool b) = enc .bool a := by
  cases a <;> cases b <;> decide

theorem rotlWord_bits {n : Nat} (hn : n ≤ 64) (a b : BitVec n) :
    rotlWord n (enc (.bits n) a) (enc (.bits n) b) =
      enc (.bits n) (a.rotateLeft (b.toNat % n)) := by
  by_cases hn0 : n = 0
  · subst hn0
    dsimp only [rotlWord]
    simp only [beq_self_eq_true, ↓reduceIte]
    apply UInt64.toNat.inj
    simp [enc_bits_toNat (by decide : 0 ≤ 64), Subsingleton.elim _ (0#0)]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    dsimp only [rotlWord]
    simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte]
    have hn_lt64 : n < 2 ^ 64 := Nat.lt_of_le_of_lt hn (by decide)
    have hk_lt : b.toNat % n < n := Nat.mod_lt _ hnpos
    have hk_lt64 : b.toNat % n < 64 := by omega
    have hs_eq : enc (.bits n) b % UInt64.ofNat n = UInt64.ofNat (b.toNat % n) := by
      apply UInt64.toNat.inj
      rw [UInt64.toNat_mod, enc_bits_toNat hn, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt hn_lt64, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hk_lt64 (by decide))]
    rw [hs_eq]
    generalize b.toNat % n = k at hk_lt hk_lt64 ⊢
    by_cases hk0 : k = 0
    · subst hk0
      simp only [show (UInt64.ofNat 0 == 0) = true from rfl, ↓reduceIte]
      congr 1
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [hi]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hsk : (UInt64.ofNat k == 0) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        have h1 : (UInt64.ofNat k).toNat = 0 := congrArg UInt64.toNat (beq_iff_eq.mp h)
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h1
        exact hk0 h1
      simp only [hsk, Bool.false_eq_true, ↓reduceIte]
      have hsub : UInt64.ofNat n - UInt64.ofNat k = UInt64.ofNat (n - k) := by
        apply UInt64.toNat.inj
        rw [UInt64.toNat_sub_of_le _ _ (by
          rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
            Nat.mod_eq_of_lt hn_lt64, Nat.mod_eq_of_lt (by omega)]; omega),
          UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt hn_lt64, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub]
      apply and_mask64_eq_enc_of_setWidth hn
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hnk_lt64 : n - k < 64 := by omega
      have ha_bv : (enc (.bits n) a).toBitVec = a.setWidth 64 := by
        apply BitVec.eq_of_toNat_eq
        rw [UInt64.toNat_toBitVec, enc_bits_toNat hn, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hn))]
      have hshl_k : a.setWidth 64 <<< BitVec.ofNat 64 k = a.setWidth 64 <<< k := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
      have hshr_nk : a.setWidth 64 >>> BitVec.ofNat 64 (n - k) = a.setWidth 64 >>> (n - k) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt (by omega : n - k < 2 ^ 64)]
      rw [BitVec.getLsbD_setWidth, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
        UInt64.toBitVec_shiftRight, u64_ofNat_mod_64 hk_lt64, u64_ofNat_mod_64 hnk_lt64,
        ha_bv, hshl_k, hshr_nk, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt hk_lt]
      simp only [hi, decide_true, Bool.true_and, show i < 64 by omega]
      by_cases hik : i < k
      · simp only [hik, ↓reduceIte, decide_true, Bool.not_true, Bool.false_and, Bool.false_or,
          BitVec.getLsbD_setWidth, show n - k + i < 64 by omega, decide_true, Bool.true_and]
      · have hhi_false : (a.setWidth 64).getLsbD (n - k + i) = false := by
          rw [BitVec.getLsbD_setWidth]
          by_cases h64 : n - k + i < 64
          · simp [h64, BitVec.getLsbD_of_ge a (n - k + i) (by omega)]
          · simp [h64]
        simp only [hik, ↓reduceIte, decide_false, Bool.not_false, Bool.true_and, hhi_false,
          Bool.or_false, BitVec.getLsbD_setWidth, show i - k < 64 by omega, decide_true,
          Bool.true_and]

theorem rotlWord_bool (a b : Bool) :
    rotlWord 1 (enc .bool a) (enc .bool b) = enc .bool a := by
  cases a <;> cases b <;> decide

theorem rotrWord_bits {n : Nat} (hn : n ≤ 64) (a b : BitVec n) :
    rotrWord n (enc (.bits n) a) (enc (.bits n) b) =
      enc (.bits n) (a.rotateRight (b.toNat % n)) := by
  by_cases hn0 : n = 0
  · subst hn0
    dsimp only [rotrWord]
    simp only [beq_self_eq_true, ↓reduceIte]
    apply UInt64.toNat.inj
    simp [enc_bits_toNat (by decide : 0 ≤ 64), Subsingleton.elim _ (0#0)]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    dsimp only [rotrWord]
    simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte]
    have hn_lt64 : n < 2 ^ 64 := Nat.lt_of_le_of_lt hn (by decide)
    have hk_lt : b.toNat % n < n := Nat.mod_lt _ hnpos
    have hk_lt64 : b.toNat % n < 64 := by omega
    have hs_eq : enc (.bits n) b % UInt64.ofNat n = UInt64.ofNat (b.toNat % n) := by
      apply UInt64.toNat.inj
      rw [UInt64.toNat_mod, enc_bits_toNat hn, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt hn_lt64, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hk_lt64 (by decide))]
    rw [hs_eq]
    generalize b.toNat % n = k at hk_lt hk_lt64 ⊢
    by_cases hk0 : k = 0
    · subst hk0
      simp only [show (UInt64.ofNat 0 == 0) = true from rfl, ↓reduceIte]
      congr 1
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [hi]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hsk : (UInt64.ofNat k == 0) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        have h1 : (UInt64.ofNat k).toNat = 0 := congrArg UInt64.toNat (beq_iff_eq.mp h)
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h1
        exact hk0 h1
      simp only [hsk, Bool.false_eq_true, ↓reduceIte]
      have hsub : UInt64.ofNat n - UInt64.ofNat k = UInt64.ofNat (n - k) := by
        apply UInt64.toNat.inj
        rw [UInt64.toNat_sub_of_le _ _ (by
          rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
            Nat.mod_eq_of_lt hn_lt64, Nat.mod_eq_of_lt (by omega)]; omega),
          UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt hn_lt64, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub]
      apply and_mask64_eq_enc_of_setWidth hn
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hnk_lt64 : n - k < 64 := by omega
      have ha_bv : (enc (.bits n) a).toBitVec = a.setWidth 64 := by
        apply BitVec.eq_of_toNat_eq
        rw [UInt64.toNat_toBitVec, enc_bits_toNat hn, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hn))]
      have hshr_k : a.setWidth 64 >>> BitVec.ofNat 64 k = a.setWidth 64 >>> k := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
      have hshl_nk : a.setWidth 64 <<< BitVec.ofNat 64 (n - k) = a.setWidth 64 <<< (n - k) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : n - k < 2 ^ 64)]
      rw [BitVec.getLsbD_setWidth, UInt64.toBitVec_or, UInt64.toBitVec_shiftRight,
        UInt64.toBitVec_shiftLeft, u64_ofNat_mod_64 hk_lt64, u64_ofNat_mod_64 hnk_lt64,
        ha_bv, hshr_k, hshl_nk, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt hk_lt]
      simp only [hi, decide_true, Bool.true_and, show i < 64 by omega]
      by_cases hik : i < n - k
      · simp only [hik, ↓reduceIte, decide_true, Bool.not_true, Bool.false_and, Bool.or_false,
          BitVec.getLsbD_setWidth, show k + i < 64 by omega, decide_true, Bool.true_and]
      · have hhi_false : (a.setWidth 64).getLsbD (k + i) = false := by
          rw [BitVec.getLsbD_setWidth]
          by_cases h64 : k + i < 64
          · simp [h64, BitVec.getLsbD_of_ge a (k + i) (by omega)]
          · simp [h64]
        simp only [hik, ↓reduceIte, decide_false, Bool.not_false, Bool.true_and, hhi_false,
          Bool.false_or, BitVec.getLsbD_setWidth, show i - (n - k) < 64 by omega, decide_true,
          Bool.true_and]

theorem rotrWord_bool (a b : Bool) :
    rotrWord 1 (enc .bool a) (enc .bool b) = enc .bool a := by
  cases a <;> cases b <;> decide

/-! ## Bitwise & Byte-Swap Word Lemmas (`bswap`, `clz`, `ctz`, `popcnt`) -/

private theorem bswapBits_go_toNat {w : Nat} (x : BitVec w) (k : Nat) :
    (bswapBits.go x (k + 1)).toNat =
      (bswapBits.go x k).toNat * 256 + (x.toNat / 2 ^ (8 * k)) % 256 := by
  dsimp only [bswapBits.go]
  rw [BitVec.toNat_cast, BitVec.toNat_append, BitVec.extractLsb'_toNat]
  have hb : (x.toNat >>> (8 * k)) % 2 ^ 8 < 2 ^ 8 := Nat.mod_lt _ (by decide)
  rw [← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]

private theorem bswapBytes_eq_go {n : Nat} (hn : n ≤ 64) (a : BitVec n) :
    ∀ m r : Nat, 8 * (r + m) ≤ n →
      bswapBytes m (enc (.bits n) a >>> UInt64.ofNat (8 * r))
        (UInt64.ofNat (bswapBits.go a r).toNat) =
      UInt64.ofNat (bswapBits.go a (r + m)).toNat
  | 0, r, _ => by rfl
  | m + 1, r, hrm => by
    dsimp only [bswapBytes]
    have h8r64 : 8 * r < 64 := by omega
    have h8r1_64 : 8 * (r + 1) ≤ 64 := by omega
    have hacc : ((UInt64.ofNat (bswapBits.go a r).toNat <<< 8) |||
        ((enc (.bits n) a >>> UInt64.ofNat (8 * r)) &&& 0xFF)) =
        UInt64.ofNat (bswapBits.go a (r + 1)).toNat := by
      apply UInt64.toNat.inj
      have hgo_lt : (bswapBits.go a r).toNat < 2 ^ (8 * r) := BitVec.isLt _
      have hgo_lt56 : (bswapBits.go a r).toNat < 2 ^ 56 :=
        Nat.lt_of_lt_of_le hgo_lt (Nat.pow_le_pow_right (by decide) (by omega))
      have hshl_lt64 : (bswapBits.go a r).toNat * 256 < 2 ^ 64 := by omega
      have hlo_lt : (a.toNat / 2 ^ (8 * r)) % 256 < 256 := Nat.mod_lt _ (by decide)
      have hgo1_lt : (bswapBits.go a (r + 1)).toNat < 2 ^ 64 := by
        have hlt := (bswapBits.go a (r + 1)).isLt
        exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) h8r1_64)
      have hshr8r : (enc (.bits n) a >>> UInt64.ofNat (8 * r)).toNat = a.toNat / 2 ^ (8 * r) := by
        rw [UInt64.toNat_shiftRight, enc_bits_toNat hn, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (by omega : 8 * r < 2 ^ 64), Nat.mod_eq_of_lt h8r64,
          Nat.shiftRight_eq_div_pow]
      rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_and, UInt64.toNat_ofNat',
        UInt64.toNat_ofNat', hshr8r,
        show (8 : UInt64).toNat % 64 = 8 by decide,
        show (0xFF : UInt64).toNat = 2 ^ 8 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hgo_lt56 (by decide)),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt hshl_lt64,
        Nat.mod_eq_of_lt hgo1_lt,
        bswapBits_go_toNat,
        show (2 ^ 8 : Nat) = 256 by decide,
        ← Nat.shiftLeft_eq _ 8,
        Nat.shiftLeft_add_eq_or_of_lt hlo_lt]
    rw [hacc]
    cases m with
    | zero => rfl
    | succ m' =>
      have h8r1_lt64 : 8 * (r + 1) < 64 := by omega
      have hshr : (enc (.bits n) a >>> UInt64.ofNat (8 * r)) >>> 8 =
          enc (.bits n) a >>> UInt64.ofNat (8 * (r + 1)) := by
        apply UInt64.toNat.inj
        rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftRight, UInt64.toNat_shiftRight,
          enc_bits_toNat hn, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
          show (8 : UInt64).toNat % 64 = 8 by decide,
          Nat.mod_eq_of_lt (by omega : 8 * r < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 8 * (r + 1) < 2 ^ 64),
          Nat.mod_eq_of_lt h8r64, Nat.mod_eq_of_lt h8r1_lt64,
          Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, ← Nat.pow_add, show 8 * r + 8 = 8 * (r + 1) by omega]
      rw [hshr]
      have h := bswapBytes_eq_go hn a (m' + 1) (r + 1) (by omega)
      rwa [show r + 1 + (m' + 1) = r + (m' + 1 + 1) by omega] at h

theorem bswapWord_bits {n : Nat} (hn : n ≤ 64) (h8 : n % 8 = 0) (a : BitVec n) :
    bswapWord n (enc (.bits n) a) = enc (.bits n) (bswapBits a) := by
  dsimp only [bswapWord]
  have hn8 : 8 * (n / 8) = n := by omega
  have h := bswapBytes_eq_go hn a (n / 8) 0 (by omega)
  have hz : UInt64.ofNat 0 = 0 := rfl
  simp only [Nat.mul_zero, hz, UInt64.shiftRight_zero] at h
  rw [Nat.zero_add] at h
  have hgo0 : (bswapBits.go a 0).toNat = 0 := rfl
  rw [hgo0, hz] at h
  rw [h]
  apply UInt64.toNat.inj
  have hgo_lt : (bswapBits.go a (n / 8)).toNat < 2 ^ n := by
    have hpow : 2 ^ (8 * (n / 8)) = 2 ^ n := congrArg (2 ^ ·) hn8
    rw [← hpow]
    exact (bswapBits.go a (n / 8)).isLt
  have hgo_lt64 : (bswapBits.go a (n / 8)).toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_le hgo_lt (Nat.pow_le_pow_right (by decide) hn)
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hgo_lt64, enc_bits_toNat hn]
  dsimp only [bswapBits]
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hgo_lt]

private theorem u64_bne_zero_eq (y : UInt64) : (y != 0) = decide (y.toNat ≠ 0) := by
  cases h : y == 0
  · have hne : y.toNat ≠ 0 := by
      intro heq
      have htr : (y == 0) = true := beq_iff_eq.mpr (UInt64.toNat.inj heq)
      rw [htr] at h; contradiction
    simp [bne, h, hne]
  · have heq : y.toNat = 0 := congrArg UInt64.toNat (beq_iff_eq.mp h)
    simp [bne, h, heq]

private theorem clzAux_toNat : ∀ (k : Nat), k ≤ 64 → ∀ (x : UInt64), x.toNat < 2 ^ k →
    (clzAux k x).toNat = if x.toNat = 0 then k else k - (x.toNat.log2 + 1)
  | 0, _, x, hx => by
    have hx0 : x.toNat = 0 := by omega
    simp [clzAux, hx0]
  | k + 1, hk, x, hx => by
    dsimp only [clzAux]
    have hk64 : k < 64 := by omega
    have hval : ((x >>> UInt64.ofNat k) &&& (1 : UInt64)).toNat = (x.toNat / 2 ^ k) % 2 := by
      rw [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hk64,
        Nat.shiftRight_eq_div_pow, show (1 : UInt64).toNat = 2 ^ 1 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
    rw [u64_bne_zero_eq, hval]
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    by_cases hhi : 2 ^ k ≤ x.toNat
    · have hq : x.toNat / 2 ^ k = 1 := by
        have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
        have h1 : 1 ≤ x.toNat / 2 ^ k := Nat.div_pos hhi hp
        have h2 : x.toNat / 2 ^ k < 2 := by rw [Nat.div_lt_iff_lt_mul hp]; omega
        omega
      have hx0 : x.toNat ≠ 0 := by have := Nat.pow_pos (a := 2) (n := k) (by decide); omega
      have hlog : x.toNat.log2 = k := by
        have hle : k ≤ x.toNat.log2 := (Nat.le_log2 hx0).mpr hhi
        have hlt : x.toNat.log2 < k + 1 := (Nat.log2_lt hx0).mpr hx
        omega
      simp [hq, hx0, hlog]
    · have hq : x.toNat / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
      simp only [hq, Nat.zero_mod, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      have hx_lt : x.toNat < 2 ^ k := by omega
      have ih := clzAux_toNat k (by omega) x hx_lt
      have ih_le : (clzAux k x).toNat ≤ k := by rw [ih]; split <;> omega
      rw [UInt64.toNat_add, UInt64.toNat_one, ih, Nat.mod_eq_of_lt (by omega)]
      by_cases hx0 : x.toNat = 0
      · simp [hx0]; omega
      · have hlog : x.toNat.log2 < k := (Nat.log2_lt hx0).mpr hx_lt
        simp [hx0]; omega

private theorem clzAux_lt_pow {n : Nat} (hn : n ≤ 64) {x : UInt64} (hx : x.toNat < 2 ^ n)
    (hnpos : 0 < n) : (clzAux n x).toNat < 2 ^ n := by
  rw [clzAux_toNat n hn x hx]
  have hle : n < 2 ^ n := Nat.lt_two_pow_self
  split <;> omega

theorem clzAux_eq {n : Nat} (hn : n ≤ 64) (a : BitVec n) :
    clzAux n (enc (.bits n) a) &&& mask64 n = enc (.bits n) a.clz := by
  by_cases hn0 : n = 0
  · subst hn0
    have ha : a = 0#0 := Subsingleton.elim a 0#0
    subst ha
    apply UInt64.toNat.inj
    simp [clzAux, enc_bits_toNat (by decide : 0 ≤ 64), Subsingleton.elim _ (0#0)]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    have ha_lt : (enc (.bits n) a).toNat < 2 ^ n := by rw [enc_bits_toNat hn]; exact a.isLt
    rw [and_mask64_eq_of_lt hn (clzAux_lt_pow hn ha_lt hnpos)]
    apply UInt64.toNat.inj
    rw [clzAux_toNat n hn _ ha_lt, enc_bits_toNat hn, enc_bits_toNat hn, BitVec.toNat_clz]
    by_cases ha0 : a = 0#n
    · subst ha0; simp
    · have hne : a.toNat ≠ 0 := fun h => ha0 (BitVec.eq_of_toNat_eq h)
      simp [ha0, hne]

private theorem clzAux_toNat_le : ∀ (k : Nat), k ≤ 64 → ∀ (x : UInt64), (clzAux k x).toNat ≤ k
  | 0, _, _ => by simp [clzAux]
  | k + 1, hk, x => by
    dsimp only [clzAux]
    split
    · simp
    · have ih := clzAux_toNat_le k (by omega) x
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
      omega

private theorem bv_getLsbD_eq_bit {w : Nat} (x : BitVec w) {i : Nat} (hi : i < w) :
    x.getLsbD i = decide ((x.toNat / 2 ^ i) % 2 ≠ 0) := by
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, Nat.testBit,
    ← Nat.shiftRight_eq_div_pow, Nat.and_comm 1 _, Nat.and_two_pow_sub_one_eq_mod (n := 1)]
  cases Nat.mod_two_eq_zero_or_one (x.toNat >>> i) with
  | inl h => simp [h]
  | inr h => simp [h]

private theorem clzAux_getLsbD {n : Nat} (hn : n ≤ 64) (x : BitVec n) :
    ∀ k ≤ n, (clzAux k (enc (.bits n) x)).toNat =
      match k with
      | 0 => 0
      | k' + 1 => if x.getLsbD k' then 0 else 1 + (clzAux k' (enc (.bits n) x)).toNat := by
  intro k hk
  cases k with
  | zero => rfl
  | succ k' =>
    dsimp only [clzAux]
    have hk64 : k' < 64 := by omega
    have hval : ((enc (.bits n) x >>> UInt64.ofNat k') &&& (1 : UInt64)).toNat =
        (x.toNat / 2 ^ k') % 2 := by
      rw [UInt64.toNat_and, UInt64.toNat_shiftRight, enc_bits_toNat hn, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega : k' < 2 ^ 64), Nat.mod_eq_of_lt hk64,
        Nat.shiftRight_eq_div_pow, show (1 : UInt64).toNat = 2 ^ 1 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
    rw [u64_bne_zero_eq, hval, ← bv_getLsbD_eq_bit x (by omega : k' < n)]
    cases hb : x.getLsbD k'
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hle := clzAux_toNat_le k' (by omega) (enc (.bits n) x)
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    · simp

private theorem ctzAux_toNat_le : ∀ (k : Nat), k ≤ 64 → ∀ (x : UInt64), (ctzAux k x).toNat ≤ k
  | 0, _, _ => by simp [ctzAux]
  | k + 1, hk, x => by
    dsimp only [ctzAux]
    split
    · simp
    · have ih := ctzAux_toNat_le k (by omega) (x >>> 1)
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
      omega

private theorem ctzAux_eq_clzAux_rev {n : Nat} (hn : n ≤ 64) (x : BitVec n) :
    ∀ k ≤ n, (ctzAux k (enc (.bits n) x >>> UInt64.ofNat (n - k))).toNat =
      (clzAux k (enc (.bits n) x.reverse)).toNat
  | 0, _ => rfl
  | k + 1, hk => by
    rw [clzAux_getLsbD hn x.reverse (k + 1) hk]
    dsimp only
    rw [BitVec.getLsbD_reverse, BitVec.getMsbD]
    dsimp only [ctzAux]
    have hlt : k < n := by omega
    have hnk64 : n - (k + 1) < 64 := by omega
    have hval : ((enc (.bits n) x >>> UInt64.ofNat (n - (k + 1))) &&& (1 : UInt64)).toNat =
        (x.toNat / 2 ^ (n - 1 - k)) % 2 := by
      rw [UInt64.toNat_and, UInt64.toNat_shiftRight, enc_bits_toNat hn, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega : n - (k + 1) < 2 ^ 64), Nat.mod_eq_of_lt hnk64,
        Nat.shiftRight_eq_div_pow, show (1 : UInt64).toNat = 2 ^ 1 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, show n - (k + 1) = n - 1 - k by omega]
    rw [u64_bne_zero_eq, hval, ← bv_getLsbD_eq_bit x (by omega : n - 1 - k < n)]
    simp only [hlt, decide_true, Bool.true_and]
    cases x.getLsbD (n - 1 - k)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hle := ctzAux_toNat_le k (by omega)
        ((enc (.bits n) x >>> UInt64.ofNat (n - (k + 1))) >>> 1)
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
      cases k with
      | zero => rfl
      | succ k' =>
        have hnk_lt64 : n - (k' + 1) < 64 := by omega
        have hshr1 : (enc (.bits n) x >>> UInt64.ofNat (n - (k' + 1 + 1))) >>> 1 =
            enc (.bits n) x >>> UInt64.ofNat (n - (k' + 1)) := by
          apply UInt64.toNat.inj
          rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftRight, UInt64.toNat_shiftRight,
            enc_bits_toNat hn, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
            show (1 : UInt64).toNat % 64 = 1 by decide,
            Nat.mod_eq_of_lt (by omega : n - (k' + 1 + 1) < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : n - (k' + 1) < 2 ^ 64),
            Nat.mod_eq_of_lt hnk64, Nat.mod_eq_of_lt hnk_lt64,
            Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
            Nat.div_div_eq_div_mul, ← Nat.pow_add,
            show n - (k' + 1 + 1) + 1 = n - (k' + 1) by omega]
        rw [hshr1, ctzAux_eq_clzAux_rev hn x (k' + 1) (by omega)]
    · simp

theorem ctzAux_eq {n : Nat} (hn : n ≤ 64) (a : BitVec n) :
    ctzAux n (enc (.bits n) a) &&& mask64 n = enc (.bits n) a.reverse.clz := by
  have h := ctzAux_eq_clzAux_rev hn a n (Nat.le_refl n)
  have hz : UInt64.ofNat 0 = 0 := rfl
  rw [Nat.sub_self, hz, UInt64.shiftRight_zero] at h
  have hclz := congrArg UInt64.toNat (clzAux_eq hn a.reverse)
  by_cases hn0 : n = 0
  · subst hn0
    have ha : a = 0#0 := Subsingleton.elim a 0#0
    subst ha
    apply UInt64.toNat.inj
    simp [ctzAux, enc_bits_toNat (by decide : 0 ≤ 64), Subsingleton.elim _ (0#0)]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hlt_n : (ctzAux n (enc (.bits n) a)).toNat < 2 ^ n :=
      Nat.lt_of_le_of_lt (ctzAux_toNat_le n hn _) Nat.lt_two_pow_self
    rw [and_mask64_eq_of_lt hn hlt_n]
    apply UInt64.toNat.inj
    rw [h, ← hclz, and_mask64_toNat hn,
      Nat.mod_eq_of_lt (clzAux_lt_pow hn (by rw [enc_bits_toNat hn]; exact a.reverse.isLt) hnpos)]

private theorem popcntAux_toNat_le : ∀ (k : Nat), k ≤ 64 → ∀ (x : UInt64), (popcntAux k x).toNat ≤ k
  | 0, _, _ => by simp [popcntAux]
  | k + 1, hk, x => by
    dsimp only [popcntAux]
    have h1 : (x &&& (1 : UInt64)).toNat ≤ 1 := by
      rw [UInt64.toNat_and, show (1 : UInt64).toNat = 2 ^ 1 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
      omega
    have ih := popcntAux_toNat_le k (by omega) (x >>> 1)
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem popcntAux_add_step : ∀ (k : Nat), k ≤ 64 → ∀ (x : UInt64),
    (popcntAux (k + 1) x).toNat = (popcntAux k x).toNat + (x.toNat.testBit k).toNat
  | 0, _, x => by
    dsimp only [popcntAux]
    have h1 : (x &&& (1 : UInt64)).toNat = (x.toNat.testBit 0).toNat := by
      rw [UInt64.toNat_and, show (1 : UInt64).toNat = 2 ^ 1 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_zero]
      cases Nat.mod_two_eq_zero_or_one x.toNat with
      | inl h => simp [h]
      | inr h => simp [h]
    rw [UInt64.toNat_add, UInt64.toNat_zero, Nat.add_zero,
      Nat.mod_eq_of_lt (by rw [h1]; cases x.toNat.testBit 0 <;> decide), h1, Nat.zero_add]
  | k + 1, hk, x => by
    rw [show popcntAux (k + 1 + 1) x = (x &&& (1 : UInt64)) + popcntAux (k + 1) (x >>> 1) from rfl]
    rw [show popcntAux (k + 1) x = (x &&& (1 : UInt64)) + popcntAux k (x >>> 1) from rfl]
    have ih := popcntAux_add_step k (by omega) (x >>> 1)
    have hshr1 : (x >>> 1).toNat = x.toNat / 2 := by
      rw [UInt64.toNat_shiftRight, show (1 : UInt64).toNat % 64 = 1 by decide,
        Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have hle1 : (x &&& (1 : UInt64)).toNat ≤ 1 := by
      rw [UInt64.toNat_and, show (1 : UInt64).toNat = 2 ^ 1 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
      omega
    have hle_k1 := popcntAux_toNat_le (k + 1) hk (x >>> 1)
    have hle_k := popcntAux_toNat_le k (by omega) (x >>> 1)
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), UInt64.toNat_add,
      Nat.mod_eq_of_lt (by omega), ih, Nat.testBit_succ, ← hshr1, Nat.add_assoc]

private theorem cpopNatRec_eq {n : Nat} (hn : n ≤ 64) (a : BitVec n) :
    ∀ (k : Nat), k ≤ n → ∀ acc : Nat,
      a.cpopNatRec k acc = acc + (popcntAux k (enc (.bits n) a)).toNat
  | 0, _, acc => by dsimp only [BitVec.cpopNatRec, popcntAux]; simp
  | k + 1, hk, acc => by
    have hbit : a.getLsbD k = a.toNat.testBit k := by
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
    rw [BitVec.cpopNatRec, cpopNatRec_eq hn a k (by omega),
      popcntAux_add_step k (by omega) (enc (.bits n) a), enc_bits_toNat hn, hbit]
    omega

theorem popcntAux_eq {n : Nat} (hn : n ≤ 64) (a : BitVec n) :
    popcntAux n (enc (.bits n) a) &&& mask64 n = enc (.bits n) a.cpop := by
  by_cases hn0 : n = 0
  · subst hn0
    have ha : a = 0#0 := Subsingleton.elim a 0#0
    subst ha
    apply UInt64.toNat.inj
    simp [popcntAux, enc_bits_toNat (by decide : 0 ≤ 64), Subsingleton.elim _ (0#0)]
  · have hlt_n : (popcntAux n (enc (.bits n) a)).toNat < 2 ^ n :=
      Nat.lt_of_le_of_lt (popcntAux_toNat_le n hn _) Nat.lt_two_pow_self
    rw [and_mask64_eq_of_lt hn hlt_n]
    apply UInt64.toNat.inj
    rw [enc_bits_toNat hn, BitVec.toNat_cpop, cpopNatRec_eq hn a n (Nat.le_refl n) 0,
      Nat.zero_add]

end LeanQbe.T.FastInterp
