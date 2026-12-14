module

public import LeanQbe.T.FastInterp.Word
public import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.BitVec
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.FrameCalc.WnfLemmas
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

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
  cases t <;> simp [Ty.wordSupported]

theorem Ty.wordWidth_le64 {t : Ty} (ht : t.wordSupported = true) : t.wordWidth ≤ 64 := by
  cases t <;> simp [Ty.wordSupported, Ty.wordWidth] at ht ⊢; exact ht

theorem Ty.hasFloat_eq_false_of_wordSupported {t : Ty} (ht : t.wordSupported = true) :
    t.hasFloat = false := by
  cases t <;> first | rfl | simp [Ty.wordSupported] at ht

theorem Ty.wordWidth_eq_size {t : Ty} (ht : t.wordSupported = true) : t.wordWidth = t.size := by
  cases t <;> first | rfl | simp [Ty.wordSupported] at ht

theorem enc_bool (b : Bool) : enc .bool b = if b then 1 else 0 := rfl

theorem enc_bool_toNat (b : Bool) : (enc .bool b).toNat = b.toNat := by
  cases b <;> decide

theorem enc_bits {n : Nat} (x : BitVec n) : enc (.bits n) x = UInt64.ofNat x.toNat := rfl

theorem enc_bits_toNat {n : Nat} (hn : n ≤ 64) (x : BitVec n) :
    (enc (.bits n) x).toNat = x.toNat := by
  rw [enc_bits, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hn))

theorem enc_lt {t : Ty} (ht : t.wordSupported = true) (x : Val t) :
    (enc t x).toNat < 2 ^ t.wordWidth := by
  cases t with
  | bool => rw [enc_bool_toNat]; cases x <;> decide
  | bits n =>
    simp only [Ty.wordSupported, decide_eq_true_eq] at ht
    rw [enc_bits_toNat ht]; exact x.isLt
  | float _ | pair _ _ => simp [Ty.wordSupported] at ht

theorem enc_lt_pow64 {t : Ty} (ht : t.wordSupported = true) (x : Val t) :
    (enc t x).toNat < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (enc_lt ht x) (Nat.pow_le_pow_right (by decide) (Ty.wordWidth_le64 ht))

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
  | float _ | pair _ _ => simp [Ty.wordSupported] at ht

theorem encWordTup_inj : {ts : List Ty} → (hts : ∀ t ∈ ts, t.wordSupported = true) →
    {xs ys : Tup Val ts} → encWordTup xs = encWordTup ys → xs = ys
  | [], _, (), (), _ => rfl
  | t :: ts, hts, (x, xs), (y, ys), h => by
    simp only [encWordTup, Prod.mk.injEq] at h
    exact Prod.ext (enc_inj (hts t (by simp)) h.1)
      (encWordTup_inj (fun u hu => hts u (by simp [hu])) h.2)

/-! ## Private `UInt64` Shift/Mask Helpers -/

private theorem u64_shr_ofNat (x : UInt64) {k : Nat} (hk : k < 64) :
    (x >>> UInt64.ofNat k).toNat = x.toNat / 2 ^ k := by
  rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]

private theorem u64_shr_ofNat_add (x : UInt64) {a b : Nat} (hab : a + b < 64) :
    (x >>> UInt64.ofNat a) >>> UInt64.ofNat b = x >>> UInt64.ofNat (a + b) := by
  apply UInt64.toNat.inj
  rw [u64_shr_ofNat _ (by omega), u64_shr_ofNat _ (by omega), u64_shr_ofNat _ hab,
    Nat.div_div_eq_div_mul, ← Nat.pow_add]

private theorem u64_and1_toNat (x : UInt64) : (x &&& (1 : UInt64)).toNat = x.toNat % 2 := by
  wnf_omega

private theorem enc_bits_toBitVec {n : Nat} (hn : n ≤ 64) (a : BitVec n) :
    (enc (.bits n) a).toBitVec = a.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toNat_toBitVec, enc_bits_toNat hn, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hn))]

private theorem u64_mod_ofNat_enc {n : Nat} (hn0 : 0 < n) (hn : n ≤ 64) (b : BitVec n) :
    enc (.bits n) b % UInt64.ofNat n = UInt64.ofNat (b.toNat % n) := by
  have hlt : b.toNat % n < n := Nat.mod_lt _ hn0
  apply UInt64.toNat.inj
  rw [UInt64.toNat_mod, enc_bits_toNat hn, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b.toNat % n < 2 ^ 64)]

/-! ## Mask & Sign-Extension Lemmas -/

theorem mask64_toNat {n : Nat} (hn : n ≤ 64) : (mask64 n).toNat = 2 ^ n - 1 := by
  dsimp only [mask64]
  by_cases h64 : n ≥ 64
  · have hn64 : n = 64 := by omega
    subst hn64; decide
  · have hlt : n < 64 := by omega
    simp only [h64, ↓reduceIte]
    have hpow1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
    have hsh : ((1 : UInt64) <<< UInt64.ofNat n).toNat = 2 ^ n := by
      rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat', UInt64.toNat_one,
        Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hlt, Nat.shiftLeft_eq,
        Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hlt)]
    rw [UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le, hsh, UInt64.toNat_one]; omega), hsh, UInt64.toNat_one]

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
  wnf_omega

theorem u64_ofNat_smod_64 {k : Nat} (hk : k < 64) :
    (UInt64.ofNat k).toInt64.toBitVec.smod (64 : BitVec 64) = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_smod, UInt64.toBitVec_toInt64]
  have hbv : (UInt64.ofNat k).toBitVec = BitVec.ofNat 64 k := by wnf_omega
  have h1 : (BitVec.ofNat 64 k).toInt = (k : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; wnf_bv
  rw [hbv, h1, show (64 : BitVec 64).toInt = 64 by decide,
    Int.fmod_eq_emod_of_nonneg _ (by omega), Int.emod_eq_of_lt (by omega) (by omega)]

theorem sextWord_64_toBitVec {m : Nat} (hm0 : 0 < m) (hm : m ≤ 64) (a : BitVec m) :
    (sextWord m 64 (enc (.bits m) a)).toBitVec = a.signExtend 64 := by
  dsimp only [sextWord]
  simp only [beq_false_of_ne (by omega : m ≠ 0), Bool.false_eq_true, ↓reduceIte]
  rw [and_mask64_eq_of_lt (by decide) (UInt64.toNat_lt_size _),
    Int64.toBitVec_toUInt64, Int64.toBitVec_shiftRight, UInt64.toBitVec_toInt64,
    UInt64.toBitVec_shiftLeft, u64_ofNat_smod_64 (by omega), u64_ofNat_mod_64 (by omega),
    enc_bits_toBitVec hm]
  have hbv : a.setWidth 64 <<< BitVec.ofNat 64 (64 - m) = a.setWidth 64 <<< (64 - m) := by
    rw [BitVec.shiftLeft_eq']; congr 1; wnf_omega
  have hlsb : (a.setWidth 64 <<< (64 - m)).msb = a.msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth]
    simp [show ¬ (63 < 64 - m) by omega, show 63 - (64 - m) = m - 1 by omega,
      show m - 1 < 64 by omega]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_sshiftRight', BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 64 - m < 2 ^ 64), BitVec.getLsbD_signExtend, hbv, hlsb]
  simp only [show ¬ (64 ≤ i) by omega, decide_false, Bool.not_false, Bool.true_and,
    BitVec.getLsbD_shiftLeft, hi, decide_true]
  by_cases hlt : 64 - m + i < 64
  · simp only [hlt, ↓reduceIte, show ¬ (64 - m + i < 64 - m) by omega, decide_false,
      Bool.not_false, Bool.true_and, BitVec.getLsbD_setWidth,
      show 64 - m + i - (64 - m) = i by omega, hi, decide_true, show i < m by omega]
  · simp only [hlt, ↓reduceIte, show ¬ i < m by omega]

theorem sextWord_64_toInt {m : Nat} (hm0 : 0 < m) (hm : m ≤ 64) (a : BitVec m) :
    (sextWord m 64 (enc (.bits m) a)).toInt64.toInt = a.toInt := by
  rw [← Int64.toInt_toBitVec, UInt64.toBitVec_toInt64, sextWord_64_toBitVec hm0 hm a,
    BitVec.toInt_signExtend_of_le hm]

theorem sextWord_eq_enc {m n : Nat} (hm : m ≤ 64) (hn : n ≤ 64) (hmn : m ≤ n)
    (a : BitVec m) :
    sextWord m n (enc (.bits m) a) = enc (.bits n) (a.signExtend n) := by
  by_cases hm0 : m = 0
  · subst hm0; have ha : a = 0#0 := Subsingleton.elim a 0#0; subst ha
    dsimp only [sextWord]; simp only [beq_self_eq_true, ↓reduceIte]
    apply UInt64.toNat.inj
    rw [UInt64.toNat_zero, enc_bits_toNat hn, BitVec.signExtend_eq_setWidth_of_msb_false (by rfl)]
    simp
  · have h64 : sextWord m n (enc (.bits m) a) = sextWord m 64 (enc (.bits m) a) &&& mask64 n := by
      dsimp only [sextWord]
      simp only [beq_false_of_ne hm0, Bool.false_eq_true, ↓reduceIte]
      rw [and_mask64_eq_of_lt (Nat.le_refl 64) (UInt64.toNat_lt_size _)]
    rw [h64]
    apply UInt64.toNat.inj
    rw [and_mask64_toNat hn, enc_bits_toNat hn, ← UInt64.toNat_toBitVec,
      sextWord_64_toBitVec (Nat.pos_of_ne_zero hm0) hm a]
    have hsw : (a.signExtend 64).setWidth n = a.signExtend n := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, BitVec.getLsbD_signExtend]
      simp only [hi, decide_true, Bool.true_and, show i < 64 by omega]
    rw [← hsw, BitVec.toNat_setWidth]

/-! ## Wide Multiplication (`mulHi64`, `smulHi64`, `umulHiWord`, `smulHiWord`) -/

private theorem u64_and_fff_toNat (x : UInt64) : (x &&& 0xFFFFFFFF).toNat = x.toNat % 2 ^ 32 := by
  wnf_omega

private theorem u64_shr32_toNat (x : UInt64) : (x >>> 32).toNat = x.toNat / 2 ^ 32 := by
  wnf_omega

theorem mulHi64_toNat (a b : UInt64) :
    (mulHi64 a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  dsimp only [mulHi64]
  have ha : a.toNat < 2 ^ 64 := a.toNat_lt_size
  have hb : b.toNat < 2 ^ 64 := b.toNat_lt_size
  have h32_64 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
  let a0 := a.toNat % 2 ^ 32; let a1 := a.toNat / 2 ^ 32
  let b0 := b.toNat % 2 ^ 32; let b1 := b.toNat / 2 ^ 32
  have ha0 : a0 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have ha1 : a1 < 2 ^ 32 := by omega
  have hb0 : b0 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hb1 : b1 < 2 ^ 32 := by omega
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
  let midN := a0 * b0 / 2 ^ 32 + (a0 * b1) % 2 ^ 32 + (a1 * b0) % 2 ^ 32
  have hmid_val :
      ((((a &&& (0xFFFFFFFF : UInt64)) * (b &&& (0xFFFFFFFF : UInt64))) >>> 32) +
        (((a &&& (0xFFFFFFFF : UInt64)) * (b >>> 32)) &&& (0xFFFFFFFF : UInt64)) +
        (((a >>> 32) * (b &&& (0xFFFFFFFF : UInt64))) &&& (0xFFFFFFFF : UInt64))).toNat =
      midN := by
    rw [UInt64.toNat_add, UInt64.toNat_add, u64_shr32_toNat, u64_and_fff_toNat,
      u64_and_fff_toNat, hp00, hp01, hp10]
    rw [Nat.mod_eq_of_lt (by omega : a0 * b0 / 2 ^ 32 + a0 * b1 % 2 ^ 32 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have hprod : a.toNat * b.toNat =
      (a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32 + midN / 2 ^ 32) * 2 ^ 64 +
      ((midN % 2 ^ 32) * 2 ^ 32 + (a0 * b0) % 2 ^ 32) := by
    have h00 : a0 * b0 = (a0 * b0 / 2 ^ 32) * 2 ^ 32 + (a0 * b0) % 2 ^ 32 := by omega
    have hmid : midN = (midN / 2 ^ 32) * 2 ^ 32 + midN % 2 ^ 32 := by omega
    have hstep1 : a.toNat * b.toNat =
        a1 * b1 * 2 ^ 64 + (a0 * b1 + a1 * b0) * 2 ^ 32 + a0 * b0 := by
      rw [show a.toNat = a1 * 2 ^ 32 + a0 by omega, show b.toNat = b1 * 2 ^ 32 + b0 by omega]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; rw [← h32_64]; ac_rfl
    have hstep2 : a0 * b1 + a1 * b0 =
        (a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32) * 2 ^ 32 +
          (a0 * b1 % 2 ^ 32 + a1 * b0 % 2 ^ 32) := by omega
    conv => lhs; rw [hstep1, hstep2, h00]
    have hstep3 :
        a1 * b1 * 2 ^ 64 +
            ((a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32) * 2 ^ 32 +
              (a0 * b1 % 2 ^ 32 + a1 * b0 % 2 ^ 32)) * 2 ^ 32 +
            ((a0 * b0 / 2 ^ 32) * 2 ^ 32 + a0 * b0 % 2 ^ 32) =
        (a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32) * 2 ^ 64 +
          midN * 2 ^ 32 + a0 * b0 % 2 ^ 32 := by
      simp only [midN, Nat.add_mul, Nat.mul_assoc, ← h32_64]; ac_rfl
    conv => lhs; rw [hstep3, hmid]
    simp only [Nat.add_mul, Nat.mul_assoc, ← h32_64]; ac_rfl
  have hq : (a.toNat * b.toNat) / 2 ^ 64 =
      a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32 + midN / 2 ^ 32 := by
    rw [hprod, Nat.mul_comm _ (2 ^ 64), Nat.mul_add_div (by decide : 0 < 2 ^ 64),
      Nat.div_eq_of_lt (by omega : (midN % 2 ^ 32) * 2 ^ 32 + (a0 * b0) % 2 ^ 32 < 2 ^ 64),
      Nat.add_zero]
  have hq_lt : a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32 + midN / 2 ^ 32 < 2 ^ 64 :=
    hq ▸ Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt ha hb)
  rw [hq, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, hp11,
    u64_shr32_toNat, hp01, u64_shr32_toNat, hp10, u64_shr32_toNat, hmid_val]
  rw [Nat.mod_eq_of_lt (by omega : a1 * b1 + a0 * b1 / 2 ^ 32 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32 < 2 ^ 64),
    Nat.mod_eq_of_lt hq_lt]

private theorem combine_hi_toNat {n p : Nat} (hn0 : 0 < n) (hn64 : n < 64)
    (lo hi : UInt64) (hlo : lo.toNat = p % 2 ^ 64) (hhi : hi.toNat = p / 2 ^ 64) :
    (((lo >>> UInt64.ofNat n) ||| (hi <<< UInt64.ofNat (64 - n))) &&& mask64 n).toNat =
      (p / 2 ^ n) % 2 ^ n := by
  have hn : n ≤ 64 := Nat.le_of_lt hn64
  rw [and_mask64_toNat hn, UInt64.toNat_or, u64_shr_ofNat _ hn64, UInt64.toNat_shiftLeft,
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 64 - n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 64 - n < 64), Nat.shiftLeft_eq, hlo, hhi]
  have h64 : 2 ^ 64 = 2 ^ n * 2 ^ (64 - n) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hn]
  have hdiv_eq : p / 2 ^ n = (p / 2 ^ 64) * 2 ^ (64 - n) + (p % 2 ^ 64) / 2 ^ n := by
    have hp1 : p = 2 ^ n * ((p / 2 ^ 64) * 2 ^ (64 - n)) + p % 2 ^ 64 := by
      rw [show 2 ^ n * ((p / 2 ^ 64) * 2 ^ (64 - n)) = (p / 2 ^ 64) * 2 ^ 64 by rw [h64]; ac_rfl]
      omega
    conv => lhs; rw [hp1]
    exact Nat.mul_add_div (Nat.pow_pos (by decide)) _ _
  have hlo_lt : (p % 2 ^ 64) / 2 ^ n < 2 ^ (64 - n) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), Nat.mul_comm, ← h64]
    exact Nat.mod_lt _ (by decide)
  have hhi_mod : ((p / 2 ^ 64) * 2 ^ (64 - n)) % 2 ^ 64 =
      ((p / 2 ^ 64) % 2 ^ n) * 2 ^ (64 - n) := by
    rw [h64, Nat.mul_mod_mul_right]
  rw [hhi_mod, Nat.or_comm, ← Nat.shiftLeft_eq ((p / 2 ^ 64) % 2 ^ n) (64 - n),
    ← Nat.shiftLeft_add_eq_or_of_lt hlo_lt, Nat.shiftLeft_eq, ← hhi_mod,
    Nat.add_mod, Nat.mod_mod_of_dvd _ ⟨2 ^ (64 - n), h64⟩, ← Nat.add_mod, ← hdiv_eq]

theorem umulHiWord_eq {n : Nat} (hn : n ≤ 64) (a b : BitVec n) :
    umulHiWord n (enc (.bits n) a) (enc (.bits n) b) =
      enc (.bits n) (BitVec.ofNat n (a.toNat * b.toNat / 2 ^ n)) := by
  by_cases hn0 : n = 0
  · subst hn0; dsimp only [umulHiWord]; simp only [beq_self_eq_true, ↓reduceIte]
    apply UInt64.toNat.inj; simp [enc_bits_toNat (by decide : 0 ≤ 64), Nat.mod_one]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    by_cases hn64 : n = 64
    · subst hn64; dsimp only [umulHiWord]
      simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte,
        show (64 : Nat) ≥ 64 by decide]
      apply UInt64.toNat.inj
      rw [mulHi64_toNat, enc_bits_toNat (Nat.le_refl 64), enc_bits_toNat (Nat.le_refl 64),
        enc_bits_toNat (Nat.le_refl 64), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt a.isLt b.isLt))]
    · have hnlt : n < 64 := by omega
      dsimp only [umulHiWord]
      simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte, show ¬ (n ≥ 64) by omega]
      apply UInt64.toNat.inj
      have hlo : (enc (.bits n) a * enc (.bits n) b).toNat = (a.toNat * b.toNat) % 2 ^ 64 := by
        rw [UInt64.toNat_mul, enc_bits_toNat hn, enc_bits_toNat hn]
      have hhi : (mulHi64 (enc (.bits n) a) (enc (.bits n) b)).toNat =
          (a.toNat * b.toNat) / 2 ^ 64 := by
        rw [mulHi64_toNat, enc_bits_toNat hn, enc_bits_toNat hn]
      rw [combine_hi_toNat hnpos hnlt _ _ hlo hhi, enc_bits_toNat hn, BitVec.toNat_ofNat]

private theorem ui64_lt_zero_iff_msb (x : UInt64) : (x.toInt64 < 0) ↔ x.toBitVec.msb = true := by
  show x.toBitVec.slt 0#64 = true ↔ x.toBitVec.msb = true
  rw [BitVec.slt_zero_eq_msb]

private theorem bv64_toNat_eq_toInt_emod (x : BitVec 64) :
    (x.toNat : Int) = x.toInt % (2 ^ 64 : Int) := by
  rw [BitVec.toInt_eq_msb_cond]
  have hlt : (x.toNat : Int) < (2 ^ 64 : Int) := by exact_mod_cast x.isLt
  cases x.msb <;> simp <;> omega

theorem smulHi64_toBitVec (a b : UInt64) :
    (smulHi64 a b).toBitVec =
      (BitVec.ofInt 128 (a.toInt64.toInt * b.toInt64.toInt)).extractLsb' 64 64 := by
  dsimp only [smulHi64]
  have h128 := smulw_toInt a.toBitVec b.toBitVec
  rw [show (64 + 64 : Nat) = 128 from rfl] at h128
  let sa : Int := if a.toBitVec.msb then 1 else 0
  let sb : Int := if b.toBitVec.msb then 1 else 0
  have hint : ∀ x : UInt64,
      x.toInt64.toInt = (x.toNat : Int) - (if x.toBitVec.msb then (1 : Int) else 0) * 2 ^ 64 := by
    intro x; rw [← Int64.toInt_toBitVec, UInt64.toBitVec_toInt64, BitVec.toInt_eq_msb_cond]
    cases x.toBitVec.msb <;> simp [UInt64.toNat_toBitVec]
  have hdiv : ((mulHi64 a b).toNat : Int) * (2 ^ 64 : Int) + ((a * b).toNat : Int) =
      (a.toNat : Int) * (b.toNat : Int) := by
    have hnat : (mulHi64 a b).toNat * 2 ^ 64 + (a * b).toNat = a.toNat * b.toNat := by
      rw [mulHi64_toNat, UInt64.toNat_mul]; omega
    exact_mod_cast hnat
  have hext_int :
      (BitVec.extractLsb' 64 64
        (BitVec.ofInt 128 (a.toInt64.toInt * b.toInt64.toInt))).toInt =
      ((mulHi64 a b).toNat : Int) - sa * (b.toNat : Int) - sb * (a.toNat : Int) +
        sa * sb * (2 ^ 64 : Int) := by
    apply (Int.mul_eq_mul_right_iff (by decide : (2 ^ 64 : Int) ≠ 0)).mp
    have hexp : a.toInt64.toInt * b.toInt64.toInt =
        (a.toNat : Int) * (b.toNat : Int) -
          (sa * (b.toNat : Int) + sb * (a.toNat : Int)) * (2 ^ 64 : Int) +
          sa * sb * (2 ^ 64 : Int) * (2 ^ 64 : Int) := by
      rw [hint a, hint b, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have h1 : sa * (2 ^ 64 : Int) * (sb * (2 ^ 64 : Int)) =
          sa * sb * (2 ^ 64 : Int) * (2 ^ 64 : Int) := by ac_rfl
      have h2 : sa * (2 ^ 64 : Int) * (b.toNat : Int) +
          (a.toNat : Int) * (sb * (2 ^ 64 : Int)) =
          (sa * (b.toNat : Int) + sb * (a.toNat : Int)) * (2 ^ 64 : Int) := by
        rw [Int.add_mul]; ac_rfl
      change _ = _; dsimp only [sa, sb] at h1 h2 ⊢; omega
    have h128' : (BitVec.extractLsb' 64 64
          (BitVec.ofInt 128 (a.toInt64.toInt * b.toInt64.toInt))).toInt * (2 ^ 64 : Int) +
        ((a * b).toNat : Int) = a.toInt64.toInt * b.toInt64.toInt := h128
    have hrhs : (((mulHi64 a b).toNat : Int) - sa * (b.toNat : Int) - sb * (a.toNat : Int) +
          sa * sb * (2 ^ 64 : Int)) * (2 ^ 64 : Int) =
        a.toInt64.toInt * b.toInt64.toInt - ((a * b).toNat : Int) := by
      rw [hexp, ← hdiv]; simp only [Int.add_mul, Int.sub_mul]; omega
    omega
  apply BitVec.eq_of_toNat_eq
  have hmod_sub : ∀ (x y : UInt64),
      ((x - y).toNat : Int) = ((x.toNat : Int) - (y.toNat : Int)) % (2 ^ 64 : Int) := by
    intro x y; rw [UInt64.toNat_sub, Int.natCast_emod]
    have hx : x.toNat < 2 ^ 64 := x.toNat_lt_size
    have hy : y.toNat < 2 ^ 64 := y.toNat_lt_size
    rw [show ((2 ^ 64 - y.toNat + x.toNat : Nat) : Int) =
      (2 ^ 64 : Int) + ((x.toNat : Int) - (y.toNat : Int)) by omega,
      show ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) by decide, Int.add_emod_left]
  have hmod_lhs : ((smulHi64 a b).toBitVec.toNat : Int) =
      (((mulHi64 a b).toNat : Int) - sa * (b.toNat : Int) - sb * (a.toNat : Int)) %
        (2 ^ 64 : Int) := by
    dsimp only [smulHi64]; rw [UInt64.toNat_toBitVec]
    have hhi_lt : ((mulHi64 a b).toNat : Int) < (2 ^ 64 : Int) := by
      exact_mod_cast (mulHi64 a b).toNat_lt_size
    cases ha : a.toBitVec.msb <;> cases hb : b.toBitVec.msb <;>
      simp only [ui64_lt_zero_iff_msb, ha, hb, ↓reduceIte, Bool.false_eq_true, sa, sb,
        Int.one_mul, Int.zero_mul, Int.sub_zero, hmod_sub, Int.emod_sub_emod]
    exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) hhi_lt).symm
  have hmod_rhs :
      (((BitVec.extractLsb' 64 64
        (BitVec.ofInt 128 (a.toInt64.toInt * b.toInt64.toInt))).toNat : Int)) =
      (((mulHi64 a b).toNat : Int) - sa * (b.toNat : Int) - sb * (a.toNat : Int)) %
        (2 ^ 64 : Int) := by
    rw [bv64_toNat_eq_toInt_emod, hext_int, Int.add_emod, Int.mul_emod_left, Int.add_zero,
      Int.emod_emod]
  exact Int.ofNat.inj (hmod_lhs.trans hmod_rhs.symm)

theorem smulHiWord_eq {n : Nat} (hn : n ≤ 64) (a b : BitVec n) :
    smulHiWord n (enc (.bits n) a) (enc (.bits n) b) =
      enc (.bits n) ((BitVec.ofInt (n + n) (a.toInt * b.toInt)).extractLsb' n n) := by
  by_cases hn0 : n = 0
  · subst hn0; dsimp only [smulHiWord]; simp only [beq_self_eq_true, ↓reduceIte]
    apply UInt64.toNat.inj
    simp [enc_bits_toNat (by decide : 0 ≤ 64), Subsingleton.elim _ (0#0)]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    by_cases hn64 : n = 64
    · subst hn64; dsimp only [smulHiWord]
      simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte,
        show (64 : Nat) ≥ 64 by decide]
      have h64 : ∀ x : BitVec 64, (enc (.bits 64) x).toInt64.toInt = x.toInt := fun x => by
        rw [← Int64.toInt_toBitVec, UInt64.toBitVec_toInt64, enc_bits_toBitVec (Nat.le_refl 64),
          BitVec.setWidth_eq]
      apply UInt64.toNat.inj
      rw [← UInt64.toNat_toBitVec, smulHi64_toBitVec, h64 a, h64 b, enc_bits_toNat (Nat.le_refl 64)]
    · have hnlt : n < 64 := by omega
      dsimp only [smulHiWord]
      simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte, show ¬ (n ≥ 64) by omega]
      let sa := sextWord n 64 (enc (.bits n) a)
      let sb := sextWord n 64 (enc (.bits n) b)
      let p128 : Nat := (BitVec.ofInt 128 (a.toInt * b.toInt)).toNat
      have hsa : sa.toInt64.toInt = a.toInt := sextWord_64_toInt hnpos hn a
      have hsb : sb.toInt64.toInt = b.toInt := sextWord_64_toInt hnpos hn b
      have hp_int : (p128 : Int) = (a.toInt * b.toInt) % (2 ^ 128 : Int) := by
        dsimp only [p128]; rw [BitVec.toNat_ofInt]
        exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
      have hlo : (sa * sb).toNat = p128 % 2 ^ 64 := by
        rw [UInt64.toNat_mul]
        have hmod : ∀ (s : UInt64) (x : BitVec n), s.toInt64.toInt = x.toInt →
            (s.toNat : Int) % (2 ^ 64 : Int) = x.toInt % (2 ^ 64 : Int) := fun s x hs => by
          have := bv64_toNat_eq_toInt_emod s.toBitVec
          rw [UInt64.toNat_toBitVec] at this
          rw [← hs, ← Int64.toInt_toBitVec, UInt64.toBitVec_toInt64, this, Int.emod_emod]
        apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast]
        rw [Int.natCast_emod, Int.natCast_emod, hp_int, Int.natCast_mul,
          show ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) by decide,
          Int.emod_emod_of_dvd (a.toInt * b.toInt) (by decide : (2 ^ 64 : Int) ∣ (2 ^ 128 : Int)),
          Int.mul_emod, hmod sa a hsa, hmod sb b hsb, ← Int.mul_emod]
      have hhi : (smulHi64 sa sb).toNat = p128 / 2 ^ 64 := by
        rw [← UInt64.toNat_toBitVec, smulHi64_toBitVec, hsa, hsb, BitVec.extractLsb'_toNat,
          Nat.shiftRight_eq_div_pow]
        exact Nat.mod_eq_of_lt (by
          rw [Nat.div_lt_iff_lt_mul (by decide)]
          exact (BitVec.ofInt 128 (a.toInt * b.toInt)).isLt)
      apply UInt64.toNat.inj
      rw [combine_hi_toNat hnpos hnlt (sa * sb) (smulHi64 sa sb) hlo hhi, enc_bits_toNat hn,
        BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      have hdvd2n : 2 ^ (n + n) ∣ 2 ^ 128 :=
        ⟨2 ^ (128 - (n + n)), by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]⟩
      have hmod2n : (BitVec.ofInt (n + n) (a.toInt * b.toInt)).toNat = p128 % 2 ^ (n + n) := by
        apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast]
        rw [BitVec.toNat_ofInt,
          Int.toNat_of_nonneg (Int.emod_nonneg _
            (Int.ne_of_gt (Int.natCast_pos.mpr (Nat.pow_pos (by decide))))),
          Int.natCast_emod, hp_int, Int.emod_emod_of_dvd _ (by exact_mod_cast hdvd2n)]
      have hdiv_eq : p128 / 2 ^ n =
          (p128 / 2 ^ (n + n)) * 2 ^ n + (p128 % 2 ^ (n + n)) / 2 ^ n := by
        have hp1 : p128 = 2 ^ n * ((p128 / 2 ^ (n + n)) * 2 ^ n) + p128 % 2 ^ (n + n) := by
          rw [show 2 ^ n * ((p128 / 2 ^ (n + n)) * 2 ^ n) = 2 ^ (n + n) * (p128 / 2 ^ (n + n)) by
            rw [Nat.pow_add]; ac_rfl, Nat.div_add_mod]
        conv => lhs; rw [hp1]
        exact Nat.mul_add_div (Nat.pow_pos (by decide)) _ _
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
  · subst hn0; dsimp only [shlWord]; simp only [beq_self_eq_true, ↓reduceIte]
    apply UInt64.toNat.inj
    simp [enc_bits_toNat (by decide : 0 ≤ 64), Subsingleton.elim _ (0#0)]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hsh_lt : b.toNat % n < n := Nat.mod_lt _ hnpos
    dsimp only [shlWord]; simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte]
    rw [u64_mod_ofNat_enc hnpos hn b]
    apply UInt64.toNat.inj
    rw [and_mask64_toNat hn, UInt64.toNat_shiftLeft, enc_bits_toNat hn, enc_bits_toNat hn,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : b.toNat % n < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b.toNat % n < 64), BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.mod_mod_of_dvd _ ⟨2 ^ (64 - n), by rw [← Nat.pow_add, Nat.add_sub_cancel' hn]⟩

theorem shlWord_bool (a b : Bool) :
    shlWord 1 (enc .bool a) (enc .bool b) = enc .bool a := by
  cases a <;> cases b <;> decide

theorem lshrWord_bits {n : Nat} (hn : n ≤ 64) (a b : BitVec n) :
    lshrWord n (enc (.bits n) a) (enc (.bits n) b) =
      enc (.bits n) (a >>> (b.toNat % n)) := by
  by_cases hn0 : n = 0
  · subst hn0; dsimp only [lshrWord]; simp only [beq_self_eq_true, ↓reduceIte]
    apply UInt64.toNat.inj
    simp [enc_bits_toNat (by decide : 0 ≤ 64), Subsingleton.elim _ (0#0)]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hsh_lt : b.toNat % n < n := Nat.mod_lt _ hnpos
    dsimp only [lshrWord]; simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte]
    rw [u64_mod_ofNat_enc hnpos hn b]
    apply UInt64.toNat.inj
    rw [u64_shr_ofNat _ (by omega), enc_bits_toNat hn, enc_bits_toNat hn,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem lshrWord_bool (a b : Bool) :
    lshrWord 1 (enc .bool a) (enc .bool b) = enc .bool a := by
  cases a <;> cases b <;> decide

theorem ashrWord_bits {n : Nat} (hn : n ≤ 64) (a b : BitVec n) :
    ashrWord n (enc (.bits n) a) (enc (.bits n) b) =
      enc (.bits n) (a.sshiftRight (b.toNat % n)) := by
  by_cases hn0 : n = 0
  · subst hn0; dsimp only [ashrWord]; simp only [beq_self_eq_true, ↓reduceIte]
    apply UInt64.toNat.inj
    simp [enc_bits_toNat (by decide : 0 ≤ 64), Subsingleton.elim _ (0#0)]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hbn_lt : b.toNat % n < n := Nat.mod_lt _ hnpos
    dsimp only [ashrWord]; simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte]
    rw [u64_mod_ofNat_enc hnpos hn b]
    apply and_mask64_eq_enc_of_setWidth hn
    rw [Int64.toBitVec_toUInt64, Int64.toBitVec_shiftRight, UInt64.toBitVec_toInt64,
      sextWord_64_toBitVec hnpos hn a, u64_ofNat_smod_64 (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight', BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : b.toNat % n < 2 ^ 64), BitVec.getLsbD_sshiftRight]
    simp only [hi, decide_true, Bool.true_and, show ¬ (64 ≤ i) by omega, decide_false,
      Bool.not_false]
    have hmsb : (a.signExtend 64).msb = a.msb := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend]
      by_cases h63 : 63 < n
      · have hn64 : n = 64 := by omega
        subst hn64; simp [BitVec.msb_eq_getLsbD_last]
      · simp [h63]
    by_cases hlt64 : b.toNat % n + i < 64
    · rw [BitVec.getLsbD_signExtend]; simp [hlt64, show ¬ (n ≤ i) by omega]
    · simp [hlt64, hmsb, show ¬ (b.toNat % n + i < n) by omega, show ¬ (n ≤ i) by omega]

theorem ashrWord_bool (a b : Bool) :
    ashrWord 1 (enc .bool a) (enc .bool b) = enc .bool a := by
  cases a <;> cases b <;> decide

private theorem setWidth64_shl_ofNat {n k : Nat} (hk : k < 64) (a : BitVec n) :
    a.setWidth 64 <<< BitVec.ofNat 64 k = a.setWidth 64 <<< k := by
  rw [BitVec.shiftLeft_eq']; congr 1; wnf_omega

private theorem setWidth64_shr_ofNat {n k : Nat} (hk : k < 64) (a : BitVec n) :
    a.setWidth 64 >>> BitVec.ofNat 64 k = a.setWidth 64 >>> k := by
  rw [BitVec.ushiftRight_eq']; congr 1; wnf_omega

private theorem setWidth64_getLsbD_ge {n j : Nat} (hj : n ≤ j) (a : BitVec n) :
    (a.setWidth 64).getLsbD j = false := by
  rw [BitVec.getLsbD_setWidth]
  by_cases h64 : j < 64
  · simp [h64, BitVec.getLsbD_of_ge a j hj]
  · simp [h64]

theorem rotlWord_bits {n : Nat} (hn : n ≤ 64) (a b : BitVec n) :
    rotlWord n (enc (.bits n) a) (enc (.bits n) b) =
      enc (.bits n) (a.rotateLeft (b.toNat % n)) := by
  by_cases hn0 : n = 0
  · subst hn0; dsimp only [rotlWord]; simp only [beq_self_eq_true, ↓reduceIte]
    apply UInt64.toNat.inj; simp [enc_bits_toNat (by decide : 0 ≤ 64), Subsingleton.elim _ (0#0)]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hk_lt : b.toNat % n < n := Nat.mod_lt _ hnpos
    dsimp only [rotlWord]; simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte]
    rw [u64_mod_ofNat_enc hnpos hn b]
    generalize b.toNat % n = k at hk_lt ⊢
    by_cases hk0 : k = 0
    · subst hk0; simp only [show (UInt64.ofNat 0 == 0) = true from rfl, ↓reduceIte]
      congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    · have hsk : (UInt64.ofNat k == 0) = false := by wnf_omega
      have hsub : UInt64.ofNat n - UInt64.ofNat k = UInt64.ofNat (n - k) := by wnf_omega
      simp only [hsk, Bool.false_eq_true, ↓reduceIte, hsub]
      apply and_mask64_eq_enc_of_setWidth hn
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_setWidth, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
        UInt64.toBitVec_shiftRight, u64_ofNat_mod_64 (by omega), u64_ofNat_mod_64 (by omega),
        enc_bits_toBitVec hn, setWidth64_shl_ofNat (by omega), setWidth64_shr_ofNat (by omega),
        BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt hk_lt]
      simp only [hi, decide_true, Bool.true_and, show i < 64 by omega]
      by_cases hik : i < k
      · simp [hik, BitVec.getLsbD_setWidth, show n - k + i < 64 by omega]
      · simp [hik, setWidth64_getLsbD_ge (by omega : n ≤ n - k + i) a, show i - k < 64 by omega]

theorem rotlWord_bool (a b : Bool) :
    rotlWord 1 (enc .bool a) (enc .bool b) = enc .bool a := by
  cases a <;> cases b <;> decide

theorem rotrWord_bits {n : Nat} (hn : n ≤ 64) (a b : BitVec n) :
    rotrWord n (enc (.bits n) a) (enc (.bits n) b) =
      enc (.bits n) (a.rotateRight (b.toNat % n)) := by
  by_cases hn0 : n = 0
  · subst hn0; dsimp only [rotrWord]; simp only [beq_self_eq_true, ↓reduceIte]
    apply UInt64.toNat.inj; simp [enc_bits_toNat (by decide : 0 ≤ 64), Subsingleton.elim _ (0#0)]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hk_lt : b.toNat % n < n := Nat.mod_lt _ hnpos
    dsimp only [rotrWord]; simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte]
    rw [u64_mod_ofNat_enc hnpos hn b]
    generalize b.toNat % n = k at hk_lt ⊢
    by_cases hk0 : k = 0
    · subst hk0; simp only [show (UInt64.ofNat 0 == 0) = true from rfl, ↓reduceIte]
      congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    · have hsk : (UInt64.ofNat k == 0) = false := by wnf_omega
      have hsub : UInt64.ofNat n - UInt64.ofNat k = UInt64.ofNat (n - k) := by wnf_omega
      simp only [hsk, Bool.false_eq_true, ↓reduceIte, hsub]
      apply and_mask64_eq_enc_of_setWidth hn
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_setWidth, UInt64.toBitVec_or, UInt64.toBitVec_shiftRight,
        UInt64.toBitVec_shiftLeft, u64_ofNat_mod_64 (by omega), u64_ofNat_mod_64 (by omega),
        enc_bits_toBitVec hn, setWidth64_shr_ofNat (by omega), setWidth64_shl_ofNat (by omega),
        BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt hk_lt]
      simp only [hi, decide_true, Bool.true_and, show i < 64 by omega]
      by_cases hik : i < n - k
      · simp [hik, BitVec.getLsbD_setWidth, show k + i < 64 by omega]
      · simp [hik, setWidth64_getLsbD_ge (by omega : n ≤ k + i) a, show i - (n - k) < 64 by omega]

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
  | 0, _, _ => rfl
  | m + 1, r, hrm => by
    dsimp only [bswapBytes]
    have h8r64 : 8 * r < 64 := by omega
    have hacc : ((UInt64.ofNat (bswapBits.go a r).toNat <<< 8) |||
        ((enc (.bits n) a >>> UInt64.ofNat (8 * r)) &&& 0xFF)) =
        UInt64.ofNat (bswapBits.go a (r + 1)).toNat := by
      apply UInt64.toNat.inj
      have hgo_lt56 : (bswapBits.go a r).toNat < 2 ^ 56 :=
        Nat.lt_of_lt_of_le (bswapBits.go a r).isLt (Nat.pow_le_pow_right (by decide) (by omega))
      have hgo1_lt : (bswapBits.go a (r + 1)).toNat < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (bswapBits.go a (r + 1)).isLt
          (Nat.pow_le_pow_right (by decide) (by omega))
      have hshr8r : (enc (.bits n) a >>> UInt64.ofNat (8 * r)).toNat = a.toNat / 2 ^ (8 * r) := by
        rw [u64_shr_ofNat _ h8r64, enc_bits_toNat hn]
      rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_and, UInt64.toNat_ofNat',
        UInt64.toNat_ofNat', hshr8r, show (8 : UInt64).toNat % 64 = 8 by decide,
        show (0xFF : UInt64).toNat = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (by omega : (bswapBits.go a r).toNat < 2 ^ 64),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : (bswapBits.go a r).toNat * 2 ^ 8 < 2 ^ 64),
        Nat.mod_eq_of_lt hgo1_lt, bswapBits_go_toNat, show (2 ^ 8 : Nat) = 256 by decide,
        ← Nat.shiftLeft_eq _ 8, Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]
    rw [hacc]
    cases m with
    | zero => rfl
    | succ m' =>
      rw [show (8 : UInt64) = UInt64.ofNat 8 from rfl,
        u64_shr_ofNat_add _ (by omega), show 8 * r + 8 = 8 * (r + 1) by omega]
      have h := bswapBytes_eq_go hn a (m' + 1) (r + 1) (by omega)
      rwa [show r + 1 + (m' + 1) = r + (m' + 1 + 1) by omega] at h

theorem bswapWord_bits {n : Nat} (hn : n ≤ 64) (a : BitVec n) :
    bswapWord n (enc (.bits n) a) = enc (.bits n) (bswapBits a) := by
  dsimp only [bswapWord]
  have h := bswapBytes_eq_go hn a (n / 8) 0 (by omega)
  have hz : UInt64.ofNat 0 = 0 := rfl
  simp only [Nat.mul_zero, hz, UInt64.shiftRight_zero] at h
  rw [Nat.zero_add, show (bswapBits.go a 0).toNat = 0 from rfl, hz] at h
  rw [h]; apply UInt64.toNat.inj
  have hgo_lt : (bswapBits.go a (n / 8)).toNat < 2 ^ n :=
    Nat.lt_of_lt_of_le (bswapBits.go a (n / 8)).isLt (Nat.pow_le_pow_right (by decide) (by omega))
  have hgo_lt64 : (bswapBits.go a (n / 8)).toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_le hgo_lt (Nat.pow_le_pow_right (by decide) hn)
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hgo_lt64, enc_bits_toNat hn, bswapBits,
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt hgo_lt]

private theorem u64_bne_zero_eq (y : UInt64) : (y != 0) = decide (y.toNat ≠ 0) := by
  wnf_bv

private theorem clzAux_toNat : ∀ (k : Nat), k ≤ 64 → ∀ (x : UInt64), x.toNat < 2 ^ k →
    (clzAux k x).toNat = if x.toNat = 0 then k else k - (x.toNat.log2 + 1)
  | 0, _, x, hx => by
    have hx0 : x.toNat = 0 := by omega
    simp [clzAux, hx0]
  | k + 1, hk, x, hx => by
    dsimp only [clzAux]
    rw [u64_bne_zero_eq, u64_and1_toNat, u64_shr_ofNat _ (by omega)]
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    by_cases hhi : 2 ^ k ≤ x.toNat
    · have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
      have h1 : 1 ≤ x.toNat / 2 ^ k := Nat.div_pos hhi hp
      have h2 : x.toNat / 2 ^ k < 2 := by rw [Nat.div_lt_iff_lt_mul hp]; omega
      have hq : x.toNat / 2 ^ k = 1 := by omega
      have hx0 : x.toNat ≠ 0 := by omega
      have hlog : x.toNat.log2 = k := by
        have := (Nat.le_log2 hx0).mpr hhi; have := (Nat.log2_lt hx0).mpr hx; omega
      simp [hq, hx0, hlog]
    · have hq : x.toNat / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
      simp only [hq, Nat.zero_mod, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      have hx_lt : x.toNat < 2 ^ k := by omega
      have ih := clzAux_toNat k (by omega) x hx_lt
      have ih_le : (clzAux k x).toNat ≤ k := by rw [ih]; split <;> omega
      have hadd : (1 + clzAux k x).toNat = 1 + (clzAux k x).toNat := by wnf_omega
      rw [hadd, ih]
      by_cases hx0 : x.toNat = 0
      · simp [hx0]; omega
      · have := (Nat.log2_lt hx0).mpr hx_lt; simp [hx0]; omega

private theorem clzAux_lt_pow {n : Nat} (hn : n ≤ 64) {x : UInt64} (hx : x.toNat < 2 ^ n) :
    (clzAux n x).toNat < 2 ^ n := by
  rw [clzAux_toNat n hn x hx]; have := Nat.lt_two_pow_self (n := n); split <;> omega

theorem clzAux_eq {n : Nat} (hn : n ≤ 64) (a : BitVec n) :
    clzAux n (enc (.bits n) a) &&& mask64 n = enc (.bits n) a.clz := by
  by_cases hn0 : n = 0
  · subst hn0; have ha : a = 0#0 := Subsingleton.elim a 0#0; subst ha
    apply UInt64.toNat.inj
    simp [clzAux, enc_bits_toNat (by decide : 0 ≤ 64), Subsingleton.elim _ (0#0)]
  · have ha_lt : (enc (.bits n) a).toNat < 2 ^ n := by rw [enc_bits_toNat hn]; exact a.isLt
    rw [and_mask64_eq_of_lt hn (clzAux_lt_pow hn ha_lt)]
    apply UInt64.toNat.inj
    rw [clzAux_toNat n hn _ ha_lt, enc_bits_toNat hn, enc_bits_toNat hn, BitVec.toNat_clz]
    by_cases ha0 : a = 0#n
    · subst ha0; simp
    · simp [ha0, show a.toNat ≠ 0 from fun h => ha0 (BitVec.eq_of_toNat_eq h)]

private theorem clzAux_toNat_le : ∀ (k : Nat), k ≤ 64 → ∀ (x : UInt64), (clzAux k x).toNat ≤ k
  | 0, _, _ => by simp [clzAux]
  | k + 1, hk, x => by
    dsimp only [clzAux]; split
    · simp
    · have ih := clzAux_toNat_le k (by omega) x; wnf_omega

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
      | k' + 1 => if x.getLsbD k' then 0 else 1 + (clzAux k' (enc (.bits n) x)).toNat
  | 0, _ => rfl
  | k' + 1, hk => by
    dsimp only [clzAux]
    rw [u64_bne_zero_eq, u64_and1_toNat, u64_shr_ofNat _ (by omega), enc_bits_toNat hn,
      ← bv_getLsbD_eq_bit x (by omega : k' < n)]
    cases x.getLsbD k'
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hle := clzAux_toNat_le k' (by omega) (enc (.bits n) x); wnf_omega
    · simp

private theorem ctzAux_toNat_le : ∀ (k : Nat), k ≤ 64 → ∀ (x : UInt64), (ctzAux k x).toNat ≤ k
  | 0, _, _ => by simp [ctzAux]
  | k + 1, hk, x => by
    dsimp only [ctzAux]; split
    · simp
    · have ih := ctzAux_toNat_le k (by omega) (x >>> 1); wnf_omega

private theorem ctzAux_eq_clzAux_rev {n : Nat} (hn : n ≤ 64) (x : BitVec n) :
    ∀ k ≤ n, (ctzAux k (enc (.bits n) x >>> UInt64.ofNat (n - k))).toNat =
      (clzAux k (enc (.bits n) x.reverse)).toNat
  | 0, _ => rfl
  | k + 1, hk => by
    rw [clzAux_getLsbD hn x.reverse (k + 1) hk]
    dsimp only [ctzAux]
    rw [BitVec.getLsbD_reverse, BitVec.getMsbD, u64_bne_zero_eq, u64_and1_toNat,
      u64_shr_ofNat _ (by omega), enc_bits_toNat hn, show n - (k + 1) = n - 1 - k by omega,
      ← bv_getLsbD_eq_bit x (by omega : n - 1 - k < n)]
    simp only [show k < n by omega, decide_true, Bool.true_and]
    cases x.getLsbD (n - 1 - k)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hle := ctzAux_toNat_le k (by omega)
        ((enc (.bits n) x >>> UInt64.ofNat (n - 1 - k)) >>> 1)
      have hadd : ((1 : UInt64) +
            ctzAux k ((enc (.bits n) x >>> UInt64.ofNat (n - 1 - k)) >>> 1)).toNat =
          1 + (ctzAux k ((enc (.bits n) x >>> UInt64.ofNat (n - 1 - k)) >>> 1)).toNat := by
        wnf_omega
      rw [hadd]
      cases k with
      | zero => rfl
      | succ k' =>
        rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, u64_shr_ofNat_add _ (by omega),
          show n - 1 - (k' + 1) + 1 = n - (k' + 1) by omega,
          ctzAux_eq_clzAux_rev hn x (k' + 1) (by omega)]
    · simp

theorem ctzAux_eq {n : Nat} (hn : n ≤ 64) (a : BitVec n) :
    ctzAux n (enc (.bits n) a) &&& mask64 n = enc (.bits n) a.reverse.clz := by
  have h := ctzAux_eq_clzAux_rev hn a n (Nat.le_refl n)
  have hz : UInt64.ofNat 0 = 0 := rfl
  rw [Nat.sub_self, hz, UInt64.shiftRight_zero] at h
  have hclz := congrArg UInt64.toNat (clzAux_eq hn a.reverse)
  by_cases hn0 : n = 0
  · subst hn0; have ha : a = 0#0 := Subsingleton.elim a 0#0; subst ha
    apply UInt64.toNat.inj
    simp [ctzAux, enc_bits_toNat (by decide : 0 ≤ 64), Subsingleton.elim _ (0#0)]
  · have hlt_n : (ctzAux n (enc (.bits n) a)).toNat < 2 ^ n :=
      Nat.lt_of_le_of_lt (ctzAux_toNat_le n hn _) Nat.lt_two_pow_self
    rw [and_mask64_eq_of_lt hn hlt_n]
    apply UInt64.toNat.inj
    rw [h, ← hclz, and_mask64_toNat hn,
      Nat.mod_eq_of_lt (clzAux_lt_pow hn (by rw [enc_bits_toNat hn]; exact a.reverse.isLt))]

private theorem popcntAux_toNat_le : ∀ (k : Nat), k ≤ 64 → ∀ (x : UInt64), (popcntAux k x).toNat ≤ k
  | 0, _, _ => by simp [popcntAux]
  | k + 1, hk, x => by
    dsimp only [popcntAux]
    have ih := popcntAux_toNat_le k (by omega) (x >>> 1)
    wnf_omega

private theorem popcntAux_add_step : ∀ (k : Nat), k ≤ 64 → ∀ (x : UInt64),
    (popcntAux (k + 1) x).toNat = (popcntAux k x).toNat + (x.toNat.testBit k).toNat
  | 0, _, x => by
    dsimp only [popcntAux]
    have h1 : (x &&& (1 : UInt64)).toNat = (x.toNat.testBit 0).toNat := by
      rw [u64_and1_toNat, Nat.testBit_zero]
      cases Nat.mod_two_eq_zero_or_one x.toNat with | inl h => simp [h] | inr h => simp [h]
    rw [UInt64.toNat_add, UInt64.toNat_zero, Nat.add_zero, h1,
      Nat.mod_eq_of_lt (by cases x.toNat.testBit 0 <;> decide), Nat.zero_add]
  | k + 1, hk, x => by
    change ((x &&& (1 : UInt64)) + popcntAux (k + 1) (x >>> 1)).toNat =
      ((x &&& (1 : UInt64)) + popcntAux k (x >>> 1)).toNat + (x.toNat.testBit (k + 1)).toNat
    have ih := popcntAux_add_step k (by omega) (x >>> 1)
    have hshr1 : (x >>> (1 : UInt64)).toNat = x.toNat / 2 := by wnf_omega
    have hle_k1 := popcntAux_toNat_le (k + 1) hk (x >>> 1)
    have hle_k := popcntAux_toNat_le k (by omega) (x >>> 1)
    rw [Nat.testBit_succ, ← hshr1]
    wnf_omega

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
  · subst hn0; have ha : a = 0#0 := Subsingleton.elim a 0#0; subst ha
    apply UInt64.toNat.inj
    simp [popcntAux, enc_bits_toNat (by decide : 0 ≤ 64), Subsingleton.elim _ (0#0)]
  · have hlt_n : (popcntAux n (enc (.bits n) a)).toNat < 2 ^ n :=
      Nat.lt_of_le_of_lt (popcntAux_toNat_le n hn _) Nat.lt_two_pow_self
    rw [and_mask64_eq_of_lt hn hlt_n]
    apply UInt64.toNat.inj
    rw [enc_bits_toNat hn, BitVec.toNat_cpop, cpopNatRec_eq hn a n (Nat.le_refl n) 0, Nat.zero_add]

end LeanQbe.T.FastInterp
