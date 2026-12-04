module

public import LeanQbe.T.FastInterp.Word
public import LeanQbe.T.FastInterp.WordLemmas
public import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.Arith

/-!
# Arithmetic, Comparison, Carry, and Division Word Lemmas

Proves `cmpWord_bits`, `cmpWord_bool`, `addcWord_eq`, `subbWord_eq`, `sdivWordOk_iff`,
`sdivWord_eq`, and `sremWord_eq` connecting `LeanQbe.T.FastInterp.Word` primitives to
`BitVec` / `Bool` semantics.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## Comparison Word Lemmas (`cmpWord`) -/

private theorem int64_lt_iff_toInt_lt (x y : Int64) : (x < y) ↔ x.toInt < y.toInt := by
  show x.toBitVec.slt y.toBitVec ↔ x.toInt < y.toInt
  rw [BitVec.slt_iff_toInt_lt, Int64.toInt_toBitVec, Int64.toInt_toBitVec]

private theorem int64_le_iff_toInt_le (x y : Int64) : (x ≤ y) ↔ x.toInt ≤ y.toInt := by
  show x.toBitVec.sle y.toBitVec ↔ x.toInt ≤ y.toInt
  rw [BitVec.sle_iff_toInt_le, Int64.toInt_toBitVec, Int64.toInt_toBitVec]

theorem cmpWord_bits (o : CmpOp) {n : Nat} (hn : n ≤ 64) (a b : BitVec n) :
    cmpWord o n (enc (.bits n) a) (enc (.bits n) b) = enc .bool (o.evalBits a b) := by
  dsimp only [cmpWord, CmpOp.evalBits]
  have henc_iff : enc (.bits n) a = enc (.bits n) b ↔ a = b :=
    ⟨enc_inj (by simp [Ty.wordSupported, hn]), congrArg _⟩
  have halt : (enc (.bits n) a < enc (.bits n) b) ↔ a.toNat < b.toNat := by
    rw [UInt64.lt_iff_toNat_lt, enc_bits_toNat hn, enc_bits_toNat hn]
  have hale : (enc (.bits n) a ≤ enc (.bits n) b) ↔ a.toNat ≤ b.toNat := by
    rw [UInt64.le_iff_toNat_le, enc_bits_toNat hn, enc_bits_toNat hn]
  have hbslt : (sextWord n 64 (enc (.bits n) a)).toInt64 <
      (sextWord n 64 (enc (.bits n) b)).toInt64 ↔ a.toInt < b.toInt := by
    by_cases hn0 : n = 0
    · subst hn0
      have ha : a = 0#0 := Subsingleton.elim a 0#0
      have hb : b = 0#0 := Subsingleton.elim b 0#0
      subst ha; subst hb
      simp [sextWord]
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
      rw [int64_lt_iff_toInt_lt, sextWord_64_toInt hnpos hn a, sextWord_64_toInt hnpos hn b]
  have hbsle : (sextWord n 64 (enc (.bits n) a)).toInt64 ≤
      (sextWord n 64 (enc (.bits n) b)).toInt64 ↔ a.toInt ≤ b.toInt := by
    by_cases hn0 : n = 0
    · subst hn0
      have ha : a = 0#0 := Subsingleton.elim a 0#0
      have hb : b = 0#0 := Subsingleton.elim b 0#0
      subst ha; subst hb
      simp [sextWord]
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
      rw [int64_le_iff_toInt_le, sextWord_64_toInt hnpos hn a, sextWord_64_toInt hnpos hn b]
  have hblt : (sextWord n 64 (enc (.bits n) b)).toInt64 <
      (sextWord n 64 (enc (.bits n) a)).toInt64 ↔ b.toInt < a.toInt := by
    by_cases hn0 : n = 0
    · subst hn0
      have ha : a = 0#0 := Subsingleton.elim a 0#0
      have hb : b = 0#0 := Subsingleton.elim b 0#0
      subst ha; subst hb
      simp [sextWord]
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
      rw [int64_lt_iff_toInt_lt, sextWord_64_toInt hnpos hn a, sextWord_64_toInt hnpos hn b]
  have hble : (sextWord n 64 (enc (.bits n) b)).toInt64 ≤
      (sextWord n 64 (enc (.bits n) a)).toInt64 ↔ b.toInt ≤ a.toInt := by
    by_cases hn0 : n = 0
    · subst hn0
      have ha : a = 0#0 := Subsingleton.elim a 0#0
      have hb : b = 0#0 := Subsingleton.elim b 0#0
      subst ha; subst hb
      simp [sextWord]
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
      rw [int64_le_iff_toInt_le, sextWord_64_toInt hnpos hn a, sextWord_64_toInt hnpos hn b]
  cases o
  · by_cases h : a = b <;> simp [henc_iff, h, enc_bool]
  · by_cases h : a = b <;> simp [henc_iff, h, enc_bool]
  · simp [BitVec.ult, halt, enc_bool]
  · simp [BitVec.ule, hale, enc_bool]
  · have hlt : (enc (.bits n) b < enc (.bits n) a) ↔ b.toNat < a.toNat := by
      rw [UInt64.lt_iff_toNat_lt, enc_bits_toNat hn, enc_bits_toNat hn]
    simp [BitVec.ult, hlt, enc_bool]
  · have hle : (enc (.bits n) b ≤ enc (.bits n) a) ↔ b.toNat ≤ a.toNat := by
      rw [UInt64.le_iff_toNat_le, enc_bits_toNat hn, enc_bits_toNat hn]
    simp [BitVec.ule, hle, enc_bool]
  · simp [BitVec.slt_iff_toInt_lt, hbslt, enc_bool]
  · simp [BitVec.sle_iff_toInt_le, hbsle, enc_bool]
  · simp [BitVec.slt_iff_toInt_lt, hblt, enc_bool]
  · simp [BitVec.sle_iff_toInt_le, hble, enc_bool]

theorem cmpWord_bool (o : CmpOp) (a b : Bool) :
    cmpWord o 1 (enc .bool a) (enc .bool b) = enc .bool (o.evalBool a b) := by
  cases o <;> cases a <;> cases b <;> decide

/-! ## Carry/Borrow Word Lemmas (`addcWord`, `subbWord`) -/

theorem addcWord_eq {n : Nat} (hn : n ≤ 64) (a b : BitVec n) (c : Bool) :
    addcWord n (enc (.bits n) a) (enc (.bits n) b) (enc .bool c) =
      (enc (.bits n) (a + b + BitVec.ofNat n c.toNat),
       enc .bool (decide (2 ^ n ≤ a.toNat + b.toNat + c.toNat))) := by
  have ha_lt : a.toNat < 2 ^ n := a.isLt
  have hb_lt : b.toNat < 2 ^ n := b.isLt
  have hc_le : c.toNat ≤ 1 := by cases c <;> decide
  have hsum_bv : (a + b + BitVec.ofNat n c.toNat).toNat =
      (a.toNat + b.toNat + c.toNat) % 2 ^ n := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod, Nat.mod_mod,
      ← Nat.add_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  by_cases hn64 : n ≥ 64
  · have hn' : n = 64 := by omega
    subst hn'
    dsimp only [addcWord]
    simp only [show (64 : Nat) ≥ 64 by decide, ↓reduceIte]
    have hs1 : (enc (.bits 64) a + enc (.bits 64) b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := by
      rw [UInt64.toNat_add, enc_bits_toNat (Nat.le_refl 64), enc_bits_toNat (Nat.le_refl 64)]
    have hs2 : (enc (.bits 64) a + enc (.bits 64) b + enc .bool c).toNat =
        (a.toNat + b.toNat + c.toNat) % 2 ^ 64 := by
      rw [UInt64.toNat_add, hs1, enc_bool_toNat, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hfst : enc (.bits 64) a + enc (.bits 64) b + enc .bool c =
        enc (.bits 64) (a + b + BitVec.ofNat 64 c.toNat) := by
      apply UInt64.toNat.inj
      rw [hs2, enc_bits_toNat (Nat.le_refl 64), hsum_bv]
    have hcy : (enc (.bits 64) a + enc (.bits 64) b < enc (.bits 64) a ||
        enc (.bits 64) a + enc (.bits 64) b + enc .bool c <
          enc (.bits 64) a + enc (.bits 64) b) =
        decide (2 ^ 64 ≤ a.toNat + b.toNat + c.toNat) := by
      apply Bool.eq_iff_iff.mpr
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq,
        UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, hs1, hs2,
        enc_bits_toNat (Nat.le_refl 64)]
      omega
    exact Prod.ext hfst (by rw [hcy]; rfl)
  · have hnlt : n < 64 := by omega
    dsimp only [addcWord]
    simp only [show ¬ (n ≥ 64) by omega, ↓reduceIte]
    have hbound : a.toNat + b.toNat + c.toNat < 2 ^ 64 := by
      have hpow : 2 ^ n ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hs : (enc (.bits n) a + enc (.bits n) b + enc .bool c).toNat =
        a.toNat + b.toNat + c.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_add, enc_bits_toNat hn, enc_bits_toNat hn,
        enc_bool_toNat, Nat.mod_eq_of_lt (by omega : a.toNat + b.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt hbound]
    have hfst : (enc (.bits n) a + enc (.bits n) b + enc .bool c) &&& mask64 n =
        enc (.bits n) (a + b + BitVec.ofNat n c.toNat) := by
      apply UInt64.toNat.inj
      rw [and_mask64_toNat hn, hs, enc_bits_toNat hn, hsum_bv]
    have hsh : (((enc (.bits n) a + enc (.bits n) b + enc .bool c) >>> UInt64.ofNat n) != 0) =
        decide (2 ^ n ≤ a.toNat + b.toNat + c.toNat) := by
      have hval : ((enc (.bits n) a + enc (.bits n) b + enc .bool c) >>> UInt64.ofNat n).toNat =
          (a.toNat + b.toNat + c.toNat) / 2 ^ n := by
        rw [UInt64.toNat_shiftRight, hs, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hnlt,
          Nat.shiftRight_eq_div_pow]
      cases h : ((enc (.bits n) a + enc (.bits n) b + enc .bool c) >>> UInt64.ofNat n) == 0
      · have hne :
            ((enc (.bits n) a + enc (.bits n) b + enc .bool c) >>> UInt64.ofNat n).toNat ≠ 0 := by
          intro heq
          have : (((enc (.bits n) a + enc (.bits n) b + enc .bool c) >>> UInt64.ofNat n) == 0) =
              true := beq_iff_eq.mpr (UInt64.toNat.inj heq)
          rw [this] at h; contradiction
        rw [hval] at hne
        have hge : 2 ^ n ≤ a.toNat + b.toNat + c.toNat := by
          rcases Nat.lt_or_ge (a.toNat + b.toNat + c.toNat) (2 ^ n) with hlt | hge
          · exact absurd (Nat.div_eq_of_lt hlt) hne
          · exact hge
        simp [bne, h, hge]
      · have heq : ((enc (.bits n) a + enc (.bits n) b + enc .bool c) >>> UInt64.ofNat n).toNat =
            0 := congrArg UInt64.toNat (beq_iff_eq.mp h)
        rw [hval] at heq
        have hlt : ¬ (2 ^ n ≤ a.toNat + b.toNat + c.toNat) := by
          intro hge
          have hpos : 1 ≤ (a.toNat + b.toNat + c.toNat) / 2 ^ n :=
            Nat.div_pos hge (Nat.pow_pos (by decide))
          omega
        simp [bne, h, hlt]
    exact Prod.ext hfst (by rw [hsh]; rfl)

theorem subbWord_eq {n : Nat} (hn : n ≤ 64) (a b : BitVec n) (c : Bool) :
    subbWord n (enc (.bits n) a) (enc (.bits n) b) (enc .bool c) =
      (enc (.bits n) (a - b - BitVec.ofNat n c.toNat),
       enc .bool (decide (a.toNat < b.toNat + c.toNat))) := by
  dsimp only [subbWord]
  have ha_lt : a.toNat < 2 ^ n := a.isLt
  have hb_lt : b.toNat < 2 ^ n := b.isLt
  have hc_le : c.toNat ≤ 1 := by cases c <;> decide
  have ha64 : a.toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_le ha_lt (Nat.pow_le_pow_right (by decide) hn)
  have hb64 : b.toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_le hb_lt (Nat.pow_le_pow_right (by decide) hn)
  have hc64 : c.toNat < 2 ^ 64 := by omega
  have hd1 : (enc (.bits n) a - enc (.bits n) b).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 := by
    rw [UInt64.toNat_sub, enc_bits_toNat hn, enc_bits_toNat hn]
  have hd2 : (enc (.bits n) a - enc (.bits n) b - enc .bool c).toNat =
      (2 ^ 64 - c.toNat + (enc (.bits n) a - enc (.bits n) b).toNat) % 2 ^ 64 := by
    rw [UInt64.toNat_sub, enc_bool_toNat]
  have hfst : (enc (.bits n) a - enc (.bits n) b - enc .bool c) &&& mask64 n =
      enc (.bits n) (a - b - BitVec.ofNat n c.toNat) := by
    apply UInt64.toNat.inj
    rw [and_mask64_toNat hn, enc_bits_toNat hn]
    have hpow_dvd : 2 ^ n ∣ 2 ^ 64 := ⟨2 ^ (64 - n), by rw [← Nat.pow_add, Nat.add_sub_cancel' hn]⟩
    have hpow_int : ((2 ^ n : Nat) : Int) ∣ (2 ^ 64 : Int) := by exact_mod_cast hpow_dvd
    have hnat_int :
        (((enc (.bits n) a - enc (.bits n) b - enc .bool c).toNat % 2 ^ n : Nat) : Int) =
        (((a - b - BitVec.ofNat n c.toNat).toNat : Nat) : Int) := by
      have hlhs : (((enc (.bits n) a - enc (.bits n) b - enc .bool c).toNat % 2 ^ n : Nat) : Int) =
          ((a.toNat : Int) - (b.toNat : Int) - (c.toNat : Int)) % ((2 ^ n : Nat) : Int) := by
        have h64c : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := by decide
        rw [Int.natCast_emod, hd2, hd1, Int.natCast_emod, h64c,
          Int.emod_emod_of_dvd _ hpow_int, Int.natCast_add, Int.natCast_emod, h64c]
        have h1 : (((2 ^ 64 - c.toNat : Nat) : Int) +
            (((2 ^ 64 - b.toNat + a.toNat : Nat) : Int) % (2 ^ 64 : Int))) % ((2 ^ n : Nat) : Int) =
            ((2 ^ 64 : Int) - (c.toNat : Int) +
              ((2 ^ 64 : Int) - (b.toNat : Int) + (a.toNat : Int))) % ((2 ^ n : Nat) : Int) := by
          rw [Int.add_emod, Int.emod_emod_of_dvd _ hpow_int, ← Int.add_emod]
          congr 1
          omega
        rw [h1]
        have h2 :
            (2 ^ 64 : Int) - (c.toNat : Int) +
              ((2 ^ 64 : Int) - (b.toNat : Int) + (a.toNat : Int)) =
            ((a.toNat : Int) - (b.toNat : Int) - (c.toNat : Int)) + 2 * (2 ^ 64 : Int) := by omega
        rw [h2]
        obtain ⟨k, hk⟩ := hpow_int
        rw [hk, show 2 * (((2 ^ n : Nat) : Int) * k) = (2 * k) * ((2 ^ n : Nat) : Int) by ac_rfl,
          Int.add_mul_emod_self_right]
      have hrhs : (((a - b - BitVec.ofNat n c.toNat).toNat : Nat) : Int) =
          ((a.toNat : Int) - (b.toNat : Int) - (c.toNat : Int)) % ((2 ^ n : Nat) : Int) := by
        have hsub : ∀ (x y : BitVec n), ((x - y).toNat : Int) =
            ((x.toNat : Int) - (y.toNat : Int)) % ((2 ^ n : Nat) : Int) := by
          intro x y
          rw [BitVec.toNat_sub, Int.natCast_emod]
          have hx := x.isLt
          have hy := y.isLt
          have h1 : ((2 ^ n - y.toNat + x.toNat : Nat) : Int) =
              ((2 ^ n : Nat) : Int) + ((x.toNat : Int) - (y.toNat : Int)) := by omega
          rw [h1, Int.add_emod_left]
        rw [hsub, hsub, BitVec.toNat_ofNat, Int.natCast_emod, Int.emod_sub_emod,
          Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
      exact hlhs.trans hrhs.symm
    exact Int.ofNat.inj hnat_int
  have hbw : (enc (.bits n) a < enc (.bits n) b ||
      enc (.bits n) a - enc (.bits n) b < enc .bool c) =
      decide (a.toNat < b.toNat + c.toNat) := by
    apply Bool.eq_iff_iff.mpr
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq,
      UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, hd1, enc_bits_toNat hn, enc_bits_toNat hn,
      enc_bool_toNat]
    by_cases hab : a.toNat < b.toNat
    · simp [hab]; omega
    · have hge : b.toNat ≤ a.toNat := by omega
      have hmod : (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 = a.toNat - b.toNat := by
        have : 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      omega
  exact Prod.ext hfst (by rw [hbw]; rfl)

/-! ## Signed Division & Remainder Word Lemmas (`sdivWordOk`, `sdivWord`, `sremWord`) -/

theorem sdivWordOk_iff {n : Nat} (hn : n ≤ 64) (a b : BitVec n) :
    sdivWordOk n (enc (.bits n) a) (enc (.bits n) b) = sdivDefined a b := by
  by_cases hn0 : n = 0
  · subst hn0
    have hb : b = 0#0 := Subsingleton.elim b 0#0
    subst hb
    simp [sdivWordOk, sdivDefined]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hb_iff : (enc (.bits n) b != 0) = decide (b ≠ 0) := by
      have h0 : (0 : UInt64) = enc (.bits n) (0#n) := by
        apply UInt64.toNat.inj; simp [enc_bits_toNat hn]
      rw [h0]
      cases hb : b == 0#n
      · have hne : b ≠ 0#n := by intro heq; rw [heq] at hb; simp at hb
        have henc_ne : (enc (.bits n) b == enc (.bits n) 0#n) = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          exact hne (enc_inj (by simp [Ty.wordSupported, hn]) (beq_iff_eq.mp h))
        simp [bne, henc_ne, hne]
      · have heq : b = 0#n := beq_iff_eq.mp hb
        subst heq; simp [bne]
    have hm1 : mask64 n = enc (.bits n) (-1#n) := by
      apply UInt64.toNat.inj
      rw [mask64_toNat hn, enc_bits_toNat hn, BitVec.toNat_neg]
      have hp : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
      by_cases h1 : n = 1
      · subst h1; decide
      · have hlt : 1 < 2 ^ n := Nat.one_lt_two_pow hn0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
    have hmin : ((1 : UInt64) <<< UInt64.ofNat (n - 1)) = enc (.bits n) (BitVec.intMin n) := by
      apply UInt64.toNat.inj
      rw [UInt64.toNat_shiftLeft, enc_bits_toNat hn, BitVec.toNat_intMin, UInt64.toNat_ofNat',
        UInt64.toNat_one, Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : n - 1 < 64), Nat.shiftLeft_eq, Nat.one_mul]
      have hpow : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by decide) (by omega)
      have hpow64 : 2 ^ (n - 1) < 2 ^ 64 :=
        Nat.lt_of_lt_of_le hpow (Nat.pow_le_pow_right (by decide) hn)
      rw [Nat.mod_eq_of_lt hpow64, Nat.mod_eq_of_lt hpow]
    dsimp only [sdivWordOk]
    rw [show (n != 0) = true by simp [bne, hn0], Bool.true_and, hb_iff, hm1, hmin]
    apply Bool.eq_iff_iff.mpr
    rw [sdivDefined_iff, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
    constructor
    · rintro ⟨hb, hab⟩
      refine ⟨hb, fun ⟨ha, hb1⟩ => ?_⟩
      rcases hab with ha' | hb'
      · exact ha' (congrArg _ ha)
      · exact hb' (congrArg _ hb1)
    · rintro ⟨hb, hab⟩
      refine ⟨hb, ?_⟩
      by_cases ha : a = BitVec.intMin n
      · right; intro hbe; exact hab ⟨ha, enc_inj (by simp [Ty.wordSupported, hn]) hbe⟩
      · left; intro hae; exact ha (enc_inj (by simp [Ty.wordSupported, hn]) hae)

private theorem setWidth_neg_64 {n : Nat} (hn : n ≤ 64) (x : BitVec 64) :
    (-x).setWidth n = -(x.setWidth n) := by
  apply BitVec.eq_of_toNat_eq
  have hdvd : ((2 ^ n : Nat) : Int) ∣ (2 ^ 64 : Int) := by
    exact_mod_cast (⟨2 ^ (64 - n), by rw [← Nat.pow_add, Nat.add_sub_cancel' hn]⟩ : 2 ^ n ∣ 2 ^ 64)
  have h1 : ((((-x).setWidth n).toNat : Nat) : Int) = ((-(x.setWidth n)).toNat : Int) := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_neg, BitVec.toNat_neg, BitVec.toNat_setWidth,
      Int.natCast_emod, Int.natCast_emod, Int.natCast_emod]
    have hx := x.isLt
    have hx_n : x.toNat % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hl : ((2 ^ 64 - x.toNat : Nat) : Int) = (2 ^ 64 : Int) - (x.toNat : Int) := by omega
    have hr : ((2 ^ n - x.toNat % 2 ^ n : Nat) : Int) =
        ((2 ^ n : Nat) : Int) - ((x.toNat % 2 ^ n : Nat) : Int) := by omega
    have h64c : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := by decide
    rw [hr, h64c, Int.emod_emod_of_dvd _ hdvd, hl]
    obtain ⟨k, hk⟩ := hdvd
    rw [Int.natCast_emod, hk]
    have hmul : ((2 ^ n : Nat) : Int) * k - (x.toNat : Int) =
        -(x.toNat : Int) + k * ((2 ^ n : Nat) : Int) := by
      rw [Int.sub_eq_add_neg, Int.mul_comm, Int.add_comm]
    rw [hmul, Int.add_mul_emod_self_right, Int.sub_emod, Int.emod_self, Int.zero_sub, Int.emod_emod]
    have hneg : -(x.toNat : Int) = 0 - (x.toNat : Int) := (Int.zero_sub _).symm
    rw [hneg, Int.sub_emod, Int.zero_emod, Int.zero_sub]
  exact Int.ofNat.inj h1

private theorem signExtend64_msb_eq {n : Nat} (hn0 : 0 < n) (hn : n ≤ 64) (a : BitVec n) :
    (a.signExtend 64).msb = a.msb := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend]
  simp only [Nat.reduceSub, show (63 : Nat) < 64 by decide, decide_true, Bool.true_and]
  by_cases h63 : 63 < n
  · have hn64 : n = 64 := by omega
    subst hn64; rw [BitVec.msb_eq_getLsbD_last]; simp
  · simp [h63]

private theorem neg_signExtend64 {n : Nat} (hn0 : 0 < n) (hn : n ≤ 64) (a : BitVec n)
    (hmsb : a.msb = true) : -(a.signExtend 64) = (-a).setWidth 64 := by
  have ha_pos : 0 < a.toNat := by
    rw [BitVec.msb_eq_toNat] at hmsb
    have hpow : 2 ^ (n - 1) ≥ 1 := Nat.one_le_pow _ _ (by decide)
    have : 2 ^ n = 2 * 2 ^ (n - 1) := by
      calc (2 ^ n : Nat)
          = 2 ^ ((n - 1) + 1) := by rw [Nat.sub_add_cancel hn0]
        _ = 2 * 2 ^ (n - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    simp only [decide_eq_true_eq] at hmsb
    omega
  have ha_int : (a.signExtend 64).toInt = a.toInt := BitVec.toInt_signExtend_of_le hn
  have hse_msb : (a.signExtend 64).msb = true := by rw [signExtend64_msb_eq hn0 hn a, hmsb]
  rw [BitVec.toInt_eq_msb_cond, BitVec.toInt_eq_msb_cond, hse_msb, hmsb] at ha_int
  simp only [↓reduceIte] at ha_int
  have hpow : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hn
  have hlt_n : 2 ^ n - a.toNat < 2 ^ n := by omega
  have hlt_64 : 2 ^ n - a.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le hlt_n hpow
  have hse_nat : (a.signExtend 64).toNat = 2 ^ 64 - 2 ^ n + a.toNat := by
    have hlt := (a.signExtend 64).isLt
    have han := a.isLt
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_neg, BitVec.toNat_setWidth, BitVec.toNat_neg, hse_nat]
  have h1 : (2 ^ 64 - (2 ^ 64 - 2 ^ n + a.toNat)) % 2 ^ 64 = 2 ^ n - a.toNat := by
    have : 2 ^ 64 - (2 ^ 64 - 2 ^ n + a.toNat) = 2 ^ n - a.toNat := by omega
    rw [this, Nat.mod_eq_of_lt hlt_64]
  rw [h1, Nat.mod_eq_of_lt hlt_n, Nat.mod_eq_of_lt hlt_64]

private theorem setWidth_udiv_setWidth {n : Nat} (hn : n ≤ 64) (u v : BitVec n) :
    ((u.setWidth 64).udiv (v.setWidth 64)).setWidth n = u.udiv v := by
  apply BitVec.eq_of_toNat_eq
  have hu : u.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le u.isLt (Nat.pow_le_pow_right (by decide) hn)
  have hv : v.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) hn)
  have hq : u.toNat / v.toNat < 2 ^ n := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) u.isLt
  rw [BitVec.toNat_setWidth]
  change (u.setWidth 64 / v.setWidth 64).toNat % 2 ^ n = (u / v).toNat
  rw [BitVec.toNat_udiv, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_udiv, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hq]

private theorem setWidth_umod_setWidth {n : Nat} (hn : n ≤ 64) (u v : BitVec n) :
    ((u.setWidth 64) % (v.setWidth 64)).setWidth n = u % v := by
  apply BitVec.eq_of_toNat_eq
  have hu : u.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le u.isLt (Nat.pow_le_pow_right (by decide) hn)
  have hv : v.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) hn)
  have hr : u.toNat % v.toNat < 2 ^ n := by
    by_cases hv0 : v.toNat = 0
    · simp [hv0, u.isLt]
    · exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero hv0)) (Nat.le_of_lt v.isLt)
  rw [BitVec.toNat_setWidth, BitVec.toNat_umod, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_umod, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hr]

theorem sdivWord_eq {n : Nat} (hn : n ≤ 64) (a b : BitVec n) :
    sdivWord n (enc (.bits n) a) (enc (.bits n) b) = enc (.bits n) (a.sdiv b) := by
  by_cases hn0 : n = 0
  · subst hn0
    have ha : a = 0#0 := Subsingleton.elim a 0#0
    have hb : b = 0#0 := Subsingleton.elim b 0#0
    subst ha; subst hb
    apply UInt64.toNat.inj
    simp [sdivWord, enc_bits_toNat (by decide : 0 ≤ 64), Subsingleton.elim _ (0#0)]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    dsimp only [sdivWord]
    simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte]
    have ha64 : (sextWord n 64 (enc (.bits n) a)).toInt64.toBitVec = a.signExtend 64 := by
      rw [UInt64.toBitVec_toInt64, sextWord_64_toBitVec hnpos hn a]
    have hb64 : (sextWord n 64 (enc (.bits n) b)).toInt64.toBitVec = b.signExtend 64 := by
      rw [UInt64.toBitVec_toInt64, sextWord_64_toBitVec hnpos hn b]
    have hdiv_bv :
        (((sextWord n 64 (enc (.bits n) a)).toInt64 /
          (sextWord n 64 (enc (.bits n) b)).toInt64).toUInt64).toBitVec =
        (a.signExtend 64).sdiv (b.signExtend 64) := by
      rw [Int64.toBitVec_toUInt64, Int64.toBitVec_div, ha64, hb64]
    apply UInt64.toNat.inj
    rw [and_mask64_toNat hn, enc_bits_toNat hn, ← UInt64.toNat_toBitVec, hdiv_bv,
      ← BitVec.toNat_setWidth (i := n)]
    congr 1
    rw [BitVec.sdiv_eq, BitVec.sdiv_eq, signExtend64_msb_eq hnpos hn a,
      signExtend64_msb_eq hnpos hn b]
    cases ha : a.msb <;> cases hb : b.msb <;> dsimp only
    · rw [BitVec.signExtend_eq_setWidth_of_msb_false ha,
        BitVec.signExtend_eq_setWidth_of_msb_false hb, setWidth_udiv_setWidth hn]
    · rw [BitVec.signExtend_eq_setWidth_of_msb_false ha, neg_signExtend64 hnpos hn b hb,
        setWidth_neg_64 hn, setWidth_udiv_setWidth hn]
    · rw [neg_signExtend64 hnpos hn a ha, BitVec.signExtend_eq_setWidth_of_msb_false hb,
        setWidth_neg_64 hn, setWidth_udiv_setWidth hn]
    · rw [neg_signExtend64 hnpos hn a ha, neg_signExtend64 hnpos hn b hb,
        setWidth_udiv_setWidth hn]

theorem sremWord_eq {n : Nat} (hn : n ≤ 64) (a b : BitVec n) :
    sremWord n (enc (.bits n) a) (enc (.bits n) b) = enc (.bits n) (a.srem b) := by
  by_cases hn0 : n = 0
  · subst hn0
    have ha : a = 0#0 := Subsingleton.elim a 0#0
    have hb : b = 0#0 := Subsingleton.elim b 0#0
    subst ha; subst hb
    apply UInt64.toNat.inj
    simp [sremWord, enc_bits_toNat (by decide : 0 ≤ 64), Subsingleton.elim _ (0#0)]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    dsimp only [sremWord]
    simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte]
    have ha64 : (sextWord n 64 (enc (.bits n) a)).toInt64.toBitVec = a.signExtend 64 := by
      rw [UInt64.toBitVec_toInt64, sextWord_64_toBitVec hnpos hn a]
    have hb64 : (sextWord n 64 (enc (.bits n) b)).toInt64.toBitVec = b.signExtend 64 := by
      rw [UInt64.toBitVec_toInt64, sextWord_64_toBitVec hnpos hn b]
    have hrem_bv :
        (((sextWord n 64 (enc (.bits n) a)).toInt64 %
          (sextWord n 64 (enc (.bits n) b)).toInt64).toUInt64).toBitVec =
        (a.signExtend 64).srem (b.signExtend 64) := by
      rw [Int64.toBitVec_toUInt64, Int64.toBitVec_mod, ha64, hb64]
    apply UInt64.toNat.inj
    rw [and_mask64_toNat hn, enc_bits_toNat hn, ← UInt64.toNat_toBitVec, hrem_bv,
      ← BitVec.toNat_setWidth (i := n)]
    congr 1
    rw [BitVec.srem_eq, BitVec.srem_eq, signExtend64_msb_eq hnpos hn a,
      signExtend64_msb_eq hnpos hn b]
    cases ha : a.msb <;> cases hb : b.msb <;> dsimp only
    · rw [BitVec.signExtend_eq_setWidth_of_msb_false ha,
        BitVec.signExtend_eq_setWidth_of_msb_false hb, setWidth_umod_setWidth hn]
    · rw [BitVec.signExtend_eq_setWidth_of_msb_false ha, neg_signExtend64 hnpos hn b hb,
        setWidth_umod_setWidth hn]
    · rw [neg_signExtend64 hnpos hn a ha, BitVec.signExtend_eq_setWidth_of_msb_false hb,
        setWidth_neg_64 hn, setWidth_umod_setWidth hn]
    · rw [neg_signExtend64 hnpos hn a ha, neg_signExtend64 hnpos hn b hb,
        setWidth_neg_64 hn, setWidth_umod_setWidth hn]

end LeanQbe.T.FastInterp
