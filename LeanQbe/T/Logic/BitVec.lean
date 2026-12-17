module

/-!
# Bit-vector and address arithmetic for `LeanQbe.T` proofs

64-bit pointer (`BitVec 64`) arithmetic and `Nat`/`UInt8` helpers for `LeanQbe.T` proofs.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T

/-! ## Sign, mask, truncation -/

theorem sar63 (lit : BitVec 64) : lit.sshiftRight 63 = if lit.slt 0 then -1 else 0 := by
  have hslt : lit.slt 0 = lit.msb := by
    rw [BitVec.slt, show (0 : BitVec 64).toInt = 0 from rfl, BitVec.toInt_eq_msb_cond]
    cases lit.msb
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
      exact Int.not_lt.mpr (Int.natCast_nonneg _)
    · simp only [↓reduceIte, decide_eq_true_eq]
      have hlt : (lit.toNat : Int) < ((2 ^ 64 : Nat) : Int) := by exact_mod_cast lit.isLt
      have h1 := Int.add_lt_add_right hlt (-((2 ^ 64 : Nat) : Int))
      rwa [Int.add_right_neg, ← Int.sub_eq_add_neg] at h1
  rw [hslt]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  have hlt : 63 + i < 64 ↔ i = 0 :=
    ⟨fun h => match i, h with
      | 0, _ => rfl
      | k + 1, h => by
        rw [Nat.add_comm k 1, ← Nat.add_assoc] at h
        exact absurd h (Nat.not_lt.mpr (Nat.le_add_right 64 k)),
     fun h => h ▸ (by decide : 63 + 0 < 64)⟩
  have hbit : (if 63 + i < 64 then lit.getLsbD (63 + i) else lit.msb) = lit.msb := by
    by_cases h0 : i = 0
    · rw [ite_eq_left (hlt.mpr h0), h0, Nat.add_zero]
      exact (BitVec.msb_eq_getLsbD_last lit).symm
    · rw [ite_eq_right (mt hlt.mp h0)]
  rw [hbit]
  cases lit.msb
  · simp [BitVec.getLsbD_zero]
  · simp only [↓reduceIte, show (-1 : BitVec 64) = BitVec.allOnes 64 from rfl,
      BitVec.getLsbD_allOnes, hi, decide_true, Nat.not_le.mpr hi, decide_false,
      Bool.not_false, Bool.and_true]

theorem negif (b : BitVec 64) (c : Bool) :
    (b ^^^ (if c then -1 else 0)) - (if c then -1 else 0) = if c then -b else b := by
  cases c <;> simp [BitVec.neg_eq_not_add, BitVec.sub_eq_add_neg]
  exact BitVec.xor_allOnes

/-! ## Address arithmetic -/

theorem ptr4 (p : BitVec 64) (i : Nat) :
    p + BitVec.ofNat 64 (4 * i) + 4 = p + BitVec.ofNat 64 (4 * (i + 1)) := by
  rw [BitVec.add_assoc, show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add,
    Nat.mul_succ]

theorem shl_two (x : BitVec 64) : x <<< 2 = BitVec.ofNat 64 (4 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    show (2 : Nat) ^ 2 = 4 from rfl, Nat.mul_comm]

@[simp] theorem shl_three (x : BitVec 64) : x <<< 3 = BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_comm]

theorem ptr_add_ofNat (base : BitVec 64) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem ptr_step_1 (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 i + 1 = base + BitVec.ofNat 64 (i + 1) :=
  ptr_add_ofNat base i 1

theorem cursor_eq_iff {base : BitVec 64} {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) :
    base + BitVec.ofNat 64 i = base + BitVec.ofNat 64 j ↔ i = j := by
  constructor
  · intro h
    have h1 := congrArg (· - base) h
    rw [BitVec.add_comm base, BitVec.add_comm base, BitVec.add_sub_cancel,
      BitVec.add_sub_cancel] at h1
    have h2 := congrArg BitVec.toNat h1
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2
  · intro h; rw [h]

/-! ## `BitVec.ofNat 64` and `Nat` -/

theorem bv64_u8_eq {b k : UInt8} :
    BitVec.ofNat 64 b.toNat = BitVec.ofNat 64 k.toNat ↔ b = k := by
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans b.toNat_lt (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans k.toNat_lt (by decide))] at h1
    exact UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h1)
  · intro h; rw [h]

theorem u8_le_iff_toNat {a b : UInt8} : a ≤ b ↔ a.toNat ≤ b.toNat :=
  UInt8.le_iff_toBitVec_le.trans BitVec.le_def

theorem u8_sub_ult_eq (lo len : Nat) (hlen : 0 < len) (h : lo + len ≤ 256) (b : UInt8) :
    (BitVec.ofNat 64 b.toNat - BitVec.ofNat 64 lo).ult (BitVec.ofNat 64 len) =
      (decide (lo ≤ b.toNat) && decide (b.toNat ≤ lo + len - 1)) := by
  have hb : b.toNat < 256 := UInt8.toNat_lt b
  have ha : b.toNat < 2 ^ 64 := Nat.lt_trans hb (by decide)
  have hlo : lo < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right lo len) h) (by decide)
  have hlen64 : len < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left len lo) h) (by decide)
  by_cases hle : lo ≤ b.toNat
  · have hsub_lt : b.toNat - lo < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
    have hsub : BitVec.ofNat 64 b.toNat - BitVec.ofNat 64 lo = BitVec.ofNat 64 (b.toNat - lo) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le
            (by simp [BitVec.le_def, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hlo]; exact hle),
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hlo, Nat.mod_eq_of_lt hsub_lt]
    rw [hsub]
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsub_lt,
      Nat.mod_eq_of_lt hlen64, decide_eq_true hle, Bool.true_and]
    congr 1; apply propext
    constructor
    · intro hlt
      have h1 : b.toNat < lo + len := by
        have := Nat.add_lt_add_left hlt lo; rwa [Nat.add_sub_of_le hle] at this
      exact Nat.le_sub_one_of_lt h1
    · intro hhi
      have h1 : b.toNat < lo + len :=
        Nat.lt_of_le_of_lt hhi (Nat.sub_lt (Nat.lt_of_lt_of_le hlen (Nat.le_add_left _ _))
          Nat.zero_lt_one)
      exact Nat.sub_lt_left_of_lt_add hle (Nat.add_comm lo len ▸ h1)
  · have hlt : b.toNat < lo := Nat.lt_of_not_ge hle
    have hwrap_lt : 2 ^ 64 - lo + b.toNat < 2 ^ 64 := by
      have h1 := Nat.add_lt_add_left hlt (2 ^ 64 - lo)
      rwa [Nat.sub_add_cancel (Nat.le_of_lt hlo)] at h1
    have hwrap_ge : len ≤ 2 ^ 64 - lo + b.toNat := by
      have h256 : 256 ≤ 2 ^ 64 - lo :=
        Nat.le_sub_of_add_le
          (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right lo len) h) 256)
            (by decide))
      exact Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_left len lo) h) h256)
        (Nat.le_add_right _ _)
    simp only [BitVec.ult, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hlo, Nat.mod_eq_of_lt hlen64, Nat.mod_eq_of_lt hwrap_lt,
      decide_eq_false (Nat.not_lt.mpr hwrap_ge), decide_eq_false hle, Bool.false_and]

theorem bv_add_ofNat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem bv_add_ofNat_toNat {a : BitVec 64} {n : Nat} (h : a.toNat + n < 2 ^ 64) :
    (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left n a.toNat) h), Nat.mod_eq_of_lt h]

theorem bv_sub_ofNat {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have hb : b < 2 ^ 64 := Nat.lt_of_le_of_lt hba ha
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le
        (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; exact hba),
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)]

theorem bv_shl_ofNat {a k : Nat} (ha : a < 2 ^ 64) (_hk : k < 64) :
    BitVec.ofNat 64 a <<< k = BitVec.ofNat 64 (a <<< k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

theorem bv_shr_ofNat {a k : Nat} (ha : a < 2 ^ 64) (_hk : k < 64) :
    BitVec.ofNat 64 a >>> k = BitVec.ofNat 64 (a >>> k) :=
  BitVec.eq_of_toNat_eq (by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)])

theorem bv_shr_one {u : Nat} (hu : u < 2 ^ 64) :
    BitVec.ofNat 64 u >>> (1 : Nat) = BitVec.ofNat 64 (u / 2) := by
  rw [bv_shr_ofNat hu (by decide), Nat.shiftRight_eq_div_pow, Nat.pow_one]

theorem bv_toNat_and_two_pow_sub_one {w k : Nat} (a : BitVec w) :
    (a &&& BitVec.ofNat w (2 ^ k - 1)).toNat = a.toNat % 2 ^ k := by
  have hk_le : ((2 ^ k - 1) % 2 ^ w) = if k ≤ w then 2 ^ k - 1 else 2 ^ w - 1 := by
    by_cases h : k ≤ w
    · have : 2 ^ k - 1 < 2 ^ w := Nat.lt_of_lt_of_le
        (Nat.sub_lt (Nat.two_pow_pos k) Nat.zero_lt_one) (Nat.pow_le_pow_right (by decide) h)
      simp [h, Nat.mod_eq_of_lt this]
    · have hw : w ≤ k := Nat.le_of_lt (Nat.lt_of_not_ge h)
      have hpow : 2 ^ k = 2 ^ w * 2 ^ (k - w) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hw]
      have hpos : 0 < 2 ^ (k - w) := Nat.two_pow_pos _
      have heq : 2 ^ k - 1 = 2 ^ w * (2 ^ (k - w) - 1) + (2 ^ w - 1) := by
        rw [hpow, Nat.mul_sub_left_distrib, Nat.mul_one]
        have hposw : 1 ≤ 2 ^ w := Nat.two_pow_pos w
        have hmul : 2 ^ w ≤ 2 ^ w * 2 ^ (k - w) := Nat.le_mul_of_pos_right _ hpos
        rw [← Nat.add_sub_assoc hposw, Nat.sub_add_cancel hmul]
      rw [ite_eq_right h, heq, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos w) Nat.zero_lt_one)]
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, hk_le]
  split
  · exact Nat.and_two_pow_sub_one_eq_mod a.toNat k
  · rename_i h
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt a.isLt]
    have hlt : a.toNat < 2 ^ k :=
      Nat.lt_of_lt_of_le a.isLt
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (Nat.lt_of_not_ge h)))
    exact (Nat.mod_eq_of_lt hlt).symm

theorem bv_and_pow2_sub_one {a k : Nat} (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (a % 2 ^ k) :=
  BitVec.eq_of_toNat_eq (by
    rw [bv_toNat_and_two_pow_sub_one, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le a _) ha)])

theorem bv_and_one {u : Nat} (hu : u < 2 ^ 64) :
    BitVec.ofNat 64 u &&& (1 : BitVec 64) = BitVec.ofNat 64 (u % 2) :=
  bv_and_pow2_sub_one (k := 1) hu

theorem bv_align_pow2 {x k : Nat} (hk : k < 64) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x &&& (-(BitVec.ofNat 64 (2 ^ k))) = BitVec.ofNat 64 ((x / 2 ^ k) * 2 ^ k) := by
  have hp : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
  have hpow_pos : 0 < 2 ^ k := @Nat.two_pow_pos k
  have hlt : (x / 2 ^ k) * 2 ^ k < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_mul_le_self x (2 ^ k)) hx
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hlt]
  have hm : (2 ^ 64 - 2 ^ k) % 2 ^ 64 = 2 ^ 64 - 2 ^ k :=
    Nat.mod_eq_of_lt (Nat.sub_lt (by decide) hpow_pos)
  have hsub : 2 ^ 64 - 2 ^ k = (2 ^ (64 - k) - 1) <<< k := by
    rw [Nat.shiftLeft_eq, Nat.mul_sub_right_distrib, Nat.one_mul, ← Nat.pow_add,
      Nat.sub_add_cancel (Nat.le_of_lt hk)]
  have hsh : (x >>> k) <<< k = x &&& (2 ^ 64 - 2 ^ k) := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_and]
    by_cases hik : k ≤ i <;> by_cases hi64 : i < 64
    · have ht1 : (2 ^ 64 - 2 ^ k).testBit i = true := by
        rw [hsub, Nat.testBit_shiftLeft]
        simp [hik, Nat.testBit_two_pow_sub_one, Nat.sub_lt_sub_right hik hi64]
      simp [hik, ht1, Nat.add_sub_cancel' hik]
    · have hx0 : x.testBit i = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi64)))
      simp [hik, Nat.add_sub_cancel' hik, hx0]
    · have ht0 : (2 ^ 64 - 2 ^ k).testBit i = false := by
        rw [hsub, Nat.testBit_shiftLeft]; simp [hik]
      simp [hik, ht0]
    · have hx0 : x.testBit i = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi64)))
      simp [hik, hx0]
  rw [hm, ← hsh, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]

theorem bv_ult_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  simp [BitVec.ult, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bv_ule_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  simp [BitVec.ule, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bv_eq_zero_iff {v : Nat} (hv : v < 2 ^ 64) :
    BitVec.ofNat 64 v = (0 : BitVec 64) ↔ v = 0 := by
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, show (0 : BitVec 64).toNat = 0 from rfl] at h1
  · intro h; subst h; rfl

/-! ## Comparisons under `jnz` -/

theorem ult_branch {a b : Nat} {P Q : Prop} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (ht : a < b → P) (hf : ¬ a < b → Q) :
    ((BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = true → P) ∧
    ((BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = false → Q) :=
  ⟨fun h => ht (by simpa [bv_ult_eq ha hb] using h),
   fun h => hf (by simpa [bv_ult_eq ha hb] using h)⟩

theorem ule_branch {a b : Nat} {P Q : Prop} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (ht : a ≤ b → P) (hf : ¬ a ≤ b → Q) :
    ((BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = true → P) ∧
    ((BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = false → Q) :=
  ⟨fun h => ht (by simpa [bv_ule_eq ha hb] using h),
   fun h => hf (by simpa [bv_ule_eq ha hb] using h)⟩

theorem bv_eq_zero_branch {v : Nat} {P Q : Prop} (hv : v < 2 ^ 64)
    (hz : v = 0 → P) (hnz : v ≠ 0 → Q) :
    (BitVec.ofNat 64 v = (0 : BitVec 64) → P) ∧
    (BitVec.ofNat 64 v ≠ (0 : BitVec 64) → Q) :=
  ⟨fun h => hz ((bv_eq_zero_iff hv).mp h), fun h => hnz (mt (bv_eq_zero_iff hv).mpr h)⟩

@[simp] theorem setWidth64_ofNat8 (b : UInt8) :
    (BitVec.ofNat 8 b.toNat).setWidth 64 = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt b.toNat_lt]

theorem bv_odd_branch {u : Nat} {P Q : Prop} (hu : u < 2 ^ 64)
    (hodd : (u % 2 != 0) = true → P) (heven : (u % 2 != 0) = false → Q) :
    (BitVec.ofNat 64 u &&& (1 : BitVec 64) ≠ 0 → P) ∧
    (BitVec.ofNat 64 u &&& (1 : BitVec 64) = 0 → Q) := by
  have hm : u % 2 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt u (by decide)) (by decide)
  rw [bv_and_one hu]
  exact ⟨fun h => hodd (bne_iff_ne.mpr (mt (bv_eq_zero_iff hm).mpr h)),
    fun h => heven (by simp [(bv_eq_zero_iff hm).mp h])⟩

theorem cursor_eof_branch {base : BitVec 64} {i n : Nat} {P Q : Prop}
    (hi : i ≤ n) (hn : n < 2 ^ 64)
    (heof : i = n → P) (hneof : i < n → Q) :
    (base + BitVec.ofNat 64 i = base + BitVec.ofNat 64 n → P) ∧
    (base + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 n → Q) := by
  have hiff := cursor_eq_iff (base := base) (Nat.lt_of_le_of_lt hi hn) hn
  exact ⟨fun h => heof (hiff.mp h), fun h => hneof (Nat.lt_of_le_of_ne hi (mt hiff.mpr h))⟩

end LeanQbe.T

end

/-! ## Canonical 32/64-bit Arithmetic & Pure `List.getD` Helpers -/

public section

namespace LeanQbe.T

theorem bv32_add1_toNat {v : BitVec 32} (h : v.toNat + 1 < 2 ^ 32) :
    (v + 1).toNat = v.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

theorem bv64_shl1_toNat {x : BitVec 64} (hx : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt hx]

theorem bv64_shl1_bv_toNat {x : BitVec 64} (hx : 2 * x.toNat < 2 ^ 64) :
    (x <<< 1#64).toNat = 2 * x.toNat := by
  exact bv64_shl1_toNat hx

theorem bv64_ofNat_shl1_toNat {d : Nat} (hd : 2 * d < 2 ^ 64) :
    (BitVec.ofNat 64 d <<< (1 : Nat)).toNat = 2 * d := by
  have hd64 : d < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left d (by decide : 0 < 2)) hd
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64, Nat.shiftLeft_eq,
    Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt hd]

theorem bv64_sub1_toNat {x : BitVec 64} (hx : x ≠ 0#64) :
    (x - 1#64).toNat = x.toNat - 1 := by
  have hpos : 0 < x.toNat :=
    Nat.pos_of_ne_zero fun h0 => hx (BitVec.eq_of_toNat_eq h0)
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ x.toNat; exact hpos)),
    show (1#64 : BitVec 64).toNat = 1 from rfl]

theorem bv64_sub1_toNat_of_pos {x : BitVec 64} (hx : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ x.toNat; exact hx)),
    show (1#64 : BitVec 64).toNat = 1 from rfl]

theorem bv64_shl3_eq_mul8 (x : BitVec 64) : x <<< 3#64 = x * 8#64 := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mul_comm]

theorem bv64_mul8_eq_ofNat (x : BitVec 64) : x * 8#64 = BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, Nat.mul_comm]

/-- Direct read-over-write rule for `List.getD` over `List.set` (kept plain without `@[grind =]`
so `Init`'s `List.getD_eq_getElem?_getD` / `List.getElem?_set` close chains with 0 extra insts). -/
theorem list_getD_set {α : Type _} (xs : List α) (i j : Nat) (v d : α) :
    (xs.set i v).getD j d =
      if i = j then (if i < xs.length then v else d) else xs.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · simp only [h, ↓reduceIte]; by_cases hl : j < xs.length <;> simp [hl]
  · simp [h]

theorem list_getD_set_eq {α : Type _} {xs : List α} {i : Nat} {v d : α}
    (hi : i < xs.length) : (xs.set i v).getD i d = v := by
  rw [list_getD_set]; simp [hi]

theorem list_getD_set_ne {α : Type _} {xs : List α} {i j : Nat} {v d : α}
    (hne : i ≠ j) : (xs.set i v).getD j d = xs.getD j d := by
  rw [list_getD_set]; simp [hne]

/-! ## Scoped `BitVec` / `UInt*` / `USize` Homomorphism & Width Rules (`LeanQbe.T.BvHom`) -/

namespace BvHom

theorem extractLsb'_zero_eq_setWidth {w : Nat} (n : Nat) (x : BitVec w) :
    x.extractLsb' 0 n = x.setWidth n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat]

theorem setWidth_sub_of_le {w k : Nat} (x y : BitVec w) (h : k ≤ w) :
    (x - y).setWidth k = x.setWidth k - y.setWidth k := by
  rw [BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ h, BitVec.setWidth_neg_of_le h,
    ← BitVec.sub_eq_add_neg]

@[scoped grind hom_pred]
theorem usize_toBitVec_size_bounds (x : USize) :
    x.toBitVec.toNat < USize.size ∧ USize.size = 2 ^ System.Platform.numBits ∧
      2 ^ 32 ≤ USize.size ∧ USize.size ≤ 2 ^ 64 :=
  ⟨x.toNat_lt_size, USize.size_eq_two_pow, USize.le_size, USize.size_le⟩

attribute [scoped grind hom]
  BitVec.ult_eq_decide BitVec.ule_eq_decide
  BitVec.toNat_not BitVec.zeroExtend_eq_setWidth BitVec.truncate_eq_setWidth
  BitVec.extractLsb'_toNat extractLsb'_zero_eq_setWidth
  BitVec.toNat_allOnes BitVec.toInt_ofInt BitVec.ofInt_toInt BitVec.setWidth_zero
  BitVec.setWidth_and BitVec.setWidth_or BitVec.setWidth_xor
  Int64.toBitVec_ofBitVec Int64.ofBitVec_toBitVec
  UInt8.toBitVec_ofBitVec UInt16.toBitVec_ofBitVec
  UInt32.toBitVec_ofBitVec UInt64.toBitVec_ofBitVec
  UInt8.ofBitVec_toBitVec UInt16.ofBitVec_toBitVec
  UInt32.ofBitVec_toBitVec UInt64.ofBitVec_toBitVec
  USize.toBitVec_ofBitVec USize.ofBitVec_toBitVec

attribute [scoped grind =]
  BitVec.setWidth_setWidth_of_le BitVec.setWidth_add setWidth_sub_of_le
  BitVec.setWidth_neg_of_le BitVec.setWidth_not

end BvHom

end LeanQbe.T

end
