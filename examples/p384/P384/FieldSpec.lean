import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512

namespace P384

def p : ℕ :=
  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff

theorem p_formula : p = 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1 := by
  unfold p; norm_num

theorem p_pos : 0 < p := by
  unfold p; norm_num

instance : NeZero p := ⟨Nat.ne_of_gt p_pos⟩

abbrev Fp : Type := ZMod p

def R : ℕ := 2 ^ 384

def C : ℕ := 2 ^ 384 - p

theorem p_lt_R : p < R := by
  unfold p R; norm_num

theorem p_add_C : p + C = R := by
  unfold C R
  exact Nat.add_sub_of_le (Nat.le_of_lt p_lt_R)

theorem C_lt_p : C < p := by
  unfold C p; norm_num

def R_inv_p : ℕ :=
  0x00000014000000140000000c00000002fffffffcfffffffafffffffbfffffffdffffffebffffffd8ffffffe100000006

theorem R_mul_R_inv_p_mod : (R * R_inv_p) % p = 1 := by
  unfold R R_inv_p p; norm_num

theorem R_mul_R_inv_p : (R : Fp) * (R_inv_p : Fp) = 1 := by
  rw [← Nat.cast_mul]
  have h : ((R * R_inv_p : ℕ) : Fp) = ((1 : ℕ) : Fp) :=
    (ZMod.natCast_eq_natCast_iff' _ _ p).mpr (by rw [R_mul_R_inv_p_mod]; unfold p; norm_num)
  simpa using h

theorem R_inv_p_mul_R : (R_inv_p : Fp) * (R : Fp) = 1 := by
  rw [mul_comm, R_mul_R_inv_p]

theorem C_cast_fp : (C : Fp) = (R : Fp) := by
  have h := congrArg (Nat.cast (R := Fp)) p_add_C
  push_cast at h
  simpa [ZMod.natCast_self] using h

def n : ℕ :=
  0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973

theorem n_pos : 0 < n := by
  unfold n; norm_num

instance : NeZero n := ⟨Nat.ne_of_gt n_pos⟩

abbrev Fq : Type := ZMod n

def nC : ℕ := 2 ^ 384 - n

theorem n_lt_R : n < R := by
  unfold n R; norm_num

theorem n_add_nC : n + nC = R := by
  unfold nC R
  exact Nat.add_sub_of_le (Nat.le_of_lt n_lt_R)

def nK : ℕ := 0x6ed46089e88fdc45

def R_inv_n : ℕ :=
  0x355ca87de39dbb1fa150206ce4f194ac78d4ba5866d61787e29f9fb70a9da219d26d4aeba664edb0610ae855f2c0d911

theorem R_mul_R_inv_n_mod : (R * R_inv_n) % n = 1 := by
  unfold R R_inv_n n; norm_num

theorem R_mul_R_inv_n : (R : Fq) * (R_inv_n : Fq) = 1 := by
  rw [← Nat.cast_mul]
  have h : ((R * R_inv_n : ℕ) : Fq) = ((1 : ℕ) : Fq) :=
    (ZMod.natCast_eq_natCast_iff' _ _ n).mpr (by rw [R_mul_R_inv_n_mod]; unfold n; norm_num)
  simpa using h

@[ext]
structure Limbs6 where
  l0 : BitVec 64
  l1 : BitVec 64
  l2 : BitVec 64
  l3 : BitVec 64
  l4 : BitVec 64
  l5 : BitVec 64
  deriving Repr, BEq, DecidableEq

namespace Limbs6

def toNat (x : Limbs6) : ℕ :=
  x.l0.toNat +
  2 ^ 64 * x.l1.toNat +
  2 ^ 128 * x.l2.toNat +
  2 ^ 192 * x.l3.toNat +
  2 ^ 256 * x.l4.toNat +
  2 ^ 320 * x.l5.toNat

theorem toNat_lt (x : Limbs6) : x.toNat < 2 ^ 384 := by
  unfold toNat
  have h0 := x.l0.isLt
  have h1 := x.l1.isLt
  have h2 := x.l2.isLt
  have h3 := x.l3.isLt
  have h4 := x.l4.isLt
  have h5 := x.l5.isLt
  omega

abbrev toInt (x : Limbs6) : ℤ := (x.toNat : ℤ)
abbrev toFp (x : Limbs6) : Fp := (x.toNat : Fp)
abbrev toFq (x : Limbs6) : Fq := (x.toNat : Fq)

def toFpMont (x : Limbs6) : Fp := x.toFp * (R_inv_p : Fp)
def toFqMont (x : Limbs6) : Fq := x.toFq * (R_inv_n : Fq)

def Canonical (x : Limbs6) : Prop := x.toNat < p
def CanonicalOrd (x : Limbs6) : Prop := x.toNat < n

def zero : Limbs6 := ⟨0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩

@[simp] theorem zero_toNat : zero.toNat = 0 := by decide
@[simp] theorem zero_toFp : zero.toFp = 0 := by simp [toFp]
@[simp] theorem zero_toFpMont : zero.toFpMont = 0 := by simp [toFpMont]
theorem zero_canonical : zero.Canonical := by unfold Canonical; rw [zero_toNat]; exact p_pos

def Lpoly : Limbs6 :=
  ⟨0x00000000ffffffff#64, 0xffffffff00000000#64, 0xfffffffffffffffe#64,
   0xffffffffffffffff#64, 0xffffffffffffffff#64, 0xffffffffffffffff#64⟩

theorem Lpoly_toNat : Lpoly.toNat = p := by
  unfold Lpoly toNat p; norm_num

def LONE_mont : Limbs6 :=
  ⟨0xffffffff00000001#64, 0x00000000ffffffff#64, 0x0000000000000001#64,
   0#64, 0#64, 0#64⟩

theorem LONE_mont_toNat : LONE_mont.toNat = C := by
  unfold LONE_mont toNat C p; norm_num

theorem LONE_mont_canonical : LONE_mont.Canonical := by
  unfold Canonical; rw [LONE_mont_toNat]; exact C_lt_p

theorem LONE_mont_toFpMont : LONE_mont.toFpMont = 1 := by
  unfold toFpMont toFp
  rw [LONE_mont_toNat, C_cast_fp, R_mul_R_inv_p]

def Lord : Limbs6 :=
  ⟨0xecec196accc52973#64, 0x581a0db248b0a77a#64, 0xc7634d81f4372ddf#64,
   0xffffffffffffffff#64, 0xffffffffffffffff#64, 0xffffffffffffffff#64⟩

theorem toFpMont_eq_neg {r a : Limbs6} (h : r.toFp = -a.toFp) :
    r.toFpMont = -a.toFpMont := by
  unfold toFpMont; rw [h, neg_mul]

theorem toFpMont_eq_add {r a b : Limbs6} (h : r.toFp = a.toFp + b.toFp) :
    r.toFpMont = a.toFpMont + b.toFpMont := by
  unfold toFpMont; rw [h, add_mul]

theorem toFpMont_eq_sub {r a b : Limbs6} (h : r.toFp = a.toFp - b.toFp) :
    r.toFpMont = a.toFpMont - b.toFpMont := by
  unfold toFpMont; rw [h, sub_mul]

theorem toFpMont_eq_mul_of_mont {r a b : Limbs6}
    (h : r.toFp = a.toFp * b.toFp * (R_inv_p : Fp)) :
    r.toFpMont = a.toFpMont * b.toFpMont := by
  unfold toFpMont; rw [h]; ring

theorem or_all_eq_zero_iff (x : Limbs6) :
    (x.l0 ||| x.l1 ||| x.l2 ||| x.l3 ||| x.l4 ||| x.l5 = 0#64) ↔ x.toNat = 0 := by
  constructor
  · intro h
    have hbv : x.l0 = 0#64 ∧ x.l1 = 0#64 ∧ x.l2 = 0#64 ∧
        x.l3 = 0#64 ∧ x.l4 = 0#64 ∧ x.l5 = 0#64 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (apply BitVec.eq_of_getLsbD_eq; intro i _;
         have hi := congrArg (fun v => v.getLsbD i) h;
         simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi ⊢;
         tauto)
    rcases hbv with ⟨h0, h1, h2, h3, h4, h5⟩
    simp [toNat, h0, h1, h2, h3, h4, h5]
  · intro h
    unfold toNat at h
    have h0 : x.l0 = 0#64 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
    have h1 : x.l1 = 0#64 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
    have h2 : x.l2 = 0#64 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
    have h3 : x.l3 = 0#64 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
    have h4 : x.l4 = 0#64 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
    have h5 : x.l5 = 0#64 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
    simp [h0, h1, h2, h3, h4, h5]

end Limbs6

theorem neg_mod_p_spec {a : ℕ} (ha : a < p) :
    (if a = 0 then 0 else p - a) < p ∧
    (((if a = 0 then 0 else p - a) : ℕ) : Fp) = -(a : Fp) := by
  split_ifs with h0
  · subst h0; exact ⟨p_pos, by simp⟩
  · refine ⟨by omega, ?_⟩
    rw [Nat.cast_sub (Nat.le_of_lt ha), ZMod.natCast_self, zero_sub]

theorem sub_masked_C_spec {a b : ℕ} (ha : a < p) (hb : b < p) :
    (if b ≤ a then a - b else a + 2 ^ 384 - b - C) < p ∧
    (((if b ≤ a then a - b else a + 2 ^ 384 - b - C) : ℕ) : Fp) = (a : Fp) - (b : Fp) := by
  have hpC : p + C = 2 ^ 384 := p_add_C
  split_ifs with hle
  · exact ⟨by omega, by rw [Nat.cast_sub hle]⟩
  · have heq : a + 2 ^ 384 - b - C = a + p - b := by omega
    rw [heq]
    refine ⟨by omega, ?_⟩
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]

theorem sub_masked_C_int {a b d r : ℕ} (ha : a < p) (hb : b < p)
    (hd_lt : d < 2 ^ 384) (hr_lt : r < 2 ^ 384)
    (borrow1 borrow2 : Bool)
    (h1 : (d : ℤ) - (if borrow1 then (2 ^ 384 : ℤ) else 0) = (a : ℤ) - (b : ℤ))
    (h2 : (r : ℤ) - (if borrow2 then (2 ^ 384 : ℤ) else 0) =
      (d : ℤ) - (if borrow1 then (C : ℤ) else 0)) :
    r < p ∧ (r : Fp) = (a : Fp) - (b : Fp) := by
  have hpC : p + C = 2 ^ 384 := p_add_C
  have hpR : p < 2 ^ 384 := p_lt_R
  cases borrow1 <;> cases borrow2 <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at h1 h2
  · have hr_eq : r = a - b := by omega
    subst hr_eq
    exact ⟨by omega, by rw [Nat.cast_sub (by omega)]⟩
  · omega
  · have hr_eq : r = a + p - b := by omega
    subst hr_eq
    refine ⟨by omega, ?_⟩
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
  · omega

theorem add_cond_sub_int {a b s t : ℕ} (ha : a < p) (hb : b < p)
    (hs_lt : s < 2 ^ 384) (ht_lt : t < 2 ^ 384)
    (c1 : Bool) (c2 : Bool)
    (h1 : (s : ℤ) + (if c1 then (2 ^ 384 : ℤ) else 0) = (a : ℤ) + (b : ℤ))
    (h2 : (t : ℤ) - (if c2 then (2 ^ 384 : ℤ) else 0) =
      (s : ℤ) + (if c1 then (2 ^ 384 : ℤ) else 0) - (p : ℤ)) :
    (if c2 then s else t) < p ∧
    (((if c2 then s else t) : ℕ) : Fp) = (a : Fp) + (b : Fp) := by
  have hpR : p < 2 ^ 384 := p_lt_R
  cases c1 <;> cases c2 <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero, sub_zero] at h1 h2 ⊢
  · have hle : p ≤ a + b := by omega
    have ht_eq : t = a + b - p := by omega
    refine ⟨by omega, ?_⟩
    rw [ht_eq, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, sub_zero]
  · have hs_eq : s = a + b := by omega
    exact ⟨by omega, by rw [hs_eq]; push_cast; rfl⟩
  · have hle : p ≤ a + b := by omega
    have ht_eq : t = a + b - p := by omega
    refine ⟨by omega, ?_⟩
    rw [ht_eq, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, sub_zero]
  · omega

end P384
