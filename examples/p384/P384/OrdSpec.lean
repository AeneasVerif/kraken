import P384.MontSpec
import P384.Mem
import P384.SepAc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024

open Std.ExtHashMap
open Kraken.X64

namespace P384.OrdSpec

def nC0 : BitVec 64 := 0x1313e695333ad68d#64
def nC1 : BitVec 64 := 0xa7e5f24db74f5885#64
def nC2 : BitVec 64 := 0x389cb27e0bc8d220#64
def nK_bv : BitVec 64 := 0x6ed46089e88fdc45#64

theorem nC_limbs_eq :
    nC0.toNat + 2 ^ 64 * nC1.toNat + 2 ^ 128 * nC2.toNat = nC := by
  unfold nC0 nC1 nC2 nC n; norm_num

theorem nC_limbs_int_eq :
    (nC0.toNat : ℤ) + 2 ^ 64 * (nC1.toNat : ℤ) + 2 ^ 128 * (nC2.toNat : ℤ) = (nC : ℤ) := by
  exact_mod_cast nC_limbs_eq

theorem nK_bv_toNat : nK_bv.toNat = nK := by
  unfold nK_bv nK; norm_num

theorem n_add_nC_int : (n : ℤ) + (nC : ℤ) = (2 ^ 384 : ℤ) := by
  exact_mod_cast n_add_nC

theorem Lord_limbs_int :
    (Limbs6.Lord.l0.toNat : ℤ) + 2 ^ 64 * (Limbs6.Lord.l1.toNat : ℤ) +
      2 ^ 128 * (Limbs6.Lord.l2.toNat : ℤ) +
      2 ^ 192 * ((0xffffffffffffffff#64 : BitVec 64).toNat : ℤ) +
      2 ^ 256 * ((0xffffffffffffffff#64 : BitVec 64).toNat : ℤ) +
      2 ^ 320 * ((0xffffffffffffffff#64 : BitVec 64).toNat : ℤ) = (n : ℤ) := by
  unfold Limbs6.Lord n; norm_num

def LordAt (addr : BitVec 64) : DataMem → Prop :=
  Limbs6At addr Limbs6.Lord

def LordCAt (addr : BitVec 64) : DataMem → Prop :=
  Word64At addr nC0 ⋆ Word64At (addr + 8#64) nC1 ⋆ Word64At (addr + 16#64) nC2

def LordKAt (addr : BitVec 64) : DataMem → Prop :=
  Word64At addr nK_bv

def OrdConstsAt (lord lordc lordk : BitVec 64) : DataMem → Prop :=
  LordAt lord ⋆ LordCAt lordc ⋆ LordKAt lordk

theorem lordC_p0 {m : DataMem} {a : BitVec 64} {R : DataMem → Prop}
    (h : m =⋆ LordCAt a ⋆ R) :
    m =⋆ Word64At a nC0 ⋆ (Word64At (a + 8#64) nC1 ⋆ Word64At (a + 16#64) nC2 ⋆ R) := by
  dsimp only [LordCAt] at h
  exact (show (Word64At a nC0 ⋆ Word64At (a + 8#64) nC1 ⋆ Word64At (a + 16#64) nC2) ⋆ R =
    Word64At a nC0 ⋆ (Word64At (a + 8#64) nC1 ⋆ Word64At (a + 16#64) nC2 ⋆ R) by sep_ac) ▸ h

theorem lordC_p1 {m : DataMem} {a : BitVec 64} {R : DataMem → Prop}
    (h : m =⋆ LordCAt a ⋆ R) :
    m =⋆ Word64At (a + 8#64) nC1 ⋆ (Word64At a nC0 ⋆ Word64At (a + 16#64) nC2 ⋆ R) := by
  dsimp only [LordCAt] at h
  exact (show (Word64At a nC0 ⋆ Word64At (a + 8#64) nC1 ⋆ Word64At (a + 16#64) nC2) ⋆ R =
    Word64At (a + 8#64) nC1 ⋆ (Word64At a nC0 ⋆ Word64At (a + 16#64) nC2 ⋆ R) by sep_ac) ▸ h

theorem lordC_p2 {m : DataMem} {a : BitVec 64} {R : DataMem → Prop}
    (h : m =⋆ LordCAt a ⋆ R) :
    m =⋆ Word64At (a + 16#64) nC2 ⋆ (Word64At a nC0 ⋆ Word64At (a + 8#64) nC1 ⋆ R) := by
  dsimp only [LordCAt] at h
  exact (show (Word64At a nC0 ⋆ Word64At (a + 8#64) nC1 ⋆ Word64At (a + 16#64) nC2) ⋆ R =
    Word64At (a + 16#64) nC2 ⋆ (Word64At a nC0 ⋆ Word64At (a + 8#64) nC1 ⋆ R) by sep_ac) ▸ h

theorem nC_mul_nK_mod : (nC * nK) % 2 ^ 64 = 1 := by
  unfold nC n nK; norm_num

theorem ord_m_mul_nC_mod (x : BitVec 64) :
    ((x * nK_bv).toNat * nC) % 2 ^ 64 = x.toNat := by
  have hm : (x * nK_bv).toNat = (x.toNat * nK) % 2 ^ 64 := by
    rw [BitVec.toNat_mul, nK_bv_toNat]
  rw [hm, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm nK nC, ← Nat.mul_mod_mod]
  rw [nC_mul_nK_mod, Nat.mul_one, Nat.mod_eq_of_lt x.isLt]

theorem ord_word_red_identity {x p0 : BitVec 64} {q_hi : ℕ}
    (hprod : (p0.toNat : ℤ) + 2 ^ 64 * (q_hi : ℤ) = ((x * nK_bv).toNat : ℤ) * (nC : ℤ)) :
    (x.toNat : ℤ) + ((x * nK_bv).toNat : ℤ) * (n : ℤ) =
      ((x * nK_bv).toNat : ℤ) * (2 ^ 384 : ℤ) - 2 ^ 64 * (q_hi : ℤ) := by
  have hnat : p0.toNat + 2 ^ 64 * q_hi = (x * nK_bv).toNat * nC := by exact_mod_cast hprod
  have hp0 : p0.toNat = x.toNat := by
    have h1 := congrArg (· % 2 ^ 64) hnat
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p0.isLt, ord_m_mul_nC_mod] at h1
    exact h1
  have hp0_z : (p0.toNat : ℤ) = (x.toNat : ℤ) := by exact_mod_cast hp0
  have hnC : (n : ℤ) + (nC : ℤ) = 2 ^ 384 := n_add_nC_int
  linear_combination hprod - hp0_z + ((x * nK_bv).toNat : ℤ) * hnC

theorem ord_red_step_exact {x : BitVec 64} {S S' S'' q_hi : ℕ} {b c : Bool}
    (hS''_lt : S'' < 2 ^ 448)
    (hbound : x.toNat + 2 ^ 64 * S + (x * nK_bv).toNat * n < 2 ^ 512)
    (hword : (x.toNat : ℤ) + ((x * nK_bv).toNat : ℤ) * (n : ℤ) =
      ((x * nK_bv).toNat : ℤ) * (2 ^ 384 : ℤ) - 2 ^ 64 * (q_hi : ℤ))
    (hsub : (S' : ℤ) - (if b then (2 ^ 448 : ℤ) else 0) = (S : ℤ) - (q_hi : ℤ))
    (hadd : (S'' : ℤ) + (if c then (2 ^ 448 : ℤ) else 0) =
      (S' : ℤ) + ((x * nK_bv).toNat : ℤ) * (2 ^ 320 : ℤ)) :
    2 ^ 64 * (S'' : ℤ) =
      (x.toNat : ℤ) + 2 ^ 64 * (S : ℤ) + ((x * nK_bv).toNat : ℤ) * (n : ℤ) := by
  have hcomb : 2 ^ 64 * ((S'' : ℤ) + (if c then (2 ^ 448 : ℤ) else 0) -
      (if b then (2 ^ 448 : ℤ) else 0)) =
      (x.toNat : ℤ) + 2 ^ 64 * (S : ℤ) + ((x * nK_bv).toNat : ℤ) * (n : ℤ) := by
    linear_combination 2 ^ 64 * (hadd + hsub) - hword
  have hS''_z : (S'' : ℤ) < 2 ^ 448 := by exact_mod_cast hS''_lt
  have hS''_nn : (0 : ℤ) ≤ (S'' : ℤ) := Int.natCast_nonneg _
  have htot_nn : (0 : ℤ) ≤ (x.toNat : ℤ) + 2 ^ 64 * (S : ℤ) + ((x * nK_bv).toNat : ℤ) * (n : ℤ) := by
    positivity
  have htot_lt : (x.toNat : ℤ) + 2 ^ 64 * (S : ℤ) + ((x * nK_bv).toNat : ℤ) * (n : ℤ) < 2 ^ 512 := by
    exact_mod_cast hbound
  cases b <;> cases c <;>
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, sub_zero] at hcomb ⊢ <;> linarith

theorem ord_mul_add_lt {k acc x y : ℕ} (ha : acc < 2 ^ k) (hx : x < 2 ^ 64) (hy : y < 2 ^ k) :
    acc + x * y < 2 ^ (k + 64) := by
  have h1 : x * y ≤ (2 ^ 64 - 1) * y := Nat.mul_le_mul_right y (Nat.le_sub_one_of_lt hx)
  have h2 : acc + (2 ^ 64 - 1) * y < 2 ^ k + (2 ^ 64 - 1) * 2 ^ k :=
    Nat.add_lt_add_of_lt_of_le ha (Nat.mul_le_mul_left _ (Nat.le_of_lt hy))
  have h3 : 2 ^ k + (2 ^ 64 - 1) * 2 ^ k = 2 ^ (k + 64) := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ k) (2 ^ 64)]
    calc 2 ^ k + (2 ^ 64 - 1) * 2 ^ k
        = 1 * 2 ^ k + (2 ^ 64 - 1) * 2 ^ k := by rw [Nat.one_mul]
      _ = (1 + (2 ^ 64 - 1)) * 2 ^ k := (Nat.add_mul _ _ _).symm
      _ = 2 ^ 64 * 2 ^ k := rfl
  omega

theorem ord_mulacc7_bound {S : ℕ} (a : Limbs6) (bj : BitVec 64) (hS : S < 2 * 2 ^ 384) :
    S + a.toNat * bj.toNat < 2 ^ 448 + 2 ^ 384 := by
  have ha : a.toNat ≤ 2 ^ 384 - 1 := Nat.le_sub_one_of_lt a.toNat_lt
  have hb : bj.toNat ≤ 2 ^ 64 - 1 := Nat.le_sub_one_of_lt bj.isLt
  have hmul : a.toNat * bj.toNat ≤ (2 ^ 384 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul ha hb
  have hprod : (2 ^ 384 - 1) * (2 ^ 64 - 1) < 2 ^ 448 - 2 ^ 384 := by norm_num
  omega

theorem ord_red_bound_mul {A : ℕ} (m : BitVec 64) (hA : A < 2 ^ 448 + 2 ^ 384) :
    A + m.toNat * n < 2 * 2 ^ 448 := by
  have hm : m.toNat ≤ 2 ^ 64 - 1 := Nat.le_sub_one_of_lt m.isLt
  have hn : n < 2 ^ 384 := n_lt_R
  have h1 : m.toNat * n ≤ (2 ^ 64 - 1) * 2 ^ 384 := Nat.mul_le_mul hm (Nat.le_of_lt hn)
  have h2 : (2 ^ 64 - 1) * 2 ^ 384 = 2 ^ 448 - 2 ^ 384 := by norm_num
  omega

theorem ord_red_out_lt_2R {A S' : ℕ} (m : BitVec 64) (hA : A < 2 ^ 448 + 2 ^ 384)
    (heq : 2 ^ 64 * (S' : ℤ) = (A : ℤ) + (m.toNat : ℤ) * (n : ℤ)) :
    S' < 2 * 2 ^ 384 := by
  have hb := ord_red_bound_mul m hA
  have hn : 2 ^ 64 * S' = A + m.toNat * n := by exact_mod_cast heq
  omega

theorem ord_red_bound_sqr {A : ℕ} (m : BitVec 64) (hA : A < 2 ^ 384) :
    A + m.toNat * n < 2 ^ 448 := by
  have hm : m.toNat ≤ 2 ^ 64 - 1 := Nat.le_sub_one_of_lt m.isLt
  have hn : n < 2 ^ 384 := n_lt_R
  have h1 : m.toNat * n ≤ (2 ^ 64 - 1) * 2 ^ 384 := Nat.mul_le_mul hm (Nat.le_of_lt hn)
  have h2 : (2 ^ 64 - 1) * 2 ^ 384 = 2 ^ 448 - 2 ^ 384 := by norm_num
  omega

theorem ord_red_out_lt_R {A S' : ℕ} (m : BitVec 64) (hA : A < 2 ^ 384)
    (heq : 2 ^ 64 * (S' : ℤ) = (A : ℤ) + (m.toNat : ℤ) * (n : ℤ)) :
    S' < 2 ^ 384 := by
  have hb := ord_red_bound_sqr m hA
  have hn : 2 ^ 64 * S' = A + m.toNat * n := by exact_mod_cast heq
  omega

theorem ord_no_ov1 {k out bound : ℕ} {c : Bool}
    (h : (out : ℤ) + (if c then ((2 ^ k : ℕ) : ℤ) else 0) = (bound : ℤ))
    (hlt : bound < 2 ^ k) : (out : ℤ) = (bound : ℤ) := by
  have hlt_z : (bound : ℤ) < ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast hlt
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h ⊢ <;> linarith

theorem ord_no_ov2 {k out bound : ℕ} {c1 c2 : Bool}
    (h : (out : ℤ) + (if c1 then ((2 ^ k : ℕ) : ℤ) else 0) +
        (if c2 then ((2 ^ k : ℕ) : ℤ) else 0) = (bound : ℤ))
    (hlt : bound < 2 ^ k) : (out : ℤ) = (bound : ℤ) := by
  have hlt_z : (bound : ℤ) < ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast hlt
  cases c1 <;> cases c2 <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h ⊢ <;> linarith

theorem ord_mul_lt_n_mul_R {a b : Limbs6} (ha : a.CanonicalOrd) (hb : b.CanonicalOrd) :
    a.toNat * b.toNat < n * 2 ^ 384 :=
  Nat.mul_lt_mul_of_lt_of_lt ha (lt_trans hb n_lt_R)

theorem ord_final_lt_two_n {T M S : ℕ} (hT : T < n * 2 ^ 384) (hM : M < 2 ^ 384)
    (heq : 2 ^ 384 * (S : ℤ) = (T : ℤ) + (M : ℤ) * (n : ℤ)) :
    S < 2 * n := by
  have hMn : M * n < 2 ^ 384 * n := Nat.mul_lt_mul_of_pos_right hM n_pos
  have hn : 2 ^ 384 * S = T + M * n := by exact_mod_cast heq
  rw [Nat.mul_comm (2 ^ 384) n] at hMn
  have hsum : 2 ^ 384 * S < 2 ^ 384 * (2 * n) := by
    have : n * 2 ^ 384 + n * 2 ^ 384 = 2 ^ 384 * (2 * n) := by ring
    omega
  exact Nat.lt_of_mul_lt_mul_left hsum

theorem ord_cond_sub_n {u d : Limbs6} {u6 d6 : BitVec 64} {borrow : Bool}
    (hlt : u.toNat + 2 ^ 384 * u6.toNat < 2 * n)
    (hsub : (d.toNat : ℤ) + 2 ^ 384 * (d6.toNat : ℤ) - (if borrow then (2 ^ 448 : ℤ) else 0) =
      (u.toNat : ℤ) + 2 ^ 384 * (u6.toNat : ℤ) - (n : ℤ)) :
    let res : Limbs6 := if borrow then u else d
    res.CanonicalOrd ∧
      (res.toNat : ℤ) = (u.toNat : ℤ) + 2 ^ 384 * (u6.toNat : ℤ) -
        (if borrow then 0 else (n : ℤ)) := by
  have hu_lt : u.toNat < 2 ^ 384 := u.toNat_lt
  have hd_lt : d.toNat < 2 ^ 384 := d.toNat_lt
  have hn_lt : n < 2 ^ 384 := n_lt_R
  have hd6_nn : (0 : ℤ) ≤ (d6.toNat : ℤ) := Int.natCast_nonneg _
  have hu6_nn : (0 : ℤ) ≤ (u6.toNat : ℤ) := Int.natCast_nonneg _
  have hlt_z : (u.toNat : ℤ) + 2 ^ 384 * (u6.toNat : ℤ) < 2 * (n : ℤ) := by exact_mod_cast hlt
  have hd_nn : (0 : ℤ) ≤ (d.toNat : ℤ) := Int.natCast_nonneg _
  have hd_lt_z : (d.toNat : ℤ) < 2 ^ 384 := by exact_mod_cast hd_lt
  have hd6_lt_z : (d6.toNat : ℤ) < 2 ^ 64 := by exact_mod_cast d6.isLt
  have hn_lt_z : (n : ℤ) < 2 ^ 384 := by exact_mod_cast hn_lt
  cases borrow
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hsub ⊢
    have hd6_zero : d6.toNat = 0 := by
      by_contra hne
      have hge : (1 : ℤ) ≤ (d6.toNat : ℤ) := by omega
      linarith
    have hd6_z : (d6.toNat : ℤ) = 0 := by exact_mod_cast hd6_zero
    rw [hd6_z, mul_zero, add_zero] at hsub
    exact ⟨by unfold Limbs6.CanonicalOrd; omega, hsub⟩
  · simp only [↓reduceIte, sub_zero] at hsub ⊢
    have hu_small : (u.toNat : ℤ) + 2 ^ 384 * (u6.toNat : ℤ) < (n : ℤ) := by
      have : (d.toNat : ℤ) + 2 ^ 384 * (d6.toNat : ℤ) < 2 ^ 448 := by linarith
      linarith
    have hu6_zero : u6.toNat = 0 := by
      by_contra hne
      have hge : (1 : ℤ) ≤ (u6.toNat : ℤ) := by omega
      linarith
    have hu6_z : (u6.toNat : ℤ) = 0 := by exact_mod_cast hu6_zero
    rw [hu6_z, mul_zero, add_zero] at hu_small ⊢
    exact ⟨by unfold Limbs6.CanonicalOrd; omega, rfl⟩

theorem ord_mont_toFq {res : Limbs6} {T M S : ℕ} {borrow : Bool}
    (hmont : 2 ^ 384 * (S : ℤ) = (T : ℤ) + (M : ℤ) * (n : ℤ))
    (hres : (res.toNat : ℤ) = (S : ℤ) - (if borrow then 0 else (n : ℤ))) :
    res.toFq = (T : Fq) * (R_inv_n : Fq) := by
  have hres_fq : (res.toNat : Fq) = (S : Fq) := by
    have h := congrArg (Int.cast (R := Fq)) hres
    cases borrow <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_zero,
      Int.cast_sub, Int.cast_natCast, ZMod.natCast_self] at h ⊢ <;> exact h
  have hmont_fq : (R : Fq) * (S : Fq) = (T : Fq) := by
    have h := congrArg (Int.cast (R := Fq)) hmont
    push_cast at h
    simpa [R, ZMod.natCast_self] using h
  change (res.toNat : Fq) = (T : Fq) * (R_inv_n : Fq)
  rw [hres_fq, ← hmont_fq]
  calc (S : Fq) = 1 * (S : Fq) := (one_mul _).symm
    _ = ((R : Fq) * (R_inv_n : Fq)) * (S : Fq) := by rw [R_mul_R_inv_n]
    _ = (R : Fq) * (S : Fq) * (R_inv_n : Fq) := by ring

theorem ord_canonical_toFqMont {res a b : Limbs6}
    (h : res.toFq = ((a.toNat * b.toNat : ℕ) : Fq) * (R_inv_n : Fq)) :
    res.toFq = a.toFq * b.toFq * (R_inv_n : Fq) ∧ res.toFqMont = a.toFqMont * b.toFqMont := by
  have h1 : res.toFq = a.toFq * b.toFq * (R_inv_n : Fq) := by
    simpa [Limbs6.toFq, Nat.cast_mul] using h
  refine ⟨h1, ?_⟩
  unfold Limbs6.toFqMont; rw [h1]; ring

theorem ord_pow2_step {x r : Fq} (k : ℕ) (h : r = x * x) :
    r ^ (2 ^ k) = x ^ (2 ^ (k + 1)) := by
  rw [h, ← sq, ← pow_mul, Nat.pow_succ, Nat.mul_comm]

theorem ite_pow64_ord (c : Bool) :
    (if c then (2 ^ 64 : ℤ) else 0) = 2 ^ 64 * (if c then (1 : ℤ) else 0) :=
  ite_pow64 c

theorem ite_pow448_ord (c : Bool) :
    (if c then (2 ^ 448 : ℤ) else 0) = 2 ^ 448 * (if c then (1 : ℤ) else 0) := by
  cases c <;> simp

end P384.OrdSpec
