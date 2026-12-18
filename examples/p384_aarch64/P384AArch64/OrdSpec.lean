import P384AArch64.MontSpec
import P384AArch64.Mem
import Kraken.SeparationTactics

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024

open Kraken.AArch64

namespace P384.OrdSpec

def nC0 : BitVec 64 := 0x1313e695333ad68d#64
def nC1 : BitVec 64 := 0xa7e5f24db74f5885#64
def nC2 : BitVec 64 := 0x389cb27e0bc8d220#64
def nK_bv : BitVec 64 := 0x6ed46089e88fdc45#64

theorem nC_limbs_int_eq :
    (nC0.toNat : ℤ) + 2 ^ 64 * (nC1.toNat : ℤ) + 2 ^ 128 * (nC2.toNat : ℤ) = (nC : ℤ) := by
  unfold nC0 nC1 nC2 nC n; norm_num

def LordCAt (addr : BitVec 64) : DataMem → Prop :=
  Word64At addr nC0 ⋆ Word64At (addr + 8#64) nC1 ⋆ Word64At (addr + 16#64) nC2

def LordKAt (addr : BitVec 64) : DataMem → Prop :=
  Word64At addr nK_bv

/-- Contiguous `.LordC` + `.LordK` table in `.rodata` (note AArch64 loads `nC2` and `nK` via `ldp x27, x28, [x28, #16]`,
    where `.LordK = .LordC + 24`). -/
def OrdConstsAt (lordc : BitVec 64) : DataMem → Prop :=
  LordCAt lordc ⋆ LordKAt (lordc + 24#64)

theorem ord_word_red_identity {x p0 : BitVec 64} {q_hi : ℕ}
    (hprod : (p0.toNat : ℤ) + 2 ^ 64 * (q_hi : ℤ) = ((x * nK_bv).toNat : ℤ) * (nC : ℤ)) :
    (x.toNat : ℤ) + ((x * nK_bv).toNat : ℤ) * (n : ℤ) =
      ((x * nK_bv).toNat : ℤ) * (2 ^ 384 : ℤ) - 2 ^ 64 * (q_hi : ℤ) := by
  have hm : (x * nK_bv).toNat = (x.toNat * nK) % 2 ^ 64 := by
    rw [BitVec.toNat_mul, show nK_bv.toNat = nK by unfold nK_bv nK; norm_num]
  have hinv : (nC * nK) % 2 ^ 64 = 1 := by unfold nC n nK; norm_num
  have hmod : ((x * nK_bv).toNat * nC) % 2 ^ 64 = x.toNat := by
    rw [hm, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm nK nC, ← Nat.mul_mod_mod,
      hinv, Nat.mul_one, Nat.mod_eq_of_lt x.isLt]
  have hnat : p0.toNat + 2 ^ 64 * q_hi = (x * nK_bv).toNat * nC := by exact_mod_cast hprod
  have hp0 : (p0.toNat : ℤ) = (x.toNat : ℤ) := by
    have h1 := congrArg (· % 2 ^ 64) hnat
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p0.isLt, hmod] at h1
    exact_mod_cast h1
  have hnC : (n : ℤ) + (nC : ℤ) = 2 ^ 384 := by exact_mod_cast n_add_nC
  linear_combination hprod - hp0 + ((x * nK_bv).toNat : ℤ) * hnC

/-- AArch64 computes `q_hi` directly via `umulh x10, m, nC0; mul/umulh m*nC1; mul/umulh m*nC2; adds/adcs/adc`
    without computing `lo = m * nC0` explicitly, because `m * nC ≡ x (mod 2^64)`!
    So `x + 2^64 * q_hi = m * nC` holds directly! -/
theorem ord_word_red_aarch64 {x m : BitVec 64} {q0 q1 q2 : BitVec 64}
    (hm : m = x * nK_bv)
    (hq : (q0.toNat : ℤ) + 2 ^ 64 * (q1.toNat : ℤ) + 2 ^ 128 * (q2.toNat : ℤ) =
      (((m.toNat * nC0.toNat) / 2 ^ 64 : ℕ) : ℤ) +
      (m.toNat : ℤ) * (nC1.toNat : ℤ) +
      2 ^ 64 * ((m.toNat : ℤ) * (nC2.toNat : ℤ))) :
    (x.toNat : ℤ) + (m.toNat : ℤ) * (n : ℤ) =
      (m.toNat : ℤ) * (2 ^ 384 : ℤ) -
        2 ^ 64 * ((q0.toNat : ℤ) + 2 ^ 64 * (q1.toNat : ℤ) + 2 ^ 128 * (q2.toNat : ℤ)) := by
  have hq_nat : (m * nC0).toNat + 2 ^ 64 * (q0.toNat + 2 ^ 64 * q1.toNat + 2 ^ 128 * q2.toNat) =
      m.toNat * nC := by
    have hmul0 : ((m * nC0).toNat : ℤ) + 2 ^ 64 * (((m.toNat * nC0.toNat) / 2 ^ 64 : ℕ) : ℤ) =
        (m.toNat : ℤ) * (nC0.toNat : ℤ) := by
      rw [BitVec.toNat_mul]; omega
    have hnc := nC_limbs_int_eq
    have hlin : ((m * nC0).toNat : ℤ) +
        2 ^ 64 * ((q0.toNat : ℤ) + 2 ^ 64 * (q1.toNat : ℤ) + 2 ^ 128 * (q2.toNat : ℤ)) =
        (m.toNat : ℤ) * (nC : ℤ) := by
      linear_combination hmul0 + 2 ^ 64 * hq + (m.toNat : ℤ) * hnc
    exact_mod_cast hlin
  subst hm
  exact ord_word_red_identity (x := x) (p0 := (x * nK_bv) * nC0)
    (q_hi := q0.toNat + 2 ^ 64 * q1.toNat + 2 ^ 128 * q2.toNat) (by exact_mod_cast hq_nat)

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
  generalize (x * nK_bv).toNat = m at *
  generalize n = n' at *
  grind

theorem ord_mulacc7_bound {S : ℕ} (a : Limbs6) (bj : BitVec 64) (hS : S < 2 * 2 ^ 384) :
    S + a.toNat * bj.toNat < 2 ^ 448 + 2 ^ 384 := by
  nlinarith [a.toNat_lt, bj.isLt]

theorem ord_red_bound_mul {A : ℕ} (m : BitVec 64) (hA : A < 2 ^ 448 + 2 ^ 384) :
    A + m.toNat * n < 2 * 2 ^ 448 := by
  have : n < 2 ^ 384 := n_lt_R
  nlinarith [m.isLt]

theorem ord_red_out_lt_2R {A S' : ℕ} (m : BitVec 64) (hA : A < 2 ^ 448 + 2 ^ 384)
    (heq : 2 ^ 64 * (S' : ℤ) = (A : ℤ) + (m.toNat : ℤ) * (n : ℤ)) :
    S' < 2 * 2 ^ 384 := by
  have := ord_red_bound_mul m hA
  have : 2 ^ 64 * S' = A + m.toNat * n := by exact_mod_cast heq
  omega

theorem ord_red_bound_sqr {A : ℕ} (m : BitVec 64) (hA : A < 2 ^ 384) :
    A + m.toNat * n < 2 ^ 448 := by
  have : n < 2 ^ 384 := n_lt_R
  nlinarith [m.isLt]

theorem ord_red_out_lt_R {A S' : ℕ} (m : BitVec 64) (hA : A < 2 ^ 384)
    (heq : 2 ^ 64 * (S' : ℤ) = (A : ℤ) + (m.toNat : ℤ) * (n : ℤ)) :
    S' < 2 ^ 384 := by
  have := ord_red_bound_sqr m hA
  have : 2 ^ 64 * S' = A + m.toNat * n := by exact_mod_cast heq
  omega

theorem ord_mul_lt_n_mul_R {a b : Limbs6} (ha : a.CanonicalOrd) (hb : b.CanonicalOrd) :
    a.toNat * b.toNat < n * 2 ^ 384 :=
  Nat.mul_lt_mul_of_lt_of_lt ha (lt_trans hb n_lt_R)

theorem ord_final_lt_two_n {T M S : ℕ} (hT : T < n * 2 ^ 384) (hM : M < 2 ^ 384)
    (heq : 2 ^ 384 * (S : ℤ) = (T : ℤ) + (M : ℤ) * (n : ℤ)) :
    S < 2 * n := by
  have : 2 ^ 384 * S = T + M * n := by exact_mod_cast heq
  nlinarith [n_pos]

/-- AArch64 final conditional subtraction mod `n` via adding `nC = 2^384 - n`:
    `adds/adcs` adds `nC0, nC1, nC2, 0, 0, 0` producing carry `c5`;
    `sbcs xzr, u6, xzr` sets `c_final = (u6 >= !c5)`, so `lo` = `!c_final` selects `u` iff `u + 2^384 * u6 < n`. -/
theorem ord_cond_add_nC {u t : Limbs6} {u6 : BitVec 64} {c5 : Bool}
    (hlt : u.toNat + 2 ^ 384 * u6.toNat < 2 * n)
    (hadd : (t.toNat : ℤ) + (if c5 then (2 ^ 384 : ℤ) else 0) = (u.toNat : ℤ) + (nC : ℤ)) :
    let lo : Bool := !decide (u6.unsigned >= (0#64 : BitVec 64).unsigned + (if c5 then (0 : ℤ) else 1))
    let res : Limbs6 := if lo then u else t
    res.CanonicalOrd ∧
      (res.toNat : ℤ) = (u.toNat : ℤ) + 2 ^ 384 * (u6.toNat : ℤ) -
        (if lo then 0 else (n : ℤ)) := by
  have hnC : (n : ℤ) + (nC : ℤ) = 2 ^ 384 := by exact_mod_cast n_add_nC
  have hnR : n < 2 ^ 384 := n_lt_R
  have hu := u.toNat_lt
  have ht := t.toNat_lt
  have hu6 : u6.toNat ≤ 1 := by omega
  dsimp only [Limbs6.CanonicalOrd, BitVec.unsigned]
  grind

theorem ord_mont_toFqMont {res a b : Limbs6} {M S : ℕ} {lo : Bool}
    (hmont : 2 ^ 384 * (S : ℤ) = ((a.toNat * b.toNat : ℕ) : ℤ) + (M : ℤ) * (n : ℤ))
    (hres : (res.toNat : ℤ) = (S : ℤ) - (if lo then 0 else (n : ℤ))) :
    res.toFqMont = a.toFqMont * b.toFqMont := by
  have hres_fq : (res.toNat : Fq) = (S : Fq) := by
    have h := congrArg (Int.cast (R := Fq)) hres
    cases lo <;> simpa [ZMod.natCast_self] using h
  have hmont_fq : (R : Fq) * (S : Fq) = ((a.toNat * b.toNat : ℕ) : Fq) := by
    have h := congrArg (Int.cast (R := Fq)) hmont
    push_cast at h
    simpa [R, ZMod.natCast_self] using h
  have hfq : res.toFq = ((a.toNat * b.toNat : ℕ) : Fq) * (R_inv_n : Fq) := by
    rw [Limbs6.toFq, hres_fq, ← hmont_fq]
    calc (S : Fq) = ((R : Fq) * (R_inv_n : Fq)) * (S : Fq) := by rw [R_mul_R_inv_n, one_mul]
      _ = (R : Fq) * (S : Fq) * (R_inv_n : Fq) := by ring
  grind [Limbs6.toFqMont]

theorem ord_pow2_step {x r : Fq} (k : ℕ) (h : r = x * x) :
    r ^ (2 ^ k) = x ^ (2 ^ (k + 1)) := by
  rw [h, ← sq, ← pow_mul, Nat.pow_succ, Nat.mul_comm]

end P384.OrdSpec
