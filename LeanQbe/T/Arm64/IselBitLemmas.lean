module

public import LeanQbe.T.Arm64.Isel
public import LeanQbe.T.OpsLemmas
import LeanQbe.T.TargetLemmas

/-!
# AArch64 Bitfield, Shift/Rotate, Compare, and Division Arithmetic Lemmas

Pure bitvector lemmas (`evalUBFM_*`, `evalSBFM_*`, `evalEXTR_*`, subword shift/rotate masks,
`armCmpCond_subs`, `cmp_subword_*`, and `udiv`/`urem`/`sdiv`/`srem` subword lemmas).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open LeanQbe.T
private theorem ubfm_lsl_gen {n m : Nat} (y : BitVec m) (hn : n < m) :
    (if (m - 1 - n) % m ≥ ((m - n) % m) % m then
      ((y >>> (((m - n) % m) % m)).take ((m - 1 - n) % m - ((m - n) % m) % m + 1)).zeroExtend m
    else
      ((y.take ((m - 1 - n) % m + 1)).zeroExtend m) <<< (m - ((m - n) % m) % m)) = y <<< n := by
  have helper : ∀ (k n' : Nat), 0 < n' → n' < m → k = m - n' →
      ((y.take k).zeroExtend m) <<< n' = y <<< n' := by
    rintro _ n' hn0 hn' rfl
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.zeroExtend, BitVec.take, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
    by_cases hni : n' ≤ i
    · simp only [decide_eq_false (by omega : ¬ i < n'), Bool.not_false, Bool.true_and,
        decide_eq_true (by omega : i - n' < m), decide_eq_true (by omega : i - n' < m - n')]
    · simp only [decide_eq_true (by omega : i < n'), Bool.not_true, Bool.false_and]
  rcases (by omega : n = 0 ∨ 0 < n) with rfl | hn0
  · have hm : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
    have hge : (m - 1 - 0) % m ≥ ((m - 0) % m) % m := by simp [hm]
    simp only [hge, ↓reduceIte, BitVec.shiftLeft_zero]
    have hlen : ∀ k : Nat, k = m → (y.take k).zeroExtend m = y := by
      rintro _ rfl; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.zeroExtend, BitVec.take, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, Nat.zero_add]
    rw [show (y >>> (((m - 0) % m) % m)) = y by simp [BitVec.ushiftRight_zero]]
    exact hlen ((m - 1 - 0) % m - ((m - 0) % m) % m + 1) (by simp [hm]; omega)
  · have h1 : ((m - n) % m) % m = m - n := by rw [Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    have h2 : (m - 1 - n) % m = m - 1 - n := Nat.mod_eq_of_lt (by omega)
    have hlt : ¬ (m - 1 - n) % m ≥ ((m - n) % m) % m := by rw [h1, h2]; omega
    simp only [hlt, ↓reduceIte, show m - ((m - n) % m) % m = n by rw [h1]; omega]
    exact helper ((m - 1 - n) % m + 1) n hn0 hn (by rw [h2]; omega)

theorem evalUBFM_lsl {w : RegWidth} (x : w.type) {n : Nat} (hn : n < w.bits) :
    evalUBFM (w := w) x ((w.bits - n) % w.bits) (w.bits - 1 - n) = x <<< n := by
  cases w <;> exact ubfm_lsl_gen x hn

private theorem ubfm_lsr_gen {n m : Nat} (y : BitVec m) (hn : n < m) :
    (if (m - 1) % m ≥ n % m then
      ((y >>> (n % m)).take ((m - 1) % m - n % m + 1)).zeroExtend m
    else
      ((y.take ((m - 1) % m + 1)).zeroExtend m) <<< (m - n % m)) = y >>> n := by
  have helper : ∀ k : Nat, k = m - n → ((y >>> n).take k).zeroExtend m = y >>> n := by
    rintro _ rfl; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.zeroExtend, BitVec.take, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and,
      Nat.zero_add]
    by_cases hil : i < m - n
    · simp [hil]
    · simp only [hil, decide_false, Bool.false_and]; symm
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.isLt
        (Nat.pow_le_pow_right (by omega) (by omega)))
  have h1 : n % m = n := Nat.mod_eq_of_lt hn
  have h2 : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
  simp only [show (m - 1) % m ≥ n % m by rw [h1, h2]; omega, ↓reduceIte]
  rw [show y >>> (n % m) = y >>> n by rw [h1]]
  exact helper _ (by rw [h1, h2]; omega)

theorem evalUBFM_lsr {w : RegWidth} (x : w.type) {n : Nat} (hn : n < w.bits) :
    evalUBFM (w := w) x n (w.bits - 1) = x >>> n := by
  cases w <;> exact ubfm_lsr_gen x hn

private theorem sbfm_asr_gen {n m : Nat} (y : BitVec m) (hn : n < m) :
    (if (m - 1) % m ≥ n % m then
      ((y >>> (n % m)).take ((m - 1) % m - n % m + 1)).signExtend m
    else
      ((y.take ((m - 1) % m + 1)).signExtend (m - (m - n % m))).zeroExtend m <<< (m - n % m)) =
      y.sshiftRight n := by
  have helper : ∀ len : Nat, len = m - n → ((y >>> n).take len).signExtend m = y.sshiftRight n := by
    rintro _ rfl; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.take, BitVec.getLsbD_signExtend, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_sshiftRight, hi, decide_true, Bool.true_and,
      Nat.zero_add]
    by_cases hil : i < m - n
    · simp only [hil, ↓reduceIte, decide_true, Bool.true_and,
        decide_eq_false (by omega : ¬ m ≤ i), Bool.not_false,
        show i + n < m by omega, show n + i = i + n by omega]
    · have h0 : 0 < m := by omega
      simp only [hil, ↓reduceIte, Bool.true_and, decide_eq_false (by omega : ¬ m ≤ i),
        Bool.not_false, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_ushiftRight, show m - n - 1 < m - n by omega, decide_true, Bool.true_and,
        Nat.zero_add, show n + (m - n - 1) = m - 1 by omega, show ¬ (n + i < m) by omega]
  have h1 : n % m = n := Nat.mod_eq_of_lt hn
  have h2 : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
  simp only [show (m - 1) % m ≥ n % m by rw [h1, h2]; omega, ↓reduceIte]
  rw [show y >>> (n % m) = y >>> n by rw [h1]]
  exact helper _ (by rw [h1, h2]; omega)

theorem evalSBFM_asr {w : RegWidth} (x : w.type) {n : Nat} (hn : n < w.bits) :
    evalSBFM (w := w) x n (w.bits - 1) = x.sshiftRight n := by
  cases w <;> exact sbfm_asr_gen x hn

private theorem ubfm_low_gen {n m : Nat} (y : BitVec m) (hn0 : 0 < n) (hn : n ≤ m) :
    (if (n - 1) % m ≥ 0 % m then
      ((y >>> (0 % m)).take ((n - 1) % m - 0 % m + 1)).zeroExtend m
    else
      ((y.take ((n - 1) % m + 1)).zeroExtend m) <<< (m - 0 % m)) =
      (y.setWidth n).setWidth m := by
  have h1 : (n - 1) % m = n - 1 := Nat.mod_eq_of_lt (by omega)
  simp only [Nat.zero_mod, Nat.ge_of_not_lt (Nat.not_lt_zero _), ↓reduceIte, Nat.sub_zero,
    BitVec.ushiftRight_zero]
  have hlen : ∀ k : Nat, n = k → (y.take k).zeroExtend m = (y.setWidth n).setWidth m := by
    intro k hk; subst hk; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.zeroExtend, BitVec.take, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi]
  exact hlen ((n - 1) % m + 1) (by rw [h1]; omega)

theorem evalUBFM_low {w : RegWidth} (x : w.type) {n : Nat} (hn0 : 0 < n) (hn : n ≤ w.bits) :
    evalUBFM (w := w) x 0 (n - 1) = (x.setWidth n).setWidth w.bits := by
  cases w <;> exact ubfm_low_gen x hn0 hn

theorem evalUBFM_bit {w : RegWidth} (x : w.type) {k : Nat} (hk : k < w.bits) :
    evalUBFM (w := w) x k k = BitVec.ofNat w.bits (x.getLsbD k).toNat := by
  cases w <;>
    (simp only [evalUBFM, RegWidth.bits, MemWidth.bits, BitVec.take, BitVec.zeroExtend] at hk ⊢;
     rw [Nat.mod_eq_of_lt hk]; simp only [Nat.le_refl, ↓reduceIte];
     apply BitVec.eq_of_getLsbD_eq; intro i hi
     simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight,
       BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.zero_add]
     by_cases hi0 : i = 0
     · subst hi0; simp [hk]; cases x[k] <;> decide
     · have hi1 : ¬ (i < 1) := by omega
       have hbi : (x.getLsbD k).toNat.testBit i = false :=
         Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
           (by cases x.getLsbD k <;> decide : (x.getLsbD k).toNat < 2 ^ 1)
           (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega)))
       simp [hi1, hbi])

private theorem sbfm_low_gen {n m : Nat} (y : BitVec m) (hn0 : 0 < n) (hn : n ≤ m) :
    (if (n - 1) % m ≥ 0 % m then
      ((y >>> (0 % m)).take ((n - 1) % m - 0 % m + 1)).signExtend m
    else
      ((y.take ((n - 1) % m + 1)).signExtend (m - (m - 0 % m))).zeroExtend m <<< (m - 0 % m)) =
      (y.setWidth n).signExtend m := by
  have h1 : (n - 1) % m = n - 1 := Nat.mod_eq_of_lt (by omega)
  simp only [Nat.zero_mod, Nat.ge_of_not_lt (Nat.not_lt_zero _), ↓reduceIte, Nat.sub_zero,
    BitVec.ushiftRight_zero]
  have helper : ∀ k : Nat, n = k → (y.take k).signExtend m = (y.setWidth n).signExtend m := by
    intro k hk; subst hk; congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.take, hi]
  exact helper ((n - 1) % m + 1) (by rw [h1]; omega)

theorem evalSBFM_low {w : RegWidth} (x : w.type) {n : Nat} (hn0 : 0 < n) (hn : n ≤ w.bits) :
    evalSBFM (w := w) x 0 (n - 1) = (x.setWidth n).signExtend w.bits := by
  cases w <;> exact sbfm_low_gen x hn0 hn

theorem evalUBFM_32_63 (x : BitVec 64) :
    evalUBFM (w := .W64) x 32 63 = x >>> 32 :=
  evalUBFM_lsr x (by decide)

private theorem extr_rotr_gen {m : Nat} (hm : 0 < m) (y : BitVec m) (k : Nat) :
    (let lsb := k % m
     if lsb == 0 then y else (y <<< (m - lsb)) ||| (y >>> lsb)) = y.rotateRight k := by
  dsimp only
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases hk0 : k % m = 0
  · simp [hk0, hi]
  · have hlt := Nat.mod_lt k hm
    by_cases him : i < m - k % m
    · have hsum : i + k % m < m := by omega
      simp [hk0, hi, him, show k % m + i = i + k % m by omega,
        BitVec.getLsbD_eq_getElem hsum]
    · have hge : y.getLsbD (k % m + i) = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hk0, hi, him, hge]

theorem evalEXTR_rotr {w : RegWidth} (x : w.type) (k : Nat) :
    (let lsb := k % w.bits
     if lsb == 0 then x else (x <<< (w.bits - lsb)) ||| (x >>> lsb)) = x.rotateRight k := by
  cases w
  · exact extr_rotr_gen (by omega : 0 < 32) x k
  · exact extr_rotr_gen (by omega : 0 < 64) x k

private theorem extr_fshr_gen {m k : Nat} (a b : BitVec m) (hk : k < m) :
    (if k == 0 then b else (a <<< (m - k)) ||| (b >>> k)) = ((a ++ b) >>> k).extractLsb' 0 m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases hk0 : k = 0
  · subst hk0; simp [BitVec.getLsbD_append, hi]
  · simp only [beq_false_of_ne hk0, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append, hi, decide_true, Bool.true_and, Nat.zero_add]
    by_cases him : i < m - k
    · simp [decide_eq_true him, show i + k < m by omega, show k + i = i + k by omega]
    · have hge : b.getLsbD (k + i) = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [decide_eq_false him, hi, hge, show ¬ (k + i < m) by omega,
        show k + i - m = i - (m - k) by omega,
        BitVec.getLsbD_eq_getElem (by omega : i - (m - k) < m)]

theorem evalEXTR_fshr {n : Nat} (hn : n = 32 ∨ n = 64) (a b : BitVec n) {k : Nat} (hk : k < n) :
    (if k == 0 then b else (a <<< (n - k)) ||| (b >>> k)) = ((a ++ b) >>> k).extractLsb' 0 n := by
  rcases hn with rfl | rfl <;> exact extr_fshr_gen a b hk

private theorem extr_fshl_gen {m k : Nat} (a b : BitVec m) (hk : k < m) :
    (a <<< k) ||| (b >>> (m - k)) = ((a ++ b) <<< k).extractLsb' m m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  by_cases hik : i < k
  · have hc : decide (i < k) = true := decide_eq_true hik
    have hlt2 : decide (m + i < k) = false := decide_eq_false (by omega)
    have hsub : m + i - k < m := by omega
    have h1 : m - k + i = m + i - k := by omega
    have h3 : m + i < m + m := by omega
    simp only [hc, Bool.not_true, Bool.false_and, Bool.false_or, hlt2, Bool.not_false,
      Bool.true_and, hsub, ↓reduceIte, h1, decide_eq_true h3]
  · have hc : decide (i < k) = false := decide_eq_false hik
    have hge : b.getLsbD (m - k + i) = false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
    have hlt2 : decide (m + i < k) = false := decide_eq_false (by omega)
    have hns : ¬ (m + i - k < m) := by omega
    simp only [hc, Bool.not_false, Bool.true_and, hge, Bool.or_false, hlt2, hns, ↓reduceIte,
      show m + i - k - m = i - k by omega]
    simp [decide_eq_true hi]

theorem evalEXTR_fshl {n : Nat} (hn : n = 32 ∨ n = 64) (a b : BitVec n) {k : Nat}
    (hk : k < n) :
    (a <<< k) ||| (b >>> (n - k)) = ((a ++ b) <<< k).extractLsb' n n := by
  rcases hn with rfl | rfl <;> exact extr_fshl_gen a b hk

private theorem and_subword_mask_mod32 {n : Nat} (hn : n = 8 ∨ n = 16) (v : BitVec 32) :
    (v &&& BitVec.ofNat 32 (n - 1)).toNat % 32 = v.toNat % n := by
  rcases hn with rfl | rfl
  · rw [BitVec.toNat_and, show (BitVec.ofNat 32 7).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (2 ^ 3 : Nat) = 8 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega : 8 < 32))]
  · rw [BitVec.toNat_and, show (BitVec.ofNat 32 15).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (2 ^ 4 : Nat) = 16 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega : 16 < 32))]

private theorem subword_shift_mask {n : Nat} (hn : n = 8 ∨ n = 16) (y : BitVec n) :
    (y.setWidth 32 &&& BitVec.ofNat 32 (n - 1)).toNat % 32 = y.toNat % n := by
  have hy32 : y.toNat < 2 ^ 32 := by have := y.isLt; rcases hn with rfl | rfl <;> omega
  rw [and_subword_mask_mod32 hn, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hy32]

theorem shl_subword_mask {n : Nat} (hn : n = 8 ∨ n = 16) (a : BitVec 32) (y : BitVec n) :
    (a <<< ((y.setWidth 32 &&& BitVec.ofNat 32 (n - 1)).toNat % 32)).setWidth n =
      a.setWidth n <<< (y.toNat % n) := by
  rw [subword_shift_mask hn]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h32 : n < 32 := by rcases hn with rfl | rfl <;> omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hci : y.toNat % n ≤ i
  · simp only [decide_eq_false (by omega : ¬ i < y.toNat % n), Bool.not_false, Bool.true_and,
      decide_eq_true (by omega : i < 32), decide_eq_true (by omega : i - y.toNat % n < n)]
  · simp only [decide_eq_true (by omega : i < y.toNat % n), Bool.not_true, Bool.false_and,
      Bool.and_false]

theorem lshr_subword_mask {n : Nat} (hn : n = 8 ∨ n = 16) (x y : BitVec n) :
    ((x.setWidth 32).ushiftRight
      ((y.setWidth 32 &&& BitVec.ofNat 32 (n - 1)).toNat % 32)).setWidth n =
      x >>> (y.toNat % n) := by
  rw [subword_shift_mask hn]
  have hn0 : 0 < n := by rcases hn with rfl | rfl <;> omega
  have hlt : y.toNat % n < n := Nat.mod_lt _ hn0
  have h32 : n < 32 := by rcases hn with rfl | rfl <;> omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  by_cases his : y.toNat % n + i < n
  · simp [show y.toNat % n + i < 32 by omega]
  · have hge2 : x.getLsbD (y.toNat % n + i) = false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [show y.toNat % n + i < 32 by omega, hge2]

theorem ashr_subword_mask {n : Nat} (hn : n = 8 ∨ n = 16) (x y : BitVec n) :
    ((x.signExtend 32).sshiftRight
      ((y.setWidth 32 &&& BitVec.ofNat 32 (n - 1)).toNat % 32)).setWidth n =
      x.sshiftRight (y.toNat % n) := by
  rw [subword_shift_mask hn]
  have hn0 : 0 < n := by rcases hn with rfl | rfl <;> omega
  have hlt : y.toNat % n < n := Nat.mod_lt _ hn0
  have h32 : n < 32 := by rcases hn with rfl | rfl <;> omega
  have hmsb : (x.signExtend 32).msb = x.msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend]
    simp [show 31 < 32 by omega, show ¬ (31 < n) by omega]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend,
    hi, decide_true, Bool.true_and, show ¬ (32 ≤ i) by omega, show ¬ (n ≤ i) by omega]
  have hlt32 : y.toNat % n + i < 32 := by omega
  by_cases his : i + y.toNat % n < n
  · have hni : y.toNat % n + i < n := by omega
    simp only [hlt32, hni, ↓reduceIte, decide_true, Bool.true_and]
  · have hni : ¬ (y.toNat % n + i < n) := by omega
    simp only [hlt32, hni, ↓reduceIte, decide_true, Bool.true_and]

theorem rotr_subword_mask {n : Nat} (hn : n = 8 ∨ n = 16) (x y : BitVec n) :
    let rep := x.setWidth 32 ||| (x.setWidth 32 <<< n)
    (rep.ushiftRight ((y.setWidth 32 &&& BitVec.ofNat 32 (n - 1)).toNat % 32)).setWidth n =
      x.rotateRight (y.toNat % n) := by
  dsimp only; rw [subword_shift_mask hn]
  have hn0 : 0 < n := by rcases hn with rfl | rfl <;> omega
  have hlt : y.toNat % n < n := Nat.mod_lt _ hn0
  have h32 : n < 32 := by rcases hn with rfl | rfl <;> omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
  by_cases his : y.toNat % n + i < n
  · have hni : decide (y.toNat % n + i < n) = true := decide_eq_true his
    have hlt2 : i < n - y.toNat % n := by omega
    simp [hni, hlt2, decide_eq_true (by omega : y.toNat % n + i < 32)]
  · have hni : decide (y.toNat % n + i < n) = false := decide_eq_false his
    have hlt2 : ¬ i < n - y.toNat % n := by omega
    have hge : x.getLsbD (y.toNat % n + i) = false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hni, hlt2, hge, decide_eq_true (by omega : y.toNat % n + i < 32),
      decide_eq_true (by omega : i - (n - y.toNat % n) < 32),
      show y.toNat % n + i - n = i - (n - y.toNat % n) by omega]

theorem rotl_subword_mask {n : Nat} (hn : n = 8 ∨ n = 16) (x y : BitVec n) :
    let rep := x.setWidth 32 ||| (x.setWidth 32 <<< n)
    let cnt := ((0#32 - y.setWidth 32) &&& BitVec.ofNat 32 (n - 1)).toNat % 32
    (rep.ushiftRight cnt).setWidth n = x.rotateLeft (y.toNat % n) := by
  have hcnt : ((0#32 - y.setWidth 32) &&& BitVec.ofNat 32 (n - 1)).toNat % 32 =
      (n - y.toNat % n) % n := by
    have hy32 : y.toNat < 2 ^ 32 := by have := y.isLt; rcases hn with rfl | rfl <;> omega
    rw [and_subword_mask_mod32 hn, BitVec.toNat_sub, BitVec.toNat_zero, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt hy32]
    rcases hn with rfl | rfl <;> omega
  dsimp only; rw [hcnt]
  have hn0 : 0 < n := by rcases hn with rfl | rfl <;> omega
  have hlt : y.toNat % n < n := Nat.mod_lt _ hn0
  have h32 : n < 32 := by rcases hn with rfl | rfl <;> omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_rotateLeft, hi, decide_true, Bool.true_and]
  by_cases hy0 : y.toNat % n = 0
  · simp [hy0, hi, show i < 32 by omega]
  · have hc : (n - y.toNat % n) % n = n - y.toNat % n := Nat.mod_eq_of_lt (by omega)
    rw [hc]
    by_cases hi1 : n - y.toNat % n + i < n
    · simp [decide_eq_true (by omega : n - (y.toNat % n - i) < 32),
        decide_eq_true (by omega : n - (y.toNat % n - i) < n),
        show i < y.toNat % n by omega, show n - y.toNat % n + i = n - (y.toNat % n - i) by omega]
    · have hni : decide (n - y.toNat % n + i < n) = false := decide_eq_false hi1
      have hge : x.getLsbD (n - y.toNat % n + i) = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hni, hge, decide_eq_true (by omega : n - y.toNat % n + i < 32),
        decide_eq_true (by omega : i - y.toNat % n < 32),
        show ¬ i < y.toNat % n by omega, show n - y.toNat % n + i - n = i - y.toNat % n by omega]

theorem armCmpCond_subs {n : Nat} (hn : n = 32 ∨ n = 64) (o : CmpOp) (x y : BitVec n) :
    (armCmpCond o).interp (StatusFlags.subs (x - y) x y) = o.evalBits x y := by
  have hn0 : 0 < n := by rcases hn with rfl | rfl <;> omega
  have hsubz : (x - y == BitVec.zero n) = decide (x = y) := bitvec_sub_eq_zero_iff x y
  have hc_iff : ((((x - y).unsigned : Int) == x.unsigned - y.unsigned) : Bool) = !x.ult y :=
    bitvec_sub_noBorrow_iff x y
  have hslt_iff : ((x - y).msb != ((x - y).signed != x.signed - y.signed)) = x.slt y :=
    bitvec_sub_slt_iff hn0 x y
  have hsge_iff : ((x - y).msb == ((x - y).signed != x.signed - y.signed)) = !x.slt y := by
    rw [← hslt_iff]; cases (x - y).msb <;> cases ((x - y).signed != x.signed - y.signed) <;> rfl
  have hbv_eq : x = y ↔ x.toNat = y.toNat := ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  have hint_eq : x = y ↔ x.toInt = y.toInt := ⟨congrArg BitVec.toInt, BitVec.eq_of_toInt_eq⟩
  simp only [armCmpCond, ArmCond.interp, ArmCond.toKraken, CondCode.interp,
    StatusFlags.subs, StatusFlags.from_result, CmpOp.evalBits]
  rw [hsubz, hc_iff, hslt_iff, hsge_iff]
  simp only [BitVec.ult, BitVec.ule, BitVec.slt, BitVec.sle]
  cases o <;> dsimp only <;> rw [Bool.eq_iff_iff] <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_not, Bool.not_eq_true', ne_eq,
      decide_eq_true_eq, decide_eq_false_iff_not] <;>
    first | (simp only [hbv_eq]; omega) | (simp only [hint_eq]; omega) | omega

theorem cmp_subword_unsigned {n : Nat} (hn : n = 8 ∨ n = 16) (o : CmpOp)
    (ho : armIsSignedCmp o = false) (x y : BitVec n) :
    o.evalBits (x.setWidth 32) (y.setWidth 32) = o.evalBits x y := by
  have hx := x.isLt; have hy := y.isLt
  have hinj : x.setWidth 32 = y.setWidth 32 ↔ x = y := by
    constructor
    · intro h; have := congrArg (BitVec.setWidth n) h
      rcases hn with rfl | rfl <;> simpa using this
    · rintro rfl; rfl
  rcases hn with rfl | rfl <;> cases o <;> simp only [armIsSignedCmp] at ho
  all_goals first
    | exact absurd ho (by decide)
    | (dsimp only [CmpOp.evalBits]; simp only [hinj, ne_eq])
    | (dsimp only [CmpOp.evalBits, BitVec.ult, BitVec.ule];
       simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32),
         Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ 32)])

theorem setWidth_signExtend_self {n w : Nat} (hle : n ≤ w) (x : BitVec n) :
    (x.signExtend w).setWidth n = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi,
    show (i : Nat) < w by omega, decide_true, Bool.true_and, ↓reduceIte]

theorem cmp_subword_signed {n : Nat} (hn : n = 8 ∨ n = 16) (o : CmpOp)
    (ho : armIsSignedCmp o = true) (x y : BitVec n) :
    o.evalBits (x.signExtend 32) (y.signExtend 32) = o.evalBits x y := by
  have hle8 : 8 ≤ 32 := by decide
  have hle16 : 16 ≤ 32 := by decide
  rcases hn with rfl | rfl <;> cases o <;> simp only [armIsSignedCmp] at ho
  all_goals first
    | exact absurd ho (by decide)
    | simp [CmpOp.evalBits, BitVec.slt, BitVec.sle, BitVec.toInt_signExtend_of_le, hle8, hle16]

theorem umod_eq_sub {n : Nat} (a b : BitVec n) : a % b = a - (a / b) * b := by
  apply BitVec.eq_of_toNat_eq
  have h := BitVec.isLt a
  rw [BitVec.toNat_umod, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv]
  have hq : a.toNat / b.toNat * b.toNat ≤ a.toNat := Nat.div_mul_le_self _ _
  have := Nat.mod_add_div a.toNat b.toNat
  rw [Nat.mul_comm] at this
  rw [Nat.mod_eq_of_lt (a := a.toNat / b.toNat * b.toNat) (by omega)]
  rw [show 2 ^ n - a.toNat / b.toNat * b.toNat + a.toNat =
    2 ^ n + (a.toNat - a.toNat / b.toNat * b.toNat) by omega]
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt (a := a.toNat - a.toNat / b.toNat * b.toNat) (by omega)]
  omega

theorem srem_eq_sub {n : Nat} (a b : BitVec n) : a.srem b = a - (a.sdiv b) * b := by
  rw [BitVec.srem_eq, BitVec.sdiv_eq]
  rcases a.msb <;> rcases b.msb <;> simp only [umod_eq_sub, BitVec.udiv_eq] <;>
    simp only [BitVec.neg_mul, BitVec.mul_neg, BitVec.neg_neg, BitVec.sub_eq_add_neg,
      BitVec.neg_add]

theorem udiv_subword_32 {n : Nat} (hn : n = 8 ∨ n = 16) (a b : BitVec n) :
    (a.setWidth 32 / b.setWidth 32).setWidth n = a / b := by
  have ha := a.isLt; have hb := b.isLt
  rcases hn with rfl | rfl <;> apply BitVec.eq_of_toNat_eq <;>
    simp [BitVec.toNat_udiv, Nat.mod_eq_of_lt (by omega : a.toNat < 4294967296),
      Nat.mod_eq_of_lt (by omega : b.toNat < 4294967296)] <;>
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha

theorem urem_subword_32 {n : Nat} (hn : n = 8 ∨ n = 16) (a b : BitVec n) :
    (a.setWidth 32 % b.setWidth 32).setWidth n = a % b := by
  have ha := a.isLt; have hb := b.isLt
  rcases hn with rfl | rfl <;> apply BitVec.eq_of_toNat_eq <;>
    simp [BitVec.toNat_umod, Nat.mod_eq_of_lt (by omega : a.toNat < 4294967296),
      Nat.mod_eq_of_lt (by omega : b.toNat < 4294967296)] <;>
    (by_cases hb0 : b.toNat = 0
     · simp [hb0, ha]
     · exact Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hb0)) hb)

theorem setWidth_sub_of_le {n w : Nat} (hle : n ≤ w) (x y : BitVec w) :
    (x - y).setWidth n = x.setWidth n - y.setWidth n := by
  apply BitVec.eq_of_toNat_eq
  rcases Nat.eq_or_lt_of_le hle with rfl | _
  · simp
  · obtain ⟨k, hk⟩ := Nat.pow_dvd_pow 2 hle
    have hx := x.isLt; have hy := y.isLt
    have hpow : 0 < 2 ^ n := Nat.two_pow_pos n
    have hyk : y.toNat < 2 ^ n * k := hk ▸ hy
    have hqlt : y.toNat / 2 ^ n < k :=
      (Nat.mul_lt_mul_left hpow).mp (by have := Nat.mul_div_le y.toNat (2 ^ n); omega)
    have hdiv : y.toNat = 2 ^ n * (y.toNat / 2 ^ n) + y.toNat % 2 ^ n := by
      have := Nat.div_add_mod y.toNat (2 ^ n); omega
    have hsum_w : y.toNat + (2 ^ n * (k - y.toNat / 2 ^ n - 1) + (2 ^ n - y.toNat % 2 ^ n)) =
        2 ^ w := by
      have hmod := Nat.mod_lt y.toNat hpow
      have hk_rhs :
          2 ^ n * k = 2 ^ n * (k - y.toNat / 2 ^ n - 1) + 2 ^ n + 2 ^ n * (y.toNat / 2 ^ n) := by
        calc 2 ^ n * k = 2 ^ n * ((k - y.toNat / 2 ^ n - 1) + 1 + y.toNat / 2 ^ n) := by
                congr 1; omega
          _ = _ := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
    have hsub_w : 2 ^ w - y.toNat =
        2 ^ n * (k - y.toNat / 2 ^ n - 1) + (2 ^ n - y.toNat % 2 ^ n) :=
      Nat.sub_eq_of_eq_add (by omega)
    simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hle), hsub_w, Nat.add_assoc, Nat.mul_add_mod,
      Nat.add_mod (2 ^ n - y.toNat % 2 ^ n) x.toNat,
      Nat.add_mod (2 ^ n - y.toNat % 2 ^ n) (x.toNat % 2 ^ n),
      Nat.mod_mod]

theorem setWidth_neg_of_le {n w : Nat} (hle : n ≤ w) (x : BitVec w) :
    (-x).setWidth n = -(x.setWidth n) := by
  simpa [BitVec.zero_sub] using setWidth_sub_of_le hle 0#w x

theorem setWidth_mul_of_le {n w : Nat} (hle : n ≤ w) (x y : BitVec w) :
    (x * y).setWidth n = x.setWidth n * y.setWidth n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_mul]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hle), Nat.mul_mod]

theorem sdiv_subword_32 {n : Nat} (hn : n = 8 ∨ n = 16) (a b : BitVec n) :
    ((a.signExtend 32).sdiv (b.signExtend 32)).setWidth n = a.sdiv b := by
  have hle : n ≤ 32 := by rcases hn with rfl | rfl <;> decide
  have hmsb : ∀ x : BitVec n, (x.signExtend 32).msb = x.msb := fun x => by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend]
    have h2 : x.msb = x.getLsbD (n - 1) := by
      rcases hn with rfl | rfl <;> exact BitVec.msb_eq_getLsbD_last x
    rw [h2]; rcases hn with rfl | rfl <;> simp
  have hpos : ∀ {x : BitVec n}, x.msb = false → x.signExtend 32 = x.setWidth 32 := fun {x} hx => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases hin : i < n
    · simp [hin]
    · have hge : x.getLsbD i = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hin, hx, hge]
  have hneg : ∀ {x : BitVec n}, x.msb = true → -(x.signExtend 32) = (-x).setWidth 32 :=
    fun {x} hx => by
    have hse : (x.signExtend 32).toInt = x.toInt := BitVec.toInt_signExtend_of_le hle
    have hxle := BitVec.le_toInt x
    have htoInt : (-(x.signExtend 32)).toInt = -x.toInt := by
      rw [BitVec.toInt_neg_of_ne_intMin (fun he => by
        have := congrArg BitVec.toInt he; rw [hse, BitVec.toInt_intMin] at this
        rcases hn with rfl | rfl <;> omega), hse]
    have hxn := x.isLt
    have hmdec := BitVec.msb_eq_decide x
    rw [hx] at hmdec
    have hhalf : 2 ^ (n - 1) ≤ x.toNat := by simpa using hmdec
    have hcondx := BitVec.toInt_eq_toNat_cond x
    have hxlt : x.toInt < 0 := by rcases hn with rfl | rfl <;> (split at hcondx <;> omega)
    have hx_sub : (-x.toInt).toNat = 2 ^ n - x.toNat := by
      rcases hn with rfl | rfl <;> (split at hcondx <;> omega)
    have hxne0 : x ≠ 0 := fun h0 => by subst h0; simp at hx
    have hxtoNat : x.toNat ≠ 0 := fun h0 => hxne0 (BitVec.eq_of_toNat_eq (by simpa using h0))
    have hneg_nat : (-(x.signExtend 32)).toNat = (-x.toInt).toNat := by
      have hcond := BitVec.toInt_eq_toNat_cond (-(x.signExtend 32))
      have hlt32 := (-(x.signExtend 32)).isLt
      rcases hn with rfl | rfl <;> (split at hcond <;> omega)
    apply BitVec.eq_of_toNat_eq
    simp [hneg_nat, hx_sub, BitVec.toNat_setWidth, BitVec.toNat_neg, hxtoNat,
      Nat.mod_eq_of_lt (by rcases hn with rfl | rfl <;> omega : 2 ^ n - x.toNat < 2 ^ 32)]
  rw [BitVec.sdiv_eq, BitVec.sdiv_eq, hmsb a, hmsb b]
  cases ha : a.msb <;> cases hb : b.msb <;>
    simp [hpos, hneg, setWidth_neg_of_le hle, udiv_subword_32 hn, ha, hb]

theorem srem_subword_32 {n : Nat} (hn : n = 8 ∨ n = 16) (a b : BitVec n) :
    ((a.signExtend 32).srem (b.signExtend 32)).setWidth n = a.srem b := by
  have hle : n ≤ 32 := by rcases hn with rfl | rfl <;> decide
  rw [srem_eq_sub, srem_eq_sub, setWidth_sub_of_le hle, setWidth_mul_of_le hle,
    sdiv_subword_32 hn, setWidth_signExtend_self hle, setWidth_signExtend_self hle]

/-! ## 2. Move/mask chunk bitfield & `mulHi` `BitVec` helpers -/

theorem bv64_mask16_eq {k : Nat} (hk : k < 65536) :
    BitVec.ofNat 64 k &&& 0xFFFF#64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat,
    show (0xFFFF#64 : BitVec 64).toNat = 2 ^ 16 - 1 from rfl,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.and_two_pow_sub_one_eq_mod _ 16,
    Nat.mod_eq_of_lt hk]

theorem chunk16_lt (n s : Nat) : (n >>> s) &&& 0xFFFF < 65536 := by
  rw [Nat.and_two_pow_sub_one_eq_mod _ 16]
  exact Nat.mod_lt _ (by decide)

theorem xor_0xFFFF_lt {k : Nat} (hk : k < 65536) : k ^^^ 0xFFFF < 65536 := by
  rw [← Nat.mod_eq_of_lt hk]
  exact Nat.xor_lt_two_pow (n := 16) (Nat.mod_lt k (by decide)) (by decide)

private theorem bv64_getLsbD_testBit (v : BitVec 64) (j : Nat) :
    v.getLsbD j = v.toNat.testBit j := rfl

private theorem testBit_0xFFFF (j : Nat) : Nat.testBit 0xFFFF j = decide (j < 16) := by
  rw [show (0xFFFF : Nat) = 2 ^ 16 - 1 from rfl, Nat.testBit_two_pow_sub_one]

private theorem bv64_mask16_getLsbD {j : Nat} (hj : j < 64) :
    (0xFFFF#64 : BitVec 64).getLsbD j = decide (j < 16) := by
  rw [BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and, testBit_0xFFFF]

private theorem chunk16_getLsbD_eq (v : BitVec 64) (s i : Nat) (hi : i < 64) :
    (BitVec.ofNat 64 ((v.toNat >>> s) &&& 0xFFFF)).getLsbD i =
      if i < 16 ∧ s + i < 64 then v.getLsbD (s + i) else false := by
  rw [BitVec.getLsbD_ofNat, bv64_getLsbD_testBit]
  simp only [hi, decide_true, Bool.true_and, Nat.testBit_and, Nat.testBit_shiftRight,
    testBit_0xFFFF]
  by_cases hi16 : i < 16
  · simp only [hi16, decide_true, Bool.and_true, true_and]
    split
    · rfl
    · rename_i hge
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt
        (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 64 ≤ s + i)))
  · simp [hi16]

private theorem chunk16_zero_bit {v : BitVec 64} {s j : Nat}
    (hz : (v.toNat >>> s) &&& 0xFFFF = 0) (hj : j < 16) (hsj : s + j < 64) :
    v.getLsbD (s + j) = false := by
  have hbit := congrArg (fun x : BitVec 64 => x.getLsbD j) (congrArg (BitVec.ofNat 64) hz)
  rw [chunk16_getLsbD_eq v s j (by omega)] at hbit
  simpa [hj, hsj] using hbit

private theorem chunk16_mem_range (i : Nat) (hi : i < 64) :
    ∃ s, s ∈ [0, 16, 32, 48] ∧ s ≤ i ∧ i < s + 16 := by
  rcases (by omega : i < 16 ∨ (16 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 64))
    with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨0, by simp, by omega, by omega⟩
  · exact ⟨16, by simp, h1, h2⟩
  · exact ⟨32, by simp, h1, h2⟩
  · exact ⟨48, by simp, h1, h2⟩

theorem armMovz1_eq {v : BitVec 64} {k : Nat} {sh : MovShift .W64}
    (h : armNonZeroChunks v = [(k, sh)]) :
    k < 65536 ∧ BitVec.ofNat 64 k <<< sh.toNat = v := by
  dsimp only [armNonZeroChunks] at h
  let p0 := v.toNat &&& 0xFFFF
  let p1 := (v.toNat >>> 16) &&& 0xFFFF
  let p2 := (v.toNat >>> 32) &&& 0xFFFF
  let p3 := (v.toNat >>> 48) &&& 0xFFFF
  have hp0 : p0 = (v.toNat >>> 0) &&& 0xFFFF := by simp [p0]
  have hchunk : ∀ s, (∀ s', s' ∈ [0, 16, 32, 48] → s' ≠ s → (v.toNat >>> s') &&& 0xFFFF = 0) →
      BitVec.ofNat 64 ((v.toNat >>> s) &&& 0xFFFF) <<< s = v := by
    intro s hz
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    by_cases hle : s ≤ i
    · simp only [decide_eq_false (by omega : ¬ i < s), Bool.not_false, Bool.true_and]
      rw [chunk16_getLsbD_eq v s (i - s) (by omega)]
      by_cases hilt : i < s + 16
      · simp [show i - s < 16 by omega, show s + (i - s) = i by omega, hi]
      · simp only [show ¬ (i - s < 16) by omega, false_and, ↓reduceIte]
        rcases chunk16_mem_range i hi with ⟨s', hsm, hsl, hsu⟩
        have hv0 := chunk16_zero_bit (j := i - s') (hz s' hsm fun e => hilt (e ▸ hsu))
          (by omega) (by omega)
        rw [show s' + (i - s') = i by omega] at hv0; exact hv0.symm
    · simp only [decide_eq_true (by omega : i < s), Bool.not_true, Bool.false_and]
      rcases chunk16_mem_range i hi with ⟨s', hsm, hsl, hsu⟩
      have hv0 := chunk16_zero_bit (j := i - s') (hz s' hsm fun e => hle (e ▸ hsl))
        (by omega) (by omega)
      rw [show s' + (i - s') = i by omega] at hv0; exact hv0.symm
  have hz_close : ∀ s, (s ≠ 0 → p0 = 0) → (s ≠ 16 → p1 = 0) → (s ≠ 32 → p2 = 0) →
      (s ≠ 48 → p3 = 0) →
      ∀ s', s' ∈ [0, 16, 32, 48] → s' ≠ s → (v.toNat >>> s') &&& 0xFFFF = 0 := by
    intro s z0 z1 z2 z3 s' hm hn
    rcases (by simpa using hm : s' = 0 ∨ s' = 16 ∨ s' = 32 ∨ s' = 48) with rfl | rfl | rfl | rfl
    · exact hp0 ▸ z0 hn.symm
    · exact z1 hn.symm
    · exact z2 hn.symm
    · exact z3 hn.symm
  by_cases h0 : p0 = 0 <;> by_cases h1 : p1 = 0 <;>
    by_cases h2 : p2 = 0 <;> by_cases h3 : p3 = 0 <;>
    simp only [p0, p1, p2, p3] at h0 h1 h2 h3 <;>
    simp [List.filter_nil, h0, h1, h2, h3] at h
  · rcases h with ⟨rfl, rfl⟩
    exact ⟨chunk16_lt _ _, hchunk 48 (hz_close 48 (fun _ => h0) (fun _ => h1) (fun _ => h2)
      (fun e => absurd rfl e))⟩
  · rcases h with ⟨rfl, rfl⟩
    exact ⟨chunk16_lt _ _, hchunk 32 (hz_close 32 (fun _ => h0) (fun _ => h1)
      (fun e => absurd rfl e) (fun _ => h3))⟩
  · rcases h with ⟨rfl, rfl⟩
    exact ⟨chunk16_lt _ _, hchunk 16 (hz_close 16 (fun _ => h0) (fun e => absurd rfl e)
      (fun _ => h2) (fun _ => h3))⟩
  · rcases h with ⟨rfl, rfl⟩
    exact ⟨hp0 ▸ chunk16_lt v.toNat 0, hp0 ▸ hchunk 0 (hz_close 0 (fun e => absurd rfl e)
      (fun _ => h1) (fun _ => h2) (fun _ => h3))⟩

private theorem movk_pair_bits {v : BitVec 64} {s1 s2 : Nat}
    (hs1 : s1 = 0 ∨ s1 = 16 ∨ s1 = 32 ∨ s1 = 48)
    (hs2 : s2 = 0 ∨ s2 = 16 ∨ s2 = 32 ∨ s2 = 48) (hne : s1 ≠ s2)
    (hz : ∀ s, s ∈ [0, 16, 32, 48] → s ≠ s1 → s ≠ s2 → (v.toNat >>> s) &&& 0xFFFF = 0) :
    ((BitVec.ofNat 64 ((v.toNat >>> s1) &&& 0xFFFF) <<< s1) &&& ~~~(0xFFFF#64 <<< s2)) |||
      (BitVec.ofNat 64 ((v.toNat >>> s2) &&& 0xFFFF) <<< s2) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    hi, decide_true, Bool.true_and]
  have hcase : ∀ s, (s = 0 ∨ s = 16 ∨ s = 32 ∨ s = 48) →
      (!decide (i < s) && (BitVec.ofNat 64 ((v.toNat >>> s) &&& 0xFFFF)).getLsbD (i - s)) =
        (if s ≤ i ∧ i < s + 16 then v.getLsbD i else false) := by
    intro s _
    by_cases hle : s ≤ i
    · simp only [decide_eq_false (by omega : ¬ i < s), Bool.not_false, Bool.true_and]
      rw [chunk16_getLsbD_eq v s (i - s) (by omega)]
      by_cases hilt : i < s + 16
      · simp [hle, hilt, show i - s < 16 by omega, show s + (i - s) = i by omega, hi]
      · simp [hle, hilt, show ¬ (i - s < 16) by omega]
    · simp [decide_eq_true (by omega : i < s), hle]
  have hmask2 :
      (!(!decide (i < s2) && (0xFFFF#64 : BitVec 64).getLsbD (i - s2))) =
        decide (¬ (s2 ≤ i ∧ i < s2 + 16)) := by
    by_cases hle : s2 ≤ i
    · simp only [decide_eq_false (by omega : ¬ i < s2), Bool.not_false, Bool.true_and,
        bv64_mask16_getLsbD (by omega : i - s2 < 64)]
      by_cases hlt : i < s2 + 16
      · simp [hle, hlt, show i - s2 < 16 by omega]
      · simp [hlt, show ¬ (i - s2 < 16) by omega]
    · simp [decide_eq_true (by omega : i < s2), hle]
  rw [hcase s1 hs1, hcase s2 hs2, hmask2]
  by_cases hi1 : s1 ≤ i ∧ i < s1 + 16 <;> by_cases hi2 : s2 ≤ i ∧ i < s2 + 16
  · exfalso
    rcases hs1 with rfl | rfl | rfl | rfl <;> rcases hs2 with rfl | rfl | rfl | rfl <;> omega
  · simp [hi1, hi2]
  · simp [hi1, hi2]
  · simp only [hi1, hi2, ↓reduceIte, Bool.false_and, Bool.false_or]
    rcases chunk16_mem_range i hi with ⟨s, hsm, hsl, hsu⟩
    have hv0 := chunk16_zero_bit (j := i - s)
      (hz s hsm (fun e => hi1 ⟨e ▸ hsl, e ▸ hsu⟩) (fun e => hi2 ⟨e ▸ hsl, e ▸ hsu⟩))
      (by omega) (by omega)
    rw [show s + (i - s) = i by omega] at hv0; exact hv0.symm

theorem armMovz2_eq {v : BitVec 64} {k1 k2 : Nat} {sh1 sh2 : MovShift .W64}
    (h : armNonZeroChunks v = [(k1, sh1), (k2, sh2)]) :
    k1 < 65536 ∧ k2 < 65536 ∧
      (((BitVec.ofNat 64 k1 <<< sh1.toNat) &&& ~~~(0xFFFF#64 <<< sh2.toNat)) |||
        (BitVec.ofNat 64 k2 <<< sh2.toNat)) = v := by
  dsimp only [armNonZeroChunks] at h
  let p0 := v.toNat &&& 0xFFFF
  let p1 := (v.toNat >>> 16) &&& 0xFFFF
  let p2 := (v.toNat >>> 32) &&& 0xFFFF
  let p3 := (v.toNat >>> 48) &&& 0xFFFF
  have hp0 : p0 = (v.toNat >>> 0) &&& 0xFFFF := by simp [p0]
  have go : ∀ (sh1' sh2' : MovShift .W64) (s1 s2 : Nat),
      sh1 = sh1' → sh2 = sh2' → sh1'.toNat = s1 → sh2'.toNat = s2 →
      s1 ≠ s2 → (s1 = 0 ∨ s1 = 16 ∨ s1 = 32 ∨ s1 = 48) →
      (s2 = 0 ∨ s2 = 16 ∨ s2 = 32 ∨ s2 = 48) →
      k1 = (v.toNat >>> s1) &&& 0xFFFF → k2 = (v.toNat >>> s2) &&& 0xFFFF →
      (∀ s, s ∈ [0, 16, 32, 48] → s ≠ s1 → s ≠ s2 → (v.toNat >>> s) &&& 0xFFFF = 0) →
      k1 < 65536 ∧ k2 < 65536 ∧
        (((BitVec.ofNat 64 k1 <<< sh1.toNat) &&& ~~~(0xFFFF#64 <<< sh2.toNat)) |||
          (BitVec.ofNat 64 k2 <<< sh2.toNat)) = v := by
    rintro sh1' sh2' s1 s2 rfl rfl rfl rfl hne hs1 hs2 rfl rfl hz
    exact ⟨chunk16_lt _ _, chunk16_lt _ _, movk_pair_bits hs1 hs2 hne hz⟩
  have hz_close : ∀ (s1 s2 : Nat),
      (s1 ≠ 0 → s2 ≠ 0 → p0 = 0) →
      (s1 ≠ 16 → s2 ≠ 16 → p1 = 0) →
      (s1 ≠ 32 → s2 ≠ 32 → p2 = 0) →
      (s1 ≠ 48 → s2 ≠ 48 → p3 = 0) →
      ∀ s, s ∈ [0, 16, 32, 48] → s ≠ s1 → s ≠ s2 → (v.toNat >>> s) &&& 0xFFFF = 0 := by
    intro s1 s2 z0 z1 z2 z3 s hm hn1 hn2
    rcases (by simpa using hm : s = 0 ∨ s = 16 ∨ s = 32 ∨ s = 48) with rfl | rfl | rfl | rfl
    · exact hp0 ▸ z0 hn1.symm hn2.symm
    · exact z1 hn1.symm hn2.symm
    · exact z2 hn1.symm hn2.symm
    · exact z3 hn1.symm hn2.symm
  by_cases h0 : p0 = 0 <;> by_cases h1 : p1 = 0 <;>
    by_cases h2 : p2 = 0 <;> by_cases h3 : p3 = 0 <;>
    simp only [p0, p1, p2, p3] at h0 h1 h2 h3 <;>
    simp [List.filter_nil, h0, h1, h2, h3] at h
  · rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact go .LSL32 .LSL48 32 48 rfl rfl rfl rfl (by decide) (by decide) (by decide)
      rfl rfl (hz_close 32 48 (fun _ _ => h0) (fun _ _ => h1)
        (fun e _ => absurd rfl e) (fun _ e => absurd rfl e))
  · rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact go .LSL16 .LSL48 16 48 rfl rfl rfl rfl (by decide) (by decide) (by decide)
      rfl rfl (hz_close 16 48 (fun _ _ => h0) (fun e _ => absurd rfl e)
        (fun _ _ => h2) (fun _ e => absurd rfl e))
  · rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact go .LSL16 .LSL32 16 32 rfl rfl rfl rfl (by decide) (by decide) (by decide)
      rfl rfl (hz_close 16 32 (fun _ _ => h0) (fun e _ => absurd rfl e)
        (fun _ e => absurd rfl e) (fun _ _ => h3))
  · rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact go .LSL0 .LSL48 0 48 rfl rfl rfl rfl (by decide) (by decide) (by decide)
      hp0 rfl (hz_close 0 48 (fun e _ => absurd rfl e) (fun _ _ => h1)
        (fun _ _ => h2) (fun _ e => absurd rfl e))
  · rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact go .LSL0 .LSL32 0 32 rfl rfl rfl rfl (by decide) (by decide) (by decide)
      hp0 rfl (hz_close 0 32 (fun e _ => absurd rfl e) (fun _ _ => h1)
        (fun _ e => absurd rfl e) (fun _ _ => h3))
  · rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact go .LSL0 .LSL16 0 16 rfl rfl rfl rfl (by decide) (by decide) (by decide)
      hp0 rfl (hz_close 0 16 (fun e _ => absurd rfl e) (fun _ e => absurd rfl e)
        (fun _ _ => h2) (fun _ _ => h3))

theorem movk_not_pair_comp {c : BitVec 64} {k1 k2 s1 s2 : Nat}
    (hk2 : k2 < 65536) (hs2 : s2 < 64)
    (heq : ((BitVec.ofNat 64 k1 <<< s1) &&& ~~~(0xFFFF#64 <<< s2)) |||
      (BitVec.ofNat 64 k2 <<< s2) = ~~~c) :
    ((~~~(BitVec.ofNat 64 k1 <<< s1)) &&& ~~~(0xFFFF#64 <<< s2)) |||
      (BitVec.ofNat 64 (k2 ^^^ 0xFFFF) <<< s2) = c := by
  have hk2' : k2 ^^^ 0xFFFF < 65536 := by
    rw [← Nat.mod_eq_of_lt hk2]
    exact Nat.xor_lt_two_pow (n := 16) (Nat.mod_lt k2 (by omega)) (by omega : 0xFFFF < 2 ^ 16)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hnotc : c.getLsbD i = !(~~~c).getLsbD i := by simp [hi]
  rw [hnotc, ← heq]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    hi, decide_true, Bool.true_and]
  by_cases hle : s2 ≤ i
  · simp only [decide_eq_false (by omega : ¬ i < s2), Bool.not_false, Bool.true_and,
      bv64_mask16_getLsbD (by omega : i - s2 < 64)]
    by_cases hij : i - s2 < 16
    · have hxor : (BitVec.ofNat 64 (k2 ^^^ 0xFFFF)).getLsbD (i - s2) =
          !(BitVec.ofNat 64 k2).getLsbD (i - s2) := by
        simp only [BitVec.getLsbD_ofNat, show i - s2 < 64 by omega, decide_true, Bool.true_and,
          Nat.testBit_xor, testBit_0xFFFF, hij, Bool.xor_true]
      rw [hxor]; simp [hij]
    · have hk2f : (BitVec.ofNat 64 k2).getLsbD (i - s2) = false := by
        simp only [BitVec.getLsbD_ofNat, show i - s2 < 64 by omega, decide_true, Bool.true_and]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk2
          (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 16 ≤ i - s2)))
      have hxorf : (BitVec.ofNat 64 (k2 ^^^ 0xFFFF)).getLsbD (i - s2) = false := by
        simp only [BitVec.getLsbD_ofNat, show i - s2 < 64 by omega, decide_true, Bool.true_and]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk2'
          (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 16 ≤ i - s2)))
      rw [hxorf, hk2f]; simp [hij]
  · simp [decide_eq_true (by omega : i < s2)]

private theorem bv64_mask16_sh_getLsbD {s i : Nat} (hi : i < 64) :
    (0xFFFF#64 <<< s).getLsbD i = decide (s ≤ i ∧ i - s < 16) := by
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hsi : s ≤ i
  · simp only [decide_eq_false (by omega : ¬ i < s), Bool.not_false, Bool.true_and, hsi, true_and,
      bv64_mask16_getLsbD (by omega : i - s < 64)]
  · simp [hsi, show i < s by omega]

private theorem bv64_chunk16_out_getLsbD {k s i : Nat} (hk : k < 65536) (hi : i < 64)
    (hout : ¬(s ≤ i ∧ i - s < 16)) :
    (BitVec.ofNat 64 k <<< s).getLsbD i = false := by
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hsi : s ≤ i
  · have hge : 16 ≤ i - s := by omega
    simp only [decide_eq_false (by omega : ¬ i < s), Bool.not_false, Bool.true_and,
      BitVec.getLsbD_ofNat, show i - s < 64 by omega, decide_true, Bool.true_and]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk
      (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
  · simp [show i < s by omega]

theorem movk_not_step (x : BitVec 64) {k s : Nat} (hk : k < 65536) :
    ((~~~x &&& ~~~(0xFFFF#64 <<< s)) ||| (BitVec.ofNat 64 (k ^^^ 0xFFFF) <<< s)) =
      ~~~((x &&& ~~~(0xFFFF#64 <<< s)) ||| (BitVec.ofNat 64 k <<< s)) := by
  have hk' : k ^^^ 0xFFFF < 65536 := by
    rw [← Nat.mod_eq_of_lt hk]
    exact Nat.xor_lt_two_pow (n := 16) (Nat.mod_lt k (by decide)) (by decide)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and, bv64_mask16_sh_getLsbD hi]
  by_cases hsi : s ≤ i ∧ i - s < 16
  · have hxor : (BitVec.ofNat 64 (k ^^^ 0xFFFF)).getLsbD (i - s) =
        !(BitVec.ofNat 64 k).getLsbD (i - s) := by
      simp only [BitVec.getLsbD_ofNat, show i - s < 64 by omega, decide_true, Bool.true_and,
        Nat.testBit_xor, testBit_0xFFFF, hsi.2, Bool.xor_true]
    simp only [hsi.1, hsi.2, and_self, decide_true, Bool.not_true, Bool.and_false, Bool.false_or,
      BitVec.getLsbD_shiftLeft, hi, decide_eq_false (by omega : ¬ i < s), Bool.not_false,
      Bool.true_and, hxor]
  · rw [bv64_chunk16_out_getLsbD hk hi hsi, bv64_chunk16_out_getLsbD hk' hi hsi]
    simp [hsi]

private theorem movk_triple_bits {v : BitVec 64} {s1 s2 s3 : Nat}
    (hz : ∀ s, s ∈ [0, 16, 32, 48] → s ≠ s1 → s ≠ s2 → s ≠ s3 → (v.toNat >>> s) &&& 0xFFFF = 0) :
    let k1 := (v.toNat >>> s1) &&& 0xFFFF
    let k2 := (v.toNat >>> s2) &&& 0xFFFF
    let k3 := (v.toNat >>> s3) &&& 0xFFFF
    let r1 := BitVec.ofNat 64 k1 <<< s1
    let r2 := (r1 &&& ~~~(0xFFFF#64 <<< s2)) ||| (BitVec.ofNat 64 k2 <<< s2)
    ((r2 &&& ~~~(0xFFFF#64 <<< s3)) ||| (BitVec.ofNat 64 k3 <<< s3)) = v := by
  dsimp only
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and, bv64_mask16_sh_getLsbD hi]
  by_cases h3 : s3 ≤ i ∧ i - s3 < 16
  · simp only [h3.1, h3.2, and_self, decide_true, Bool.not_true, Bool.and_false, Bool.false_or,
      BitVec.getLsbD_shiftLeft, hi, decide_eq_false (by omega : ¬ i < s3), Bool.not_false,
      Bool.true_and, chunk16_getLsbD_eq v s3 (i - s3) (by omega), show s3 + (i - s3) = i by omega,
      ↓reduceIte]
  · rw [bv64_chunk16_out_getLsbD (chunk16_lt _ _) hi h3]
    simp only [h3, decide_false, Bool.not_false, Bool.and_true, Bool.or_false]
    by_cases h2 : s2 ≤ i ∧ i - s2 < 16
    · simp only [h2.1, h2.2, and_self, decide_true, Bool.not_true, Bool.and_false, Bool.false_or,
        BitVec.getLsbD_shiftLeft, hi, decide_eq_false (by omega : ¬ i < s2), Bool.not_false,
        Bool.true_and, chunk16_getLsbD_eq v s2 (i - s2) (by omega),
        show s2 + (i - s2) = i by omega, ↓reduceIte]
    · rw [bv64_chunk16_out_getLsbD (chunk16_lt _ _) hi h2]
      simp only [h2, decide_false, Bool.not_false, Bool.and_true, Bool.or_false]
      by_cases h1 : s1 ≤ i ∧ i - s1 < 16
      · simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
          decide_eq_false (by omega : ¬ i < s1), Bool.not_false,
          chunk16_getLsbD_eq v s1 (i - s1) (by omega), h1.2, show s1 + (i - s1) = i by omega,
          and_self, ↓reduceIte]
      · rw [bv64_chunk16_out_getLsbD (chunk16_lt _ _) hi h1]
        rcases chunk16_mem_range i hi with ⟨s, hsm, hsl, hsu⟩
        have hv0 := chunk16_zero_bit (j := i - s)
          (hz s hsm (fun e => h1 ⟨e ▸ hsl, by omega⟩) (fun e => h2 ⟨e ▸ hsl, by omega⟩)
            (fun e => h3 ⟨e ▸ hsl, by omega⟩)) (by omega) (by omega)
        rw [show s + (i - s) = i by omega] at hv0; exact hv0.symm

theorem armMovz3_eq {v : BitVec 64} {k1 k2 k3 : Nat} {sh1 sh2 sh3 : MovShift .W64}
    (h : armNonZeroChunks v = [(k1, sh1), (k2, sh2), (k3, sh3)]) :
    k1 < 65536 ∧ k2 < 65536 ∧ k3 < 65536 ∧
      let r1 := BitVec.ofNat 64 k1 <<< sh1.toNat
      let r2 := (r1 &&& ~~~(0xFFFF#64 <<< sh2.toNat)) ||| (BitVec.ofNat 64 k2 <<< sh2.toNat)
      ((r2 &&& ~~~(0xFFFF#64 <<< sh3.toNat)) ||| (BitVec.ofNat 64 k3 <<< sh3.toNat)) = v := by
  dsimp only [armNonZeroChunks] at h
  let p0 := v.toNat &&& 0xFFFF
  let p1 := (v.toNat >>> 16) &&& 0xFFFF
  let p2 := (v.toNat >>> 32) &&& 0xFFFF
  let p3 := (v.toNat >>> 48) &&& 0xFFFF
  have hp0 : p0 = (v.toNat >>> 0) &&& 0xFFFF := by simp [p0]
  have go : ∀ (sh1' sh2' sh3' : MovShift .W64) (s1 s2 s3 : Nat),
      sh1 = sh1' → sh2 = sh2' → sh3 = sh3' →
      sh1'.toNat = s1 → sh2'.toNat = s2 → sh3'.toNat = s3 →
      k1 = (v.toNat >>> s1) &&& 0xFFFF → k2 = (v.toNat >>> s2) &&& 0xFFFF →
      k3 = (v.toNat >>> s3) &&& 0xFFFF →
      (∀ s, s ∈ [0, 16, 32, 48] → s ≠ s1 → s ≠ s2 → s ≠ s3 → (v.toNat >>> s) &&& 0xFFFF = 0) →
      k1 < 65536 ∧ k2 < 65536 ∧ k3 < 65536 ∧
        let r1 := BitVec.ofNat 64 k1 <<< sh1.toNat
        let r2 := (r1 &&& ~~~(0xFFFF#64 <<< sh2.toNat)) ||| (BitVec.ofNat 64 k2 <<< sh2.toNat)
        ((r2 &&& ~~~(0xFFFF#64 <<< sh3.toNat)) ||| (BitVec.ofNat 64 k3 <<< sh3.toNat)) = v := by
    rintro sh1' sh2' sh3' s1 s2 s3 rfl rfl rfl rfl rfl rfl rfl rfl rfl hz
    exact ⟨chunk16_lt _ _, chunk16_lt _ _, chunk16_lt _ _, movk_triple_bits hz⟩
  have hz_close : ∀ (s1 s2 s3 : Nat),
      (s1 ≠ 0 → s2 ≠ 0 → s3 ≠ 0 → p0 = 0) → (s1 ≠ 16 → s2 ≠ 16 → s3 ≠ 16 → p1 = 0) →
      (s1 ≠ 32 → s2 ≠ 32 → s3 ≠ 32 → p2 = 0) → (s1 ≠ 48 → s2 ≠ 48 → s3 ≠ 48 → p3 = 0) →
      ∀ s, s ∈ [0, 16, 32, 48] → s ≠ s1 → s ≠ s2 → s ≠ s3 → (v.toNat >>> s) &&& 0xFFFF = 0 := by
    intro s1 s2 s3 z0 z1 z2 z3 s hm hn1 hn2 hn3
    rcases (by simpa using hm : s = 0 ∨ s = 16 ∨ s = 32 ∨ s = 48) with rfl | rfl | rfl | rfl
    · exact hp0 ▸ z0 hn1.symm hn2.symm hn3.symm
    · exact z1 hn1.symm hn2.symm hn3.symm
    · exact z2 hn1.symm hn2.symm hn3.symm
    · exact z3 hn1.symm hn2.symm hn3.symm
  by_cases h0 : p0 = 0 <;> by_cases h1 : p1 = 0 <;>
    by_cases h2 : p2 = 0 <;> by_cases h3 : p3 = 0 <;>
    simp only [p0, p1, p2, p3] at h0 h1 h2 h3 <;>
    simp [List.filter_nil, h0, h1, h2, h3] at h
  · rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact go .LSL16 .LSL32 .LSL48 16 32 48 rfl rfl rfl rfl rfl rfl
      rfl rfl rfl (hz_close 16 32 48 (fun _ _ _ => h0) (fun e _ _ => absurd rfl e)
        (fun _ e _ => absurd rfl e) (fun _ _ e => absurd rfl e))
  · rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact go .LSL0 .LSL32 .LSL48 0 32 48 rfl rfl rfl rfl rfl rfl
      hp0 rfl rfl (hz_close 0 32 48 (fun e _ _ => absurd rfl e) (fun _ _ _ => h1)
        (fun _ e _ => absurd rfl e) (fun _ _ e => absurd rfl e))
  · rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact go .LSL0 .LSL16 .LSL48 0 16 48 rfl rfl rfl rfl rfl rfl
      hp0 rfl rfl (hz_close 0 16 48 (fun e _ _ => absurd rfl e) (fun _ e _ => absurd rfl e)
        (fun _ _ _ => h2) (fun _ _ e => absurd rfl e))
  · rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact go .LSL0 .LSL16 .LSL32 0 16 32 rfl rfl rfl rfl rfl rfl
      hp0 rfl rfl (hz_close 0 16 32 (fun e _ _ => absurd rfl e) (fun _ e _ => absurd rfl e)
        (fun _ _ e => absurd rfl e) (fun _ _ _ => h3))

theorem armMovz4_eq (v : BitVec 64) :
    let k0 := v.toNat &&& 0xFFFF
    let k1 := (v.toNat >>> 16) &&& 0xFFFF
    let k2 := (v.toNat >>> 32) &&& 0xFFFF
    let k3 := (v.toNat >>> 48) &&& 0xFFFF
    k0 < 65536 ∧ k1 < 65536 ∧ k2 < 65536 ∧ k3 < 65536 ∧
      let r0 := BitVec.ofNat 64 k0 <<< 0
      let r1 := (r0 &&& ~~~(0xFFFF#64 <<< 16)) ||| (BitVec.ofNat 64 k1 <<< 16)
      let r2 := (r1 &&& ~~~(0xFFFF#64 <<< 32)) ||| (BitVec.ofNat 64 k2 <<< 32)
      ((r2 &&& ~~~(0xFFFF#64 <<< 48)) ||| (BitVec.ofNat 64 k3 <<< 48)) = v := by
  have hp0 : v.toNat &&& 0xFFFF = (v.toNat >>> 0) &&& 0xFFFF := by simp
  refine ⟨hp0 ▸ chunk16_lt v.toNat 0, chunk16_lt _ _, chunk16_lt _ _, chunk16_lt _ _, ?_⟩
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and, bv64_mask16_sh_getLsbD hi]
  by_cases h3 : 48 ≤ i ∧ i - 48 < 16
  · simp only [h3.1, h3.2, and_self, decide_true, Bool.not_true, Bool.and_false, Bool.false_or,
      BitVec.getLsbD_shiftLeft, hi, decide_eq_false (by omega : ¬ i < 48), Bool.not_false,
      Bool.true_and, chunk16_getLsbD_eq v 48 (i - 48) (by omega), show 48 + (i - 48) = i by omega,
      ↓reduceIte]
  · rw [bv64_chunk16_out_getLsbD (chunk16_lt _ _) hi h3]
    simp only [h3, decide_false, Bool.not_false, Bool.and_true, Bool.or_false]
    by_cases h2 : 32 ≤ i ∧ i - 32 < 16
    · simp only [h2.1, h2.2, and_self, decide_true, Bool.not_true, Bool.and_false, Bool.false_or,
        BitVec.getLsbD_shiftLeft, hi, decide_eq_false (by omega : ¬ i < 32), Bool.not_false,
        Bool.true_and, chunk16_getLsbD_eq v 32 (i - 32) (by omega),
        show 32 + (i - 32) = i by omega, ↓reduceIte]
    · rw [bv64_chunk16_out_getLsbD (chunk16_lt _ _) hi h2]
      simp only [h2, decide_false, Bool.not_false, Bool.and_true, Bool.or_false]
      by_cases h1 : 16 ≤ i ∧ i - 16 < 16
      · simp only [h1.1, h1.2, and_self, decide_true, Bool.not_true, Bool.and_false, Bool.false_or,
          BitVec.getLsbD_shiftLeft, hi, decide_eq_false (by omega : ¬ i < 16), Bool.not_false,
          Bool.true_and, chunk16_getLsbD_eq v 16 (i - 16) (by omega),
          show 16 + (i - 16) = i by omega, ↓reduceIte]
      · rw [bv64_chunk16_out_getLsbD (chunk16_lt _ _) hi h1]
        have hi16 : i < 16 := by omega
        simp only [h1, decide_false, Bool.not_false, Bool.and_true, Bool.or_false,
          BitVec.shiftLeft_zero, hp0, chunk16_getLsbD_eq v 0 i hi, hi16, Nat.zero_add, hi,
          and_self, ↓reduceIte]

private theorem orElse_eq_some {α : Type} {a b : Option α} {x : α}
    (h : (a <|> b) = some x) : a = some x ∨ b = some x := by
  cases a with
  | some y => exact Or.inl (by simpa using h)
  | none => exact Or.inr (by simpa using h)

private theorem armTryOrrMovk1?_spec {d : XReg} {c base : BitVec 64} {sh : MovShift .W64}
    {is : List Instr} (h : armTryOrrMovk1? d c base sh = some is) :
    ∃ base' k sh', k < 65536 ∧ is = [armOrrImm64I d base', armMovkI d k sh'] ∧
      ((base' &&& ~~~(0xFFFF#64 <<< sh'.toNat)) ||| (BitVec.ofNat 64 k <<< sh'.toNat)) = c := by
  dsimp only [armTryOrrMovk1?] at h
  split at h
  · rename_i hcond; cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    exact ⟨base, (c.toNat >>> sh.toNat) &&& 0xFFFF, sh, chunk16_lt _ _, rfl, hcond.2⟩
  · cases h

theorem armMovImmOrrMovk1_spec {d : XReg} {c : BitVec 64} {is : List Instr}
    (h : armMovImmOrrMovk1? d c = some is) :
    ∃ base k sh, k < 65536 ∧ is = [armOrrImm64I d base, armMovkI d k sh] ∧
      ((base &&& ~~~(0xFFFF#64 <<< sh.toNat)) ||| (BitVec.ofNat 64 k <<< sh.toNat)) = c := by
  dsimp only [armMovImmOrrMovk1?] at h
  have lane : ∀ sh opp (pe zf : Bool),
      ((if pe = true then armTryOrrMovk1? d c (armSetChunk16 c sh opp) sh else none) <|>
       (if zf = true then
         armTryOrrMovk1? d c (armSetChunk16 c sh 0) sh <|>
         armTryOrrMovk1? d c (armSetChunk16 c sh 0xFFFF) sh
        else none)) = some is →
      ∃ base k sh', k < 65536 ∧ is = [armOrrImm64I d base, armMovkI d k sh'] ∧
        ((base &&& ~~~(0xFFFF#64 <<< sh'.toNat)) ||| (BitVec.ofNat 64 k <<< sh'.toNat)) = c := by
    intro sh opp pe zf hl
    rcases orElse_eq_some hl with h1 | h2
    · split at h1
      · exact armTryOrrMovk1?_spec h1
      · cases h1
    · split at h2
      · rcases orElse_eq_some h2 with h2a | h2b
        · exact armTryOrrMovk1?_spec h2a
        · exact armTryOrrMovk1?_spec h2b
      · cases h2
  rcases orElse_eq_some h with h0 | h
  · exact lane .LSL0 _ _ _ h0
  · rcases orElse_eq_some h with h1 | h
    · exact lane .LSL16 _ _ _ h1
    · rcases orElse_eq_some h with h2 | h3
      · exact lane .LSL32 _ _ _ h2
      · exact lane .LSL48 _ _ _ h3

private theorem armTryOrrMovk2?_spec {d : XReg} {c base : BitVec 64}
    {sh1 sh2 : MovShift .W64} {is : List Instr}
    (h : armTryOrrMovk2? d c base sh1 sh2 = some is) :
    ∃ base' k1 k2 sh1' sh2', k1 < 65536 ∧ k2 < 65536 ∧
      is = [armOrrImm64I d base', armMovkI d k1 sh1', armMovkI d k2 sh2'] ∧
      let r1 := (base' &&& ~~~(0xFFFF#64 <<< sh1'.toNat)) ||| (BitVec.ofNat 64 k1 <<< sh1'.toNat)
      ((r1 &&& ~~~(0xFFFF#64 <<< sh2'.toNat)) ||| (BitVec.ofNat 64 k2 <<< sh2'.toNat)) = c := by
  dsimp only [armTryOrrMovk2?] at h
  split at h
  · rename_i hcond; cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    exact ⟨base, (c.toNat >>> sh1.toNat) &&& 0xFFFF, (c.toNat >>> sh2.toNat) &&& 0xFFFF,
      sh1, sh2, chunk16_lt _ _, chunk16_lt _ _, rfl, hcond.2⟩
  · cases h

theorem armMovImmOrrMovk2_spec {d : XReg} {c : BitVec 64} {is : List Instr}
    (h : armMovImmOrrMovk2? d c = some is) :
    ∃ base k1 k2 sh1 sh2, k1 < 65536 ∧ k2 < 65536 ∧
      is = [armOrrImm64I d base, armMovkI d k1 sh1, armMovkI d k2 sh2] ∧
      let r1 := (base &&& ~~~(0xFFFF#64 <<< sh1.toNat)) ||| (BitVec.ofNat 64 k1 <<< sh1.toNat)
      ((r1 &&& ~~~(0xFFFF#64 <<< sh2.toNat)) ||| (BitVec.ofNat 64 k2 <<< sh2.toNat)) = c := by
  dsimp only [armMovImmOrrMovk2?] at h
  have br : ∀ (p : Bool) base sh1 sh2,
      (if p = true then armTryOrrMovk2? d c base sh1 sh2 else none) = some is →
      ∃ base' k1 k2 sh1' sh2', k1 < 65536 ∧ k2 < 65536 ∧
        is = [armOrrImm64I d base', armMovkI d k1 sh1', armMovkI d k2 sh2'] ∧
        let r1 := (base' &&& ~~~(0xFFFF#64 <<< sh1'.toNat)) ||| (BitVec.ofNat 64 k1 <<< sh1'.toNat)
        ((r1 &&& ~~~(0xFFFF#64 <<< sh2'.toNat)) ||| (BitVec.ofNat 64 k2 <<< sh2'.toNat)) = c := by
    intro p base sh1 sh2 hb
    split at hb
    · exact armTryOrrMovk2?_spec hb
    · cases hb
  rcases orElse_eq_some h with h1 | h
  · exact br _ _ _ _ h1
  · rcases orElse_eq_some h with h2 | h
    · exact br _ _ _ _ h2
    · rcases orElse_eq_some h with h3 | h
      · exact br _ _ _ _ h3
      · rcases orElse_eq_some h with h4 | h
        · exact br _ _ _ _ h4
        · rcases orElse_eq_some h with h5 | h6
          · exact br _ _ _ _ h5
          · exact br _ _ _ _ h6

theorem bv64_take32_unsigned (v : BitVec 64) :
    (v.take 32).unsigned = ((v.setWidth 32).setWidth 64).unsigned := by
  have h32 : v.take 32 = v.setWidth 32 := by ext i; simp [BitVec.take]
  simp only [h32, BitVec.unsigned, BitVec.toNat_setWidth]
  have hlt : v.toNat % 2 ^ 32 < 2 ^ 64 :=
    Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 2 ^ 32)) (by decide : 2 ^ 32 < 2 ^ 64)
  rw [Nat.mod_eq_of_lt hlt]

theorem zeroExtend_setWidth_low {k m : Nat} (hk : k ≤ m) (hk64 : k ≤ 64) (v : BitVec k) :
    ((v.zeroExtend m).setWidth 64).setWidth k = v := by
  rw [BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le _ hk64,
    BitVec.setWidth_setWidth_of_le _ hk, BitVec.setWidth_eq]

theorem take_setWidth_32_low {k : Nat} (hk : k ≤ 32) (v : BitVec 64) :
    ((v.setWidth 32).take k) = v.setWidth k := by
  ext i hi; simp [BitVec.take, show (i : Nat) < 32 by omega]

private theorem mul_lt_pow64' (a b : BitVec 32) : a.toNat * b.toNat < 2 ^ 64 := by
  have ha := a.isLt; have hb := b.isLt
  calc a.toNat * b.toNat ≤ 2 ^ 32 * b.toNat := Nat.mul_le_mul_right _ (Nat.le_of_lt ha)
    _ < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_left (by decide) |>.mpr hb
    _ = 2 ^ 64 := by decide

theorem umulw32_hi' (a b : BitVec 32) :
    ((BitVec.ofInt 64 (a.unsigned * b.unsigned + (0#64).signed)) >>> 32).setWidth 32 =
      BitVec.ofNat 32 (a.toNat * b.toNat / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  have hlt := mul_lt_pow64' a b
  have hdiv : a.toNat * b.toNat / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul hlt
  have hzero : (0#64).signed = 0 := by simp [BitVec.signed]
  rw [hzero, Int.add_zero, BitVec.unsigned, BitVec.unsigned, ← Int.natCast_mul,
    BitVec.ofInt_natCast]
  simp [Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hdiv]

theorem smulw32_hi' (a b : BitVec 32) :
    ((BitVec.ofInt 64 (a.signed * b.signed + (0#64).signed)) >>> 32).setWidth 32 =
      (BitVec.ofInt (32 + 32) (a.toInt * b.toInt)).extractLsb' 32 32 := by
  have hzero : (0#64).signed = 0 := by simp [BitVec.signed]
  rw [hzero, Int.add_zero]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi, BitVec.signed, Nat.add_comm 32 i]

theorem umulw64_hi' (a b : BitVec 64) :
    (BitVec.ofInt 128 (a.unsigned * b.unsigned)).extractLsb' 64 64 =
      BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.unsigned, BitVec.unsigned, ← Int.natCast_mul, BitVec.ofInt_natCast]
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, hi, show 64 + i < 128 by omega,
    decide_true, Bool.true_and]
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

end LeanQbe.T.Arm64
