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

open LeanQbe.T Kraken.AArch64

/-! ### Pure `Nat` / `BitVec` micro-helpers (zero `omega` `_proof_N` bloat) -/

private theorem bv_getLsbD_ge {w : Nat} (x : BitVec w) {i : Nat} (h : w ≤ i) :
    x.getLsbD i = false :=
  Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (Nat.le_succ 1) h))

private theorem nat_sub_add_comm_of_le {a b c : Nat} (h : b ≤ a) : a - b + c = a + c - b :=
  (Nat.sub_add_comm h).symm

private theorem nat_add_sub_cancel_of_lt {m k i : Nat} (hk : k < m) (hge : ¬ i < m - k) :
    k + i - m = i - (m - k) := by
  have h1 : m - k ≤ i := Nat.le_of_not_lt hge
  have h2 : m ≤ k + i := by
    have := Nat.add_le_add_left h1 k; rwa [Nat.add_sub_of_le (Nat.le_of_lt hk)] at this
  apply Nat.add_right_cancel (m := m); rw [Nat.sub_add_cancel h2]; symm
  calc i - (m - k) + m = i - (m - k) + ((m - k) + k) := by rw [Nat.sub_add_cancel (Nat.le_of_lt hk)]
    _ = (i - (m - k) + (m - k)) + k := (Nat.add_assoc _ _ _).symm
    _ = k + i := by rw [Nat.sub_add_cancel h1, Nat.add_comm]

private theorem nat_mod_sub_of_dvd {k n a : Nat} (hn : 0 < n) (hdvd : k % n = 0) (ha : a ≤ k) :
    (k - a) % n = (n - a % n) % n := by
  have hk : n * (k / n) = k := by have := Nat.div_add_mod k n; rwa [hdvd, Nat.add_zero] at this
  have hda := Nat.div_add_mod a n
  by_cases hr : a % n = 0
  · rw [hr, Nat.sub_zero, Nat.mod_self]; rw [hr, Nat.add_zero] at hda
    rw [← hk, ← hda, ← Nat.mul_sub_left_distrib, Nat.mul_mod_right]
  · have hrlt : a % n < n := Nat.mod_lt a hn
    have hqlt : a / n < k / n := Nat.lt_of_not_ge fun hge => by
      have h1 : k ≤ n * (a / n) := by rw [← hk]; exact Nat.mul_le_mul_left n hge
      have h2 : n * (a / n) < a := by
        have := Nat.lt_add_of_pos_right (n := n * (a / n)) (Nat.pos_of_ne_zero hr)
        rwa [hda] at this
      exact Nat.not_lt_of_ge ha (Nat.lt_of_le_of_lt h1 h2)
    have hsub : k - a = n * (k / n - a / n - 1) + (n - a % n) := by
      apply Nat.add_right_cancel (m := a); rw [Nat.sub_add_cancel ha]
      have hq : k / n = (k / n - a / n - 1) + (a / n + 1) := by
        rw [Nat.sub_sub, Nat.sub_add_cancel hqlt]
      calc k = n * ((k / n - a / n - 1) + (a / n + 1)) := by rw [← hq, hk]
        _ = n * (k / n - a / n - 1) + (n * (a / n) + n) := by rw [Nat.mul_add, Nat.mul_succ]
        _ = n * (k / n - a / n - 1) + ((n - a % n) + (n * (a / n) + a % n)) := by
            congr 1; rw [Nat.add_left_comm, Nat.sub_add_cancel (Nat.le_of_lt hrlt), Nat.add_comm]
        _ = n * (k / n - a / n - 1) + (n - a % n) + a := by rw [hda, Nat.add_assoc]
    rw [hsub, Nat.mul_add_mod]

private theorem ubfm_lsl_gen {n m : Nat} (y : BitVec m) (hn : n < m) :
    (if (m - 1 - n) % m ≥ ((m - n) % m) % m then
      ((y >>> (((m - n) % m) % m)).take ((m - 1 - n) % m - ((m - n) % m) % m + 1)).zeroExtend m
    else
      ((y.take ((m - 1 - n) % m + 1)).zeroExtend m) <<< (m - ((m - n) % m) % m)) = y <<< n := by
  have hm0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le n) hn
  have helper : ∀ (k n' : Nat), n' < m → k = m - n' →
      ((y.take k).zeroExtend m) <<< n' = y <<< n' := by
    rintro _ n' hn' rfl
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.zeroExtend, BitVec.take, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
    by_cases hni : n' ≤ i
    · have hltm : i - n' < m := Nat.lt_of_le_of_lt (Nat.sub_le i n') hi
      have hltmn : i - n' < m - n' := Nat.sub_lt_sub_right hni hi
      simp only [decide_eq_false (Nat.not_lt_of_ge hni), Bool.not_false, Bool.true_and,
        decide_eq_true hltm, decide_eq_true hltmn]
    · simp only [decide_eq_true (Nat.lt_of_not_ge hni), Bool.not_true, Bool.false_and]
  cases n with
  | zero =>
    have hm1lt : m - 1 < m := Nat.sub_lt hm0 Nat.zero_lt_one
    have hm : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt hm1lt
    have hge : (m - 1 - 0) % m ≥ ((m - 0) % m) % m := by
      simp only [Nat.sub_zero, Nat.mod_self, Nat.zero_mod, Nat.zero_le]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hge), BitVec.shiftLeft_zero]
    have hsh : ((m - 0) % m) % m = 0 := by simp only [Nat.sub_zero, Nat.mod_self, Nat.zero_mod]
    have hlen : ∀ k : Nat, k = m → (y.take k).zeroExtend m = y := by
      rintro _ rfl; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.zeroExtend, BitVec.take, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, Nat.zero_add]
    have hy0 : y >>> (((m - 0) % m) % m) = y := by rw [hsh, BitVec.ushiftRight_zero]
    rw [hy0]
    exact hlen _ (by rw [Nat.sub_zero, hm, hsh, Nat.sub_zero, Nat.sub_add_cancel hm0])
  | succ k =>
    have hn0 : 0 < k + 1 := Nat.succ_pos k
    have hmnlt : m - (k + 1) < m := Nat.sub_lt hm0 hn0
    have hm1lt : m - 1 - (k + 1) < m :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hm0 Nat.zero_lt_one)
    have h1 : ((m - (k + 1)) % m) % m = m - (k + 1) := by
      rw [Nat.mod_mod, Nat.mod_eq_of_lt hmnlt]
    have h2 : (m - 1 - (k + 1)) % m = m - 1 - (k + 1) := Nat.mod_eq_of_lt hm1lt
    have hsub1 : m - 1 - (k + 1) = m - (k + 1) - 1 := Nat.sub_right_comm m 1 (k + 1)
    have hpos : 0 < m - (k + 1) := Nat.sub_pos_of_lt hn
    have hlt : ¬ (m - 1 - (k + 1)) % m ≥ ((m - (k + 1)) % m) % m := by
      rw [h1, h2, hsub1]; exact Nat.not_le_of_gt (Nat.sub_lt hpos Nat.zero_lt_one)
    have hmn : m - ((m - (k + 1)) % m) % m = k + 1 := by
      rw [h1, Nat.sub_sub_self (Nat.le_of_lt hn)]
    have hlen : (m - 1 - (k + 1)) % m + 1 = m - (k + 1) := by
      rw [h2, hsub1, Nat.sub_add_cancel hpos]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), hmn]
    exact helper _ (k + 1) hn hlen

theorem evalUBFM_lsl {w : RegWidth} (x : w.type) {n : Nat} (hn : n < w.bits) :
    evalUBFM (w := w) x ((w.bits - n) % w.bits) (w.bits - 1 - n) = x <<< n := by
  cases w <;> exact ubfm_lsl_gen x hn

private theorem bfm_hi_arith {n m : Nat} (hn : n < m) :
    n % m = n ∧ (m - 1) % m ≥ n % m ∧ (m - 1) % m - n % m + 1 = m - n := by
  have hm0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le n) hn
  have h1 : n % m = n := Nat.mod_eq_of_lt hn
  have h2 : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (Nat.sub_lt hm0 Nat.zero_lt_one)
  refine ⟨h1, by rw [h1, h2]; exact Nat.le_sub_one_of_lt hn, ?_⟩
  rw [h1, h2, Nat.sub_right_comm, Nat.sub_add_cancel (Nat.sub_pos_of_lt hn)]

private theorem ubfm_lsr_gen {n m : Nat} (y : BitVec m) (hn : n < m) :
    (if (m - 1) % m ≥ n % m then
      ((y >>> (n % m)).take ((m - 1) % m - n % m + 1)).zeroExtend m
    else
      ((y.take ((m - 1) % m + 1)).zeroExtend m) <<< (m - n % m)) = y >>> n := by
  obtain ⟨h1, hge, hlen⟩ := bfm_hi_arith hn
  have helper : ∀ k : Nat, k = m - n → ((y >>> n).take k).zeroExtend m = y >>> n := by
    rintro _ rfl; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.zeroExtend, BitVec.take, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and,
      Nat.zero_add]
    by_cases hil : i < m - n
    · simp only [hil, decide_true, Bool.true_and]
    · simp only [hil, decide_false, Bool.false_and]; symm
      have hge_m : m ≤ n + i := by
        have := Nat.add_le_add_left (Nat.le_of_not_lt hil) n
        rwa [Nat.add_sub_of_le (Nat.le_of_lt hn)] at this
      exact bv_getLsbD_ge y hge_m
  rw [ite_eq_left_of_eq_true _ _ (eq_true hge), show y >>> (n % m) = y >>> n by rw [h1]]
  exact helper _ hlen

theorem evalUBFM_lsr {w : RegWidth} (x : w.type) {n : Nat} (hn : n < w.bits) :
    evalUBFM (w := w) x n (w.bits - 1) = x >>> n := by
  cases w <;> exact ubfm_lsr_gen x hn

private theorem sbfm_asr_gen {n m : Nat} (y : BitVec m) (hn : n < m) :
    (if (m - 1) % m ≥ n % m then
      ((y >>> (n % m)).take ((m - 1) % m - n % m + 1)).signExtend m
    else
      ((y.take ((m - 1) % m + 1)).signExtend (m - (m - n % m))).zeroExtend m <<< (m - n % m)) =
      y.sshiftRight n := by
  obtain ⟨h1, hge, hlen⟩ := bfm_hi_arith hn
  have helper : ∀ k : Nat, k = m - n → ((y >>> n).take k).signExtend m = y.sshiftRight n := by
    rintro _ rfl; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.take, BitVec.getLsbD_signExtend, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_sshiftRight, hi, decide_true, Bool.true_and,
      Nat.zero_add, decide_eq_false (Nat.not_le_of_gt hi), Bool.not_false]
    by_cases hil : i < m - n
    · have hltm : n + i < m := by
        have := Nat.add_lt_add_left hil n
        rwa [Nat.add_sub_of_le (Nat.le_of_lt hn)] at this
      simp only [hil, ↓reduceIte, decide_true, Bool.true_and, hltm]
    · have hpos : 0 < m - n := Nat.sub_pos_of_lt hn
      have hlast : m - n - 1 < m - n := Nat.sub_lt hpos Nat.zero_lt_one
      have hsum : n + (m - n - 1) = m - 1 := by
        rw [← Nat.add_sub_assoc hpos, Nat.add_sub_of_le (Nat.le_of_lt hn)]
      have hge_m : ¬ (n + i < m) := by
        apply Nat.not_lt_of_ge
        have := Nat.add_le_add_left (Nat.le_of_not_lt hil) n
        rwa [Nat.add_sub_of_le (Nat.le_of_lt hn)] at this
      simp only [hil, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_ushiftRight, hlast, decide_true, Bool.true_and, Nat.zero_add, hsum, hge_m]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hge), show y >>> (n % m) = y >>> n by rw [h1]]
  exact helper _ hlen

theorem evalSBFM_asr {w : RegWidth} (x : w.type) {n : Nat} (hn : n < w.bits) :
    evalSBFM (w := w) x n (w.bits - 1) = x.sshiftRight n := by
  cases w <;> exact sbfm_asr_gen x hn

private theorem ubfm_low_gen {n m : Nat} (y : BitVec m) (hn0 : 0 < n) (hn : n ≤ m) :
    (if (n - 1) % m ≥ 0 % m then
      ((y >>> (0 % m)).take ((n - 1) % m - 0 % m + 1)).zeroExtend m
    else
      ((y.take ((n - 1) % m + 1)).zeroExtend m) <<< (m - 0 % m)) =
      (y.setWidth n).setWidth m := by
  have h1 : (n - 1) % m = n - 1 :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.sub_lt hn0 Nat.zero_lt_one) hn)
  simp only [Nat.zero_mod, Nat.ge_of_not_lt (Nat.not_lt_zero _), ↓reduceIte, Nat.sub_zero,
    BitVec.ushiftRight_zero]
  have hlen : ∀ k : Nat, k = n → (y.take k).zeroExtend m = (y.setWidth n).setWidth m := by
    rintro _ rfl; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.zeroExtend, BitVec.take, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
      hi, decide_true, Bool.true_and, Nat.zero_add]
  exact hlen _ (by rw [h1, Nat.sub_add_cancel hn0])

theorem evalUBFM_low {w : RegWidth} (x : w.type) {n : Nat} (hn0 : 0 < n) (hn : n ≤ w.bits) :
    evalUBFM (w := w) x 0 (n - 1) = (x.setWidth n).setWidth w.bits := by
  cases w <;> exact ubfm_low_gen x hn0 hn

private theorem ubfm_bit_gen {m k : Nat} (y : BitVec m) (hk : k < m) :
    (if k % m ≥ k % m then
      ((y >>> (k % m)).take (k % m - k % m + 1)).zeroExtend m
    else
      ((y.take (k % m + 1)).zeroExtend m) <<< (m - k % m)) =
      BitVec.ofNat m (y.getLsbD k).toNat := by
  rw [Nat.mod_eq_of_lt hk]
  simp only [Nat.le_refl, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend, BitVec.take, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.zero_add,
    Nat.sub_self]
  cases i with
  | zero =>
    simp only [Nat.zero_lt_one, decide_true, Bool.true_and, Nat.add_zero]
    cases y.getLsbD k <;> rfl
  | succ j =>
    have hlt1 : ¬ (j + 1 < 1) := Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le j))
    have hbi : (y.getLsbD k).toNat.testBit (j + 1) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
        (by cases y.getLsbD k <;> decide : (y.getLsbD k).toNat < 2 ^ 1)
        (Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.succ_le_succ (Nat.zero_le j))))
    simp only [hlt1, decide_false, Bool.false_and, hbi]

theorem evalUBFM_bit {w : RegWidth} (x : w.type) {k : Nat} (hk : k < w.bits) :
    evalUBFM (w := w) x k k = BitVec.ofNat w.bits (x.getLsbD k).toNat := by
  cases w <;> exact ubfm_bit_gen x hk

private theorem sbfm_low_gen {n m : Nat} (y : BitVec m) (hn0 : 0 < n) (hn : n ≤ m) :
    (if (n - 1) % m ≥ 0 % m then
      ((y >>> (0 % m)).take ((n - 1) % m - 0 % m + 1)).signExtend m
    else
      ((y.take ((n - 1) % m + 1)).signExtend (m - (m - 0 % m))).zeroExtend m <<< (m - 0 % m)) =
      (y.setWidth n).signExtend m := by
  have h1 : (n - 1) % m = n - 1 :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.sub_lt hn0 Nat.zero_lt_one) hn)
  simp only [Nat.zero_mod, Nat.ge_of_not_lt (Nat.not_lt_zero _), ↓reduceIte, Nat.sub_zero,
    BitVec.ushiftRight_zero]
  have hlen : ∀ k : Nat, k = n → (y.take k).signExtend m = (y.setWidth n).signExtend m := by
    rintro _ rfl; congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.take, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
      hi, decide_true, Bool.true_and, Nat.zero_add]
  exact hlen _ (by rw [h1, Nat.sub_add_cancel hn0])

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
  · simp only [hk0, beq_self_eq_true, ↓reduceIte, BitVec.getLsbD_rotateRight, hi, Nat.sub_zero]
    rw [Nat.zero_add]
  · have hlt := Nat.mod_lt k hm
    simp only [beq_false_of_ne hk0, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_rotateRight,
      hi, decide_true, Bool.true_and]
    by_cases him : i < m - k % m
    · have hsum : i + k % m < m := by
        have := Nat.add_lt_add_right him (k % m)
        rwa [Nat.sub_add_cancel (Nat.le_of_lt hlt)] at this
      simp only [him, decide_true, Bool.not_true, Bool.false_and, Bool.false_or, ↓reduceIte,
        Nat.add_comm (k % m) i, BitVec.getLsbD_eq_getElem hsum]
    · have hge_m : m ≤ k % m + i := by
        have := Nat.add_le_add_left (Nat.le_of_not_lt him) (k % m)
        rwa [Nat.add_sub_of_le (Nat.le_of_lt hlt)] at this
      have hge : y.getLsbD (k % m + i) = false := bv_getLsbD_ge y hge_m
      have hsub : i - (m - k % m) < m := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi
      simp only [him, decide_false, Bool.not_false, Bool.true_and, hge, Bool.or_false,
        ↓reduceIte, BitVec.getLsbD_eq_getElem hsub]

theorem evalEXTR_rotr {w : RegWidth} (x : w.type) (k : Nat) :
    (let lsb := k % w.bits
     if lsb == 0 then x else (x <<< (w.bits - lsb)) ||| (x >>> lsb)) = x.rotateRight k := by
  cases w
  · exact extr_rotr_gen (by decide : 0 < 32) x k
  · exact extr_rotr_gen (by decide : 0 < 64) x k

private theorem extr_fshr_gen {m k : Nat} (a b : BitVec m) (hk : k < m) :
    (if k == 0 then b else (a <<< (m - k)) ||| (b >>> k)) = ((a ++ b) >>> k).extractLsb' 0 m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases hk0 : k = 0
  · subst hk0
    simp only [beq_self_eq_true, ↓reduceIte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append, hi, decide_true, Bool.true_and, Nat.zero_add]
  · simp only [beq_false_of_ne hk0, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append, hi, decide_true, Bool.true_and, Nat.zero_add]
    by_cases him : i < m - k
    · have hsum : k + i < m := by
        have := Nat.add_lt_add_left him k
        rwa [Nat.add_sub_of_le (Nat.le_of_lt hk)] at this
      simp only [decide_eq_true him, Bool.not_true, Bool.false_and, Bool.false_or, hsum, ↓reduceIte]
    · have hge_m : m ≤ k + i := by
        have := Nat.add_le_add_left (Nat.le_of_not_lt him) k
        rwa [Nat.add_sub_of_le (Nat.le_of_lt hk)] at this
      have hge : b.getLsbD (k + i) = false := bv_getLsbD_ge b hge_m
      have heq : k + i - m = i - (m - k) := nat_add_sub_cancel_of_lt hk him
      simp only [decide_eq_false him, Bool.not_false, Bool.true_and, hge, Bool.or_false,
        Nat.not_lt_of_ge hge_m, ↓reduceIte, heq]

theorem evalEXTR_fshr {n : Nat} (hn : n = 32 ∨ n = 64) (a b : BitVec n) {k : Nat} (hk : k < n) :
    (if k == 0 then b else (a <<< (n - k)) ||| (b >>> k)) = ((a ++ b) >>> k).extractLsb' 0 n := by
  rcases hn with rfl | rfl <;> exact extr_fshr_gen a b hk

private theorem extr_fshl_gen {m k : Nat} (a b : BitVec m) (hk : k < m) :
    (a <<< k) ||| (b >>> (m - k)) = ((a ++ b) <<< k).extractLsb' m m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hlt2 : ¬ (m + i < k) :=
    Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_lt hk) (Nat.le_add_right m i))
  have h3 : m + i < m + m := Nat.add_lt_add_left hi m
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
    decide_eq_false hlt2, Bool.not_false, decide_eq_true h3]
  by_cases hik : i < k
  · have h1 : m - k + i = m + i - k := nat_sub_add_comm_of_le (Nat.le_of_lt hk)
    have hsub : m + i - k < m := by
      rw [← h1]
      have := Nat.add_lt_add_left hik (m - k)
      rwa [Nat.sub_add_cancel (Nat.le_of_lt hk)] at this
    simp only [decide_eq_true hik, Bool.not_true, Bool.false_and, Bool.false_or,
      hsub, ↓reduceIte, h1]
  · have hki : k ≤ i := Nat.le_of_not_lt hik
    have hge_m : m ≤ m - k + i := by
      have := Nat.add_le_add_left hki (m - k)
      rwa [Nat.sub_add_cancel (Nat.le_of_lt hk)] at this
    have hge : b.getLsbD (m - k + i) = false := bv_getLsbD_ge b hge_m
    have hns : ¬ (m + i - k < m) := by
      rw [← nat_sub_add_comm_of_le (Nat.le_of_lt hk)]; exact Nat.not_lt_of_ge hge_m
    have heq : m + i - k - m = i - k := by
      rw [Nat.add_sub_assoc hki, Nat.add_sub_cancel_left]
    simp only [decide_eq_false hik, Bool.not_false, Bool.true_and, hge, Bool.or_false,
      hns, ↓reduceIte, heq]

theorem evalEXTR_fshl {n : Nat} (hn : n = 32 ∨ n = 64) (a b : BitVec n) {k : Nat}
    (hk : k < n) :
    (a <<< k) ||| (b >>> (n - k)) = ((a ++ b) <<< k).extractLsb' n n := by
  rcases hn with rfl | rfl <;> exact extr_fshl_gen a b hk

private theorem subword_props {n : Nat} (hn : n = 8 ∨ n = 16) :
    0 < n ∧ n ≤ 16 ∧ n < 32 ∧ 2 ^ n < 2 ^ 32 ∧ (2 ^ 32) % n = 0 := by
  rcases hn with rfl | rfl <;> decide

private theorem and_subword_mask_mod32 {n : Nat} (hn : n = 8 ∨ n = 16) (v : BitVec 32) :
    (v &&& BitVec.ofNat 32 (n - 1)).toNat % 32 = v.toNat % n := by
  rcases hn with rfl | rfl
  · rw [BitVec.toNat_and, show (BitVec.ofNat 32 7).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (2 ^ 3 : Nat) = 8 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide : 8 < 32))]
  · rw [BitVec.toNat_and, show (BitVec.ofNat 32 15).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (2 ^ 4 : Nat) = 16 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide : 16 < 32))]

private theorem subword_shift_mask {n : Nat} (hn : n = 8 ∨ n = 16) (y : BitVec n) :
    (y.setWidth 32 &&& BitVec.ofNat 32 (n - 1)).toNat % 32 = y.toNat % n := by
  have hy32 : y.toNat < 2 ^ 32 := Nat.lt_trans y.isLt (subword_props hn).2.2.2.1
  rw [and_subword_mask_mod32 hn, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hy32]

theorem shl_subword_mask {n : Nat} (hn : n = 8 ∨ n = 16) (a : BitVec 32) (y : BitVec n) :
    (a <<< ((y.setWidth 32 &&& BitVec.ofNat 32 (n - 1)).toNat % 32)).setWidth n =
      a.setWidth n <<< (y.toNat % n) := by
  rw [subword_shift_mask hn]
  have h32 : n < 32 := (subword_props hn).2.2.1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hci : y.toNat % n ≤ i
  · simp only [decide_eq_false (Nat.not_lt_of_ge hci), Bool.not_false, Bool.true_and,
      decide_eq_true (Nat.lt_trans hi h32),
      decide_eq_true (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi)]
  · simp only [decide_eq_true (Nat.lt_of_not_ge hci), Bool.not_true, Bool.false_and, Bool.and_false]

theorem lshr_subword_mask {n : Nat} (hn : n = 8 ∨ n = 16) (x y : BitVec n) :
    ((x.setWidth 32).ushiftRight
      ((y.setWidth 32 &&& BitVec.ofNat 32 (n - 1)).toNat % 32)).setWidth n =
      x >>> (y.toNat % n) := by
  rw [subword_shift_mask hn]
  obtain ⟨hn0, hn16, _, _, _⟩ := subword_props hn
  have hlt : y.toNat % n < n := Nat.mod_lt _ hn0
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hsum32 : y.toNat % n + i < 32 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add hlt hi) (Nat.add_le_add hn16 hn16)
  change ((x.setWidth 32 >>> (y.toNat % n)).setWidth n).getLsbD i = _
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and,
    hsum32]

theorem ashr_subword_mask {n : Nat} (hn : n = 8 ∨ n = 16) (x y : BitVec n) :
    ((x.signExtend 32).sshiftRight
      ((y.setWidth 32 &&& BitVec.ofNat 32 (n - 1)).toNat % 32)).setWidth n =
      x.sshiftRight (y.toNat % n) := by
  rw [subword_shift_mask hn]
  obtain ⟨hn0, hn16, h32, _, _⟩ := subword_props hn
  have hlt : y.toNat % n < n := Nat.mod_lt _ hn0
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hlt32 : y.toNat % n + i < 32 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add hlt hi) (Nat.add_le_add hn16 hn16)
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend,
    hi, decide_true, Bool.true_and,
    decide_eq_false (Nat.not_le_of_gt (Nat.lt_trans hi h32)),
    decide_eq_false (Nat.not_le_of_gt hi), Bool.not_false, hlt32, ↓reduceIte]

private theorem rep_ushiftRight_eq_rotr {n c : Nat} (hn16 : n ≤ 16) (hc : c < n) (x : BitVec n) :
    ((x.setWidth 32 ||| (x.setWidth 32 <<< n)).ushiftRight c).setWidth n = x.rotateRight c := by
  have hmod : c % n = c := Nat.mod_eq_of_lt hc
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hsum32 : c + i < 32 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add hc hi) (Nat.add_le_add hn16 hn16)
  change (((x.setWidth 32 ||| (x.setWidth 32 <<< n)) >>> c).setWidth n).getLsbD i = _
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and,
    hsum32, hmod]
  by_cases his : c + i < n
  · have hlt2 : i < n - c := by
      apply Nat.lt_sub_of_add_lt; rwa [Nat.add_comm]
    simp only [hlt2, ↓reduceIte, Nat.add_comm c i,
      BitVec.getLsbD_eq_getElem (Nat.add_comm c i ▸ his)]
    rw [decide_eq_true (Nat.add_comm c i ▸ his)]
    simp only [Bool.not_true, Bool.false_and, Bool.or_false]
  · have hge_n : n ≤ c + i := Nat.le_of_not_lt his
    have hlt2 : ¬ i < n - c := by
      apply Nat.not_lt_of_ge; exact Nat.sub_le_of_le_add (Nat.add_comm c i ▸ hge_n)
    have hsub : c + i - n = i - (n - c) := nat_add_sub_cancel_of_lt hc hlt2
    have hsub_lt : i - (n - c) < n := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi
    have hsub_32 : i - (n - c) < 32 := Nat.lt_trans hsub_lt (Nat.lt_of_le_of_lt hn16 (by decide))
    rw [bv_getLsbD_ge x hge_n]
    simp only [his, decide_false, Bool.not_false, Bool.true_and, Bool.false_or,
      hlt2, ↓reduceIte, hsub, hsub_32, decide_true, BitVec.getLsbD_eq_getElem hsub_lt]

theorem rotr_subword_mask {n : Nat} (hn : n = 8 ∨ n = 16) (x y : BitVec n) :
    let rep := x.setWidth 32 ||| (x.setWidth 32 <<< n)
    (rep.ushiftRight ((y.setWidth 32 &&& BitVec.ofNat 32 (n - 1)).toNat % 32)).setWidth n =
      x.rotateRight (y.toNat % n) := by
  dsimp only; rw [subword_shift_mask hn]
  obtain ⟨hn0, hn16, _, _, _⟩ := subword_props hn
  exact rep_ushiftRight_eq_rotr hn16 (Nat.mod_lt _ hn0) x

private theorem rotr_sub_eq_rotl {n k : Nat} (hk : k < n) (x : BitVec n) :
    x.rotateRight ((n - k) % n) = x.rotateLeft k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateLeft, hi, decide_true, Bool.true_and,
    Nat.mod_eq_of_lt hk]
  cases k with
  | zero =>
    simp only [Nat.sub_zero, Nat.mod_self, Nat.zero_mod, Nat.zero_add, hi, ↓reduceIte,
      Nat.not_lt_zero]
  | succ k' =>
    have hlt : n - (k' + 1) < n :=
      Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hk) (Nat.succ_pos k')
    have hsub_self : n - (n - (k' + 1)) = k' + 1 := Nat.sub_sub_self (Nat.le_of_lt hk)
    simp only [Nat.mod_eq_of_lt hlt, hsub_self]

theorem rotl_subword_mask {n : Nat} (hn : n = 8 ∨ n = 16) (x y : BitVec n) :
    let rep := x.setWidth 32 ||| (x.setWidth 32 <<< n)
    let cnt := ((0#32 - y.setWidth 32) &&& BitVec.ofNat 32 (n - 1)).toNat % 32
    (rep.ushiftRight cnt).setWidth n = x.rotateLeft (y.toNat % n) := by
  obtain ⟨hn0, hn16, _, hpow, hdvd⟩ := subword_props hn
  have hy32 : y.toNat < 2 ^ 32 := Nat.lt_trans y.isLt hpow
  have hcnt : ((0#32 - y.setWidth 32) &&& BitVec.ofNat 32 (n - 1)).toNat % 32 =
      (n - y.toNat % n) % n := by
    rw [and_subword_mask_mod32 hn, BitVec.toNat_sub, BitVec.toNat_zero, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt hy32, Nat.add_zero]
    have hmod_dvd : (2 ^ 32 - y.toNat) % 2 ^ 32 % n = (2 ^ 32 - y.toNat) % n :=
      Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hdvd)
    rw [hmod_dvd, nat_mod_sub_of_dvd hn0 hdvd (Nat.le_of_lt hy32)]
  dsimp only; rw [hcnt, rep_ushiftRight_eq_rotr hn16 (Nat.mod_lt _ hn0),
    rotr_sub_eq_rotl (Nat.mod_lt _ hn0)]

private theorem bool_not_lt_and_ne_nat (a b : Nat) :
    ((!decide (a < b)) && !decide (a = b)) = decide (b < a) := by
  rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, Nat.not_lt]
  exact ⟨fun ⟨h1, h2⟩ => Nat.lt_of_le_of_ne h1 (Ne.symm h2),
    fun h => ⟨Nat.le_of_lt h, Nat.ne_of_gt h⟩⟩

private theorem bool_lt_or_eq_nat (a b : Nat) :
    (decide (a < b) || decide (a = b)) = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq, Nat.le_iff_lt_or_eq]

private theorem bool_not_lt_and_ne_int (a b : Int) :
    ((!decide (a < b)) && !decide (a = b)) = decide (b < a) := by
  rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, Int.not_lt]
  exact ⟨fun ⟨h1, h2⟩ => (Int.le_iff_lt_or_eq.mp h1).resolve_right (Ne.symm h2),
    fun h => ⟨Int.le_of_lt h, Int.ne_of_gt h⟩⟩

private theorem bool_lt_or_eq_int (a b : Int) :
    (decide (a < b) || decide (a = b)) = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq, Int.le_iff_lt_or_eq]

theorem armCmpCond_subs {n : Nat} (hn : n = 32 ∨ n = 64) (o : CmpOp) (x y : BitVec n) :
    (armCmpCond o).interp (StatusFlags.subs (x - y) x y) = o.evalBits x y := by
  have hn0 : 0 < n := by rcases hn with rfl | rfl <;> decide
  have hsubz : (x - y == BitVec.zero n) = decide (x = y) := bitvec_sub_eq_zero_iff x y
  have hc_iff : ((((x - y).unsigned : Int) == x.unsigned - y.unsigned) : Bool) = !x.ult y :=
    bitvec_sub_noBorrow_iff x y
  have hslt_iff : ((x - y).msb != ((x - y).signed != x.signed - y.signed)) = x.slt y :=
    bitvec_sub_slt_iff hn0 x y
  have hsge_iff : ((x - y).msb == ((x - y).signed != x.signed - y.signed)) = !x.slt y := by
    rw [← hslt_iff]; cases (x - y).msb <;> cases ((x - y).signed != x.signed - y.signed) <;> rfl
  have hnat_eq : decide (x = y) = decide (x.toNat = y.toNat) :=
    decide_eq_decide.mpr ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  have hint_eq : decide (x = y) = decide (x.toInt = y.toInt) :=
    decide_eq_decide.mpr ⟨congrArg BitVec.toInt, BitVec.eq_of_toInt_eq⟩
  cases o
  · exact hsubz
  · change (!(x - y == BitVec.zero n)) = decide (x ≠ y)
    rw [hsubz, decide_not]
  · change (!((((x - y).unsigned : Int) == x.unsigned - y.unsigned) : Bool)) = x.ult y
    rw [hc_iff, Bool.not_not]
  · change ((!((((x - y).unsigned : Int) == x.unsigned - y.unsigned) : Bool)) ||
      (x - y == BitVec.zero n)) = x.ule y
    rw [hc_iff, Bool.not_not, hsubz, hnat_eq]; exact bool_lt_or_eq_nat x.toNat y.toNat
  · change ((((x - y).unsigned : Int) == x.unsigned - y.unsigned) &&
      !(x - y == BitVec.zero n)) = y.ult x
    rw [hc_iff, hsubz, hnat_eq]; exact bool_not_lt_and_ne_nat x.toNat y.toNat
  · change ((((x - y).unsigned : Int) == x.unsigned - y.unsigned) : Bool) = y.ule x
    rw [hc_iff, BitVec.ult, BitVec.ule, ← decide_not]
    exact decide_eq_decide.mpr Nat.not_lt
  · exact hslt_iff
  · change ((x - y == BitVec.zero n) ||
      ((x - y).msb != ((x - y).signed != x.signed - y.signed))) = x.sle y
    rw [Bool.or_comm, hslt_iff, hsubz, hint_eq]; exact bool_lt_or_eq_int x.toInt y.toInt
  · change ((!(x - y == BitVec.zero n)) &&
      ((x - y).msb == ((x - y).signed != x.signed - y.signed))) = y.slt x
    rw [Bool.and_comm, hsge_iff, hsubz, hint_eq]; exact bool_not_lt_and_ne_int x.toInt y.toInt
  · change ((x - y).msb == ((x - y).signed != x.signed - y.signed)) = y.sle x
    rw [hsge_iff, BitVec.slt, BitVec.sle, ← decide_not]
    exact decide_eq_decide.mpr Int.not_lt

theorem cmp_subword_unsigned {n : Nat} (hn : n = 8 ∨ n = 16) (o : CmpOp)
    (ho : armIsSignedCmp o = false) (x y : BitVec n) :
    o.evalBits (x.setWidth 32) (y.setWidth 32) = o.evalBits x y := by
  have hpow : 2 ^ n < 2 ^ 32 := (subword_props hn).2.2.2.1
  have hxw : (x.setWidth 32).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt hpow)]
  have hyw : (y.setWidth 32).toNat = y.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans y.isLt hpow)]
  have hinj : x.setWidth 32 = y.setWidth 32 ↔ x = y :=
    ⟨fun h => BitVec.eq_of_toNat_eq (by rw [← hxw, ← hyw, h]), fun h => h ▸ rfl⟩
  cases o
  · exact decide_eq_decide.mpr hinj
  · exact decide_eq_decide.mpr (not_congr hinj)
  · exact congr (congrArg (fun a b => decide (a < b)) hxw) hyw
  · exact congr (congrArg (fun a b => decide (a ≤ b)) hxw) hyw
  · exact congr (congrArg (fun a b => decide (a < b)) hyw) hxw
  · exact congr (congrArg (fun a b => decide (a ≤ b)) hyw) hxw
  all_goals exact absurd ho (by decide)

theorem setWidth_signExtend_self {n w : Nat} (hle : n ≤ w) (x : BitVec n) :
    (x.signExtend w).setWidth n = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi,
    Nat.lt_of_lt_of_le hi hle, decide_true, Bool.true_and, ↓reduceIte]

theorem cmp_subword_signed {n : Nat} (hn : n = 8 ∨ n = 16) (o : CmpOp)
    (ho : armIsSignedCmp o = true) (x y : BitVec n) :
    o.evalBits (x.signExtend 32) (y.signExtend 32) = o.evalBits x y := by
  have hle : n ≤ 32 := Nat.le_of_lt (subword_props hn).2.2.1
  have hxi : (x.signExtend 32).toInt = x.toInt := BitVec.toInt_signExtend_of_le hle
  have hyi : (y.signExtend 32).toInt = y.toInt := BitVec.toInt_signExtend_of_le hle
  cases o
  case slt => exact congr (congrArg (fun a b => decide (a < b)) hxi) hyi
  case sle => exact congr (congrArg (fun a b => decide (a ≤ b)) hxi) hyi
  case sgt => exact congr (congrArg (fun a b => decide (a < b)) hyi) hxi
  case sge => exact congr (congrArg (fun a b => decide (a ≤ b)) hyi) hxi
  all_goals exact absurd ho (by decide)

theorem umod_eq_sub {n : Nat} (a b : BitVec n) : a % b = a - (a / b) * b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv]
  let q := a.toNat / b.toNat * b.toNat
  have hq : q ≤ a.toNat := Nat.div_mul_le_self _ _
  have hq_lt : q < 2 ^ n := Nat.lt_of_le_of_lt hq a.isLt
  have hrem : a.toNat - q = a.toNat % b.toNat := by
    have h := Nat.mod_add_div a.toNat b.toNat
    rw [Nat.mul_comm] at h
    exact Nat.sub_eq_of_eq_add h.symm
  have hsum : 2 ^ n - q + a.toNat = 2 ^ n + (a.toNat - q) := by
    calc 2 ^ n - q + a.toNat = 2 ^ n - q + (q + (a.toNat - q)) := by
          rw [Nat.add_sub_of_le hq]
      _ = (2 ^ n - q + q) + (a.toNat - q) := (Nat.add_assoc _ _ _).symm
      _ = 2 ^ n + (a.toNat - q) := by rw [Nat.sub_add_cancel (Nat.le_of_lt hq_lt)]
  change a.toNat % b.toNat = (2 ^ n - q % 2 ^ n + a.toNat) % 2 ^ n
  rw [Nat.mod_eq_of_lt hq_lt, hsum, Nat.add_mod_left,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt), hrem]

theorem srem_eq_sub {n : Nat} (a b : BitVec n) : a.srem b = a - (a.sdiv b) * b := by
  rw [BitVec.srem_eq, BitVec.sdiv_eq]
  rcases a.msb <;> rcases b.msb <;> simp only [umod_eq_sub, BitVec.udiv_eq] <;>
    simp only [BitVec.neg_mul, BitVec.mul_neg, BitVec.neg_neg, BitVec.sub_eq_add_neg,
      BitVec.neg_add]

theorem udiv_subword_32 {n : Nat} (hn : n = 8 ∨ n = 16) (a b : BitVec n) :
    (a.setWidth 32 / b.setWidth 32).setWidth n = a / b := by
  have hpow : 2 ^ n < 2 ^ 32 := (subword_props hn).2.2.2.1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_udiv, BitVec.toNat_udiv,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans a.isLt hpow),
    Nat.mod_eq_of_lt (Nat.lt_trans b.isLt hpow),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt)]

theorem urem_subword_32 {n : Nat} (hn : n = 8 ∨ n = 16) (a b : BitVec n) :
    (a.setWidth 32 % b.setWidth 32).setWidth n = a % b := by
  have hpow : 2 ^ n < 2 ^ 32 := (subword_props hn).2.2.2.1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_umod, BitVec.toNat_umod,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans a.isLt hpow),
    Nat.mod_eq_of_lt (Nat.lt_trans b.isLt hpow)]
  by_cases hb0 : b.toNat = 0
  · rw [hb0, Nat.mod_zero, Nat.mod_eq_of_lt a.isLt]
  · exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hb0)) b.isLt)

theorem setWidth_sub_of_le {n w : Nat} (hle : n ≤ w) (x y : BitVec w) :
    (x - y).setWidth n = x.setWidth n - y.setWidth n := by
  rw [BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ hle, BitVec.setWidth_neg_of_le hle,
    ← BitVec.sub_eq_add_neg]

theorem setWidth_neg_of_le {n w : Nat} (hle : n ≤ w) (x : BitVec w) :
    (-x).setWidth n = -(x.setWidth n) :=
  BitVec.setWidth_neg_of_le hle

theorem setWidth_mul_of_le {n w : Nat} (hle : n ≤ w) (x y : BitVec w) :
    (x * y).setWidth n = x.setWidth n * y.setWidth n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_mul]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hle), Nat.mul_mod]

private theorem signExtend_32_msb {n : Nat} (hn : n = 8 ∨ n = 16) (x : BitVec n) :
    (x.signExtend 32).msb = x.msb := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend]
  have h31 : ¬ (31 < n) := by rcases hn with rfl | rfl <;> decide
  simp only [show (31 : Nat) < 32 from by decide, decide_true, Bool.true_and, h31, ↓reduceIte]

private theorem signExtend_32_of_msb_false {n : Nat} (x : BitVec n) (hx : x.msb = false) :
    x.signExtend 32 = x.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases hin : i < n
  · simp only [hin, ↓reduceIte]
  · simp only [hin, ↓reduceIte, hx, bv_getLsbD_ge x (Nat.le_of_not_lt hin)]

private theorem neg_signExtend_32_of_msb_true {n : Nat} (hn : n = 8 ∨ n = 16)
    (x : BitVec n) (hx : x.msb = true) :
    -(x.signExtend 32) = (-x).setWidth 32 := by
  have hle : n ≤ 32 := Nat.le_of_lt (subword_props hn).2.2.1
  have hse : (x.signExtend 32).toInt = x.toInt := BitVec.toInt_signExtend_of_le hle
  have htoInt : x.toInt = (x.toNat : Int) - (2 ^ n : Nat) := by
    simp only [BitVec.toInt_eq_msb_cond, hx, ↓reduceIte]
  have hneg_int : -x.toInt = ((2 ^ n - x.toNat : Nat) : Int) := by
    rw [htoInt, Int.neg_sub, Int.ofNat_sub (Nat.le_of_lt x.isLt)]
  have hxne0 : x.toNat ≠ 0 := by
    intro h0
    have hz : x = 0#n := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
    rw [hz, BitVec.msb_zero] at hx; cases hx
  have hneg_toNat : (-x).toNat = 2 ^ n - x.toNat := by
    rw [BitVec.toNat_neg]
    exact Nat.mod_eq_of_lt (Nat.sub_lt (Nat.pow_pos (by decide : 0 < 2)) (Nat.pos_of_ne_zero hxne0))
  calc -(x.signExtend 32) = -(BitVec.ofInt 32 (x.signExtend 32).toInt) := by
        rw [BitVec.ofInt_toInt]
    _ = BitVec.ofInt 32 (-x.toInt) := by rw [hse, BitVec.ofInt_neg]
    _ = BitVec.ofNat 32 (2 ^ n - x.toNat) := by rw [hneg_int, BitVec.ofInt_natCast]
    _ = (-x).setWidth 32 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, hneg_toNat]

theorem sdiv_subword_32 {n : Nat} (hn : n = 8 ∨ n = 16) (a b : BitVec n) :
    ((a.signExtend 32).sdiv (b.signExtend 32)).setWidth n = a.sdiv b := by
  have hle : n ≤ 32 := Nat.le_of_lt (subword_props hn).2.2.1
  rw [BitVec.sdiv_eq, BitVec.sdiv_eq, signExtend_32_msb hn a, signExtend_32_msb hn b]
  cases ha : a.msb <;> cases hb : b.msb
  · rw [signExtend_32_of_msb_false a ha, signExtend_32_of_msb_false b hb]
    exact udiv_subword_32 hn a b
  · rw [signExtend_32_of_msb_false a ha, neg_signExtend_32_of_msb_true hn b hb,
      setWidth_neg_of_le hle]
    exact congrArg (- ·) (udiv_subword_32 hn a (-b))
  · rw [neg_signExtend_32_of_msb_true hn a ha, signExtend_32_of_msb_false b hb,
      setWidth_neg_of_le hle]
    exact congrArg (- ·) (udiv_subword_32 hn (-a) b)
  · rw [neg_signExtend_32_of_msb_true hn a ha, neg_signExtend_32_of_msb_true hn b hb]
    exact udiv_subword_32 hn (-a) (-b)

theorem srem_subword_32 {n : Nat} (hn : n = 8 ∨ n = 16) (a b : BitVec n) :
    ((a.signExtend 32).srem (b.signExtend 32)).setWidth n = a.srem b := by
  have hle : n ≤ 32 := Nat.le_of_lt (subword_props hn).2.2.1
  rw [srem_eq_sub, srem_eq_sub, setWidth_sub_of_le hle, setWidth_mul_of_le hle,
    sdiv_subword_32 hn, setWidth_signExtend_self hle, setWidth_signExtend_self hle]

/-! ## 2. Move/mask chunk bitfield & `mulHi` `BitVec` helpers -/

theorem bv64_mask16_eq {k : Nat} (hk : k < 65536) :
    BitVec.ofNat 64 k &&& 0xFFFF#64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat,
    show (0xFFFF#64 : BitVec 64).toNat = 2 ^ 16 - 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide : 65536 < 2 ^ 64)),
    Nat.and_two_pow_sub_one_eq_mod _ 16, Nat.mod_eq_of_lt hk]

theorem chunk16_lt (n s : Nat) : (n >>> s) &&& 0xFFFF < 65536 := by
  rw [Nat.and_two_pow_sub_one_eq_mod _ 16]
  exact Nat.mod_lt _ (by decide)

theorem xor_0xFFFF_lt {k : Nat} (hk : k < 65536) : k ^^^ 0xFFFF < 65536 := by
  rw [← Nat.mod_eq_of_lt hk]
  exact Nat.xor_lt_two_pow (n := 16) (Nat.mod_lt k (by decide)) (by decide)

private theorem testBit_0xFFFF (j : Nat) : Nat.testBit 0xFFFF j = decide (j < 16) := by
  rw [show (0xFFFF : Nat) = 2 ^ 16 - 1 from rfl, Nat.testBit_two_pow_sub_one]

private theorem bv64_mask16_getLsbD {j : Nat} (hj : j < 64) :
    (0xFFFF#64 : BitVec 64).getLsbD j = decide (j < 16) := by
  rw [BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and, testBit_0xFFFF]

private theorem chunk16_getLsbD_eq (v : BitVec 64) (s i : Nat) (hi : i < 64) :
    (BitVec.ofNat 64 ((v.toNat >>> s) &&& 0xFFFF)).getLsbD i =
      if i < 16 ∧ s + i < 64 then v.getLsbD (s + i) else false := by
  rw [BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and, Nat.testBit_and, Nat.testBit_shiftRight,
    testBit_0xFFFF]
  by_cases hi16 : i < 16
  · simp only [hi16, decide_true, Bool.and_true, true_and]
    by_cases hsi : s + i < 64
    · simp only [hsi, ↓reduceIte]; rfl
    · simp only [hsi, ↓reduceIte]
      exact bv_getLsbD_ge v (Nat.le_of_not_lt hsi)
  · simp only [hi16, decide_false, Bool.and_false, false_and, ↓reduceIte]

private theorem bv64_mask16_sh_getLsbD {s i : Nat} (hi : i < 64) :
    (0xFFFF#64 <<< s).getLsbD i = decide (s ≤ i ∧ i - s < 16) := by
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hsi : s ≤ i
  · simp only [decide_eq_false (Nat.not_lt_of_ge hsi), Bool.not_false, Bool.true_and, hsi, true_and,
      bv64_mask16_getLsbD (Nat.lt_of_le_of_lt (Nat.sub_le i s) hi)]
  · simp only [decide_eq_true (Nat.lt_of_not_ge hsi), Bool.not_true, Bool.false_and,
      hsi, false_and, decide_false]

private theorem bv64_chunk16_out_getLsbD {k s i : Nat} (hk : k < 65536) (hi : i < 64)
    (hout : ¬(s ≤ i ∧ i - s < 16)) :
    (BitVec.ofNat 64 k <<< s).getLsbD i = false := by
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hsi : s ≤ i
  · have hge : 16 ≤ i - s := Nat.le_of_not_lt (fun hlt => hout ⟨hsi, hlt⟩)
    simp only [decide_eq_false (Nat.not_lt_of_ge hsi), Bool.not_false, Bool.true_and,
      BitVec.getLsbD_ofNat, decide_eq_true (Nat.lt_of_le_of_lt (Nat.sub_le i s) hi),
      Bool.true_and]
    exact Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
  · simp only [decide_eq_true (Nat.lt_of_not_ge hsi), Bool.not_true, Bool.false_and]

private theorem bv64_movz_getLsbD (v : BitVec 64) (s : Nat) {i : Nat} (hi : i < 64) :
    (BitVec.ofNat 64 ((v.toNat >>> s) &&& 0xFFFF) <<< s).getLsbD i =
      if s ≤ i ∧ i - s < 16 then v.getLsbD i else false := by
  by_cases hsi : s ≤ i ∧ i - s < 16
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hsi)]
    simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
      decide_eq_false (Nat.not_lt_of_ge hsi.1), Bool.not_false,
      chunk16_getLsbD_eq v s (i - s) (Nat.lt_of_le_of_lt (Nat.sub_le i s) hi),
      Nat.add_sub_of_le hsi.1, hsi.2, and_self, ↓reduceIte]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hsi)]
    exact bv64_chunk16_out_getLsbD (chunk16_lt _ _) hi hsi

private theorem bv64_movk_getLsbD (x v : BitVec 64) (s : Nat) {i : Nat} (hi : i < 64) :
    ((x &&& ~~~(0xFFFF#64 <<< s)) |||
      (BitVec.ofNat 64 ((v.toNat >>> s) &&& 0xFFFF) <<< s)).getLsbD i =
      if s ≤ i ∧ i - s < 16 then v.getLsbD i else x.getLsbD i := by
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and, bv64_mask16_sh_getLsbD hi, bv64_movz_getLsbD v s hi]
  by_cases hsi : s ≤ i ∧ i - s < 16
  · rw [decide_eq_true hsi, ite_eq_left_of_eq_true _ _ (eq_true hsi),
      ite_eq_left_of_eq_true _ _ (eq_true hsi)]
    simp only [Bool.not_true, Bool.and_false, Bool.false_or]
  · rw [decide_eq_false hsi, ite_eq_right_of_eq_false _ _ (eq_false hsi),
      ite_eq_right_of_eq_false _ _ (eq_false hsi)]
    simp only [Bool.not_false, Bool.and_true, Bool.or_false]

private theorem chunk16_zero_bit {v : BitVec 64} {s i : Nat} (hi : i < 64)
    (hz : (v.toNat >>> s) &&& 0xFFFF = 0) (hsi : s ≤ i ∧ i - s < 16) :
    v.getLsbD i = false := by
  have h := bv64_movz_getLsbD v s hi
  rw [hz, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.zero_shiftLeft,
    BitVec.getLsbD_zero, ite_eq_left_of_eq_true _ _ (eq_true hsi)] at h
  exact h.symm

private theorem chunk16_shift_of_lt {i : Nat} (hi : i < 64) :
    ∃ sh : MovShift .W64, sh.toNat ≤ i ∧ i - sh.toNat < 16 := by
  by_cases h16 : i < 16
  · exact ⟨.LSL0, Nat.zero_le i, by rwa [MovShift.toNat, Nat.sub_zero]⟩
  · by_cases h32 : i < 32
    · exact ⟨.LSL16, Nat.le_of_not_lt h16, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h16) h32⟩
    · by_cases h48 : i < 48
      · exact ⟨.LSL32, Nat.le_of_not_lt h32, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h32) h48⟩
      · exact ⟨.LSL48, Nat.le_of_not_lt h48, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h48) hi⟩

private theorem armNonZeroChunks_mem_val {v : BitVec 64} {k : Nat} {sh : MovShift .W64}
    (hm : (k, sh) ∈ armNonZeroChunks v) :
    k = (v.toNat >>> sh.toNat) &&& 0xFFFF := by
  have h1 := (List.mem_filter.mp hm).1
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private theorem armNonZeroChunks_complete (v : BitVec 64) (sh : MovShift .W64) :
    (∃ k, (k, sh) ∈ armNonZeroChunks v) ∨ (v.toNat >>> sh.toNat) &&& 0xFFFF = 0 := by
  by_cases hz : (v.toNat >>> sh.toNat) &&& 0xFFFF = 0
  · exact Or.inr hz
  · refine Or.inl ⟨(v.toNat >>> sh.toNat) &&& 0xFFFF, List.mem_filter.mpr ⟨?_, ?_⟩⟩
    · cases sh <;> simp [MovShift.toNat]
    · simp only [bne_iff_ne, ne_eq, hz, not_false_eq_true]

private theorem ite_eq_of_neg {α : Type} {P : Prop} [Decidable P] {a b : α}
    (h : ¬ P → b = a) : (if P then a else b) = a := by
  by_cases hp : P
  · exact ite_eq_left_of_eq_true _ _ (eq_true hp)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)]; exact h hp

private theorem armMovz_miss_eq_false {v : BitVec 64} {xs : List (Nat × MovShift .W64)}
    (h : armNonZeroChunks v = xs) {i : Nat} (hi : i < 64)
    (hmiss : ∀ p ∈ xs, ¬(p.2.toNat ≤ i ∧ i - p.2.toNat < 16)) :
    false = v.getLsbD i := by
  rcases chunk16_shift_of_lt hi with ⟨sh', hsh'⟩
  rcases armNonZeroChunks_complete v sh' with ⟨k', hm⟩ | hz
  · exact absurd hsh' (hmiss (k', sh') (h ▸ hm))
  · exact (chunk16_zero_bit hi hz hsh').symm

theorem armMovz1_eq {v : BitVec 64} {k : Nat} {sh : MovShift .W64}
    (h : armNonZeroChunks v = [(k, sh)]) :
    k < 65536 ∧ BitVec.ofNat 64 k <<< sh.toNat = v := by
  have hk := armNonZeroChunks_mem_val (h ▸ List.Mem.head _)
  refine ⟨hk ▸ chunk16_lt _ _, ?_⟩
  rw [hk]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [bv64_movz_getLsbD v sh.toNat hi]
  exact ite_eq_of_neg fun h1 => armMovz_miss_eq_false h hi fun p hp => by
    simp only [List.mem_singleton] at hp; exact hp ▸ h1

theorem armMovz2_eq {v : BitVec 64} {k1 k2 : Nat} {sh1 sh2 : MovShift .W64}
    (h : armNonZeroChunks v = [(k1, sh1), (k2, sh2)]) :
    k1 < 65536 ∧ k2 < 65536 ∧
      (((BitVec.ofNat 64 k1 <<< sh1.toNat) &&& ~~~(0xFFFF#64 <<< sh2.toNat)) |||
        (BitVec.ofNat 64 k2 <<< sh2.toNat)) = v := by
  have hk1 := armNonZeroChunks_mem_val (h ▸ List.Mem.head _)
  have hk2 := armNonZeroChunks_mem_val (h ▸ List.Mem.tail _ (List.Mem.head _))
  refine ⟨hk1 ▸ chunk16_lt _ _, hk2 ▸ chunk16_lt _ _, ?_⟩
  rw [hk1, hk2]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [bv64_movk_getLsbD _ v sh2.toNat hi, bv64_movz_getLsbD v sh1.toNat hi]
  exact ite_eq_of_neg fun h2 => ite_eq_of_neg fun h1 => armMovz_miss_eq_false h hi fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> assumption

theorem movk_not_step (x : BitVec 64) {k s : Nat} (hk : k < 65536) :
    ((~~~x &&& ~~~(0xFFFF#64 <<< s)) ||| (BitVec.ofNat 64 (k ^^^ 0xFFFF) <<< s)) =
      ~~~((x &&& ~~~(0xFFFF#64 <<< s)) ||| (BitVec.ofNat 64 k <<< s)) := by
  have hk' : k ^^^ 0xFFFF < 65536 := xor_0xFFFF_lt hk
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and, bv64_mask16_sh_getLsbD hi]
  by_cases hsi : s ≤ i ∧ i - s < 16
  · have hxor : (BitVec.ofNat 64 (k ^^^ 0xFFFF)).getLsbD (i - s) =
        !(BitVec.ofNat 64 k).getLsbD (i - s) := by
      simp only [BitVec.getLsbD_ofNat, decide_eq_true (Nat.lt_of_le_of_lt (Nat.sub_le i s) hi),
        Bool.true_and, Nat.testBit_xor, testBit_0xFFFF, hsi.2, decide_true, Bool.xor_true]
    rw [decide_eq_true hsi]
    simp only [Bool.not_true, Bool.and_false, Bool.false_or, BitVec.getLsbD_shiftLeft, hi,
      decide_true, decide_eq_false (Nat.not_lt_of_ge hsi.1), Bool.not_false, Bool.true_and, hxor]
  · rw [bv64_chunk16_out_getLsbD hk hi hsi, bv64_chunk16_out_getLsbD hk' hi hsi,
      decide_eq_false hsi]
    simp only [Bool.not_false, Bool.and_true, Bool.or_false]

theorem movk_not_pair_comp {c : BitVec 64} {k1 k2 s1 s2 : Nat}
    (hk2 : k2 < 65536) (hs2 : s2 < 64)
    (heq : ((BitVec.ofNat 64 k1 <<< s1) &&& ~~~(0xFFFF#64 <<< s2)) |||
      (BitVec.ofNat 64 k2 <<< s2) = ~~~c) :
    ((~~~(BitVec.ofNat 64 k1 <<< s1)) &&& ~~~(0xFFFF#64 <<< s2)) |||
      (BitVec.ofNat 64 (k2 ^^^ 0xFFFF) <<< s2) = c := by
  let _ := hs2
  rw [movk_not_step _ hk2, heq, BitVec.not_not]

theorem armMovz3_eq {v : BitVec 64} {k1 k2 k3 : Nat} {sh1 sh2 sh3 : MovShift .W64}
    (h : armNonZeroChunks v = [(k1, sh1), (k2, sh2), (k3, sh3)]) :
    k1 < 65536 ∧ k2 < 65536 ∧ k3 < 65536 ∧
      let r1 := BitVec.ofNat 64 k1 <<< sh1.toNat
      let r2 := (r1 &&& ~~~(0xFFFF#64 <<< sh2.toNat)) ||| (BitVec.ofNat 64 k2 <<< sh2.toNat)
      ((r2 &&& ~~~(0xFFFF#64 <<< sh3.toNat)) ||| (BitVec.ofNat 64 k3 <<< sh3.toNat)) = v := by
  have hk1 := armNonZeroChunks_mem_val (h ▸ List.Mem.head _)
  have hk2 := armNonZeroChunks_mem_val (h ▸ List.Mem.tail _ (List.Mem.head _))
  have hk3 := armNonZeroChunks_mem_val (h ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  refine ⟨hk1 ▸ chunk16_lt _ _, hk2 ▸ chunk16_lt _ _, hk3 ▸ chunk16_lt _ _, ?_⟩
  dsimp only; rw [hk1, hk2, hk3]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [bv64_movk_getLsbD _ v sh3.toNat hi, bv64_movk_getLsbD _ v sh2.toNat hi,
    bv64_movz_getLsbD v sh1.toNat hi]
  exact ite_eq_of_neg fun h3 => ite_eq_of_neg fun h2 => ite_eq_of_neg fun h1 =>
    armMovz_miss_eq_false h hi fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> assumption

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
  have hp0 : v.toNat &&& 0xFFFF = (v.toNat >>> 0) &&& 0xFFFF := rfl
  refine ⟨hp0 ▸ chunk16_lt v.toNat 0, chunk16_lt _ _, chunk16_lt _ _, chunk16_lt _ _, ?_⟩
  dsimp only; rw [hp0]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [bv64_movk_getLsbD _ v 48 hi, bv64_movk_getLsbD _ v 32 hi,
    bv64_movk_getLsbD _ v 16 hi, bv64_movz_getLsbD v 0 hi]
  exact ite_eq_of_neg fun h48 => ite_eq_of_neg fun h32 => ite_eq_of_neg fun h16 =>
    ite_eq_of_neg fun h0 => by
      rcases chunk16_shift_of_lt hi with ⟨sh, hsh⟩
      cases sh <;> exact absurd hsh ‹_›

private theorem ite_some_eq {α : Type} {p : Bool} {a : Option α} {x : α}
    (h : (if p = true then a else none) = some x) : a = some x := by
  cases p
  · cases h
  · exact h

private theorem orElse_eq_some {α : Type} {a b : Option α} {x : α}
    (h : (a <|> b) = some x) : a = some x ∨ b = some x := by
  cases a with | some y => exact Or.inl h | none => exact Or.inr h

private theorem armTryOrrMovk1?_spec {d : XReg} {c base : BitVec 64} {sh : MovShift .W64}
    {is : List Instr} (h : armTryOrrMovk1? d c base sh = some is) :
    ∃ base' k sh', k < 65536 ∧ is = [armOrrImm64I d base', armMovkI d k sh'] ∧
      ((base' &&& ~~~(0xFFFF#64 <<< sh'.toNat)) ||| (BitVec.ofNat 64 k <<< sh'.toNat)) = c := by
  dsimp only [armTryOrrMovk1?] at h; split at h
  · rename_i hcond; cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    exact ⟨base, (c.toNat >>> sh.toNat) &&& 0xFFFF, sh, chunk16_lt _ _, rfl, hcond.2⟩
  · cases h

theorem armMovImmOrrMovk1_spec {d : XReg} {c : BitVec 64} {is : List Instr}
    (h : armMovImmOrrMovk1? d c = some is) :
    ∃ base k sh, k < 65536 ∧ is = [armOrrImm64I d base, armMovkI d k sh] ∧
      ((base &&& ~~~(0xFFFF#64 <<< sh.toNat)) ||| (BitVec.ofNat 64 k <<< sh.toNat)) = c := by
  dsimp only [armMovImmOrrMovk1?] at h
  have lane : ∀ {sh opp pe zf},
      ((if pe = true then armTryOrrMovk1? d c (armSetChunk16 c sh opp) sh else none) <|>
       (if zf = true then armTryOrrMovk1? d c (armSetChunk16 c sh 0) sh <|>
         armTryOrrMovk1? d c (armSetChunk16 c sh 0xFFFF) sh else none)) = some is →
      ∃ base k sh', k < 65536 ∧ is = [armOrrImm64I d base, armMovkI d k sh'] ∧
        ((base &&& ~~~(0xFFFF#64 <<< sh'.toNat)) ||| (BitVec.ofNat 64 k <<< sh'.toNat)) = c := by
    intro sh opp pe zf hl
    rcases orElse_eq_some hl with h1 | h2
    · exact armTryOrrMovk1?_spec (ite_some_eq h1)
    · rcases orElse_eq_some (ite_some_eq h2) with ha | hb <;> exact armTryOrrMovk1?_spec ‹_›
  repeat (rcases orElse_eq_some h with h | h; · exact lane h)
  exact lane h

private theorem armTryOrrMovk2?_spec {d : XReg} {c base : BitVec 64}
    {sh1 sh2 : MovShift .W64} {is : List Instr}
    (h : armTryOrrMovk2? d c base sh1 sh2 = some is) :
    ∃ base' k1 k2 sh1' sh2', k1 < 65536 ∧ k2 < 65536 ∧
      is = [armOrrImm64I d base', armMovkI d k1 sh1', armMovkI d k2 sh2'] ∧
      let r1 := (base' &&& ~~~(0xFFFF#64 <<< sh1'.toNat)) ||| (BitVec.ofNat 64 k1 <<< sh1'.toNat)
      ((r1 &&& ~~~(0xFFFF#64 <<< sh2'.toNat)) ||| (BitVec.ofNat 64 k2 <<< sh2'.toNat)) = c := by
  dsimp only [armTryOrrMovk2?] at h; split at h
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
  repeat (rcases orElse_eq_some h with h | h; · exact armTryOrrMovk2?_spec (ite_some_eq h))
  exact armTryOrrMovk2?_spec (ite_some_eq h)

theorem bv64_take32_unsigned (v : BitVec 64) :
    (v.take 32).unsigned = ((v.setWidth 32).setWidth 64).unsigned := by
  have h32 : v.take 32 = v.setWidth 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.take, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
      hi, decide_true, Bool.true_and, Nat.zero_add]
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
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.take, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
    hi, Nat.lt_of_lt_of_le hi hk, decide_true, Bool.true_and, Nat.zero_add]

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
  have hzero : (0#64).signed = 0 := rfl
  rw [hzero, Int.add_zero, BitVec.unsigned, BitVec.unsigned, ← Int.natCast_mul,
    BitVec.ofInt_natCast]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hdiv]

theorem smulw32_hi' (a b : BitVec 32) :
    ((BitVec.ofInt 64 (a.signed * b.signed + (0#64).signed)) >>> 32).setWidth 32 =
      (BitVec.ofInt (32 + 32) (a.toInt * b.toInt)).extractLsb' 32 32 := by
  have hzero : (0#64).signed = 0 := rfl
  rw [hzero, Int.add_zero]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
    hi, decide_true, Bool.true_and, BitVec.signed, Nat.add_comm 32 i]

theorem umulw64_hi' (a b : BitVec 64) :
    (BitVec.ofInt 128 (a.unsigned * b.unsigned)).extractLsb' 64 64 =
      BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.unsigned, BitVec.unsigned, ← Int.natCast_mul, BitVec.ofInt_natCast]
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, hi,
    Nat.add_lt_add_left hi 64, decide_true, Bool.true_and]
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

end LeanQbe.T.Arm64
