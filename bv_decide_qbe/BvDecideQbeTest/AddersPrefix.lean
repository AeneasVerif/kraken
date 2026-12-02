module

public import BvDecideQbeTest.AddersBase
public meta import BvDecideQbeTest.AddersBase

set_option autoImplicit false

public section

namespace BvDecideQbeTest.Adders

/-! ## 6. Word-Level Parallel-Prefix Infrastructure & Five Prefix Adders -/

/-- Unmasked word-level parallel-prefix step at distance `d`:
`(g', p') = (g ||| (p &&& (g <<< d)), p &&& (p <<< d))`. -/
@[expose, inline] def prefixStepUnmasked {w : Nat} (g p : BitVec w) (d : Nat) :
    BitVec w × BitVec w :=
  (g ||| (p &&& (g <<< d)), p &&& (p <<< d))

/-- Masked word-level parallel-prefix step at distance `d`:
updates only bit positions where `mask` is `1`. -/
@[expose, inline] def prefixStepMask {w : Nat} (g p : BitVec w) (d : Nat) (mask : BitVec w) :
    BitVec w × BitVec w :=
  (g ||| (mask &&& p &&& (g <<< d)), p &&& (~~~mask ||| (p <<< d)))

/-- Helper building raw mask integer over `k` bits starting at `i`. -/
@[expose] def mkMaskGo (f : Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, i => (if f i then 2 ^ i else 0) + mkMaskGo f k (i + 1)

/-- Build a constant `BitVec w` mask from predicate `f : Nat → Bool`. -/
@[expose] def mkMask (w : Nat) (f : Nat → Bool) : BitVec w :=
  BitVec.ofNat w (mkMaskGo f w 0)

private theorem mkMask_go_testBit (f : Nat → Bool) :
    ∀ k base j : Nat,
      (mkMaskGo f k base).testBit j = (decide (base ≤ j ∧ j < base + k) && f j) := by
  intro k
  induction k with
  | zero =>
    intro base j
    simp [mkMaskGo]
    omega
  | succ k ih =>
    intro base j
    rw [mkMaskGo]
    -- Prove via `div 2^j % 2`:
    have hgo_div : ∀ n b : Nat, 2 ^ (b + 1) ∣ mkMaskGo f n (b + 1) := by
      intro n
      induction n with
      | zero => intro b; simp [mkMaskGo]
      | succ n ihn =>
        intro b
        rw [mkMaskGo]
        have h1 : 2 ^ (b + 1) ∣ (if f (b + 1) then 2 ^ (b + 1) else 0) := by
          split <;> simp
        have h2 : 2 ^ (b + 1) ∣ mkMaskGo f n (b + 2) :=
          Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (ihn (b + 1))
        exact Nat.dvd_add h1 h2
    have hlow : 2 ^ (base + 1) ∣ mkMaskGo f k (base + 1) := hgo_div k base
    rcases hlow with ⟨q, hq⟩
    rw [hq]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases hlt : j < base
    · have hj1 : 2 ^ (j + 1) ∣ 2 ^ base := Nat.pow_dvd_pow 2 (by omega)
      have hj2 : 2 ^ (j + 1) ∣ 2 ^ (base + 1) := Nat.pow_dvd_pow 2 (by omega)
      have hd1 : ((if f base then 2 ^ base else 0) + 2 ^ (base + 1) * q) =
          2 ^ (j + 1) * ((if f base then 2 ^ (base - (j + 1)) else 0) +
            2 ^ (base + 1 - (j + 1)) * q) := by
        have hp1 : 2 ^ base = 2 ^ (j + 1) * 2 ^ (base - (j + 1)) := by
          rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        have hp2 : 2 ^ (base + 1) = 2 ^ (j + 1) * 2 ^ (base + 1 - (j + 1)) := by
          rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        cases f base <;> simp [hp1, hp2, Nat.mul_add, Nat.mul_assoc]
      rw [hd1, Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
      simp; omega
    · by_cases heq : j = base
      · subst heq
        have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hp]
        have hmod : ((if f j then 2 ^ j else 0) + 2 * 2 ^ j * q) / 2 ^ j =
            (if f j then 1 else 0) + 2 * q := by
          have hk : 2 ^ j > 0 := Nat.pow_pos (by decide)
          cases f j
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            rw [Nat.mul_right_comm 2 (2 ^ j) q, Nat.mul_div_left _ hk]
          · simp only [↓reduceIte]
            have : 2 ^ j + 2 * 2 ^ j * q = (1 + 2 * q) * 2 ^ j := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc 2 q (2 ^ j),
                Nat.mul_comm q (2 ^ j), ← Nat.mul_assoc 2 (2 ^ j) q]
            rw [this, Nat.mul_div_left _ hk]
        rw [hmod]
        cases hf : f j <;> simp [Nat.add_mod]
      · have hgt : j ≥ base + 1 := by omega
        have hlt_pow : (if f base then 2 ^ base else 0) < 2 ^ j := by
          have hle : 2 ^ base < 2 ^ j := Nat.pow_lt_pow_right (by decide) (by omega)
          cases hf : f base
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.pow_pos (by decide)
          · simp only [↓reduceIte]; exact hle
        have hdiv : ((if f base then 2 ^ base else 0) + 2 ^ (base + 1) * q) / 2 ^ j =
            (2 ^ (base + 1) * q) / 2 ^ j := by
          have hk : 2 ^ j > 0 := Nat.pow_pos (by decide)
          have hdvd : 2 ^ (base + 1) ∣ 2 ^ j := Nat.pow_dvd_pow 2 hgt
          rcases hdvd with ⟨m, hm⟩
          have hq_split := Nat.div_add_mod q m
          have hprod : 2 ^ (base + 1) * q =
              (q / m) * 2 ^ j + 2 ^ (base + 1) * (q % m) := by
            have h0 : 2 ^ (base + 1) * (m * (q / m) + q % m) =
                (q / m) * 2 ^ j + 2 ^ (base + 1) * (q % m) := by
              rw [Nat.mul_add, ← Nat.mul_assoc, ← hm, Nat.mul_comm (2 ^ j) (q / m)]
            rwa [hq_split] at h0
          have hm_pos : m > 0 := by
            have : 2 ^ j > 0 := Nat.pow_pos (by decide)
            rw [hm] at this; exact Nat.pos_of_mul_pos_left this
          have hrem_lt : (if f base then 2 ^ base else 0) + 2 ^ (base + 1) * (q % m) < 2 ^ j := by
            have hqm : q % m ≤ m - 1 := Nat.le_pred_of_lt (Nat.mod_lt q hm_pos)
            have hmul : 2 ^ (base + 1) * (q % m) ≤ 2 ^ (base + 1) * (m - 1) :=
              Nat.mul_le_mul_left _ hqm
            have hm_eq : 2 ^ (base + 1) * (m - 1) + 2 ^ (base + 1) = 2 ^ j := by
              rw [hm]; cases m with | zero => omega | succ m => rw [Nat.succ_sub_one, Nat.mul_succ]
            have hbp : 0 < 2 ^ base := Nat.pow_pos (by decide)
            have hlt2 : 2 ^ base < 2 ^ (base + 1) := by rw [Nat.pow_succ]; omega
            have hp2 : 0 < 2 ^ (base + 1) := Nat.pow_pos (by decide)
            cases hf : f base
            · simp only [Bool.false_eq_true, ↓reduceIte]; omega
            · simp only [↓reduceIte]; omega
          have hadd2 : (if f base then 2 ^ base else 0) +
              ((q / m) * 2 ^ j + 2 ^ (base + 1) * (q % m)) =
              ((if f base then 2 ^ base else 0) + 2 ^ (base + 1) * (q % m)) + (q / m) * 2 ^ j := by
            omega
          have hlt_qm : 2 ^ (base + 1) * (q % m) < 2 ^ j := by
            rw [hm]
            exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt q hm_pos) (Nat.pow_pos (by decide))
          have h1 : ((if f base then 2 ^ base else 0) + 2 ^ (base + 1) * q) / 2 ^ j = q / m := by
            rw [hprod, hadd2, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
          have h2 : (2 ^ (base + 1) * q) / 2 ^ j = q / m := by
            rw [hprod, Nat.add_comm ((q / m) * 2 ^ j), Nat.add_mul_div_right _ _ hk,
              Nat.div_eq_of_lt hlt_qm, Nat.zero_add]
          rw [h1, h2]
        rw [hdiv, ← hq, ← Nat.testBit_eq_decide_div_mod_eq, ih (base + 1) j]
        have h1 : decide (base ≤ j ∧ j < base + (k + 1)) =
            decide (base + 1 ≤ j ∧ j < base + 1 + k) := by
          have he : (base ≤ j ∧ j < base + (k + 1)) ↔ (base + 1 ≤ j ∧ j < base + 1 + k) := by omega
          simp [he]
        rw [h1]

theorem mkMask_getLsbD {w : Nat} (f : Nat → Bool) {i : Nat} (hi : i < w) :
    (mkMask w f).getLsbD i = f i := by
  rw [mkMask, BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and]
  rw [mkMask_go_testBit]
  simp [hi]

/-- Inject carry-in `cin : BitVec 1` into initial `(g, p)` for `[lo .. lo + len)` (`len ≥ 1`). -/
@[expose, inline] def injectCin (len : Nat) (g0 p0 : BitVec len) (cin : BitVec 1) : BitVec len :=
  g0 ||| (p0 &&& BitVec.setWidth len cin)

theorem setWidth_bit1_getLsbD (len : Nat) (cin : BitVec 1) {i : Nat} (hi : i < len) :
    (BitVec.setWidth len cin).getLsbD i = (decide (i = 0) && cin.getLsbD 0) := by
  rw [BitVec.getLsbD_setWidth]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h0 : i = 0
  · subst h0; simp
  · have hcin01 : cin = 0#1 ∨ cin = 1#1 := by
      have : cin.toNat < 2 := cin.isLt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ this) with h00 | h11
      · left; apply BitVec.eq_of_toNat_eq; simp; omega
      · right; apply BitVec.eq_of_toNat_eq; simp; omega
    rcases hcin01 with rfl | rfl <;> simp [h0]

/-- Common prefix invariant for word-level prefix state `(g, p : BitVec n)` against `a', b'`
(when `cin = false`, `span i` is the window size `[i + 1 - span i .. i]`). -/
@[expose] def PrefixSpanOk {n : Nat} (a b : BitVec n) (g p : BitVec n)
    (span : Nat → Nat) : Prop :=
  ∀ i : Nat, i < n →
    let len := min (i + 1) (span i)
    (g.getLsbD i, p.getLsbD i).1 = (gpRange a b (i + 1 - len) len).1 ∧
    (len < i + 1 → (g.getLsbD i, p.getLsbD i).2 = (gpRange a b (i + 1 - len) len).2)

theorem prefixStepUnmasked_getLsbD {w : Nat} (g p : BitVec w) (d i : Nat) (hi : i < w) :
    (prefixStepUnmasked g p d).1.getLsbD i =
      (g.getLsbD i || (p.getLsbD i && (if d ≤ i then g.getLsbD (i - d) else false))) ∧
    (prefixStepUnmasked g p d).2.getLsbD i =
      (p.getLsbD i && (if d ≤ i then p.getLsbD (i - d) else false)) := by
  simp only [prefixStepUnmasked, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    hi, decide_true, Bool.true_and]
  by_cases hd : d ≤ i
  · simp [hd, Nat.not_lt.mpr hd]
  · have hlt : i < d := by omega
    simp [hd, hlt]

theorem prefixStepMask_getLsbD {w : Nat} (g p mask : BitVec w) (d i : Nat) (hi : i < w) :
    (prefixStepMask g p d mask).1.getLsbD i =
      (if mask.getLsbD i then
        g.getLsbD i || (p.getLsbD i && (if d ≤ i then g.getLsbD (i - d) else false))
      else g.getLsbD i) ∧
    (prefixStepMask g p d mask).2.getLsbD i =
      (if mask.getLsbD i then
        p.getLsbD i && (if d ≤ i then p.getLsbD (i - d) else false)
      else p.getLsbD i) := by
  simp only [prefixStepMask, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hm : mask.getLsbD i <;> by_cases hd : d ≤ i
  · simp [hm, hd, Nat.not_lt.mpr hd]
  · have hlt : i < d := by omega
    simp [hm, hd, hlt]
  · simp [hm]
  · simp [hm]

private theorem prefix_final_ok {w : Nat} (a b g p0 : BitVec w)
    (hp0 : p0 = a ^^^ b)
    (hg : ∀ i : Nat, i < w → g.getLsbD i = (gpRange a b 0 (i + 1)).1) :
    p0 ^^^ (g <<< 1) = a + b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [← specAdd_false a b, specAdd_getLsbD a b false hi]
  simp only [hp0, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  cases i with
  | zero =>
    simp [carryAt, carryFrom]
  | succ i =>
    have hlt : ¬ (i + 1 < 1) := by omega
    simp only [hlt, decide_false, Nat.add_sub_cancel]
    rw [hg i (by omega), carryAt_false_eq_gpRange]
    cases a.getLsbD (i + 1) <;> cases b.getLsbD (i + 1) <;> cases (gpRange a b 0 (i + 1)).1 <;> rfl

/-! ### 6.1 Kogge-Stone Parallel-Prefix Adder (`koggeStoneAdd`) -/

/-- Kogge-Stone prefix loop (`d = 2^s` doubling until `d ≥ w`). -/
@[expose] def koggeStoneLoop {w : Nat} (g p : BitVec w) (d : Nat) (hd : d ≥ 1) :
    BitVec w × BitVec w :=
  if h : d < w then
    let (g', p') := prefixStepUnmasked g p d
    koggeStoneLoop g' p' (2 * d) (by omega)
  else
    (g, p)
termination_by w - d

/-- Parametric `w`-bit Kogge-Stone Parallel-Prefix Adder (`koggeStoneAdd a b = a + b`). -/
@[expose] def koggeStoneAdd {w : Nat} (a b : BitVec w) : BitVec w :=
  let p0 := a ^^^ b
  let g0 := a &&& b
  let (gFinal, _) := koggeStoneLoop g0 p0 1 (by decide)
  p0 ^^^ (gFinal <<< 1)

theorem koggeStoneLoop_ok {w : Nat} (a b : BitVec w) :
    ∀ (d : Nat) (hd : d ≥ 1) (g p : BitVec w),
      (∀ i, i < w →
        (i < d → g.getLsbD i = (gpRange a b 0 (i + 1)).1) ∧
        (d ≤ i → g.getLsbD i = (gpRange a b (i + 1 - d) d).1 ∧
                 p.getLsbD i = (gpRange a b (i + 1 - d) d).2)) →
      ∀ i, i < w → (koggeStoneLoop g p d hd).1.getLsbD i = (gpRange a b 0 (i + 1)).1 := by
  intro d
  induction hfuel : w - d using Nat.strongRecOn generalizing d with
  | ind m ih =>
    intro hd g p hinv i hi
    rw [koggeStoneLoop]
    split
    · next hdw =>
      let gp' := prefixStepUnmasked g p d
      have hinv' : ∀ j, j < w →
          (j < 2 * d → gp'.1.getLsbD j = (gpRange a b 0 (j + 1)).1) ∧
          (2 * d ≤ j → gp'.1.getLsbD j = (gpRange a b (j + 1 - 2 * d) (2 * d)).1 ∧
                       gp'.2.getLsbD j = (gpRange a b (j + 1 - 2 * d) (2 * d)).2) := by
        intro j hj
        have hstep := prefixStepUnmasked_getLsbD g p d j hj
        constructor
        · intro hj2d
          by_cases hjd : j < d
          · dsimp only [gp']
            simp only [hstep.1, show ¬(d ≤ j) by omega, ↓reduceIte, Bool.and_false, Bool.or_false]
            exact (hinv j hj).1 hjd
          · have hge : d ≤ j := by omega
            have hjd_lt : j - d < d := by omega
            dsimp only [gp']
            simp only [hstep.1, hge, ↓reduceIte]
            have hhi := (hinv j hj).2 hge
            have hlo := (hinv (j - d) (by omega)).1 hjd_lt
            rw [hhi.1, hhi.2, hlo]
            have hsplit : j + 1 = (j - d + 1) + d := by omega
            have hgp := gpRange_append a b 0 (j - d + 1) d
            rw [← hsplit, Nat.zero_add] at hgp
            rw [hgp, show j + 1 - d = j - d + 1 by omega]
            simp [gpOpB]
        · intro hj2d
          have hjd : d ≤ j := by omega
          have hjm : d ≤ j - d := by omega
          have hhi := (hinv j hj).2 hjd
          have hlo := (hinv (j - d) (by omega)).2 hjm
          dsimp only [gp']
          simp only [hstep.1, hstep.2, hjd, ↓reduceIte]
          rw [hhi.1, hhi.2, hlo.1, hlo.2]
          have hsplit : 2 * d = d + d := by omega
          have hbase : j + 1 - 2 * d + d = j + 1 - d := by omega
          have hlo_base : j - d + 1 - d = j + 1 - 2 * d := by omega
          have hgp := gpRange_append a b (j + 1 - 2 * d) d d
          rw [← hsplit, hbase] at hgp
          rw [hgp, hlo_base]
          constructor <;> simp [gpOpB]
      exact ih (w - 2 * d) (by omega) (2 * d) rfl (by omega) gp'.1 gp'.2 hinv' i hi
    · next hge =>
      have hid : i < d := by omega
      exact (hinv i hi).1 hid

theorem koggeStoneAdd_eq_add {w : Nat} (a b : BitVec w) : koggeStoneAdd a b = a + b := by
  apply prefix_final_ok a b _ (a ^^^ b) rfl
  intro i hi
  apply koggeStoneLoop_ok a b 1 (by decide) (a &&& b) (a ^^^ b)
  · intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, gpRange, gpOpB, Bool.and_true]
    constructor
    · intro hj1
      have hj0 : j = 0 := by omega
      subst hj0; simp [gpRange]
    · intro hj1
      simp
  · exact hi

/-! ### 6.2 Han-Carlson Parallel-Prefix Adder (`hanCarlsonAdd`) -/

/-- Odd-index bit mask (`bit i = (i % 2 == 1)`). -/
@[expose] def oddMask (w : Nat) : BitVec w := mkMask w (fun i => i % 2 == 1)

/-- Positive even-index bit mask (`bit i = (i % 2 == 0 && i > 0)`). -/
@[expose] def evenGt0Mask (w : Nat) : BitVec w := mkMask w (fun i => i % 2 == 0 && i > 0)

/-- Kogge-Stone loop restricted to odd-indexed positions (`d = 2, 4, 8, ...`). -/
@[expose] def hcOddLoop {w : Nat} (g p mask : BitVec w) (d : Nat) (hd : d ≥ 1) :
    BitVec w × BitVec w :=
  if h : d < w then
    let (g', p') := prefixStepMask g p d mask
    hcOddLoop g' p' mask (2 * d) (by omega)
  else
    (g, p)
termination_by w - d

/-- Parametric `w`-bit Han-Carlson Parallel-Prefix Adder (`hanCarlsonAdd a b = a + b`). -/
@[expose] def hanCarlsonAdd {w : Nat} (a b : BitVec w) : BitVec w :=
  let p0 := a ^^^ b
  let g0 := a &&& b
  let oMask := oddMask w
  let eMask := evenGt0Mask w
  let (g1, p1) := prefixStepMask g0 p0 1 oMask
  let (g2, p2) := hcOddLoop g1 p1 oMask 2 (by decide)
  let (g3, _) := prefixStepMask g2 p2 1 eMask
  p0 ^^^ (g3 <<< 1)

theorem hcOddLoop_ok {w : Nat} (a b : BitVec w) :
    ∀ (d : Nat) (hd : d ≥ 2) (hd_even : d % 2 = 0) (g p : BitVec w),
      (∀ i, i < w → i % 2 = 0 →
        g.getLsbD i = (a.getLsbD i && b.getLsbD i) ∧
        p.getLsbD i = (a.getLsbD i != b.getLsbD i)) →
      (∀ i, i < w → i % 2 = 1 →
        (i < d → g.getLsbD i = (gpRange a b 0 (i + 1)).1) ∧
        (d ≤ i → g.getLsbD i = (gpRange a b (i + 1 - d) d).1 ∧
                 p.getLsbD i = (gpRange a b (i + 1 - d) d).2)) →
      ∀ i, i < w →
        (i % 2 = 0 →
          (hcOddLoop g p (oddMask w) d (by omega)).1.getLsbD i = (a.getLsbD i && b.getLsbD i) ∧
          (hcOddLoop g p (oddMask w) d (by omega)).2.getLsbD i = (a.getLsbD i != b.getLsbD i)) ∧
        (i % 2 = 1 → (hcOddLoop g p (oddMask w) d (by omega)).1.getLsbD i =
          (gpRange a b 0 (i + 1)).1) := by
  intro d
  induction hfuel : w - d using Nat.strongRecOn generalizing d with
  | ind m ih =>
    intro hd hd_even g p heven hodd i hi
    rw [hcOddLoop]
    split
    · next hdw =>
      let gp' := prefixStepMask g p d (oddMask w)
      have heven' : ∀ j, j < w → j % 2 = 0 →
          gp'.1.getLsbD j = (a.getLsbD j && b.getLsbD j) ∧
          gp'.2.getLsbD j = (a.getLsbD j != b.getLsbD j) := by
        intro j hj hje
        have hstep := prefixStepMask_getLsbD g p (oddMask w) d j hj
        have hm : (oddMask w).getLsbD j = false := by
          rw [oddMask, mkMask_getLsbD _ hj]; simp [hje]
        dsimp only [gp']
        rw [hstep.1, hstep.2, hm]
        exact heven j hj hje
      have hodd' : ∀ j, j < w → j % 2 = 1 →
          (j < 2 * d → gp'.1.getLsbD j = (gpRange a b 0 (j + 1)).1) ∧
          (2 * d ≤ j → gp'.1.getLsbD j = (gpRange a b (j + 1 - 2 * d) (2 * d)).1 ∧
                       gp'.2.getLsbD j = (gpRange a b (j + 1 - 2 * d) (2 * d)).2) := by
        intro j hj hjo
        have hstep := prefixStepMask_getLsbD g p (oddMask w) d j hj
        have hm : (oddMask w).getLsbD j = true := by
          rw [oddMask, mkMask_getLsbD _ hj]; simp [hjo]
        dsimp only [gp']
        simp only [hstep.1, hstep.2, hm, ↓reduceIte]
        constructor
        · intro hj2d
          by_cases hjd : j < d
          · simp only [show ¬(d ≤ j) by omega, ↓reduceIte, Bool.and_false, Bool.or_false]
            exact (hodd j hj hjo).1 hjd
          · have hge : d ≤ j := by omega
            have hjd_lt : j - d < d := by omega
            have hjmd_odd : (j - d) % 2 = 1 := by omega
            simp only [hge, ↓reduceIte]
            have hhi := (hodd j hj hjo).2 hge
            have hlo := (hodd (j - d) (by omega) hjmd_odd).1 hjd_lt
            rw [hhi.1, hhi.2, hlo]
            have hsplit : j + 1 = (j - d + 1) + d := by omega
            have hgp := gpRange_append a b 0 (j - d + 1) d
            rw [← hsplit, Nat.zero_add] at hgp
            rw [hgp, show j + 1 - d = j - d + 1 by omega]
            simp [gpOpB]
        · intro hj2d
          have hjd : d ≤ j := by omega
          have hjm : d ≤ j - d := by omega
          have hjmd_odd : (j - d) % 2 = 1 := by omega
          have hhi := (hodd j hj hjo).2 hjd
          have hlo := (hodd (j - d) (by omega) hjmd_odd).2 hjm
          simp only [hjd, ↓reduceIte]
          rw [hhi.1, hhi.2, hlo.1, hlo.2]
          have hsplit : 2 * d = d + d := by omega
          have hbase : j + 1 - 2 * d + d = j + 1 - d := by omega
          have hlo_base : j - d + 1 - d = j + 1 - 2 * d := by omega
          have hgp := gpRange_append a b (j + 1 - 2 * d) d d
          rw [← hsplit, hbase] at hgp
          rw [hgp, hlo_base]
          constructor <;> simp [gpOpB]
      exact ih (w - 2 * d) (by omega) (2 * d) rfl (by omega) (by omega)
        gp'.1 gp'.2 heven' hodd' i hi
    · next hge =>
      exact ⟨fun hje => heven i hi hje, fun hjo => (hodd i hi hjo).1 (by omega)⟩

theorem hanCarlsonAdd_eq_add {w : Nat} (a b : BitVec w) : hanCarlsonAdd a b = a + b := by
  apply prefix_final_ok a b _ (a ^^^ b) rfl
  intro i hi
  let p0 := a ^^^ b
  let g0 := a &&& b
  let gp1 := prefixStepMask g0 p0 1 (oddMask w)
  have heven1 : ∀ j, j < w → j % 2 = 0 →
      gp1.1.getLsbD j = (a.getLsbD j && b.getLsbD j) ∧
      gp1.2.getLsbD j = (a.getLsbD j != b.getLsbD j) := by
    intro j hj hje
    have hs := prefixStepMask_getLsbD g0 p0 (oddMask w) 1 j hj
    have hm : (oddMask w).getLsbD j = false := by rw [oddMask, mkMask_getLsbD _ hj]; simp [hje]
    dsimp only [gp1]
    rw [hs.1, hs.2, hm]
    simp [g0, p0]
  have hodd1 : ∀ j, j < w → j % 2 = 1 →
      (j < 2 → gp1.1.getLsbD j = (gpRange a b 0 (j + 1)).1) ∧
      (2 ≤ j → gp1.1.getLsbD j = (gpRange a b (j + 1 - 2) 2).1 ∧
               gp1.2.getLsbD j = (gpRange a b (j + 1 - 2) 2).2) := by
    intro j hj hjo
    have hs := prefixStepMask_getLsbD g0 p0 (oddMask w) 1 j hj
    have hm : (oddMask w).getLsbD j = true := by rw [oddMask, mkMask_getLsbD _ hj]; simp [hjo]
    have hge1 : 1 ≤ j := by omega
    dsimp only [gp1]
    simp only [hs.1, hs.2, hm, hge1, ↓reduceIte, g0, p0,
      BitVec.getLsbD_and, BitVec.getLsbD_xor]
    constructor
    · intro hj2
      have hj1 : j = 1 := by omega
      subst hj1
      simp [gpRange, gpOpB]
    · intro hj2
      have hsub1 : j + 1 - 2 = j - 1 := by omega
      have hsub2 : j - 1 + 1 = j := by omega
      rw [hsub1, gpRange, gpRange, gpRange, hsub2]
      simp only [gpOpB]
      cases a.getLsbD j <;> cases b.getLsbD j <;> cases a.getLsbD (j - 1) <;>
        cases b.getLsbD (j - 1) <;> simp
  let gp2 := hcOddLoop gp1.1 gp1.2 (oddMask w) 2 (by decide)
  have hgp2_i := hcOddLoop_ok a b 2 (by decide) (by decide) gp1.1 gp1.2 heven1 hodd1 i hi
  have hs3 := prefixStepMask_getLsbD gp2.1 gp2.2 (evenGt0Mask w) 1 i hi
  change (prefixStepMask gp2.1 gp2.2 1 (evenGt0Mask w)).1.getLsbD i = (gpRange a b 0 (i + 1)).1
  rw [hs3.1]
  by_cases hie : i % 2 = 0
  · by_cases hi0 : i = 0
    · subst hi0
      have hm : (evenGt0Mask w).getLsbD 0 = false := by
        rw [evenGt0Mask, mkMask_getLsbD _ hi]; simp
      simp only [hm, Bool.false_eq_true, ↓reduceIte]
      simpa [gpRange, gpOpB] using (hgp2_i.1 hie).1
    · have hm : (evenGt0Mask w).getLsbD i = true := by
        rw [evenGt0Mask, mkMask_getLsbD _ hi]; simp [hie, Nat.pos_of_ne_zero hi0]
      have hge1 : 1 ≤ i := by omega
      have hprev := (hcOddLoop_ok a b 2 (by decide) (by decide) gp1.1 gp1.2 heven1 hodd1
        (i - 1) (by omega)).2 (by omega)
      rw [show i - 1 + 1 = i by omega] at hprev
      have hgp_rhs : gpRange a b 0 (i + 1) =
          gpOpB (a.getLsbD i && b.getLsbD i, a.getLsbD i != b.getLsbD i) (gpRange a b 0 i) := by
        rw [gpRange, Nat.zero_add]
      simp only [hm, hge1, ↓reduceIte]
      rw [(hgp2_i.1 hie).1, (hgp2_i.1 hie).2, hprev, hgp_rhs]
      simp [gpOpB]
  · have hm : (evenGt0Mask w).getLsbD i = false := by
      rw [evenGt0Mask, mkMask_getLsbD _ hi]; simp [hie]
    rw [hm]
    exact hgp2_i.2 (by omega)

/-! ### 6.3 Brent-Kung Parallel-Prefix Adder (`brentKungAdd`) -/

/-- Brent-Kung up-sweep mask at stride `d`: bit `i` is `1` iff `(i + 1) % (2 * d) == 0`. -/
@[expose] def bkUpMask (w d : Nat) : BitVec w :=
  mkMask w (fun i => (i + 1) % (2 * d) == 0)

/-- Brent-Kung down-sweep mask at stride `d`: bit `i` is `1` iff
`d ≤ i` and `(i + 1) % (2 * d) == d`. -/
@[expose] def bkDownMask (w d : Nat) : BitVec w :=
  mkMask w (fun i => decide (d ≤ i) && ((i + 1) % (2 * d) == d))

/-- Brent-Kung up-sweep loop (`d = 1, 2, 4, ... < w`), returning final `(g, p)` and `maxD`. -/
@[expose] def bkUpLoop {w : Nat} (g p : BitVec w) (d : Nat) (hd : d ≥ 1) :
    BitVec w × BitVec w × Nat :=
  if h : 2 * d ≤ w then
    let (g', p') := prefixStepMask g p d (bkUpMask w d)
    bkUpLoop g' p' (2 * d) (by omega)
  else
    (g, p, d)
termination_by w - d

/-- Brent-Kung down-sweep loop (`d` halving down to `1`). -/
@[expose] def bkDownLoop {w : Nat} (g p : BitVec w) (d : Nat) : BitVec w × BitVec w :=
  if _h : d = 0 then
    (g, p)
  else
    let (g', p') := prefixStepMask g p d (bkDownMask w d)
    bkDownLoop g' p' (d / 2)
termination_by d

/-- Parametric `w`-bit Brent-Kung Parallel-Prefix Adder (`brentKungAdd a b = a + b`). -/
@[expose] def brentKungAdd {w : Nat} (a b : BitVec w) : BitVec w :=
  let p0 := a ^^^ b
  let g0 := a &&& b
  let (g1, p1, dTop) := bkUpLoop g0 p0 1 (by decide)
  let (gFinal, _) := bkDownLoop g1 p1 (dTop / 2)
  p0 ^^^ (gFinal <<< 1)

/-- Largest power of `2` dividing `x` (with `lsbPow2 0 = 1`). -/
@[expose] def lsbPow2 : Nat → Nat
  | 0 => 1
  | n + 1 =>
    if (n + 1) % 2 == 0 then 2 * lsbPow2 ((n + 1) / 2) else 1
termination_by n => n

theorem lsbPow2_pos (x : Nat) : 0 < lsbPow2 x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    cases x with
    | zero => simp [lsbPow2]
    | succ k =>
      rw [lsbPow2]
      split
      · have h := ih ((k + 1) / 2) (by omega)
        omega
      · decide

theorem lsbPow2_dvd {x : Nat} (hx : 0 < x) : lsbPow2 x ∣ x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    cases x with
    | zero => omega
    | succ k =>
      rw [lsbPow2]
      split
      · next hev =>
        have hev' : (k + 1) % 2 = 0 := by simpa using hev
        have hpos : 0 < (k + 1) / 2 := by omega
        have hd := ih ((k + 1) / 2) (by omega) hpos
        rcases hd with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        have hk2 : k + 1 = 2 * ((k + 1) / 2) := by omega
        calc
          k + 1 = 2 * ((k + 1) / 2) := hk2
          _ = 2 * (lsbPow2 ((k + 1) / 2) * m) := congrArg (2 * ·) hm
          _ = (2 * lsbPow2 ((k + 1) / 2)) * m := (Nat.mul_assoc 2 _ m).symm
      · exact Nat.one_dvd _

theorem lsbPow2_le {x : Nat} (hx : 0 < x) : lsbPow2 x ≤ x :=
  Nat.le_of_dvd hx (lsbPow2_dvd hx)

theorem lsbPow2_odd_quot {x : Nat} (hx : 0 < x) :
    (x / lsbPow2 x) % 2 = 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    cases x with
    | zero => omega
    | succ k =>
      rw [lsbPow2]
      split
      · next hev =>
        have hev' : (k + 1) % 2 = 0 := by simpa using hev
        have hpos : 0 < (k + 1) / 2 := by omega
        have hdiv : (k + 1) / (2 * lsbPow2 ((k + 1) / 2)) =
            ((k + 1) / 2) / lsbPow2 ((k + 1) / 2) := by
          rw [← Nat.div_div_eq_div_mul]
        rw [hdiv]
        exact ih ((k + 1) / 2) (by omega) hpos
      · next hodd =>
        have hodd' : (k + 1) % 2 ≠ 0 := by simpa using hodd
        simp only [Nat.div_one]
        omega

theorem lsbPow2_is_pow2 (x : Nat) : ∃ k, lsbPow2 x = 2 ^ k := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    cases x with
    | zero => exact ⟨0, by simp [lsbPow2]⟩
    | succ n =>
      rw [lsbPow2]
      split
      · rcases ih ((n + 1) / 2) (by omega) with ⟨k, hk⟩
        exact ⟨k + 1, by rw [hk, Nat.pow_succ, Nat.mul_comm]⟩
      · exact ⟨0, rfl⟩

theorem lsbPow2_dvd_iff {x d : Nat} (hx : 0 < x) (hd : ∃ k, d = 2 ^ k) :
    d ∣ x ↔ d ∣ lsbPow2 x := by
  constructor
  · intro hdx
    rcases lsbPow2_is_pow2 x with ⟨kx, hkx⟩
    rcases hd with ⟨kd, hkd⟩
    rw [hkx, hkd]
    by_cases hle : kd ≤ kx
    · exact Nat.pow_dvd_pow 2 hle
    · exfalso
      have hgt : kx + 1 ≤ kd := by omega
      have hp : 2 ^ (kx + 1) ∣ x := Nat.dvd_trans (Nat.pow_dvd_pow 2 hgt) (hkd ▸ hdx)
      rcases hp with ⟨m, hm⟩
      have hq : x / lsbPow2 x = 2 * m := by
        rw [hkx, hm, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (2 ^ kx) (2 * m)]
        exact Nat.mul_div_left (2 * m) (Nat.pow_pos (by decide))
      have hodd := lsbPow2_odd_quot hx
      omega
  · intro hdl
    exact Nat.dvd_trans hdl (lsbPow2_dvd hx)

private theorem bkUpLoop_ok {w : Nat} (a b : BitVec w) :
    ∀ (d : Nat) (hd : d ≥ 1), (∃ k, d = 2 ^ k) → ∀ (g p : BitVec w),
      (∀ i, i < w →
        let len := min d (lsbPow2 (i + 1))
        g.getLsbD i = (gpRange a b (i + 1 - len) len).1 ∧
        p.getLsbD i = (gpRange a b (i + 1 - len) len).2) →
      let (g1, p1, dTop) := bkUpLoop g p d hd
      w < 2 * dTop ∧ (∃ k, dTop = 2 ^ k) ∧ dTop ≥ 1 ∧
      (∀ i, i < w →
        let len := lsbPow2 (i + 1)
        g1.getLsbD i = (gpRange a b (i + 1 - len) len).1 ∧
        p1.getLsbD i = (gpRange a b (i + 1 - len) len).2) := by
  intro d
  induction hfuel : w - d using Nat.strongRecOn generalizing d with
  | ind m ih =>
    intro hd hd2 g p hinv
    rw [bkUpLoop]
    by_cases h2dw : 2 * d ≤ w
    · simp only [h2dw, ↓reduceDIte]
      let gp' := prefixStepMask g p d (bkUpMask w d)
      have hinv' : ∀ j, j < w →
          let len := min (2 * d) (lsbPow2 (j + 1))
          gp'.1.getLsbD j = (gpRange a b (j + 1 - len) len).1 ∧
          gp'.2.getLsbD j = (gpRange a b (j + 1 - len) len).2 := by
        intro j hj
        have hs := prefixStepMask_getLsbD g p (bkUpMask w d) d j hj
        have hm_eq : (bkUpMask w d).getLsbD j = ((j + 1) % (2 * d) == 0) := by
          rw [bkUpMask, mkMask_getLsbD _ hj]
        have h2d2 : ∃ k, 2 * d = 2 ^ k := by
          rcases hd2 with ⟨k, hk⟩; exact ⟨k + 1, by rw [hk, Nat.pow_succ, Nat.mul_comm]⟩
        have hdvd_iff := lsbPow2_dvd_iff (Nat.succ_pos j) h2d2
        rcases lsbPow2_is_pow2 (j + 1) with ⟨kl, hkl⟩
        rcases hd2 with ⟨kd, hkd⟩
        by_cases hdiv : (j + 1) % (2 * d) == 0
        · have h2d_dvd : 2 * d ∣ j + 1 := Nat.dvd_of_mod_eq_zero (by simpa using hdiv)
          have h2d_le_j1 : 2 * d ≤ j + 1 := Nat.le_of_dvd (Nat.succ_pos j) h2d_dvd
          have h2d_le_l : 2 * d ≤ lsbPow2 (j + 1) :=
            Nat.le_of_dvd (lsbPow2_pos _) (hdvd_iff.mp h2d_dvd)
          have hl_eq : min (2 * d) (lsbPow2 (j + 1)) = 2 * d := Nat.min_eq_left h2d_le_l
          have hd_le_l : d ≤ lsbPow2 (j + 1) := by omega
          have hhi_len : min d (lsbPow2 (j + 1)) = d := Nat.min_eq_left hd_le_l
          have hjmd_dvd : d ∣ (j - d + 1) := by
            rcases h2d_dvd with ⟨q, hq⟩
            have hq_pos : 1 ≤ q := by cases q with | zero => simp at hq | succ => omega
            refine ⟨2 * q - 1, ?_⟩
            rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm d 2, ← hq]
            omega
          have hd_dvd_l : d ∣ lsbPow2 (j - d + 1) :=
            (lsbPow2_dvd_iff (by omega) ⟨kd, hkd⟩).mp hjmd_dvd
          have hd_le_lo : d ≤ lsbPow2 (j - d + 1) := Nat.le_of_dvd (lsbPow2_pos _) hd_dvd_l
          have hlo_len : min d (lsbPow2 (j - d + 1)) = d := Nat.min_eq_left hd_le_lo
          have hhi := hinv j hj
          have hlo := hinv (j - d) (by omega)
          dsimp only at hhi hlo
          rw [hhi_len] at hhi
          rw [hlo_len] at hlo
          dsimp only [gp']
          simp only [hs.1, hs.2, hm_eq, hdiv, ↓reduceIte, show d ≤ j by omega]
          rw [hhi.1, hhi.2, hlo.1, hlo.2]
          rw [hl_eq]
          have hsplit : 2 * d = d + d := by omega
          have hbase : j + 1 - 2 * d + d = j + 1 - d := by omega
          have hlo_base : j - d + 1 - d = j + 1 - 2 * d := by omega
          have hgp := gpRange_append a b (j + 1 - 2 * d) d d
          rw [← hsplit, hbase] at hgp
          rw [hgp, hlo_base]
          constructor <;> simp [gpOpB]
        · have hndvd : ¬ (2 * d ∣ j + 1) := fun hc => by
            simp [Nat.mod_eq_zero_of_dvd hc] at hdiv
          have hnl : ¬ (2 * d ∣ lsbPow2 (j + 1)) := fun hc => hndvd (hdvd_iff.mpr hc)
          have hl_le : lsbPow2 (j + 1) ≤ d := by
            rw [hkl, hkd]
            rw [hkl, hkd] at hnl
            by_cases hle : kl ≤ kd
            · exact Nat.pow_le_pow_right (by decide) hle
            · exfalso
              have hge : kd + 1 ≤ kl := by omega
              have hd2p : 2 * 2 ^ kd = 2 ^ (kd + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
              rw [hd2p] at hnl
              exact hnl (Nat.pow_dvd_pow 2 hge)
          have hm1 : min (2 * d) (lsbPow2 (j + 1)) = lsbPow2 (j + 1) := by omega
          have hm2 : min d (lsbPow2 (j + 1)) = lsbPow2 (j + 1) := by omega
          have hhi := hinv j hj
          dsimp only at hhi
          rw [hm2] at hhi
          dsimp only [gp']
          simp only [hs.1, hs.2, hm_eq, hdiv, Bool.false_eq_true, ↓reduceIte]
          rw [hm1]
          exact hhi
      exact ih (w - 2 * d) (by omega) (2 * d) rfl (by omega)
        (by rcases hd2 with ⟨k, hk⟩; exact ⟨k + 1, by rw [hk, Nat.pow_succ, Nat.mul_comm]⟩)
        gp'.1 gp'.2 hinv'
    · simp only [h2dw, ↓reduceDIte]
      refine ⟨by omega, hd2, hd, ?_⟩
      intro i hi
      have hl_le : lsbPow2 (i + 1) ≤ w := Nat.le_trans (lsbPow2_le (Nat.succ_pos i)) (by omega)
      have hl_lt_2d : lsbPow2 (i + 1) < 2 * d := by omega
      rcases lsbPow2_is_pow2 (i + 1) with ⟨kl, hkl⟩
      rcases hd2 with ⟨kd, hkd⟩
      have hl_le_d : lsbPow2 (i + 1) ≤ d := by
        rw [hkl, hkd] at hl_lt_2d ⊢
        have hlt_exp : kl < kd + 1 := by
          rcases Nat.lt_or_ge kl (kd + 1) with hlt | hge
          · exact hlt
          · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
            rw [Nat.pow_succ, Nat.mul_comm] at this
            omega
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have hmin : min d (lsbPow2 (i + 1)) = lsbPow2 (i + 1) := Nat.min_eq_right hl_le_d
      have hi_inv := hinv i hi
      dsimp only at hi_inv
      rw [hmin] at hi_inv
      exact hi_inv

/-- Clean invariant for `bkDownLoop`:
Every `i < w` satisfies EITHER:
(a) `g[i], p[i] = gpRange a b 0 (i + 1)` (already resolved!), OR
(b) `lsbPow2 (i + 1) ≤ d` and `g[i], p[i]` cover `gpRange a b` over `lsbPow2 (i + 1)` bits. -/
private theorem bkDownLoop_ok' {w : Nat} (a b : BitVec w) :
    ∀ (d : Nat), (d = 0 ∨ ∃ k, d = 2 ^ k) → ∀ (g p : BitVec w),
      (∀ i, i < w →
        (g.getLsbD i = (gpRange a b 0 (i + 1)).1 ∧
         p.getLsbD i = (gpRange a b 0 (i + 1)).2) ∨
        (lsbPow2 (i + 1) ≤ d ∧
         g.getLsbD i = (gpRange a b (i + 1 - lsbPow2 (i + 1)) (lsbPow2 (i + 1))).1 ∧
         p.getLsbD i = (gpRange a b (i + 1 - lsbPow2 (i + 1)) (lsbPow2 (i + 1))).2)) →
      ∀ i, i < w → (bkDownLoop g p d).1.getLsbD i = (gpRange a b 0 (i + 1)).1 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd2 g p hinv i hi
    rw [bkDownLoop]
    by_cases hd0 : d = 0
    · subst hd0
      simp only [↓reduceDIte]
      rcases hinv i hi with hres | ⟨hl_le, _, _⟩
      · exact hres.1
      · have := lsbPow2_pos (i + 1)
        omega
    · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
      rcases hd2 with rfl | ⟨kd, hkd⟩
      · omega
      simp only [hd0, ↓reduceDIte]
      let gp' := prefixStepMask g p d (bkDownMask w d)
      have hinv' : ∀ j, j < w →
          (gp'.1.getLsbD j = (gpRange a b 0 (j + 1)).1 ∧
           gp'.2.getLsbD j = (gpRange a b 0 (j + 1)).2) ∨
          (lsbPow2 (j + 1) ≤ d / 2 ∧
           gp'.1.getLsbD j = (gpRange a b (j + 1 - lsbPow2 (j + 1)) (lsbPow2 (j + 1))).1 ∧
           gp'.2.getLsbD j = (gpRange a b (j + 1 - lsbPow2 (j + 1)) (lsbPow2 (j + 1))).2) := by
        intro j hj
        have hs := prefixStepMask_getLsbD g p (bkDownMask w d) d j hj
        have hm_eq : (bkDownMask w d).getLsbD j =
            (decide (d ≤ j) && ((j + 1) % (2 * d) == d)) := by
          rw [bkDownMask, mkMask_getLsbD _ hj]
        dsimp only [gp']
        rw [hs.1, hs.2, hm_eq]
        rcases hinv j hj with hres | ⟨hl_le, hl_g, hl_p⟩
        · by_cases hmask : (decide (d ≤ j) && ((j + 1) % (2 * d) == d)) = true
          · have hdj : d ≤ j := by
              have := (Bool.and_eq_true _ _).mp hmask
              exact of_decide_eq_true this.1
            have hmod : (j + 1) % (2 * d) = d := by
              have := (Bool.and_eq_true _ _).mp hmask
              simpa using this.2
            have hjm_ge : 2 * d ∣ (j - d + 1) := by
              have hdm := Nat.div_add_mod (j + 1) (2 * d)
              refine ⟨(j + 1) / (2 * d), ?_⟩
              omega
            have hl_jm : 2 * d ≤ lsbPow2 (j - d + 1) := by
              have hdvd := (lsbPow2_dvd_iff (by omega)
                ⟨kd + 1, by rw [Nat.pow_succ, Nat.mul_comm, ← hkd]⟩).mp hjm_ge
              exact Nat.le_of_dvd (lsbPow2_pos _) hdvd
            have hjm_res : g.getLsbD (j - d) = (gpRange a b 0 (j - d + 1)).1 ∧
                p.getLsbD (j - d) = (gpRange a b 0 (j - d + 1)).2 := by
              rcases hinv (j - d) (by omega) with hlo | ⟨hlo_le, _, _⟩
              · exact hlo
              · omega
            simp only [hmask, ↓reduceIte]
            simp only [hdj, ↓reduceIte]
            rw [hres.1, hres.2, hjm_res.1, hjm_res.2]
            left
            have hsplit : j + 1 = (j - d + 1) + d := by omega
            have h0 : 0 + (j - d + 1) = j - d + 1 := by omega
            have hgp := gpRange_append a b 0 (j - d + 1) d
            rw [← hsplit, Nat.zero_add] at hgp
            rw [hgp]
            simp only [gpOpB]
            cases (gpRange a b (j - d + 1) d).1 <;> cases (gpRange a b (j - d + 1) d).2 <;>
              cases (gpRange a b 0 (j - d + 1)).1 <;> cases (gpRange a b 0 (j - d + 1)).2 <;>
              simp
          · simp only [hmask, Bool.false_eq_true, ↓reduceIte]
            exact Or.inl hres
        · by_cases hl_eq_d : lsbPow2 (j + 1) = d
          · have hmod : (j + 1) % (2 * d) = d := by
              have hd_dvd : d ∣ j + 1 := hl_eq_d ▸ lsbPow2_dvd (by omega : 0 < j + 1)
              rcases hd_dvd with ⟨q, hq⟩
              have hq_odd : q % 2 = 1 := by
                have hq0 := lsbPow2_odd_quot (by omega : 0 < j + 1)
                rw [hl_eq_d, hq, Nat.mul_div_right q hd_pos] at hq0
                exact hq0
              have hq1 : q = 2 * (q / 2) + 1 := by omega
              have hnum : d * (2 * (q / 2) + 1) = (2 * d) * (q / 2) + d := by
                rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm d 2]
              rw [hq, hq1, hnum, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            by_cases hdj : d ≤ j
            · have hmask : (decide (d ≤ j) && ((j + 1) % (2 * d) == d)) = true := by
                simp [hdj, hmod]
              have hjm_ge : 2 * d ∣ (j - d + 1) := by
                have hdm := Nat.div_add_mod (j + 1) (2 * d)
                refine ⟨(j + 1) / (2 * d), ?_⟩; omega
              have hl_jm : 2 * d ≤ lsbPow2 (j - d + 1) := by
                have hdvd := (lsbPow2_dvd_iff (by omega)
                  ⟨kd + 1, by rw [Nat.pow_succ, Nat.mul_comm, ← hkd]⟩).mp hjm_ge
                exact Nat.le_of_dvd (lsbPow2_pos _) hdvd
              have hjm_res : g.getLsbD (j - d) = (gpRange a b 0 (j - d + 1)).1 ∧
                  p.getLsbD (j - d) = (gpRange a b 0 (j - d + 1)).2 := by
                rcases hinv (j - d) (by omega) with hlo | ⟨hlo_le, _, _⟩
                · exact hlo
                · omega
              simp only [hmask, ↓reduceIte]
              simp only [hdj, ↓reduceIte]
              rw [hl_g, hl_p, hjm_res.1, hjm_res.2, hl_eq_d]
              left
              have hsplit : j + 1 = (j - d + 1) + d := by omega
              have hgp := gpRange_append a b 0 (j - d + 1) d
              rw [← hsplit, Nat.zero_add] at hgp
              rw [hgp, show j + 1 - d = j - d + 1 by omega]
              constructor <;> simp [gpOpB]
            · -- `d ≤ j` is false, so `j < d`, and since `d ∣ j + 1`, `j + 1 = d`!
              have hj1_eq_d : j + 1 = d := by
                have hd_dvd : d ∣ j + 1 := hl_eq_d ▸ lsbPow2_dvd (by omega : 0 < j + 1)
                have hle : d ≤ j + 1 := Nat.le_of_dvd (by omega : 0 < j + 1) hd_dvd
                omega
              have hmask : (decide (d ≤ j) && ((j + 1) % (2 * d) == d)) = false := by
                simp [hdj]
              simp only [hmask, Bool.false_eq_true, ↓reduceIte]
              rw [hl_g, hl_p, hl_eq_d, hj1_eq_d, Nat.sub_self]
              exact Or.inl ⟨rfl, rfl⟩
          · -- `lsbPow2 (j + 1) < d`: since both are powers of 2, `lsbPow2 (j + 1) ≤ d / 2`!
            rcases lsbPow2_is_pow2 (j + 1) with ⟨kl, hkl⟩
            have hlt_pow : 2 ^ kl < 2 ^ kd := by rw [← hkl, ← hkd]; omega
            have hlt_exp : kl < kd := by
              rcases Nat.lt_or_ge kl kd with hlt | hge
              · exact hlt
              · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
                omega
            have hle_half : lsbPow2 (j + 1) ≤ d / 2 := by
              rw [hkl, hkd]
              have hkd_pos : 0 < kd := by omega
              have hd2 : 2 ^ kd / 2 = 2 ^ (kd - 1) := by
                have hk_eq : kd = (kd - 1) + 1 := by omega
                have hp : 2 ^ kd = 2 ^ (kd - 1) * 2 := by
                  have h0 := congrArg (2 ^ ·) hk_eq
                  rwa [Nat.pow_succ] at h0
                rw [hp, Nat.mul_comm, Nat.mul_div_right _ (by decide)]
              rw [hd2]
              exact Nat.pow_le_pow_right (by decide) (by omega)
            have hndvd_d : ¬ (d ∣ j + 1) := fun hc => by
              have hle := Nat.le_of_dvd (lsbPow2_pos _)
                ((lsbPow2_dvd_iff (by omega : 0 < j + 1) ⟨kd, hkd⟩).mp hc)
              omega
            have hmask : (decide (d ≤ j) && ((j + 1) % (2 * d) == d)) = false := by
              by_cases hdj : d ≤ j
              · by_cases hmod : (j + 1) % (2 * d) = d
                · exfalso; apply hndvd_d
                  have hdm := Nat.div_add_mod (j + 1) (2 * d)
                  rw [hmod] at hdm
                  refine ⟨2 * ((j + 1) / (2 * d)) + 1, ?_⟩
                  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm d 2, hdm]
                · simp [hdj, hmod]
              · simp [hdj]
            simp only [hmask, Bool.false_eq_true, ↓reduceIte]
            exact Or.inr ⟨hle_half, hl_g, hl_p⟩
      have hd2' : d / 2 = 0 ∨ ∃ k, d / 2 = 2 ^ k := by
        cases kd with
        | zero => left; rw [hkd]
        | succ k =>
          right; refine ⟨k, ?_⟩
          rw [hkd, Nat.pow_succ, Nat.mul_comm, Nat.mul_div_right _ (by decide)]
      exact ih (d / 2) (Nat.div_lt_self hd_pos (by decide)) hd2' gp'.1 gp'.2 hinv' i hi

theorem brentKungAdd_eq_add {w : Nat} (a b : BitVec w) : brentKungAdd a b = a + b := by
  apply prefix_final_ok a b _ (a ^^^ b) rfl
  intro i hi
  let p0 := a ^^^ b
  let g0 := a &&& b
  have hup0 : ∀ j, j < w →
      let len := min 1 (lsbPow2 (j + 1))
      g0.getLsbD j = (gpRange a b (j + 1 - len) len).1 ∧
      p0.getLsbD j = (gpRange a b (j + 1 - len) len).2 := by
    intro j hj
    have hmin : min 1 (lsbPow2 (j + 1)) = 1 := Nat.min_eq_left (lsbPow2_pos _)
    dsimp only
    rw [hmin, Nat.add_sub_cancel]
    simp [g0, p0, gpRange, gpOpB]
  have hup := bkUpLoop_ok a b 1 (by decide) ⟨0, rfl⟩ g0 p0 hup0
  rcases hup_eq : bkUpLoop g0 p0 1 (by decide) with ⟨g1, p1, dTop⟩
  rw [hup_eq] at hup
  dsimp only at hup
  rcases hup with ⟨hw_lt, ⟨kTop, hkTop⟩, hdTop_ge1, hup_inv⟩
  have hdTop2 : dTop / 2 = 0 ∨ ∃ k, dTop / 2 = 2 ^ k := by
    cases kTop with
    | zero => left; rw [hkTop]
    | succ k =>
      right; refine ⟨k, ?_⟩
      rw [hkTop, Nat.pow_succ, Nat.mul_comm, Nat.mul_div_right _ (by decide)]
  dsimp only
  apply bkDownLoop_ok' a b (dTop / 2) hdTop2 g1 p1 _ i hi
  intro j hj
  rcases hup_inv j hj with ⟨hg, hp⟩
  by_cases hj1 : lsbPow2 (j + 1) ≤ dTop / 2
  · exact Or.inr ⟨hj1, hg, hp⟩
  · -- `lsbPow2 (j + 1) > dTop / 2`; if `kTop = 0` (`dTop = 1`), `w = 1` and `j = 0`.
    cases hkTop_case : kTop with
    | zero =>
      subst hkTop_case
      rw [hkTop, Nat.pow_zero] at hw_lt
      have hj0 : j = 0 := by omega
      subst hj0
      left
      rw [Nat.zero_add, show lsbPow2 1 = 1 by rw [lsbPow2]; simp, Nat.sub_self] at hg hp
      exact ⟨hg, hp⟩
    | succ kTopPred =>
      rcases lsbPow2_is_pow2 (j + 1) with ⟨kl, hkl⟩
      have hle_j1 : lsbPow2 (j + 1) ≤ w :=
        Nat.le_trans (lsbPow2_le (by omega : 0 < j + 1)) (by omega)
      have hlt_2d : lsbPow2 (j + 1) < 2 * dTop := by omega
      have hkTop_eq : dTop = 2 ^ (kTopPred + 1) := hkTop_case ▸ hkTop
      have hdHalf : dTop / 2 = 2 ^ kTopPred := by
        rw [hkTop_eq, Nat.pow_succ, Nat.mul_comm, Nat.mul_div_right _ (by decide)]
      have hkl_ge : kTopPred + 1 ≤ kl := by
        rcases Nat.lt_or_ge kl (kTopPred + 1) with hlt | hge
        · have : 2 ^ kl ≤ 2 ^ kTopPred := Nat.pow_le_pow_right (by decide) (by omega)
          rw [← hkl, ← hdHalf] at this
          omega
        · exact hge
      have hkl_lt : kl < kTopPred + 2 := by
        rcases Nat.lt_or_ge kl (kTopPred + 2) with hlt | hge
        · exact hlt
        · have : 2 ^ (kTopPred + 2) ≤ 2 ^ kl := Nat.pow_le_pow_right (by decide) hge
          rw [Nat.pow_succ, Nat.mul_comm, ← hkTop_eq, ← hkl] at this
          omega
      have hkl_eq : kl = kTopPred + 1 := by omega
      have hl_eq_dTop : lsbPow2 (j + 1) = dTop := by rw [hkl, hkTop_eq, hkl_eq]
      have hq_eq : j + 1 = dTop := by
        have hd_dvd := lsbPow2_dvd (by omega : 0 < j + 1)
        rw [hl_eq_dTop] at hd_dvd
        rcases hd_dvd with ⟨q, hq⟩
        have hq_lt2 : q < 2 := by
          rcases Nat.lt_or_ge q 2 with hlt | hge
          · exact hlt
          · have hmul : 2 * dTop ≤ j + 1 := by
              rw [Nat.mul_comm, hq]
              exact Nat.mul_le_mul_left dTop hge
            omega
        have hq1 : q = 1 := by
          cases q with
          | zero => simp at hq
          | succ q => omega
        rw [hq, hq1, Nat.mul_one]
      left
      rw [hl_eq_dTop, hq_eq, Nat.sub_self] at hg hp
      rw [hq_eq]
      exact ⟨hg, hp⟩

/-! ### 6.4 Sklansky Parallel-Prefix Adder (`sklanskyAdd`) -/

/-- Prefix `(G, P)` range product directly over `(g0, p0 : BitVec n)` on `[lo .. lo + len)`. -/
@[expose] def gpRangeVec {n : Nat} (g0 p0 : BitVec n) (lo : Nat) : Nat → Bool × Bool
  | 0 => (false, true)
  | k + 1 => gpOpB (g0.getLsbD (lo + k), p0.getLsbD (lo + k)) (gpRangeVec g0 p0 lo k)

theorem gpRangeVec_append {n : Nat} (g0 p0 : BitVec n) (lo m k : Nat) :
    gpRangeVec g0 p0 lo (m + k) = gpOpB (gpRangeVec g0 p0 (lo + m) k) (gpRangeVec g0 p0 lo m) := by
  induction k with
  | zero => simp [gpRangeVec, gpOpB]
  | succ k ih => rw [Nat.add_succ, gpRangeVec, ih, gpRangeVec, gpOpB_assoc, Nat.add_assoc]

theorem gpRangeVec_of_ab {w : Nat} (a b : BitVec w) (lo len : Nat) :
    gpRangeVec (a &&& b) (a ^^^ b) lo len = gpRange a b lo len := by
  induction len with
  | zero => simp [gpRangeVec, gpRange]
  | succ k ih => simp [gpRangeVec, gpRange, ih]

theorem gpRangeVec_injectCin {w : Nat} (a b : BitVec w) (cin : BitVec 1) (hw : 1 ≤ w)
    (i : Nat) (hi : i < w) :
    (gpRangeVec (injectCin w (a &&& b) (a ^^^ b) cin) (a ^^^ b) 0 (i + 1)).1 =
      carryFrom a b 0 (cin.getLsbD 0) (i + 1) := by
  induction i with
  | zero =>
    simp only [gpRangeVec, injectCin, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor,
      setWidth_bit1_getLsbD w cin hw, decide_true, Bool.true_and, gpOpB, Bool.and_true,
      carryFrom, Nat.add_zero]
    cases a.getLsbD 0 <;> cases b.getLsbD 0 <;> cases cin.getLsbD 0 <;> rfl
  | succ i ih =>
    have hprev := ih (by omega)
    rw [gpRangeVec, Nat.zero_add, carryFrom, Nat.zero_add, ← hprev]
    have hnz : i + 1 ≠ 0 := by omega
    simp only [injectCin, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor,
      setWidth_bit1_getLsbD w cin hi, gpOpB, hnz, decide_false]
    cases a.getLsbD (i + 1) <;> cases b.getLsbD (i + 1) <;> cases cin.getLsbD 0 <;>
      cases (gpRangeVec (injectCin w (a &&& b) (a ^^^ b) cin) (a ^^^ b) 0 (i + 1)).1 <;> rfl

private theorem gpRangeVec_extractLsb' {n m : Nat} (g0 p0 : BitVec n) (start len k : Nat)
    (hle : len + k ≤ m) (hk : start + len + k ≤ n) :
    gpRangeVec (BitVec.extractLsb' start m g0) (BitVec.extractLsb' start m p0) len k =
      gpRangeVec g0 p0 (start + len) k := by
  induction k with
  | zero => simp [gpRangeVec]
  | succ k ih =>
    have hlt : len + k < m := by omega
    rw [gpRangeVec, gpRangeVec, ih (by omega) (by omega),
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
    simp only [hlt, decide_true, Bool.true_and, Nat.add_assoc]

/-- Recursive Sklansky parallel-prefix `(G, P)` tree on `BitVec n`. -/
@[expose] def sklanskyRec : (n : Nat) → BitVec n → BitVec n → BitVec n × BitVec n
  | 0, _, _ => (0#0, 0#0)
  | 1, g0, p0 => (g0, p0)
  | m + 2, g0, p0 =>
    let lo := (m + 2) / 2
    let hiW := (m + 2) - lo
    let (gLo, pLo) := sklanskyRec lo (BitVec.extractLsb' 0 lo g0) (BitVec.extractLsb' 0 lo p0)
    let (gHi, pHi) := sklanskyRec hiW (BitVec.extractLsb' lo hiW g0) (BitVec.extractLsb' lo hiW p0)
    let gMid := (BitVec.replicate hiW (bit1 gLo (lo - 1))).cast (Nat.one_mul hiW)
    let pMid := (BitVec.replicate hiW (bit1 pLo (lo - 1))).cast (Nat.one_mul hiW)
    let gHi' := gHi ||| (pHi &&& gMid)
    let pHi' := pHi &&& pMid
    ((gHi' ++ gLo).cast (by omega), (pHi' ++ pLo).cast (by omega))
termination_by n => n

/-- Parametric `w`-bit Sklansky Parallel-Prefix Adder (`sklanskyAdd a b = a + b`). -/
@[expose] def sklanskyAdd {w : Nat} (a b : BitVec w) : BitVec w :=
  let p0 := a ^^^ b
  let g0 := a &&& b
  let (gFinal, _) := sklanskyRec w g0 p0
  p0 ^^^ (gFinal <<< 1)

theorem sklanskyRec_ok :
    ∀ (n : Nat) (g0 p0 : BitVec n),
      let (gOut, pOut) := sklanskyRec n g0 p0
      ∀ i, i < n →
        gOut.getLsbD i = (gpRangeVec g0 p0 0 (i + 1)).1 ∧
        pOut.getLsbD i = (gpRangeVec g0 p0 0 (i + 1)).2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro g0 p0 i hi
    match n with
    | 0 => omega
    | 1 =>
      have hi0 : i = 0 := by omega
      subst hi0
      simp [sklanskyRec, gpRangeVec, gpOpB]
    | m + 2 =>
      let lo := (m + 2) / 2
      let hiW := (m + 2) - lo
      have hlo_lt : lo < m + 2 := by omega
      have hhi_lt : hiW < m + 2 := by omega
      have hlo_pos : 0 < lo := by omega
      let gLo0 := BitVec.extractLsb' 0 lo g0
      let pLo0 := BitVec.extractLsb' 0 lo p0
      let gHi0 := BitVec.extractLsb' lo hiW g0
      let pHi0 := BitVec.extractLsb' lo hiW p0
      have hlo_def : lo = (m + 2) / 2 := rfl
      have hhiW_def : hiW = (m + 2) - lo := rfl
      have ihLo := ih lo hlo_lt gLo0 pLo0
      have ihHi := ih hiW hhi_lt gHi0 pHi0
      rw [sklanskyRec]
      dsimp only
      rw [BitVec.getLsbD_cast, BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_append]
      by_cases hil : i < (m + 2) / 2
      · simp only [hil, ↓reduceIte]
        have h := ihLo i (by omega)
        have hgv := gpRangeVec_extractLsb' (m := lo) g0 p0 0 0 (i + 1) (by omega) (by omega)
        simpa [hlo_def] using (by rwa [hgv] at h)
      · have hge : ¬ (i < (m + 2) / 2) := hil
        have hij : i - (m + 2) / 2 < (m + 2) - (m + 2) / 2 := by omega
        simp only [hge, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_and]
        simp only [BitVec.getLsbD_cast, BitVec_replicate_getLsbD _ hij, bit1_getLsbD_0]
        have hhi := ihHi (i - lo) (by omega)
        have hmsb := ihLo (lo - 1) (by omega)
        have hgv1 := gpRangeVec_extractLsb' (m := hiW) g0 p0 lo 0 (i - lo + 1) (by omega) (by omega)
        have hgv0 := gpRangeVec_extractLsb' (m := lo) g0 p0 0 0 lo (by omega) (by omega)
        dsimp only [lo, hiW, gLo0, pLo0, gHi0, pHi0] at hhi hmsb hgv1 hgv0 hlo_pos
        simp only [Nat.add_zero] at hgv1
        simp only [Nat.zero_add] at hgv0
        rw [Nat.sub_add_cancel hlo_pos] at hmsb
        rw [hhi.1, hhi.2, hmsb.1, hmsb.2, hgv1, hgv0]
        have hsplit : i + 1 = (m + 2) / 2 + (i - (m + 2) / 2 + 1) := by omega
        have hgp := gpRangeVec_append g0 p0 0 ((m + 2) / 2) (i - (m + 2) / 2 + 1)
        rw [← hsplit, Nat.zero_add] at hgp
        rw [hgp]
        constructor <;> simp [gpOpB]

theorem sklanskyAdd_eq_add {w : Nat} (a b : BitVec w) : sklanskyAdd a b = a + b := by
  apply prefix_final_ok a b _ (a ^^^ b) rfl
  intro i hi
  have h := sklanskyRec_ok w (a &&& b) (a ^^^ b) i hi
  rw [gpRangeVec_of_ab] at h
  exact h.1

/-! ### 6.5 Ladner-Fischer Parallel-Prefix Adder (`ladnerFischerAdd`) -/

/-- Pack odd-indexed bits `2*k + 1` (`k < m`) of `x : BitVec n` into `BitVec m`. -/
@[expose] def packOddTree {n : Nat} (x : BitVec n) (lo len : Nat) : BitVec len :=
  match len with
  | 0 => 0#0
  | 1 => bit1 x (2 * lo + 1)
  | m + 2 =>
    let half := (m + 2) / 2
    let loV := packOddTree x lo half
    let hiV := packOddTree x (lo + half) (m + 2 - half)
    (hiV ++ loV).cast (by omega)
termination_by len

/-- Rebuild `BitVec len` at `[lo .. lo + len)` from `(g0, p0 : BitVec n)` and resolved odd
positions `(gOdd, pOdd : BitVec (n / 2))`. -/
@[expose] def lfExpandTree {n : Nat} (g0 p0 : BitVec n) (gOdd pOdd : BitVec (n / 2))
    (lo len : Nat) :
    BitVec len × BitVec len :=
  match len with
  | 0 => (0#0, 0#0)
  | 1 =>
    if lo % 2 == 1 then
      (bit1 gOdd (lo / 2), bit1 pOdd (lo / 2))
    else if lo == 0 then
      (bit1 g0 0, bit1 p0 0)
    else
      let gp := gpOp1 (bit1 g0 lo, bit1 p0 lo) (bit1 gOdd (lo / 2 - 1), bit1 pOdd (lo / 2 - 1))
      gp
  | m + 2 =>
    let half := (m + 2) / 2
    let (gLo, pLo) := lfExpandTree g0 p0 gOdd pOdd lo half
    let (gHi, pHi) := lfExpandTree g0 p0 gOdd pOdd (lo + half) (m + 2 - half)
    ((gHi ++ gLo).cast (by omega), (pHi ++ pLo).cast (by omega))
termination_by len

/-- Parametric `w`-bit Ladner-Fischer Parallel-Prefix Adder (`ladnerFischerAdd a b = a + b`).
Combines adjacent `(2k, 2k+1)` pairs into odd positions, runs `sklanskyRec` on the `w / 2`
odd representatives, and expands back to fill even positions. -/
@[expose] def ladnerFischerAdd {w : Nat} (a b : BitVec w) : BitVec w :=
  let p0 := a ^^^ b
  let g0 := a &&& b
  if w ≤ 1 then
    p0 ^^^ (g0 <<< 1)
  else
    let (g1, p1) := prefixStepMask g0 p0 1 (oddMask w)
    let m := w / 2
    let gOdd0 := packOddTree g1 0 m
    let pOdd0 := packOddTree p1 0 m
    let (gOdd, pOdd) := sklanskyRec m gOdd0 pOdd0
    let (gFinal, _) := lfExpandTree g0 p0 gOdd pOdd 0 w
    p0 ^^^ (gFinal <<< 1)

private theorem packOddTree_getLsbD {n : Nat} (x : BitVec n) :
    ∀ (len lo i : Nat), i < len →
      (packOddTree x lo len).getLsbD i = x.getLsbD (2 * (lo + i) + 1) := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro lo i hi
    match len with
    | 0 => omega
    | 1 =>
      have hi0 : i = 0 := by omega
      subst hi0
      rw [packOddTree, bit1_getLsbD_0]
      simp
    | m + 2 =>
      let half := (m + 2) / 2
      rw [packOddTree, BitVec.getLsbD_cast, BitVec.getLsbD_append]
      by_cases hil : i < half
      · simp only [half] at hil ⊢
        simp only [hil, ↓reduceIte]
        exact ih half (by omega) lo i hil
      · simp only [half] at hil ⊢
        simp only [hil, ↓reduceIte]
        rw [ih (m + 2 - half) (by omega) (lo + half) (i - half) (by omega)]
        congr 1; omega

private theorem gpRangeVec_pair_fold {n : Nat} (g1 p1 g0 p0 : BitVec n)
    (hpair : ∀ k, k < n / 2 →
      g1.getLsbD (2 * k + 1) = (gpRangeVec g0 p0 (2 * k) 2).1 ∧
      p1.getLsbD (2 * k + 1) = (gpRangeVec g0 p0 (2 * k) 2).2) :
    ∀ k, k ≤ n / 2 →
      gpRangeVec (packOddTree g1 0 (n / 2)) (packOddTree p1 0 (n / 2)) 0 k =
        gpRangeVec g0 p0 0 (2 * k) := by
  intro k hk
  induction k with
  | zero => simp [gpRangeVec]
  | succ k ih =>
    rw [gpRangeVec, ih (by omega), Nat.zero_add,
      packOddTree_getLsbD g1 (n / 2) 0 k (by omega),
      packOddTree_getLsbD p1 (n / 2) 0 k (by omega),
      Nat.zero_add, (hpair k (by omega)).1, (hpair k (by omega)).2]
    have hsplit : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hsplit, gpRangeVec_append, Nat.zero_add]

private theorem lfExpandTree_ok {n : Nat} (g0 p0 : BitVec n) (gOdd pOdd : BitVec (n / 2))
    (hodd : ∀ k, k < n / 2 →
      gOdd.getLsbD k = (gpRangeVec g0 p0 0 (2 * (k + 1))).1 ∧
      pOdd.getLsbD k = (gpRangeVec g0 p0 0 (2 * (k + 1))).2) :
    ∀ (len lo i : Nat), i < len → lo + i < n →
      (lfExpandTree g0 p0 gOdd pOdd lo len).1.getLsbD i =
        (gpRangeVec g0 p0 0 (lo + i + 1)).1 := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro lo i hi hbd
    match len with
    | 0 => omega
    | 1 =>
      have hi0 : i = 0 := by omega
      subst hi0
      rw [lfExpandTree, Nat.add_zero]
      split
      · next ho =>
        have ho' : lo % 2 = 1 := by simpa using ho
        have hk : lo / 2 < n / 2 := by omega
        have h2 : 2 * (lo / 2 + 1) = lo + 1 := by omega
        rw [bit1_getLsbD_0]
        simpa [h2] using (hodd (lo / 2) hk).1
      · next hne =>
        have hne' : lo % 2 ≠ 1 := by simpa using hne
        split
        · next hz =>
          have hz' : lo = 0 := by simpa using hz
          subst hz'
          rw [bit1_getLsbD_0]
          simp [gpRangeVec, gpOpB]
        · next hnz =>
          have hz' : lo ≠ 0 := by simpa using hnz
          have hlo_ge2 : 2 ≤ lo := by omega
          have hk : lo / 2 - 1 < n / 2 := by omega
          have h2 : 2 * (lo / 2 - 1 + 1) = lo := by omega
          have hprev := hodd (lo / 2 - 1) hk
          rw [h2] at hprev
          simp only [gpOp1, BitVec.getLsbD_or, BitVec.getLsbD_and, bit1_getLsbD_0, hprev.1]
          rw [gpRangeVec, Nat.zero_add]
          simp [gpOpB]
    | m + 2 =>
      let half := (m + 2) / 2
      rw [lfExpandTree]
      dsimp only
      rw [BitVec.getLsbD_cast, BitVec.getLsbD_append]
      by_cases hil : i < half
      · simp only [half] at hil ⊢
        simp only [hil, ↓reduceIte]
        exact ih half (by omega) lo i hil (by omega)
      · simp only [half] at hil ⊢
        simp only [hil, ↓reduceIte]
        have h1 := ih (m + 2 - (m + 2) / 2) (by omega) (lo + (m + 2) / 2) (i - (m + 2) / 2)
          (by omega) (by omega)
        rw [h1, show lo + (m + 2) / 2 + (i - (m + 2) / 2) = lo + i by omega]

theorem ladnerFischerAdd_eq_add {w : Nat} (a b : BitVec w) : ladnerFischerAdd a b = a + b := by
  dsimp only [ladnerFischerAdd]
  split
  · next hw1 =>
    apply prefix_final_ok a b _ (a ^^^ b) rfl
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp [gpRange, gpOpB]
  · next hw2 =>
    apply prefix_final_ok a b _ (a ^^^ b) rfl
    intro i hi
    let p0 := a ^^^ b
    let g0 := a &&& b
    let gp1 := prefixStepMask g0 p0 1 (oddMask w)
    have hpair : ∀ k, k < w / 2 →
        gp1.1.getLsbD (2 * k + 1) = (gpRangeVec g0 p0 (2 * k) 2).1 ∧
        gp1.2.getLsbD (2 * k + 1) = (gpRangeVec g0 p0 (2 * k) 2).2 := by
      intro k hk
      have hidx : 2 * k + 1 < w := by omega
      have hs := prefixStepMask_getLsbD g0 p0 (oddMask w) 1 (2 * k + 1) hidx
      have hm : (oddMask w).getLsbD (2 * k + 1) = true := by
        rw [oddMask, mkMask_getLsbD _ hidx]; simp [Nat.add_mod]
      dsimp only [gp1]
      simp only [hs.1, hs.2, hm, ↓reduceIte, show 1 ≤ 2 * k + 1 by omega]
      simp only [Nat.add_sub_cancel, gpRangeVec, gpOpB, Nat.add_zero,
        Bool.and_false, Bool.or_false, Bool.and_true]
      exact ⟨trivial, trivial⟩
    let m := w / 2
    let gOdd0 := packOddTree gp1.1 0 m
    let pOdd0 := packOddTree gp1.2 0 m
    let gpOdd := sklanskyRec m gOdd0 pOdd0
    have hodd : ∀ k, k < w / 2 →
        gpOdd.1.getLsbD k = (gpRangeVec g0 p0 0 (2 * (k + 1))).1 ∧
        gpOdd.2.getLsbD k = (gpRangeVec g0 p0 0 (2 * (k + 1))).2 := by
      intro k hk
      have hs := sklanskyRec_ok m gOdd0 pOdd0 k hk
      have hfold := gpRangeVec_pair_fold gp1.1 gp1.2 g0 p0 hpair (k + 1) (by omega)
      rw [hs.1, hs.2, hfold]
      exact ⟨rfl, rfl⟩
    have hexp := lfExpandTree_ok g0 p0 gpOdd.1 gpOdd.2 hodd w 0 i hi (by omega)
    rw [Nat.zero_add] at hexp
    rw [hexp, gpRangeVec_of_ab]

end BvDecideQbeTest.Adders
