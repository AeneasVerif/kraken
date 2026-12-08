/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Arith

/-!
# Symbolic-Base Horner & `Bool`-Guarded Two's-Complement Arithmetic (`Logic.TwosComp`)

Arch-free (`0` Amd64/Arm64 imports, `<= std3`) pure `Nat`/`Int`/`BitVec` multi-limb Horner and
`Bool`-guarded two's-complement toolkit avoiding concrete `2^256`/`2^320` reduction traps and
`Prop`-`ite` `Decidable` instance churn:

1. **Symbolic-base Horner layer (`powBase`, `evalBase`, `evalLimbs`)**:
   `pow_mul_eq_pow_pow`, `horner_lt_base_pow`, `limbsVal_eq_evalLimbs`, `evalLimbs_ofNat_lt`.
2. **`Bool`-guarded `twosComp` & arbitrary-`n` `limbsTwosComp`**:
   `twosComp` using `cond`/`decide`, `twosComp_{bounds,mod_eq,unique,mod2}`, and width/length-
   parametric `limbsTwosComp_{mod2,add_of_carry,neg_of_mod_zero,ashr1}`.
3. **Saturated multi-limb model (`evalTwosComp`, `satAdd`, `satOpp`, `satAshr1`, `satSelect`)**:
   `evalTwosComp_{satAdd,satOpp,satAshr1,satSelect,satMod2}`.
4. **Scalar signed `BitVec w` bridges**:
   `bv_toInt_eq_twosComp`, `bv_slt_zero_iff`, `bv_and1_ne0_eq_decide`, `bv_toInt_add_of_bounds`,
   `bv_toInt_neg_of_ne_intMin`, `bv_toInt_sshiftRight_one`, `bv_fshr1_toNat`,
   `bv_sshiftRight1_toNat`.
-/

set_option autoImplicit false

namespace LeanQbe.T

/-! ## 1. Symbolic-Base Power & Horner Evaluation -/

@[expose] public section

/-- Symbolic power base `(2 ^ w) ^ n` avoiding concrete `2^256`/`2^320` literal reduction. -/
def powBase (w n : Nat) : Nat :=
  (2 ^ w) ^ n

/-- Little-endian positional evaluation of `Nat` limbs in an arbitrary base `B`. -/
def evalBase (B : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + B * evalBase B xs

/-- Little-endian positional evaluation of `w`-bit `Nat` limbs (`evalBase (2 ^ w)`). -/
def evalLimbs (w : Nat) : List Nat → Nat :=
  evalBase (2 ^ w)

/-- Multi-limb arithmetic right shift by 1 bit on `List (BitVec w)`. -/
def limbsAshr1 {w : Nat} : List (BitVec w) → List (BitVec w)
  | [] => []
  | [x] => [x.sshiftRight 1]
  | x :: y :: rest => (((y ++ x) >>> 1).extractLsb' 0 w) :: limbsAshr1 (y :: rest)

end

public section

@[simp] theorem evalBase_nil (B : Nat) : evalBase B [] = 0 := rfl

@[simp] theorem evalBase_cons (B x : Nat) (xs : List Nat) :
    evalBase B (x :: xs) = x + B * evalBase B xs := rfl

@[simp] theorem evalLimbs_nil (w : Nat) : evalLimbs w [] = 0 := rfl

@[simp] theorem evalLimbs_cons (w x : Nat) (xs : List Nat) :
    evalLimbs w (x :: xs) = x + 2 ^ w * evalLimbs w xs := rfl

theorem evalLimbs_eq_evalBase (w : Nat) (xs : List Nat) :
    evalLimbs w xs = evalBase (2 ^ w) xs := rfl

theorem pow_mul_eq_pow_pow (w n : Nat) : 2 ^ (w * n) = (2 ^ w) ^ n :=
  Nat.pow_mul 2 w n

theorem pow_mul_eq_powBase (w n : Nat) : 2 ^ (w * n) = powBase w n :=
  Nat.pow_mul 2 w n

theorem pow2_split {w : Nat} (hw : 0 < w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  calc (2 : Nat) ^ w = 2 ^ ((w - 1) + 1) := by congr 1; omega
    _ = 2 * 2 ^ (w - 1) := by rw [Nat.pow_succ, Nat.mul_comm]

theorem int_pow2_split {w : Nat} (hw : 0 < w) :
    (2 : Int) ^ w = 2 * (2 : Int) ^ (w - 1) := by
  calc (2 : Int) ^ w = (2 : Int) ^ ((w - 1) + 1) := by congr 1; omega
    _ = 2 * (2 : Int) ^ (w - 1) := by rw [Int.pow_succ, Int.mul_comm]

theorem natCast_pow2 (n : Nat) : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]
    rfl

theorem evalBase_append (B : Nat) : ∀ (xs ys : List Nat),
    evalBase B (xs ++ ys) = evalBase B xs + B ^ xs.length * evalBase B ys
  | [], ys => by simp
  | x :: xs, ys => by
    simp only [List.cons_append, evalBase_cons, List.length_cons, evalBase_append B xs ys,
      Nat.pow_succ, Nat.mul_add]
    rw [Nat.mul_comm (B ^ xs.length) B, ← Nat.mul_assoc]
    ac_rfl

theorem evalLimbs_append (w : Nat) (xs ys : List Nat) :
    evalLimbs w (xs ++ ys) = evalLimbs w xs + 2 ^ (w * xs.length) * evalLimbs w ys := by
  unfold evalLimbs
  rw [evalBase_append, pow_mul_eq_pow_pow]

theorem evalBase_replicate_zero (B : Nat) : ∀ n : Nat, evalBase B (List.replicate n 0) = 0
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, evalBase_replicate_zero B n]

theorem evalLimbs_replicate_zero (w n : Nat) : evalLimbs w (List.replicate n 0) = 0 :=
  evalBase_replicate_zero (2 ^ w) n

theorem horner_lt_base_pow {B : Nat} :
    ∀ (xs : List Nat), (∀ x ∈ xs, x < B) → evalBase B xs < B ^ xs.length
  | [], _ => by simp
  | x :: xs, h => by
    have hx : x < B := h x List.mem_cons_self
    have ih := horner_lt_base_pow xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [evalBase_cons, List.length_cons, Nat.pow_succ, Nat.mul_comm (B ^ xs.length) B]
    have hmul : B * evalBase B xs + B ≤ B * B ^ xs.length := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left B ih
    omega

theorem evalLimbs_lt {w : Nat} (xs : List Nat) (h : ∀ x ∈ xs, x < 2 ^ w) :
    evalLimbs w xs < 2 ^ (w * xs.length) := by
  rw [pow_mul_eq_pow_pow]
  exact horner_lt_base_pow xs h

theorem evalLimbs_lt_powBase {w : Nat} (xs : List Nat) (h : ∀ x ∈ xs, x < 2 ^ w) :
    evalLimbs w xs < powBase w xs.length :=
  horner_lt_base_pow xs h

@[simp] theorem limbsVal_eq_evalLimbs {w : Nat} :
    ∀ (xs : List (BitVec w)), limbsVal xs = evalLimbs w (xs.map BitVec.toNat)
  | [] => rfl
  | x :: xs => by
    simp only [limbsVal_cons, List.map_cons, evalLimbs_cons, limbsVal_eq_evalLimbs xs]

theorem evalLimbs_ofNat_lt {w : Nat} :
    ∀ (xs : List Nat), (∀ x ∈ xs, x < 2 ^ w) → limbsVal (xs.map (BitVec.ofNat w)) = evalLimbs w xs
  | [], _ => rfl
  | x :: xs, h => by
    have hx : x < 2 ^ w := h x List.mem_cons_self
    have ih := evalLimbs_ofNat_lt xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, limbsVal_cons, evalLimbs_cons, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx, ih]

theorem evalBase_mod2 {B : Nat} (hB : 2 ∣ B) :
    ∀ (xs : List Nat), evalBase B xs % 2 = xs.headD 0 % 2
  | [] => rfl
  | x :: xs => by
    rcases hB with ⟨k, rfl⟩
    simp only [evalBase_cons, List.headD_cons, Nat.mul_assoc, Nat.add_mul_mod_self_left]

theorem evalLimbs_mod2 {w : Nat} (hw : 0 < w) (xs : List Nat) :
    evalLimbs w xs % 2 = xs.headD 0 % 2 :=
  evalBase_mod2 ⟨2 ^ (w - 1), pow2_split hw⟩ xs

theorem limbsVal_mod2 {w : Nat} (hw : 0 < w) (xs : List (BitVec w)) :
    limbsVal xs % 2 = (xs.headD 0).toNat % 2 := by
  rw [limbsVal_eq_evalLimbs, evalLimbs_mod2 hw]
  cases xs <;> simp

end

/-! ## 2. `Bool`-Guarded `twosComp` & Arbitrary-`n` `limbsTwosComp` -/

@[expose] public section

/-- `Bool`-guarded `W`-bit two's-complement interpretation of unsigned `Nat` (no `Prop`-`ite`). -/
def twosComp (W x : Nat) : Int :=
  let r := x % 2 ^ W
  cond (decide (r < 2 ^ (W - 1))) (r : Int) ((r : Int) - ((2 ^ W : Nat) : Int))

/-- Signed two's-complement value of an arbitrary-length `List (BitVec w)`. -/
def limbsTwosComp {w : Nat} (xs : List (BitVec w)) : Int :=
  twosComp (w * xs.length) (limbsVal xs)

end

public section

theorem twosComp_zero_width (x : Nat) : twosComp 0 x = 0 := by
  unfold twosComp
  simp [Nat.mod_one]

theorem twosComp_zero (W : Nat) : twosComp W 0 = 0 := by
  unfold twosComp
  have hpos : 0 < 2 ^ (W - 1) := Nat.two_pow_pos _
  simp [hpos]

theorem twosComp_mod_left (W x : Nat) : twosComp W (x % 2 ^ W) = twosComp W x := by
  unfold twosComp
  simp

theorem twosComp_eq_pos {W x : Nat} (h : x % 2 ^ W < 2 ^ (W - 1)) :
    twosComp W x = ((x % 2 ^ W : Nat) : Int) := by
  unfold twosComp
  simp [decide_eq_true h]

theorem twosComp_eq_neg {W x : Nat} (h : 2 ^ (W - 1) ≤ x % 2 ^ W) :
    twosComp W x = ((x % 2 ^ W : Nat) : Int) - ((2 ^ W : Nat) : Int) := by
  unfold twosComp
  simp [decide_eq_false (by omega : ¬ x % 2 ^ W < 2 ^ (W - 1))]

theorem twosComp_bounds {W : Nat} (hW : 0 < W) (x : Nat) :
    -((2 : Int) ^ (W - 1)) ≤ twosComp W x ∧ twosComp W x < (2 : Int) ^ (W - 1) := by
  unfold twosComp
  have hpow : 2 ^ W = 2 * 2 ^ (W - 1) := pow2_split hW
  have hlt : x % 2 ^ W < 2 ^ W := Nat.mod_lt x (Nat.two_pow_pos W)
  dsimp only
  rw [← natCast_pow2 (W - 1)]
  cases h : decide (x % 2 ^ W < 2 ^ (W - 1))
  · have hge : 2 ^ (W - 1) ≤ x % 2 ^ W := by simpa [decide_eq_false_iff_not] using h
    simp only [Bool.cond_false]
    omega
  · have hlt1 : x % 2 ^ W < 2 ^ (W - 1) := by simpa [decide_eq_true_eq] using h
    simp only [Bool.cond_true]
    omega

theorem twosComp_mod_eq {W : Nat} (_hW : 0 < W) (x : Nat) :
    twosComp W x % (2 : Int) ^ W = ((x % 2 ^ W : Nat) : Int) := by
  unfold twosComp
  have hlt : x % 2 ^ W < 2 ^ W := Nat.mod_lt x (Nat.two_pow_pos W)
  dsimp only
  rw [← natCast_pow2 W]
  cases h : decide (x % 2 ^ W < 2 ^ (W - 1))
  · simp only [Bool.cond_false]
    have hsub : ((x % 2 ^ W : Nat) : Int) - ((2 ^ W : Nat) : Int) =
        ((x % 2 ^ W : Nat) : Int) + (-1) * ((2 ^ W : Nat) : Int) := by omega
    rw [hsub, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
  · simp only [Bool.cond_true]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)

theorem twosComp_unique {W : Nat} (hW : 0 < W) {x : Nat} {z : Int}
    (hlo : -((2 : Int) ^ (W - 1)) ≤ z) (hhi : z < (2 : Int) ^ (W - 1))
    (hmod : z % (2 : Int) ^ W = ((x % 2 ^ W : Nat) : Int)) :
    twosComp W x = z := by
  have hb := twosComp_bounds hW x
  have hm := twosComp_mod_eq hW x
  have hpow : (2 : Int) ^ W = 2 * (2 : Int) ^ (W - 1) := int_pow2_split hW
  have hdiff : (twosComp W x - z) % (2 : Int) ^ W = 0 := by
    rw [Int.sub_emod, hm, hmod, Int.sub_self, Int.zero_emod]
  rcases Int.dvd_of_emod_eq_zero hdiff with ⟨q, hq⟩
  have hpos : (0 : Int) < (2 : Int) ^ (W - 1) := Int.pow_pos (by decide)
  have hq0 : q = 0 := by
    by_cases h1 : 1 ≤ q
    · have : (2 : Int) ^ W ≤ (2 : Int) ^ W * q := by
        calc (2 : Int) ^ W = (2 : Int) ^ W * 1 := (Int.mul_one _).symm
          _ ≤ (2 : Int) ^ W * q := Int.mul_le_mul_of_nonneg_left h1 (by omega)
      omega
    · by_cases h2 : q ≤ -1
      · have : (2 : Int) ^ W * q ≤ -((2 : Int) ^ W) := by
          calc (2 : Int) ^ W * q ≤ (2 : Int) ^ W * (-1) :=
                Int.mul_le_mul_of_nonneg_left h2 (by omega)
            _ = -((2 : Int) ^ W) := by omega
        omega
      · omega
  subst hq0
  omega

theorem twosComp_mod2 {W : Nat} (hW : 0 < W) (x : Nat) :
    twosComp W x % 2 = ((x % 2 : Nat) : Int) := by
  have h2dvd : (2 : Nat) ∣ 2 ^ W := ⟨2 ^ (W - 1), pow2_split hW⟩
  have hmod : (x % 2 ^ W) % 2 = x % 2 := Nat.mod_mod_of_dvd x h2dvd
  have h2pow : ((2 ^ W : Nat) : Int) % 2 = 0 := by
    rcases h2dvd with ⟨k, hk⟩; rw [hk]; omega
  unfold twosComp
  dsimp only
  cases h : decide (x % 2 ^ W < 2 ^ (W - 1))
  · simp only [Bool.cond_false]; omega
  · simp only [Bool.cond_true]; omega

theorem limbsTwosComp_nil {w : Nat} : limbsTwosComp ([] : List (BitVec w)) = 0 := by
  simp [limbsTwosComp, twosComp]

theorem limbsTwosComp_bounds {w : Nat} (hw : 0 < w) {xs : List (BitVec w)} (hn : 0 < xs.length) :
    -((2 : Int) ^ (w * xs.length - 1)) ≤ limbsTwosComp xs ∧
      limbsTwosComp xs < (2 : Int) ^ (w * xs.length - 1) :=
  twosComp_bounds (Nat.mul_pos hw hn) (limbsVal xs)

theorem limbsTwosComp_mod_eq {w : Nat} (hw : 0 < w) (xs : List (BitVec w)) :
    limbsTwosComp xs % (2 : Int) ^ (w * xs.length) = (limbsVal xs : Int) := by
  by_cases hn : xs.length = 0
  · obtain rfl := List.eq_nil_of_length_eq_zero hn
    simp [limbsTwosComp_nil]
  · have hwn := Nat.mul_pos hw (Nat.pos_of_ne_zero hn)
    rw [limbsTwosComp, twosComp_mod_eq hwn, Nat.mod_eq_of_lt (limbsVal_lt_pow xs)]

theorem limbsTwosComp_unique {w : Nat} (hw : 0 < w) {xs : List (BitVec w)} (hn : 0 < xs.length)
    {z : Int} (hlo : -((2 : Int) ^ (w * xs.length - 1)) ≤ z)
    (hhi : z < (2 : Int) ^ (w * xs.length - 1))
    (hmod : z % (2 : Int) ^ (w * xs.length) = (limbsVal xs : Int)) :
    limbsTwosComp xs = z := by
  apply twosComp_unique (Nat.mul_pos hw hn) hlo hhi
  rwa [Nat.mod_eq_of_lt (limbsVal_lt_pow xs)]

private theorem decide_and1_ne0_eq_mod2 {w : Nat} (hw : 0 < w) (x : BitVec w) :
    decide (x &&& 1 ≠ 0) = decide (((x.toNat % 2 : Nat) : Int) = 1) := by
  have h1 : (1 : BitVec w).toNat = 1 := by
    show (BitVec.ofNat w 1).toNat = 1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]
  have hand : (x &&& 1).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and, h1, Nat.and_one_is_mod]
  have hne : (x &&& 1 ≠ 0) ↔ x.toNat % 2 ≠ 0 := by
    constructor
    · intro h h0
      apply h
      apply BitVec.eq_of_toNat_eq
      rw [hand, h0]
      simp
    · intro h h0
      rw [h0] at hand
      exact h (by simpa using hand.symm)
  rcases Nat.mod_two_eq_zero_or_one x.toNat with h0 | h1m
  · have hfalse : ¬ (x &&& 1 ≠ 0) := fun h => (hne.1 h) h0
    rw [decide_eq_false hfalse, h0]
    decide
  · have htrue : x &&& 1 ≠ 0 := hne.2 (by omega)
    rw [decide_eq_true htrue, h1m]
    decide

theorem limbsTwosComp_mod2 {w : Nat} (hw : 0 < w) {x : BitVec w} {xs : List (BitVec w)} :
    decide (x &&& 1 ≠ 0) = decide (limbsTwosComp (x :: xs) % 2 = 1) := by
  have hwn : 0 < w * (x :: xs).length := Nat.mul_pos hw (by simp)
  unfold limbsTwosComp
  rw [twosComp_mod2 hwn, limbsVal_mod2 hw (x :: xs), List.headD_cons]
  exact decide_and1_ne0_eq_mod2 hw x

theorem limbsTwosComp_add_of_carry {w : Nat} (hw : 0 < w) {ss xs ys : List (BitVec w)} {c : Bool}
    (hn : 0 < xs.length) (hss : ss.length = xs.length) (hys : ys.length = xs.length)
    (hadd : c.toNat * 2 ^ (w * xs.length) + limbsVal ss = limbsVal xs + limbsVal ys)
    (hlo : -((2 : Int) ^ (w * xs.length - 1)) ≤ limbsTwosComp xs + limbsTwosComp ys)
    (hhi : limbsTwosComp xs + limbsTwosComp ys < (2 : Int) ^ (w * xs.length - 1)) :
    limbsTwosComp ss = limbsTwosComp xs + limbsTwosComp ys := by
  have hwn : 0 < w * xs.length := Nat.mul_pos hw hn
  unfold limbsTwosComp at hlo hhi ⊢
  rw [hss]
  apply twosComp_unique hwn hlo hhi
  have hmx := twosComp_mod_eq hwn (limbsVal xs)
  have hmy : twosComp (w * ys.length) (limbsVal ys) % (2 : Int) ^ (w * xs.length) =
      ((limbsVal ys % 2 ^ (w * xs.length) : Nat) : Int) := by
    rw [← hys]
    exact twosComp_mod_eq (hys ▸ hwn) (limbsVal ys)
  rw [Int.add_emod, hmx, hmy]
  have hmod : (limbsVal xs + limbsVal ys) % 2 ^ (w * xs.length) =
      limbsVal ss % 2 ^ (w * xs.length) := by
    rw [← hadd, Nat.mul_add_mod_self_right]
  rw [← Int.natCast_add, ← natCast_pow2, ← Int.natCast_emod, ← Nat.add_mod, hmod]

theorem limbsTwosComp_neg_of_mod_zero {w : Nat} (hw : 0 < w) {rs xs : List (BitVec w)}
    (hn : 0 < xs.length) (hrs : rs.length = xs.length)
    (hsum : (limbsVal rs + limbsVal xs) % 2 ^ (w * xs.length) = 0)
    (hnc : limbsTwosComp xs ≠ -((2 : Int) ^ (w * xs.length - 1))) :
    limbsTwosComp rs = -limbsTwosComp xs := by
  have hwn : 0 < w * xs.length := Nat.mul_pos hw hn
  have hb := limbsTwosComp_bounds hw hn (xs := xs)
  have hlt_r : limbsVal rs < 2 ^ (w * xs.length) := hrs ▸ limbsVal_lt_pow rs
  have hlt_x : limbsVal xs < 2 ^ (w * xs.length) := limbsVal_lt_pow xs
  have hmx := twosComp_mod_eq hwn (limbsVal xs)
  rw [Nat.mod_eq_of_lt hlt_x] at hmx
  unfold limbsTwosComp at hnc hb ⊢
  rw [hrs]
  apply twosComp_unique hwn (by omega) (by omega)
  rw [Nat.mod_eq_of_lt hlt_r, Int.neg_emod, hmx]
  by_cases hz : limbsVal xs = 0
  · have hr0 : limbsVal rs = 0 := by
      rw [hz, Nat.add_zero, Nat.mod_eq_of_lt hlt_r] at hsum
      exact hsum
    rw [hz, hr0, twosComp_zero]
    simp
  · have hndvd : ¬ ((2 : Int) ^ (w * xs.length) ∣ twosComp (w * xs.length) (limbsVal xs)) := by
      intro hdvd
      have h0 := Int.emod_eq_zero_of_dvd hdvd
      rw [hmx] at h0
      omega
    rw [ite_eq_right hndvd]
    have hrx : limbsVal rs + limbsVal xs = 2 ^ (w * xs.length) := by
      by_cases hlt : limbsVal rs + limbsVal xs < 2 ^ (w * xs.length)
      · rw [Nat.mod_eq_of_lt hlt] at hsum; omega
      · by_cases heq : limbsVal rs + limbsVal xs = 2 ^ (w * xs.length)
        · exact heq
        · have hsub : limbsVal rs + limbsVal xs - 2 ^ (w * xs.length) < 2 ^ (w * xs.length) := by
            omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at hsum
          omega
    rw [← natCast_pow2 (w * xs.length), Int.natAbs_natCast, ← hrx, Int.natCast_add]
    omega

end

/-! ## 3. Saturated Multi-Limb Model (`evalTwosComp`, `satAdd`, `satOpp`, `satAshr1`) -/

@[expose] public section

/-- Signed two's-complement value of `xs.length` limbs of width `w`. -/
def evalTwosComp (w : Nat) (xs : List Nat) : Int :=
  twosComp (w * xs.length) (evalLimbs w xs)

/-- Carry-propagating saturated multi-limb addition (dropping final carry, mod `2^(w*n)`). -/
def satAddCarry (w : Nat) : Nat → List Nat → List Nat → List Nat
  | _, [], _ => []
  | _, _, [] => []
  | c, a :: as, b :: bs =>
    let s := a + b + c
    (s % 2 ^ w) :: satAddCarry w (s / 2 ^ w) as bs

/-- Saturated multi-limb addition modulo `2^(w*n)` with zero carry-in. -/
def satAdd (w : Nat) (xs ys : List Nat) : List Nat :=
  satAddCarry w 0 xs ys

/-- Zero constant encoded as `n` zero limbs. -/
def satZero (n : Nat) : List Nat :=
  List.replicate n 0

/-- Constant `1` encoded as `n` little-endian limbs (`[]` when `n = 0`). -/
def satOne : Nat → List Nat
  | 0 => []
  | n + 1 => 1 :: List.replicate n 0

/-- Saturated multi-limb two's-complement negation (`(~xs) + 1 mod 2^(w*n)`). -/
def satOpp (w : Nat) (xs : List Nat) : List Nat :=
  satAdd w (satOne xs.length) (xs.map fun x => (2 ^ w - 1) - x)

/-- Arithmetic right shift by 1 on a saturated `w`-bit multi-limb two's-complement integer. -/
def satAshr1 (w : Nat) : List Nat → List Nat
  | [] => []
  | [x] =>
    let signBit := cond (x / 2 ^ (w - 1) == 0) 0 (2 ^ (w - 1))
    [x / 2 + signBit]
  | x :: y :: rest =>
    (x / 2 + (y % 2) * 2 ^ (w - 1)) :: satAshr1 w (y :: rest)

/-- Branchless `Bool`-guarded limb-list select (`ys` when `c = true`, `xs` when `c = false`). -/
def satSelect (c : Bool) (xs ys : List Nat) : List Nat :=
  cond c ys xs

/-- Parity predicate (`xs[0] % 2 == 1`) on saturated little-endian limbs. -/
def satMod2 (xs : List Nat) : Bool :=
  (xs.headD 0) % 2 == 1

end

public section

theorem limbsTwosComp_eq_evalTwosComp {w : Nat} (xs : List (BitVec w)) :
    limbsTwosComp xs = evalTwosComp w (xs.map BitVec.toNat) := by
  simp [limbsTwosComp, evalTwosComp]

theorem satAddCarry_length (w : Nat) : ∀ (c : Nat) (xs ys : List Nat),
    xs.length = ys.length → (satAddCarry w c xs ys).length = xs.length
  | _, [], [], _ => rfl
  | c, _ :: as, _ :: bs, h => by
    simp only [satAddCarry, List.length_cons] at h ⊢
    exact congrArg Nat.succ (satAddCarry_length w _ as bs (by omega))

theorem satAdd_length (w : Nat) {xs ys : List Nat} (h : xs.length = ys.length) :
    (satAdd w xs ys).length = xs.length :=
  satAddCarry_length w 0 xs ys h

theorem satAddCarry_bounds (w : Nat) : ∀ (c : Nat) (xs ys : List Nat) (z : Nat),
    z ∈ satAddCarry w c xs ys → z < 2 ^ w
  | _, [], _, _, hz => by simp [satAddCarry] at hz
  | _, _ :: _, [], _, hz => by simp [satAddCarry] at hz
  | c, a :: as, b :: bs, z, hz => by
    simp only [satAddCarry, List.mem_cons] at hz
    rcases hz with rfl | hrest
    · exact Nat.mod_lt _ (Nat.two_pow_pos w)
    · exact satAddCarry_bounds w _ as bs z hrest

private theorem mod_mul_step (r q B M : Nat) (hr : r < B) :
    (r + B * q) % (B * M) = r + B * (q % M) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hq := Nat.div_add_mod q M
    have h1 : r + B * q = (r + B * (q % M)) + (B * M) * (q / M) := by
      have : B * q = B * (M * (q / M)) + B * (q % M) := by
        rw [← Nat.mul_add, hq]
      rw [this]
      ac_rfl
    rw [h1, Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    have hlt : q % M + 1 ≤ M := Nat.mod_lt q hM
    have hmul : B * (q % M) + B ≤ B * M := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hlt
    omega

private theorem evalLimbs_satAddCarry (w : Nat) : ∀ (c : Nat) (xs ys : List Nat),
    xs.length = ys.length →
    evalLimbs w (satAddCarry w c xs ys) % 2 ^ (w * xs.length) =
      (evalLimbs w xs + evalLimbs w ys + c) % 2 ^ (w * xs.length)
  | c, [], [], _ => by simp [satAddCarry, evalLimbs, Nat.mod_one]
  | c, a :: as, b :: bs, h => by
    have hlen : as.length = bs.length := by simp at h; exact h
    have ih := evalLimbs_satAddCarry w ((a + b + c) / 2 ^ w) as bs hlen
    simp only [satAddCarry, evalLimbs_cons, List.length_cons, Nat.mul_succ, Nat.pow_add,
      Nat.mul_comm (2 ^ (w * as.length))]
    have h2w : 0 < 2 ^ w := Nat.two_pow_pos w
    have hdm := Nat.div_add_mod (a + b + c) (2 ^ w)
    rw [mod_mul_step _ _ _ _ (Nat.mod_lt _ h2w), ih]
    have hlhs : a + 2 ^ w * evalLimbs w as + (b + 2 ^ w * evalLimbs w bs) + c =
        (a + b + c) % 2 ^ w + 2 ^ w * (evalLimbs w as + evalLimbs w bs + (a + b + c) / 2 ^ w) := by
      rw [Nat.mul_add, Nat.mul_add]
      omega
    rw [hlhs, mod_mul_step _ _ _ _ (Nat.mod_lt _ h2w)]

theorem evalLimbs_satAdd (w : Nat) {xs ys : List Nat} (h : xs.length = ys.length) :
    evalLimbs w (satAdd w xs ys) =
      (evalLimbs w xs + evalLimbs w ys) % 2 ^ (w * xs.length) := by
  unfold satAdd
  have hlen := satAddCarry_length w 0 xs ys h
  have hlt := evalLimbs_lt (w := w) (satAddCarry w 0 xs ys) (satAddCarry_bounds w 0 xs ys)
  rw [hlen] at hlt
  have heq := evalLimbs_satAddCarry w 0 xs ys h
  rwa [Nat.mod_eq_of_lt hlt, Nat.add_zero] at heq

theorem evalTwosComp_satAdd {w : Nat} (hw : 0 < w) {xs ys : List Nat}
    (hn : 0 < xs.length) (hlen : xs.length = ys.length)
    (hlo : -((2 : Int) ^ (w * xs.length - 1)) ≤ evalTwosComp w xs + evalTwosComp w ys)
    (hhi : evalTwosComp w xs + evalTwosComp w ys < (2 : Int) ^ (w * xs.length - 1)) :
    evalTwosComp w (satAdd w xs ys) = evalTwosComp w xs + evalTwosComp w ys := by
  have hlen' : (satAdd w xs ys).length = xs.length := satAdd_length w hlen
  have hwn : 0 < w * xs.length := Nat.mul_pos hw hn
  unfold evalTwosComp at hlo hhi ⊢
  rw [hlen', evalLimbs_satAdd w hlen]
  apply twosComp_unique hwn hlo hhi
  rw [Int.add_emod, twosComp_mod_eq hwn, ← hlen, twosComp_mod_eq hwn, hlen, Nat.mod_mod]
  rw [← Int.natCast_add, ← natCast_pow2, ← Int.natCast_emod, ← Nat.add_mod]

private theorem satOne_length : ∀ n, 0 < n → (satOne n).length = n
  | 0, h => by omega
  | n + 1, _ => by simp [satOne]

private theorem evalLimbs_satOne (w : Nat) : ∀ n, 0 < n → evalLimbs w (satOne n) = 1
  | 0, h => by omega
  | n + 1, _ => by simp [satOne, evalLimbs_cons, evalLimbs_replicate_zero]

private theorem evalLimbs_compl (w : Nat) : ∀ (xs : List Nat),
    (∀ x ∈ xs, x < 2 ^ w) →
    evalLimbs w xs + evalLimbs w (xs.map fun x => (2 ^ w - 1) - x) = 2 ^ (w * xs.length) - 1
  | [], _ => by simp
  | x :: xs, h => by
    have hx : x < 2 ^ w := h x List.mem_cons_self
    have ih := evalLimbs_compl w xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, evalLimbs_cons, List.length_cons, Nat.mul_succ, Nat.pow_add,
      Nat.mul_comm (2 ^ (w * xs.length))]
    have h1 : 1 ≤ 2 ^ w := Nat.two_pow_pos w
    have h2 : 1 ≤ 2 ^ (w * xs.length) := Nat.two_pow_pos _
    have hmul : 2 ^ w * (evalLimbs w xs + evalLimbs w (xs.map fun x => 2 ^ w - 1 - x)) =
        2 ^ w * (2 ^ (w * xs.length) - 1) := congrArg (2 ^ w * ·) ih
    rw [Nat.mul_add, Nat.mul_sub_left_distrib, Nat.mul_one] at hmul
    have hle : 2 ^ w ≤ 2 ^ w * 2 ^ (w * xs.length) := Nat.le_mul_of_pos_right _ h2
    omega

theorem satOpp_length (w : Nat) {xs : List Nat} (hn : 0 < xs.length) :
    (satOpp w xs).length = xs.length := by
  unfold satOpp
  rw [satAdd_length w (by rw [satOne_length _ hn, List.length_map]), satOne_length _ hn]

theorem evalTwosComp_satOpp {w : Nat} (hw : 0 < w) {xs : List Nat}
    (hn : 0 < xs.length) (hxb : ∀ x ∈ xs, x < 2 ^ w)
    (hnc : evalTwosComp w xs ≠ -((2 : Int) ^ (w * xs.length - 1))) :
    evalTwosComp w (satOpp w xs) = -evalTwosComp w xs := by
  have hwn : 0 < w * xs.length := Nat.mul_pos hw hn
  have h1len := satOne_length xs.length hn
  have hmlen : (xs.map fun x => (2 ^ w - 1) - x).length = xs.length := List.length_map _
  have hlen := satOpp_length w hn
  have heval : evalLimbs w (satOpp w xs) =
      (2 ^ (w * xs.length) - evalLimbs w xs) % 2 ^ (w * xs.length) := by
    unfold satOpp
    rw [evalLimbs_satAdd w (by rw [h1len, hmlen]), h1len, evalLimbs_satOne w _ hn]
    have hc := evalLimbs_compl w xs hxb
    have hlt := evalLimbs_lt xs hxb
    have h1 : 1 ≤ 2 ^ (w * xs.length) := Nat.two_pow_pos _
    congr 1
    omega
  have hb := twosComp_bounds hwn (evalLimbs w xs)
  unfold evalTwosComp at hnc hb ⊢
  rw [hlen, heval]
  apply twosComp_unique hwn (by omega) (by omega)
  have hlt := evalLimbs_lt xs hxb
  rw [Nat.mod_mod]
  have hm := twosComp_mod_eq hwn (evalLimbs w xs)
  rw [Nat.mod_eq_of_lt hlt] at hm
  by_cases hz : evalLimbs w xs = 0
  · rw [hz, twosComp_zero]
    simp
  · have hsublt : 2 ^ (w * xs.length) - evalLimbs w xs < 2 ^ (w * xs.length) := by omega
    rw [Nat.mod_eq_of_lt hsublt, Int.neg_emod, hm]
    have hndvd : ¬ ((2 : Int) ^ (w * xs.length) ∣ twosComp (w * xs.length) (evalLimbs w xs)) := by
      intro hdvd
      have h0 := Int.emod_eq_zero_of_dvd hdvd
      rw [hm] at h0
      omega
    rw [ite_eq_right hndvd, ← natCast_pow2, Int.natAbs_natCast]
    omega

theorem satAshr1_length (w : Nat) : ∀ (xs : List Nat), (satAshr1 w xs).length = xs.length
  | [] => rfl
  | [_] => rfl
  | _ :: y :: rest => congrArg Nat.succ (satAshr1_length w (y :: rest))

private theorem evalLimbs_satAshr1 (w : Nat) (hw : 0 < w) : ∀ (xs : List Nat),
    xs ≠ [] → (∀ x ∈ xs, x < 2 ^ w) →
    evalLimbs w (satAshr1 w xs) =
      evalLimbs w xs / 2 +
        cond (decide (evalLimbs w xs < 2 ^ (w * xs.length - 1))) 0 (2 ^ (w * xs.length - 1))
  | [], hne, _ => absurd rfl hne
  | [x], _, hxb => by
    have hx : x < 2 ^ w := hxb x List.mem_cons_self
    simp only [satAshr1, evalLimbs_cons, evalLimbs_nil, List.length_singleton, Nat.mul_one,
      Nat.mul_zero, Nat.add_zero]
    have hpow := pow2_split hw
    have h2p : 0 < 2 ^ (w - 1) := Nat.two_pow_pos _
    by_cases hlt : x < 2 ^ (w - 1)
    · have hd0 : x / 2 ^ (w - 1) = 0 := Nat.div_eq_of_lt hlt
      simp [hd0, decide_eq_true hlt]
    · have hd1 : x / 2 ^ (w - 1) ≠ 0 := by
        intro h0
        have := (Nat.div_eq_zero_iff_lt h2p).1 h0
        omega
      simp [hd1, decide_eq_false hlt]
  | x :: y :: rest, _, hxb => by
    have hx : x < 2 ^ w := hxb x List.mem_cons_self
    have hyr : ∀ z ∈ y :: rest, z < 2 ^ w := fun z hz => hxb z (List.mem_cons_of_mem _ hz)
    have ih := evalLimbs_satAshr1 w hw (y :: rest) (by simp) hyr
    show x / 2 + (y % 2) * 2 ^ (w - 1) + 2 ^ w * evalLimbs w (satAshr1 w (y :: rest)) =
      (x + 2 ^ w * evalLimbs w (y :: rest)) / 2 +
        cond (decide (x + 2 ^ w * evalLimbs w (y :: rest) < 2 ^ (w * (x :: y :: rest).length - 1)))
          0 (2 ^ (w * (x :: y :: rest).length - 1))
    rw [ih]
    have hpow := pow2_split hw
    have hlen_pos : 1 ≤ w * (y :: rest).length := Nat.mul_pos hw (by simp)
    have hpow_hi : 2 ^ (w * (x :: y :: rest).length - 1) =
        2 ^ w * 2 ^ (w * (y :: rest).length - 1) := by
      rw [← Nat.pow_add]
      congr 1
      simp only [List.length_cons, Nat.mul_succ]
      omega
    have hcmp : (x + 2 ^ w * evalLimbs w (y :: rest) < 2 ^ (w * (x :: y :: rest).length - 1)) ↔
        (evalLimbs w (y :: rest) < 2 ^ (w * (y :: rest).length - 1)) := by
      rw [hpow_hi]
      constructor
      · intro h
        by_cases hge : 2 ^ (w * (y :: rest).length - 1) ≤ evalLimbs w (y :: rest)
        · have := Nat.mul_le_mul_left (2 ^ w) hge; omega
        · omega
      · intro h
        have h1 : evalLimbs w (y :: rest) + 1 ≤ 2 ^ (w * (y :: rest).length - 1) := by omega
        have h2 : 2 ^ w * evalLimbs w (y :: rest) + 2 ^ w ≤
            2 ^ w * 2 ^ (w * (y :: rest).length - 1) := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h1
        omega
    have hmod_y : evalLimbs w (y :: rest) % 2 = y % 2 := evalLimbs_mod2 hw (y :: rest)
    have hdiv_step : (x + 2 ^ w * evalLimbs w (y :: rest)) / 2 =
        x / 2 + (y % 2) * 2 ^ (w - 1) + 2 ^ w * (evalLimbs w (y :: rest) / 2) := by
      have hdm := Nat.div_add_mod (evalLimbs w (y :: rest)) 2
      rw [hmod_y] at hdm
      have h2e : 2 ^ w * evalLimbs w (y :: rest) =
          2 * (2 ^ w * (evalLimbs w (y :: rest) / 2) + (y % 2) * 2 ^ (w - 1)) := by
        calc 2 ^ w * evalLimbs w (y :: rest)
            = 2 ^ w * (2 * (evalLimbs w (y :: rest) / 2) + y % 2) := by rw [hdm]
          _ = 2 ^ w * (2 * (evalLimbs w (y :: rest) / 2)) + 2 ^ w * (y % 2) := Nat.mul_add _ _ _
          _ = 2 * (2 ^ w * (evalLimbs w (y :: rest) / 2)) + 2 * (2 ^ (w - 1) * (y % 2)) := by
              rw [hpow]; ac_rfl
          _ = 2 * (2 ^ w * (evalLimbs w (y :: rest) / 2) + (y % 2) * 2 ^ (w - 1)) := by
              rw [Nat.mul_add, Nat.mul_comm (y % 2)]
      rw [h2e, Nat.add_mul_div_left _ _ (by decide)]
      omega
    by_cases hlt : evalLimbs w (y :: rest) < 2 ^ (w * (y :: rest).length - 1)
    · have hlt2 : x + 2 ^ w * evalLimbs w (y :: rest) < 2 ^ (w * (x :: y :: rest).length - 1) :=
        hcmp.2 hlt
      rw [decide_eq_true hlt, decide_eq_true hlt2, Bool.cond_true, Bool.cond_true,
        Nat.add_zero, Nat.add_zero, hdiv_step]
    · have hlt2 : ¬ (x + 2 ^ w * evalLimbs w (y :: rest) <
          2 ^ (w * (x :: y :: rest).length - 1)) := fun h => hlt (hcmp.1 h)
      rw [decide_eq_false hlt, decide_eq_false hlt2, Bool.cond_false, Bool.cond_false,
        hdiv_step, Nat.mul_add, ← hpow_hi]
      omega

private theorem int_sub_two_pow_ediv2 {w : Nat} (hw : 0 < w) (n : Nat) :
    ((n : Int) - ((2 ^ w : Nat) : Int)) / 2 =
      ((n / 2 : Nat) : Int) - ((2 ^ (w - 1) : Nat) : Int) := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := pow2_split hw
  have h2 : ((2 ^ w : Nat) : Int) = 2 * ((2 ^ (w - 1) : Nat) : Int) := by
    rw [hpow, Int.natCast_mul]; rfl
  rw [h2, show (n : Int) - 2 * ((2 ^ (w - 1) : Nat) : Int) =
      (n : Int) + (-((2 ^ (w - 1) : Nat) : Int)) * 2 by omega,
    Int.add_mul_ediv_right _ _ (by decide),
    show (2 : Int) = ((2 : Nat) : Int) from rfl, ← Int.natCast_ediv]
  omega

theorem evalTwosComp_satAshr1 {w : Nat} (hw : 0 < w) {xs : List Nat}
    (hn : 0 < xs.length) (hxb : ∀ x ∈ xs, x < 2 ^ w) :
    evalTwosComp w (satAshr1 w xs) = evalTwosComp w xs / 2 := by
  have hne : xs ≠ [] := List.ne_nil_of_length_pos hn
  have hwn : 0 < w * xs.length := Nat.mul_pos hw hn
  unfold evalTwosComp
  rw [satAshr1_length, evalLimbs_satAshr1 w hw xs hne hxb]
  have hlt := evalLimbs_lt xs hxb
  have hpow : 2 ^ (w * xs.length) = 2 * 2 ^ (w * xs.length - 1) := pow2_split hwn
  cases hsign : decide (evalLimbs w xs < 2 ^ (w * xs.length - 1))
  · have hge_x : 2 ^ (w * xs.length - 1) ≤ evalLimbs w xs := by
      simpa [decide_eq_false_iff_not] using hsign
    simp only [Bool.cond_false]
    have hge : 2 ^ (w * xs.length - 1) ≤ evalLimbs w xs / 2 + 2 ^ (w * xs.length - 1) := by omega
    have hlt2 : evalLimbs w xs / 2 + 2 ^ (w * xs.length - 1) < 2 ^ (w * xs.length) := by omega
    rw [twosComp_eq_neg (by rw [Nat.mod_eq_of_lt hlt2]; exact hge),
      twosComp_eq_neg (by rw [Nat.mod_eq_of_lt hlt]; exact hge_x),
      Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt, int_sub_two_pow_ediv2 hwn]
    omega
  · have hlt_x : evalLimbs w xs < 2 ^ (w * xs.length - 1) := by
      simpa [decide_eq_true_eq] using hsign
    simp only [Bool.cond_true, Nat.add_zero]
    have hlt2 : evalLimbs w xs / 2 < 2 ^ (w * xs.length - 1) := by omega
    rw [twosComp_eq_pos (by rw [Nat.mod_eq_of_lt (by omega)]; exact hlt2),
      twosComp_eq_pos (by rw [Nat.mod_eq_of_lt hlt]; exact hlt_x),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt]
    exact (Int.natCast_ediv (evalLimbs w xs) 2).symm

theorem evalTwosComp_satSelect (w : Nat) (c : Bool) (xs ys : List Nat) :
    evalTwosComp w (satSelect c xs ys) =
      cond c (evalTwosComp w ys) (evalTwosComp w xs) := by
  cases c <;> rfl

theorem evalTwosComp_satMod2 {w : Nat} (hw : 0 < w) {xs : List Nat} (hn : 0 < xs.length) :
    satMod2 xs = decide (evalTwosComp w xs % 2 = 1) := by
  unfold satMod2 evalTwosComp
  rw [twosComp_mod2 (Nat.mul_pos hw hn), evalLimbs_mod2 hw xs]
  rcases Nat.mod_two_eq_zero_or_one (xs.headD 0) with h0 | h1
  · rw [h0]; decide
  · rw [h1]; decide

theorem evalTwosComp_satZero (w n : Nat) :
    evalTwosComp w (satZero n) = 0 := by
  unfold evalTwosComp satZero
  rw [evalLimbs_replicate_zero, twosComp_zero]

end

/-! ## 4. Scalar Signed `BitVec w` Lemmas & Multi-Limb `limbsAshr1` -/

public section

theorem bv_toInt_eq_twosComp {w : Nat} (x : BitVec w) :
    x.toInt = twosComp w x.toNat := by
  by_cases hw : w = 0
  · subst hw
    have hx : x = 0#0 := Subsingleton.elim x 0#0
    subst hx
    simp [twosComp_zero_width]
  · unfold twosComp
    dsimp only
    rw [Nat.mod_eq_of_lt x.isLt, BitVec.toInt_eq_msb_cond, BitVec.msb_eq_toNat]
    by_cases hlt : x.toNat < 2 ^ (w - 1)
    · have hge : ¬ (2 ^ (w - 1) ≤ x.toNat) := by omega
      simp [hlt, hge]
    · have hge : 2 ^ (w - 1) ≤ x.toNat := by omega
      simp [hlt, hge]

theorem bv_slt_zero_iff {w : Nat} (d : BitVec w) :
    BitVec.slt 0 d = decide (0 < d.toInt) := by
  rw [BitVec.slt_eq_decide]
  have h0 : (0 : BitVec w).toInt = 0 := by simp
  rw [h0]

theorem bv_and1_ne0_eq_decide {w : Nat} (hw : 0 < w) (x : BitVec w) :
    decide (x &&& 1 ≠ 0) = decide (x.toInt % 2 = 1) := by
  rw [bv_toInt_eq_twosComp, twosComp_mod2 hw]
  exact decide_and1_ne0_eq_mod2 hw x

theorem bv_and1_bne0_eq_decide {w : Nat} (hw : 0 < w) (x : BitVec w) :
    (x &&& 1 != 0) = decide (x.toInt % 2 = 1) := by
  rw [← bv_and1_ne0_eq_decide hw x]
  cases hb : (x &&& 1 != 0)
  · have heq : x &&& 1 = 0 := bne_eq_false_iff_eq.mp hb
    exact (decide_eq_false (fun h => h heq)).symm
  · have htrue : x &&& 1 ≠ 0 := bne_iff_ne.1 hb
    exact (decide_eq_true htrue).symm

theorem bv_toInt_add_of_bounds {w : Nat} {x y : BitVec w}
    (hlo : -((2 : Int) ^ (w - 1)) ≤ x.toInt + y.toInt)
    (hhi : x.toInt + y.toInt < (2 : Int) ^ (w - 1)) :
    (x + y).toInt = x.toInt + y.toInt := by
  by_cases hw : w = 0
  · subst hw
    have hx : x = 0#0 := Subsingleton.elim x 0#0
    have hy : y = 0#0 := Subsingleton.elim y 0#0
    subst hx hy
    rfl
  · have hwpos : 0 < w := Nat.pos_of_ne_zero hw
    have hpow : ((2 ^ w : Nat) : Int) = 2 * (2 : Int) ^ (w - 1) := by
      rw [pow2_split hwpos, Int.natCast_mul, natCast_pow2]; rfl
    rw [BitVec.toInt_add]
    exact Int.bmod_eq_of_le (by omega) (by omega)

theorem bv_toInt_neg_of_ne_intMin {w : Nat} {x : BitVec w}
    (hnc : x.toInt ≠ -((2 : Int) ^ (w - 1))) :
    (-x).toInt = -x.toInt := by
  by_cases hw : w = 0
  · subst hw
    have hx : x = 0#0 := Subsingleton.elim x 0#0
    subst hx
    rfl
  · have hwpos : 0 < w := Nat.pos_of_ne_zero hw
    have hpow : ((2 ^ w : Nat) : Int) = 2 * (2 : Int) ^ (w - 1) := by
      rw [pow2_split hwpos, Int.natCast_mul, natCast_pow2]; rfl
    rw [BitVec.toInt_neg]
    have hlo : -((2 : Int) ^ (w - 1)) ≤ x.toInt := by simpa using x.le_toInt
    have hhi : x.toInt < (2 : Int) ^ (w - 1) := by simpa using x.toInt_lt
    exact Int.bmod_eq_of_le (by omega) (by omega)

theorem bv_toInt_sshiftRight_one {w : Nat} (x : BitVec w) :
    (x.sshiftRight 1).toInt = x.toInt / 2 := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  simp

theorem bv_fshr1_toNat {w : Nat} (hw : 0 < w) (hi lo : BitVec w) :
    (((hi ++ lo) >>> 1).extractLsb' 0 w).toNat = lo.toNat / 2 + (hi.toNat % 2) * 2 ^ (w - 1) := by
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight, BitVec.toNat_append]
  simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.pow_zero, Nat.div_one, Nat.shiftLeft_eq]
  have hlo : lo.toNat < 2 ^ w := lo.isLt
  have h1 : hi.toNat * 2 ^ w ||| lo.toNat = hi.toNat * 2 ^ w + lo.toNat := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.shiftLeft_eq]
    by_cases hiw : i < w
    · have hnot : ¬ (w ≤ i) := by omega
      simp only [hnot, decide_false, Bool.false_and, Bool.false_or]
      have hmod : (hi.toNat * 2 ^ w + lo.toNat) % 2 ^ w = lo.toNat := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlo]
      have htb1 : (hi.toNat * 2 ^ w + lo.toNat).testBit i =
          ((hi.toNat * 2 ^ w + lo.toNat) % 2 ^ w).testBit i := by
        rw [Nat.testBit_mod_two_pow]; simp [hiw]
      rw [htb1, hmod]
    · have hge : w ≤ i := by omega
      have hlo0 : lo.toNat.testBit i = false := Nat.testBit_lt_two_pow (by
        calc lo.toNat < 2 ^ w := hlo
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge)
      simp only [hge, decide_true, Bool.true_and, hlo0, Bool.or_false]
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hpi : 2 ^ i = 2 ^ w * 2 ^ (i - w) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hpi, ← Nat.div_div_eq_div_mul, Nat.mul_comm hi.toNat (2 ^ w),
        Nat.mul_add_div (Nat.two_pow_pos w), Nat.div_eq_of_lt hlo, Nat.add_zero]
  rw [h1]
  have hpow := pow2_split hw
  have hdiv : (hi.toNat * 2 ^ w + lo.toNat) / 2 =
      hi.toNat * 2 ^ (w - 1) + lo.toNat / 2 := by
    have : hi.toNat * 2 ^ w = 2 * (hi.toNat * 2 ^ (w - 1)) := by
      rw [hpow]; ac_rfl
    rw [this, Nat.mul_add_div (by decide)]
  rw [hdiv]
  have hdm := Nat.div_add_mod hi.toNat 2
  have h2 : hi.toNat * 2 ^ (w - 1) + lo.toNat / 2 =
      (lo.toNat / 2 + (hi.toNat % 2) * 2 ^ (w - 1)) + 2 ^ w * (hi.toNat / 2) := by
    calc hi.toNat * 2 ^ (w - 1) + lo.toNat / 2
        = (2 * (hi.toNat / 2) + hi.toNat % 2) * 2 ^ (w - 1) + lo.toNat / 2 := by rw [hdm]
      _ = 2 * (hi.toNat / 2) * 2 ^ (w - 1) + (hi.toNat % 2) * 2 ^ (w - 1) + lo.toNat / 2 := by
          rw [Nat.add_mul]
      _ = (lo.toNat / 2 + (hi.toNat % 2) * 2 ^ (w - 1)) +
            2 * 2 ^ (w - 1) * (hi.toNat / 2) := by ac_rfl
      _ = (lo.toNat / 2 + (hi.toNat % 2) * 2 ^ (w - 1)) + 2 ^ w * (hi.toNat / 2) := by
          rw [← hpow]
  rw [h2, Nat.add_mul_mod_self_left]
  have hmod2 : hi.toNat % 2 ≤ 1 := by omega
  have hlo_div : lo.toNat / 2 < 2 ^ (w - 1) := by omega
  have hhi_mul : (hi.toNat % 2) * 2 ^ (w - 1) ≤ 2 ^ (w - 1) := by
    rcases Nat.mod_two_eq_zero_or_one hi.toNat with hm | hm <;> simp [hm]
  exact Nat.mod_eq_of_lt (by omega)

theorem bv_sshiftRight1_toNat {w : Nat} (hw : 0 < w) (x : BitVec w) :
    (x.sshiftRight 1).toNat =
      x.toNat / 2 + cond (decide (x.toNat < 2 ^ (w - 1))) 0 (2 ^ (w - 1)) := by
  have h1 := bv_toInt_sshiftRight_one x
  rw [bv_toInt_eq_twosComp, bv_toInt_eq_twosComp] at h1
  unfold twosComp at h1
  dsimp only at h1
  rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt (x.sshiftRight 1).isLt] at h1
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := pow2_split hw
  have hpow_int : ((2 ^ w : Nat) : Int) = 2 * ((2 ^ (w - 1) : Nat) : Int) := by
    rw [hpow, Int.natCast_mul]; rfl
  have hxlt := x.isLt
  have hrlt := (x.sshiftRight 1).isLt
  cases hs : decide (x.toNat < 2 ^ (w - 1))
  · have hge_x : 2 ^ (w - 1) ≤ x.toNat := by simpa [decide_eq_false_iff_not] using hs
    rw [hs, Bool.cond_false] at h1
    simp only [Bool.cond_false]
    rw [int_sub_two_pow_ediv2 hw] at h1
    cases hr : decide ((x.sshiftRight 1).toNat < 2 ^ (w - 1))
    · have hge_r : 2 ^ (w - 1) ≤ (x.sshiftRight 1).toNat := by
        simpa [decide_eq_false_iff_not] using hr
      rw [hr, Bool.cond_false] at h1
      omega
    · have hlt_r : (x.sshiftRight 1).toNat < 2 ^ (w - 1) := by
        simpa [decide_eq_true_eq] using hr
      rw [hr, Bool.cond_true] at h1
      omega
  · have hlt_x : x.toNat < 2 ^ (w - 1) := by simpa [decide_eq_true_eq] using hs
    rw [hs, Bool.cond_true] at h1
    simp only [Bool.cond_true, Nat.add_zero]
    rw [show (2 : Int) = ((2 : Nat) : Int) from rfl, ← Int.natCast_ediv] at h1
    cases hr : decide ((x.sshiftRight 1).toNat < 2 ^ (w - 1))
    · have hge_r : 2 ^ (w - 1) ≤ (x.sshiftRight 1).toNat := by
        simpa [decide_eq_false_iff_not] using hr
      rw [hr, Bool.cond_false] at h1
      omega
    · have hlt_r : (x.sshiftRight 1).toNat < 2 ^ (w - 1) := by
        simpa [decide_eq_true_eq] using hr
      rw [hr, Bool.cond_true] at h1
      omega

theorem limbsAshr1_length {w : Nat} :
    ∀ (xs : List (BitVec w)), (limbsAshr1 xs).length = xs.length
  | [] => rfl
  | [_] => rfl
  | _ :: y :: rest => congrArg Nat.succ (limbsAshr1_length (y :: rest))

private theorem limbsVal_limbsAshr1 {w : Nat} (hw : 0 < w) :
    ∀ (xs : List (BitVec w)),
      limbsVal (limbsAshr1 xs) = evalLimbs w (satAshr1 w (xs.map BitVec.toNat))
  | [] => rfl
  | [x] => by
    simp only [limbsAshr1, limbsVal_cons, limbsVal_nil, List.map_cons, List.map_nil, satAshr1,
      evalLimbs_cons, evalLimbs_nil, bv_sshiftRight1_toNat hw]
    have hx := x.isLt
    have hpow := pow2_split hw
    have h2p : 0 < 2 ^ (w - 1) := Nat.two_pow_pos _
    by_cases hlt : x.toNat < 2 ^ (w - 1)
    · have hd0 : x.toNat / 2 ^ (w - 1) = 0 := Nat.div_eq_of_lt hlt
      simp [hlt, hd0]
    · have hd1 : x.toNat / 2 ^ (w - 1) ≠ 0 := by
        intro h0
        have := (Nat.div_eq_zero_iff_lt h2p).1 h0
        omega
      simp [hlt, hd1]
  | x :: y :: rest => by
    have ih := limbsVal_limbsAshr1 hw (y :: rest)
    simp only [limbsAshr1, limbsVal_cons, List.map_cons, satAshr1, evalLimbs_cons,
      bv_fshr1_toNat hw] at ih ⊢
    rw [ih]

theorem limbsTwosComp_of_satAshr1 {w : Nat} (hw : 0 < w) {rs xs : List (BitVec w)}
    (hn : 0 < xs.length) (hrs : rs.length = xs.length)
    (hval : limbsVal rs = evalLimbs w (satAshr1 w (xs.map BitVec.toNat))) :
    limbsTwosComp rs = limbsTwosComp xs / 2 := by
  have hsat := evalTwosComp_satAshr1 hw (xs := xs.map BitVec.toNat) (by simpa using hn)
    (fun z hz => by
      rcases List.mem_map.mp hz with ⟨v, _, rfl⟩
      exact v.isLt)
  unfold limbsTwosComp
  rw [hrs, hval]
  unfold evalTwosComp at hsat
  rw [satAshr1_length, List.length_map] at hsat
  rw [hsat, ← limbsVal_eq_evalLimbs]

theorem limbsTwosComp_ashr1 {w : Nat} (hw : 0 < w) {xs : List (BitVec w)} (hn : 0 < xs.length) :
    limbsTwosComp (limbsAshr1 xs) = limbsTwosComp xs / 2 :=
  limbsTwosComp_of_satAshr1 hw hn (limbsAshr1_length xs) (limbsVal_limbsAshr1 hw xs)

end

end LeanQbe.T
