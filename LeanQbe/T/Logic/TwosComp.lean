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
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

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
  | x :: rest =>
    List.casesOn rest [x.sshiftRight 1] fun y _ =>
      (((y ++ x) >>> 1).extractLsb' 0 w) :: limbsAshr1 rest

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
theorem pow_mul_eq_pow_pow (w n : Nat) : 2 ^ (w * n) = (2 ^ w) ^ n := Nat.pow_mul 2 w n
theorem pow_mul_eq_powBase (w n : Nat) : 2 ^ (w * n) = powBase w n := Nat.pow_mul 2 w n

theorem pow2_split {w : Nat} (hw : 0 < w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  calc (2 : Nat) ^ w = 2 ^ ((w - 1) + 1) := congrArg (2 ^ ·) (Nat.sub_add_cancel hw).symm
    _ = 2 * 2 ^ (w - 1) := by rw [Nat.pow_succ, Nat.mul_comm]

theorem int_pow2_split {w : Nat} (hw : 0 < w) : (2 : Int) ^ w = 2 * (2 : Int) ^ (w - 1) := by
  calc (2 : Int) ^ w
      = (2 : Int) ^ ((w - 1) + 1) := congrArg ((2 : Int) ^ ·) (Nat.sub_add_cancel hw).symm
    _ = 2 * (2 : Int) ^ (w - 1) := by rw [Int.pow_succ, Int.mul_comm]

theorem natCast_pow2 (n : Nat) : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]; rfl

theorem evalBase_append (B : Nat) (xs ys : List Nat) :
    evalBase B (xs ++ ys) = evalBase B xs + B ^ xs.length * evalBase B ys := by
  induction xs with
  | nil =>
    rw [List.nil_append, evalBase_nil, List.length_nil, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
  | cons x xs ih =>
    rw [List.cons_append, evalBase_cons, evalBase_cons, List.length_cons, ih, Nat.pow_succ,
      Nat.mul_add, Nat.mul_comm (B ^ xs.length) B, ← Nat.mul_assoc]
    ac_rfl

theorem evalLimbs_append (w : Nat) (xs ys : List Nat) :
    evalLimbs w (xs ++ ys) = evalLimbs w xs + 2 ^ (w * xs.length) * evalLimbs w ys := by
  unfold evalLimbs; rw [evalBase_append, pow_mul_eq_pow_pow]

theorem evalBase_replicate_zero (B n : Nat) : evalBase B (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, evalBase_cons, ih, Nat.mul_zero, Nat.add_zero]

theorem evalLimbs_replicate_zero (w n : Nat) : evalLimbs w (List.replicate n 0) = 0 :=
  evalBase_replicate_zero (2 ^ w) n

private theorem nat_add_mul_lt_mul {x B q M : Nat} (hx : x < B) (hq : q < M) :
    x + B * q < B * M := by
  have h1 : x + B * q < B + B * q := Nat.add_lt_add_right hx _
  have h2 : B + B * q ≤ B * M := by
    rw [Nat.add_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left B hq
  exact Nat.lt_of_lt_of_le h1 h2

theorem horner_lt_base_pow {B : Nat} (xs : List Nat) (h : ∀ x ∈ xs, x < B) :
    evalBase B xs < B ^ xs.length := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hih := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [evalBase_cons, List.length_cons, Nat.pow_succ, Nat.mul_comm (B ^ xs.length) B]
    exact nat_add_mul_lt_mul hx hih

theorem evalLimbs_lt {w : Nat} (xs : List Nat) (h : ∀ x ∈ xs, x < 2 ^ w) :
    evalLimbs w xs < 2 ^ (w * xs.length) := pow_mul_eq_pow_pow w xs.length ▸ horner_lt_base_pow xs h
theorem evalLimbs_lt_powBase {w : Nat} (xs : List Nat) (h : ∀ x ∈ xs, x < 2 ^ w) :
    evalLimbs w xs < powBase w xs.length := horner_lt_base_pow xs h
@[simp] theorem limbsVal_eq_evalLimbs {w : Nat} (xs : List (BitVec w)) :
    limbsVal xs = evalLimbs w (xs.map BitVec.toNat) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [limbsVal_cons, List.map_cons, evalLimbs_cons, ih]
theorem evalLimbs_ofNat_lt {w : Nat} (xs : List Nat) (h : ∀ x ∈ xs, x < 2 ^ w) :
    limbsVal (xs.map (BitVec.ofNat w)) = evalLimbs w xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, limbsVal_cons, evalLimbs_cons, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (h x List.mem_cons_self), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
theorem evalBase_mod2 {B : Nat} (hB : 2 ∣ B) (xs : List Nat) :
    evalBase B xs % 2 = xs.headD 0 % 2 := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rcases hB with ⟨k, rfl⟩
    rw [evalBase_cons, List.headD_cons, Nat.mul_assoc, Nat.add_mul_mod_self_left]
theorem evalLimbs_mod2 {w : Nat} (hw : 0 < w) (xs : List Nat) :
    evalLimbs w xs % 2 = xs.headD 0 % 2 := evalBase_mod2 ⟨2 ^ (w - 1), pow2_split hw⟩ xs
theorem limbsVal_mod2 {w : Nat} (hw : 0 < w) (xs : List (BitVec w)) :
    limbsVal xs % 2 = (xs.headD 0).toNat % 2 := by
  rw [limbsVal_eq_evalLimbs, evalLimbs_mod2 hw]; cases xs <;> rfl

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
  unfold twosComp; dsimp only; rw [Nat.pow_zero, Nat.mod_one]; rfl
theorem twosComp_zero (W : Nat) : twosComp W 0 = 0 := by
  unfold twosComp; dsimp only; rw [Nat.zero_mod, decide_eq_true (Nat.two_pow_pos _)]; rfl
theorem twosComp_mod_left (W x : Nat) : twosComp W (x % 2 ^ W) = twosComp W x := by
  unfold twosComp; dsimp only; rw [Nat.mod_mod]
theorem twosComp_eq_pos {W x : Nat} (h : x % 2 ^ W < 2 ^ (W - 1)) :
    twosComp W x = ((x % 2 ^ W : Nat) : Int) := by
  unfold twosComp; dsimp only; rw [decide_eq_true h]; rfl
theorem twosComp_eq_neg {W x : Nat} (h : 2 ^ (W - 1) ≤ x % 2 ^ W) :
    twosComp W x = ((x % 2 ^ W : Nat) : Int) - ((2 ^ W : Nat) : Int) := by
  unfold twosComp; dsimp only; rw [decide_eq_false (Nat.not_lt.mpr h)]; rfl

private theorem int_neg_le_sub_two {r h : Nat} (hge : h ≤ r) :
    -(h : Int) ≤ (r : Int) - ((2 * h : Nat) : Int) := by
  have heq : (h : Int) - ((2 * h : Nat) : Int) = -(h : Int) := by
    rw [Nat.two_mul, Int.natCast_add, Int.sub_eq_add_neg, Int.neg_add,
      ← Int.add_assoc, Int.add_right_neg, Int.zero_add]
  exact heq ▸ Int.sub_le_sub_right (Int.ofNat_le.mpr hge) _

private theorem int_sub_two_lt {r h : Nat} (hlt : r < 2 * h) :
    (r : Int) - ((2 * h : Nat) : Int) < (h : Int) := by
  have h0 : (r : Int) - ((2 * h : Nat) : Int) < 0 := by
    rw [Int.sub_eq_add_neg, ← Int.add_right_neg ((2 * h : Nat) : Int)]
    exact Int.add_lt_add_right (Int.ofNat_lt.mpr hlt) _
  exact Int.lt_of_lt_of_le h0 (Int.natCast_nonneg h)

private theorem int_sub_emod_self (a b : Int) : (a - b) % b = a % b := by
  rw [Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod]

theorem twosComp_bounds {W : Nat} (hW : 0 < W) (x : Nat) :
    -((2 : Int) ^ (W - 1)) ≤ twosComp W x ∧ twosComp W x < (2 : Int) ^ (W - 1) := by
  unfold twosComp
  have hpow : 2 ^ W = 2 * 2 ^ (W - 1) := pow2_split hW
  have hlt : x % 2 ^ W < 2 ^ W := Nat.mod_lt x (Nat.two_pow_pos W)
  dsimp only
  rw [← natCast_pow2 (W - 1)]
  cases h : decide (x % 2 ^ W < 2 ^ (W - 1))
  · have hge : 2 ^ (W - 1) ≤ x % 2 ^ W := Nat.le_of_not_lt (of_decide_eq_false h)
    have hlo := int_neg_le_sub_two hge
    have hhi := int_sub_two_lt (hpow ▸ hlt)
    rw [← hpow] at hlo hhi
    rw [Bool.cond_false]
    exact ⟨hlo, hhi⟩
  · have hlt1 : x % 2 ^ W < 2 ^ (W - 1) := of_decide_eq_true h
    rw [Bool.cond_true]
    exact ⟨Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) (Int.natCast_nonneg _),
      Int.ofNat_lt.mpr hlt1⟩

theorem twosComp_mod_eq {W : Nat} (_hW : 0 < W) (x : Nat) :
    twosComp W x % (2 : Int) ^ W = ((x % 2 ^ W : Nat) : Int) := by
  unfold twosComp
  have hlt : x % 2 ^ W < 2 ^ W := Nat.mod_lt x (Nat.two_pow_pos W)
  dsimp only
  rw [← natCast_pow2 W]
  cases h : decide (x % 2 ^ W < 2 ^ (W - 1))
  · rw [Bool.cond_false, int_sub_emod_self]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)
  · rw [Bool.cond_true]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)

private theorem int_eq_of_bounds_dvd {a b h : Int}
    (ha1 : -h ≤ a) (ha2 : a < h) (hb1 : -h ≤ b) (hb2 : b < h)
    (hdvd : 2 * h ∣ a - b) : a = b := by
  rcases hdvd with ⟨q, hq⟩
  have h2h : 0 < 2 * h := by
    have : -h < h := Int.lt_of_le_of_lt ha1 ha2
    have h2 : 0 < h + h := by
      have := Int.add_lt_add_left this h
      rwa [Int.add_right_neg] at this
    rwa [Int.two_mul]
  have hlt_hi : a - b < 2 * h := by
    rw [Int.two_mul, Int.sub_eq_add_neg]
    exact Int.add_lt_add_of_lt_of_le ha2 (Int.neg_neg h ▸ Int.neg_le_neg hb1)
  have hlt_lo : -(2 * h) < a - b := by
    rw [Int.two_mul, Int.neg_add, Int.sub_eq_add_neg]
    exact Int.add_lt_add_of_le_of_lt ha1 (Int.neg_lt_neg hb2)
  have hq0 : q = 0 := by
    rcases Int.lt_trichotomy q 0 with hneg | rfl | hpos
    · have hqle : q ≤ -1 := Int.le_sub_one_of_lt hneg
      have hmul : 2 * h * q ≤ 2 * h * (-1) := Int.mul_le_mul_of_nonneg_left hqle (Int.le_of_lt h2h)
      rw [Int.mul_neg, Int.mul_one, ← hq] at hmul
      exact absurd (Int.lt_of_lt_of_le hlt_lo hmul) (Int.lt_irrefl _)
    · rfl
    · have hqge : 1 ≤ q := hpos
      have hmul : 2 * h * 1 ≤ 2 * h * q := Int.mul_le_mul_of_nonneg_left hqge (Int.le_of_lt h2h)
      rw [Int.mul_one, ← hq] at hmul
      exact absurd (Int.lt_of_le_of_lt hmul hlt_hi) (Int.lt_irrefl _)
  rw [hq0, Int.mul_zero] at hq
  exact Int.eq_of_sub_eq_zero hq

theorem twosComp_unique {W : Nat} (hW : 0 < W) {x : Nat} {z : Int}
    (hlo : -((2 : Int) ^ (W - 1)) ≤ z) (hhi : z < (2 : Int) ^ (W - 1))
    (hmod : z % (2 : Int) ^ W = ((x % 2 ^ W : Nat) : Int)) :
    twosComp W x = z := by
  have ⟨hb1, hb2⟩ := twosComp_bounds hW x
  have hm := twosComp_mod_eq hW x
  have hdiff : (twosComp W x - z) % (2 : Int) ^ W = 0 := by
    rw [Int.sub_emod, hm, hmod, Int.sub_self, Int.zero_emod]
  have hdvd : 2 * (2 : Int) ^ (W - 1) ∣ twosComp W x - z :=
    int_pow2_split hW ▸ Int.dvd_of_emod_eq_zero hdiff
  exact int_eq_of_bounds_dvd hb1 hb2 hlo hhi hdvd

theorem twosComp_mod2 {W : Nat} (hW : 0 < W) (x : Nat) :
    twosComp W x % 2 = ((x % 2 : Nat) : Int) := by
  have h2dvd : (2 : Nat) ∣ 2 ^ W := ⟨2 ^ (W - 1), pow2_split hW⟩
  have hmod : (x % 2 ^ W) % 2 = x % 2 := Nat.mod_mod_of_dvd x h2dvd
  have h2pow : ((2 ^ W : Nat) : Int) % 2 = 0 := by
    rw [pow2_split hW, Int.natCast_mul]; exact Int.mul_emod_right _ _
  have hnat : ((x % 2 ^ W : Nat) : Int) % 2 = ((x % 2 : Nat) : Int) := by
    rw [show (2 : Int) = ((2 : Nat) : Int) from rfl, ← Int.natCast_emod, hmod]
  unfold twosComp
  dsimp only
  cases h : decide (x % 2 ^ W < 2 ^ (W - 1))
  · rw [Bool.cond_false, Int.sub_emod, h2pow, Int.sub_zero, Int.emod_emod, hnat]
  · rw [Bool.cond_true, hnat]

theorem limbsTwosComp_nil {w : Nat} : limbsTwosComp ([] : List (BitVec w)) = 0 := by
  unfold limbsTwosComp
  rw [List.length_nil, Nat.mul_zero, twosComp_zero_width]

theorem limbsTwosComp_bounds {w : Nat} (hw : 0 < w) {xs : List (BitVec w)} (hn : 0 < xs.length) :
    -((2 : Int) ^ (w * xs.length - 1)) ≤ limbsTwosComp xs ∧
      limbsTwosComp xs < (2 : Int) ^ (w * xs.length - 1) :=
  twosComp_bounds (Nat.mul_pos hw hn) (limbsVal xs)

theorem limbsTwosComp_mod_eq {w : Nat} (hw : 0 < w) (xs : List (BitVec w)) :
    limbsTwosComp xs % (2 : Int) ^ (w * xs.length) = (limbsVal xs : Int) := by
  cases xs with
  | nil => rw [limbsTwosComp_nil]; rfl
  | cons x xs =>
    have hwn : 0 < w * (x :: xs).length := Nat.mul_pos hw (Nat.zero_lt_succ _)
    rw [limbsTwosComp, twosComp_mod_eq hwn, Nat.mod_eq_of_lt (limbsVal_lt_pow (x :: xs))]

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
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hw))]
  have hand : (x &&& 1).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and, h1, Nat.and_one_is_mod]
  have hne : (x &&& 1 ≠ 0) ↔ x.toNat % 2 ≠ 0 := by
    constructor
    · intro h h0
      exact h (BitVec.eq_of_toNat_eq (by rw [hand, h0]; rfl))
    · intro h h0
      rw [h0] at hand
      exact h hand.symm
  rcases Nat.mod_two_eq_zero_or_one x.toNat with h0 | h1m
  · rw [decide_eq_false (fun h => (hne.1 h) h0), h0]; rfl
  · rw [decide_eq_true (hne.2 (h1m ▸ Nat.one_ne_zero)), h1m]; rfl

theorem limbsTwosComp_mod2 {w : Nat} (hw : 0 < w) {x : BitVec w} {xs : List (BitVec w)} :
    decide (x &&& 1 ≠ 0) = decide (limbsTwosComp (x :: xs) % 2 = 1) := by
  have hwn : 0 < w * (x :: xs).length := Nat.mul_pos hw (Nat.zero_lt_succ _)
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
    rw [← hys]; exact twosComp_mod_eq (hys ▸ hwn) (limbsVal ys)
  rw [Int.add_emod, hmx, hmy]
  have hmod : (limbsVal xs + limbsVal ys) % 2 ^ (w * xs.length) =
      limbsVal ss % 2 ^ (w * xs.length) := by
    rw [← hadd, Nat.mul_add_mod_self_right]
  rw [← Int.natCast_add, ← natCast_pow2, ← Int.natCast_emod, ← Nat.add_mod, hmod]

private theorem int_neg_bounds_of_ne_min {z h : Int}
    (hlo : -h ≤ z) (hhi : z < h) (hnc : z ≠ -h) : -h ≤ -z ∧ -z < h :=
  ⟨Int.neg_le_neg (Int.le_of_lt hhi),
   Int.neg_neg h ▸ Int.neg_lt_neg (by
     rcases Int.lt_or_eq_of_le hlo with hlt | heq
     · exact hlt
     · exact absurd heq.symm hnc)⟩

private theorem twosComp_neg_of_mod_sub {W r x : Nat} (hW : 0 < W)
    (hltr : r < 2 ^ W) (hltx : x < 2 ^ W)
    (hnc : twosComp W x ≠ -((2 : Int) ^ (W - 1)))
    (hrel : r = (2 ^ W - x) % 2 ^ W) :
    twosComp W r = -twosComp W x := by
  have ⟨hb1, hb2⟩ := twosComp_bounds hW x
  have ⟨hn1, hn2⟩ := int_neg_bounds_of_ne_min hb1 hb2 hnc
  apply twosComp_unique hW hn1 hn2
  have hmx := twosComp_mod_eq hW x
  rw [Nat.mod_eq_of_lt hltx] at hmx
  rw [Nat.mod_eq_of_lt hltr, Int.neg_emod, hmx]
  rcases Nat.eq_zero_or_pos x with rfl | hxpos
  · rw [twosComp_zero, hrel, Nat.sub_zero, Nat.mod_self]; rfl
  · have hndvd : ¬ ((2 : Int) ^ W ∣ twosComp W x) := by
      intro hdvd
      have h0 := Int.emod_eq_zero_of_dvd hdvd
      rw [hmx] at h0
      exact Nat.ne_of_gt hxpos (Int.ofNat.inj h0)
    have hsublt : 2 ^ W - x < 2 ^ W := Nat.sub_lt (Nat.two_pow_pos W) hxpos
    rw [ite_eq_right hndvd, ← natCast_pow2 W, Int.natAbs_natCast, hrel, Nat.mod_eq_of_lt hsublt,
      Int.ofNat_sub (Nat.le_of_lt hltx)]

theorem limbsTwosComp_neg_of_mod_zero {w : Nat} (hw : 0 < w) {rs xs : List (BitVec w)}
    (hn : 0 < xs.length) (hrs : rs.length = xs.length)
    (hsum : (limbsVal rs + limbsVal xs) % 2 ^ (w * xs.length) = 0)
    (hnc : limbsTwosComp xs ≠ -((2 : Int) ^ (w * xs.length - 1))) :
    limbsTwosComp rs = -limbsTwosComp xs := by
  have hwn : 0 < w * xs.length := Nat.mul_pos hw hn
  have hltr : limbsVal rs < 2 ^ (w * xs.length) := hrs ▸ limbsVal_lt_pow rs
  have hltx : limbsVal xs < 2 ^ (w * xs.length) := limbsVal_lt_pow xs
  have hrel : limbsVal rs = (2 ^ (w * xs.length) - limbsVal xs) % 2 ^ (w * xs.length) := by
    rcases Nat.eq_zero_or_pos (limbsVal xs) with hz | hxpos
    · rw [hz, Nat.add_zero, Nat.mod_eq_of_lt hltr] at hsum
      rw [hsum, hz, Nat.sub_zero, Nat.mod_self]
    · have hsublt : 2 ^ (w * xs.length) - limbsVal xs < 2 ^ (w * xs.length) :=
        Nat.sub_lt (Nat.two_pow_pos _) hxpos
      rw [Nat.mod_eq_of_lt hsublt]
      rcases Nat.lt_trichotomy (limbsVal rs + limbsVal xs) (2 ^ (w * xs.length)) with
        hlt | heq | hgt
      · rw [Nat.mod_eq_of_lt hlt] at hsum
        exact absurd (Nat.eq_zero_of_add_eq_zero_left hsum) (Nat.ne_of_gt hxpos)
      · exact (Nat.sub_eq_of_eq_add heq.symm).symm
      · have hle : 2 ^ (w * xs.length) ≤ limbsVal rs + limbsVal xs := Nat.le_of_lt hgt
        have hsub2 : limbsVal rs + limbsVal xs - 2 ^ (w * xs.length) < 2 ^ (w * xs.length) :=
          Nat.sub_lt_left_of_lt_add hle (Nat.add_lt_add hltr hltx)
        rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hsub2] at hsum
        exact absurd (Nat.le_of_sub_eq_zero hsum) (Nat.not_le_of_gt hgt)
  unfold limbsTwosComp at hnc ⊢
  rw [hrs]
  exact twosComp_neg_of_mod_sub hwn hltr hltx hnc hrel

end

/-! ## 3. Saturated Multi-Limb Model (`evalTwosComp`, `satAdd`, `satOpp`, `satAshr1`) -/

@[expose] public section

/-- Signed two's-complement value of `xs.length` limbs of width `w`. -/
def evalTwosComp (w : Nat) (xs : List Nat) : Int :=
  twosComp (w * xs.length) (evalLimbs w xs)

/-- Carry-propagating saturated multi-limb addition (dropping final carry, mod `2^(w*n)`). -/
def satAddCarry (w : Nat) (c : Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: as, ys =>
    List.casesOn ys [] fun b bs =>
      let s := a + b + c
      (s % 2 ^ w) :: satAddCarry w (s / 2 ^ w) as bs

/-- Saturated multi-limb addition modulo `2^(w*n)` with zero carry-in. -/
def satAdd (w : Nat) (xs ys : List Nat) : List Nat := satAddCarry w 0 xs ys
/-- Zero constant encoded as `n` zero limbs. -/
def satZero (n : Nat) : List Nat := List.replicate n 0
/-- Constant `1` encoded as `n` little-endian limbs (`[]` when `n = 0`). -/
def satOne (n : Nat) : List Nat := Nat.casesOn n [] fun k => 1 :: List.replicate k 0
/-- Saturated multi-limb two's-complement negation (`(~xs) + 1 mod 2^(w*n)`). -/
def satOpp (w : Nat) (xs : List Nat) : List Nat :=
  satAdd w (satOne xs.length) (xs.map fun x => (2 ^ w - 1) - x)
/-- Arithmetic right shift by 1 on a saturated `w`-bit multi-limb two's-complement integer. -/
def satAshr1 (w : Nat) : List Nat → List Nat
  | [] => []
  | x :: rest =>
    List.casesOn rest
      [x / 2 + cond (x / 2 ^ (w - 1) == 0) 0 (2 ^ (w - 1))]
      fun y _ => (x / 2 + (y % 2) * 2 ^ (w - 1)) :: satAshr1 w rest
/-- Branchless `Bool`-guarded limb-list select (`ys` when `c = true`, `xs` when `c = false`). -/
def satSelect (c : Bool) (xs ys : List Nat) : List Nat := cond c ys xs
/-- Parity predicate (`xs[0] % 2 == 1`) on saturated little-endian limbs. -/
def satMod2 (xs : List Nat) : Bool := (xs.headD 0) % 2 == 1

end

public section

theorem limbsTwosComp_eq_evalTwosComp {w : Nat} (xs : List (BitVec w)) :
    limbsTwosComp xs = evalTwosComp w (xs.map BitVec.toNat) := by
  unfold limbsTwosComp evalTwosComp
  rw [List.length_map, limbsVal_eq_evalLimbs]

theorem satAddCarry_length (w c : Nat) (xs ys : List Nat) (h : xs.length = ys.length) :
    (satAddCarry w c xs ys).length = xs.length := by
  induction xs generalizing c ys with
  | nil => rfl
  | cons a as ih =>
    cases ys with
    | nil => exact absurd h (Nat.succ_ne_zero _)
    | cons b bs =>
      exact congrArg Nat.succ (ih _ bs (Nat.succ.inj h))

theorem satAdd_length (w : Nat) {xs ys : List Nat} (h : xs.length = ys.length) :
    (satAdd w xs ys).length = xs.length :=
  satAddCarry_length w 0 xs ys h

theorem satAddCarry_bounds (w c : Nat) (xs ys : List Nat) (z : Nat)
    (hz : z ∈ satAddCarry w c xs ys) : z < 2 ^ w := by
  induction xs generalizing c ys with
  | nil => exact absurd hz List.not_mem_nil
  | cons a as ih =>
    cases ys with
    | nil => exact absurd hz List.not_mem_nil
    | cons b bs =>
      rcases List.mem_cons.mp hz with rfl | hrest
      · exact Nat.mod_lt _ (Nat.two_pow_pos w)
      · exact ih _ bs hrest

private theorem mod_mul_step (r q B M : Nat) (hr : r < B) :
    (r + B * q) % (B * M) = r + B * (q % M) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [Nat.mul_zero, Nat.mod_zero, Nat.mod_zero]
  · have h1 : r + B * q = (r + B * (q % M)) + (B * M) * (q / M) := by
      have : B * q = B * (M * (q / M)) + B * (q % M) := by
        rw [← Nat.mul_add, Nat.div_add_mod]
      rw [this]; ac_rfl
    rw [h1, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (nat_add_mul_lt_mul hr (Nat.mod_lt q hM))

private theorem evalLimbs_satAddCarry (w c : Nat) (xs ys : List Nat) (h : xs.length = ys.length) :
    evalLimbs w (satAddCarry w c xs ys) % 2 ^ (w * xs.length) =
      (evalLimbs w xs + evalLimbs w ys + c) % 2 ^ (w * xs.length) := by
  induction xs generalizing c ys with
  | nil =>
    cases ys with
    | nil => rw [List.length_nil, Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.mod_one]
    | cons _ _ => exact absurd h (Nat.zero_ne_add_one _)
  | cons a as ih =>
    cases ys with
    | nil => exact absurd h (Nat.succ_ne_zero _)
    | cons b bs =>
      have hih := ih ((a + b + c) / 2 ^ w) bs (Nat.succ.inj h)
      have h2w : 0 < 2 ^ w := Nat.two_pow_pos w
      change evalLimbs w (((a + b + c) % 2 ^ w) :: satAddCarry w ((a + b + c) / 2 ^ w) as bs) %
          2 ^ (w * (as.length + 1)) = _
      rw [evalLimbs_cons, evalLimbs_cons, evalLimbs_cons, List.length_cons, Nat.mul_succ,
        Nat.pow_add, Nat.mul_comm (2 ^ (w * as.length)),
        mod_mul_step _ _ _ _ (Nat.mod_lt _ h2w), hih]
      have hlhs : a + 2 ^ w * evalLimbs w as + (b + 2 ^ w * evalLimbs w bs) + c =
          (a + b + c) % 2 ^ w +
            2 ^ w * (evalLimbs w as + evalLimbs w bs + (a + b + c) / 2 ^ w) := by
        rw [Nat.mul_add, Nat.mul_add]
        have hdm := Nat.div_add_mod (a + b + c) (2 ^ w)
        calc a + 2 ^ w * evalLimbs w as + (b + 2 ^ w * evalLimbs w bs) + c
            = (a + b + c) + 2 ^ w * evalLimbs w as + 2 ^ w * evalLimbs w bs := by ac_rfl
          _ = (2 ^ w * ((a + b + c) / 2 ^ w) + (a + b + c) % 2 ^ w) +
                2 ^ w * evalLimbs w as + 2 ^ w * evalLimbs w bs := by rw [hdm]
          _ = (a + b + c) % 2 ^ w +
                (2 ^ w * evalLimbs w as + 2 ^ w * evalLimbs w bs +
                  2 ^ w * ((a + b + c) / 2 ^ w)) := by ac_rfl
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
  rw [Int.add_emod, twosComp_mod_eq hwn, ← hlen, twosComp_mod_eq hwn, hlen, Nat.mod_mod,
    ← Int.natCast_add, ← natCast_pow2, ← Int.natCast_emod, ← Nat.add_mod]

private theorem satOne_length (n : Nat) (h : 0 < n) : (satOne n).length = n := by
  cases n with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ k =>
    change (1 :: List.replicate k 0).length = k + 1
    rw [List.length_cons, List.length_replicate]

private theorem evalLimbs_satOne (w n : Nat) (h : 0 < n) : evalLimbs w (satOne n) = 1 := by
  cases n with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ k =>
    change evalLimbs w (1 :: List.replicate k 0) = 1
    rw [evalLimbs_cons, evalLimbs_replicate_zero, Nat.mul_zero, Nat.add_zero]

private theorem evalLimbs_compl (w : Nat) (xs : List Nat) (h : ∀ x ∈ xs, x < 2 ^ w) :
    evalLimbs w xs + evalLimbs w (xs.map fun x => (2 ^ w - 1) - x) = 2 ^ (w * xs.length) - 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hih := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.map_cons, evalLimbs_cons, evalLimbs_cons, List.length_cons, Nat.mul_succ, Nat.pow_add,
      Nat.mul_comm (2 ^ (w * xs.length))]
    let cs := xs.map fun y => 2 ^ w - 1 - y
    have hmul : 2 ^ w * evalLimbs w xs + 2 ^ w * evalLimbs w cs =
        2 ^ w * 2 ^ (w * xs.length) - 2 ^ w := by
      rw [← Nat.mul_add, hih, Nat.mul_sub_left_distrib, Nat.mul_one]
    have hle : 2 ^ w ≤ 2 ^ w * 2 ^ (w * xs.length) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    calc x + 2 ^ w * evalLimbs w xs + (2 ^ w - 1 - x + 2 ^ w * evalLimbs w cs)
        = (x + (2 ^ w - 1 - x)) + (2 ^ w * evalLimbs w xs + 2 ^ w * evalLimbs w cs) := by ac_rfl
      _ = (2 ^ w - 1) + (2 ^ w * 2 ^ (w * xs.length) - 2 ^ w) := by
          rw [Nat.add_sub_of_le (Nat.le_sub_one_of_lt hx), hmul]
      _ = (2 ^ w + (2 ^ w * 2 ^ (w * xs.length) - 2 ^ w)) - 1 :=
          (Nat.sub_add_comm (Nat.two_pow_pos w)).symm
      _ = 2 ^ w * 2 ^ (w * xs.length) - 1 := by rw [Nat.add_sub_of_le hle]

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
  have hlt := evalLimbs_lt xs hxb
  have heval : evalLimbs w (satOpp w xs) =
      (2 ^ (w * xs.length) - evalLimbs w xs) % 2 ^ (w * xs.length) := by
    unfold satOpp
    rw [evalLimbs_satAdd w (by rw [h1len, hmlen]), h1len, evalLimbs_satOne w _ hn]
    have hsub : evalLimbs w (xs.map fun x => 2 ^ w - 1 - x) =
        2 ^ (w * xs.length) - 1 - evalLimbs w xs := Nat.eq_sub_of_add_eq' (evalLimbs_compl w xs hxb)
    rw [hsub, Nat.sub_right_comm,
      Nat.add_sub_of_le (Nat.le_sub_of_add_le (Nat.add_comm 1 _ ▸ hlt))]
  unfold evalTwosComp at hnc ⊢; rw [hlen]
  exact twosComp_neg_of_mod_sub hwn (heval ▸ Nat.mod_lt _ (Nat.two_pow_pos _)) hlt hnc heval

theorem satAshr1_length (w : Nat) (xs : List Nat) : (satAshr1 w xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y rest' => exact congrArg Nat.succ ih

private theorem div_half_beq_zero_eq_decide_lt {w x : Nat} :
    (x / 2 ^ (w - 1) == 0) = decide (x < 2 ^ (w - 1)) := by
  have h2p : 0 < 2 ^ (w - 1) := Nat.two_pow_pos _
  by_cases hlt : x < 2 ^ (w - 1)
  · rw [Nat.div_eq_of_lt hlt, decide_eq_true hlt]; rfl
  · have hne : x / 2 ^ (w - 1) ≠ 0 := fun h0 => hlt ((Nat.div_eq_zero_iff_lt h2p).1 h0)
    rw [beq_eq_false_iff_ne.mpr hne, decide_eq_false hlt]

private theorem evalLimbs_satAshr1 (w : Nat) (hw : 0 < w) (xs : List Nat)
    (hne : xs ≠ []) (hxb : ∀ x ∈ xs, x < 2 ^ w) :
    evalLimbs w (satAshr1 w xs) =
      evalLimbs w xs / 2 +
        cond (decide (evalLimbs w xs < 2 ^ (w * xs.length - 1))) 0 (2 ^ (w * xs.length - 1)) := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x rest ih =>
    cases rest with
    | nil =>
      change (x / 2 + cond (x / 2 ^ (w - 1) == 0) 0 (2 ^ (w - 1))) + 2 ^ w * 0 =
        (x + 2 ^ w * 0) / 2 +
          cond (decide (x + 2 ^ w * 0 < 2 ^ (w * 1 - 1))) 0 (2 ^ (w * 1 - 1))
      rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero, Nat.mul_one, div_half_beq_zero_eq_decide_lt]
    | cons y rest' =>
      have hx : x < 2 ^ w := hxb x List.mem_cons_self
      have hyr : ∀ z ∈ y :: rest', z < 2 ^ w := fun z hz => hxb z (List.mem_cons_of_mem _ hz)
      have hih := ih (List.cons_ne_nil y rest') hyr
      show x / 2 + (y % 2) * 2 ^ (w - 1) + 2 ^ w * evalLimbs w (satAshr1 w (y :: rest')) =
        (x + 2 ^ w * evalLimbs w (y :: rest')) / 2 +
          cond (decide (x + 2 ^ w * evalLimbs w (y :: rest') <
            2 ^ (w * (x :: y :: rest').length - 1)))
            0 (2 ^ (w * (x :: y :: rest').length - 1))
      rw [hih]
      have hpow := pow2_split hw
      have hlen_pos : 1 ≤ w * (y :: rest').length := Nat.mul_pos hw (Nat.zero_lt_succ _)
      have hpow_hi : 2 ^ (w * (x :: y :: rest').length - 1) =
          2 ^ w * 2 ^ (w * (y :: rest').length - 1) := by
        rw [← Nat.pow_add]
        congr 1
        rw [List.length_cons, Nat.mul_succ, Nat.add_comm (w * (y :: rest').length) w,
          Nat.add_sub_assoc hlen_pos]
      have hcmp : (x + 2 ^ w * evalLimbs w (y :: rest') < 2 ^ (w * (x :: y :: rest').length - 1)) ↔
          (evalLimbs w (y :: rest') < 2 ^ (w * (y :: rest').length - 1)) := by
        rw [hpow_hi]
        constructor
        · intro h
          by_cases hge : 2 ^ (w * (y :: rest').length - 1) ≤ evalLimbs w (y :: rest')
          · have h1 := Nat.le_trans (Nat.mul_le_mul_left (2 ^ w) hge) (Nat.le_add_left _ x)
            exact absurd (Nat.lt_of_le_of_lt h1 h) (Nat.lt_irrefl _)
          · exact Nat.lt_of_not_le hge
        · exact fun h => nat_add_mul_lt_mul hx h
      have hdiv_step : (x + 2 ^ w * evalLimbs w (y :: rest')) / 2 =
          x / 2 + (y % 2) * 2 ^ (w - 1) + 2 ^ w * (evalLimbs w (y :: rest') / 2) := by
        have hdm := Nat.div_add_mod (evalLimbs w (y :: rest')) 2
        rw [evalLimbs_mod2 hw (y :: rest'), List.headD_cons] at hdm
        have h2e : 2 ^ w * evalLimbs w (y :: rest') =
            2 * (2 ^ w * (evalLimbs w (y :: rest') / 2) + (y % 2) * 2 ^ (w - 1)) := by
          calc 2 ^ w * evalLimbs w (y :: rest')
              = 2 ^ w * (2 * (evalLimbs w (y :: rest') / 2) + y % 2) := by rw [hdm]
            _ = 2 ^ w * (2 * (evalLimbs w (y :: rest') / 2)) + 2 ^ w * (y % 2) := Nat.mul_add _ _ _
            _ = 2 * (2 ^ w * (evalLimbs w (y :: rest') / 2)) + 2 * (2 ^ (w - 1) * (y % 2)) := by
                rw [hpow]; ac_rfl
            _ = 2 * (2 ^ w * (evalLimbs w (y :: rest') / 2) + (y % 2) * 2 ^ (w - 1)) := by
                rw [Nat.mul_add, Nat.mul_comm (y % 2)]
        rw [h2e, Nat.add_mul_div_left _ _ (Nat.zero_lt_succ 1)]; ac_rfl
      by_cases hlt : evalLimbs w (y :: rest') < 2 ^ (w * (y :: rest').length - 1)
      · rw [decide_eq_true hlt, decide_eq_true (hcmp.2 hlt), Bool.cond_true, Bool.cond_true,
          Nat.add_zero, Nat.add_zero, hdiv_step]
      · rw [decide_eq_false hlt, decide_eq_false (fun h => hlt (hcmp.1 h)), Bool.cond_false,
          Bool.cond_false, hdiv_step, Nat.mul_add, ← hpow_hi]; ac_rfl

private theorem int_sub_two_pow_ediv2 {w : Nat} (hw : 0 < w) (n : Nat) :
    ((n : Int) - ((2 ^ w : Nat) : Int)) / 2 =
      ((n / 2 : Nat) : Int) - ((2 ^ (w - 1) : Nat) : Int) := by
  have h2 : ((2 ^ w : Nat) : Int) = 2 * ((2 ^ (w - 1) : Nat) : Int) := by
    rw [pow2_split hw, Int.natCast_mul]; rfl
  have hsub : (n : Int) - 2 * ((2 ^ (w - 1) : Nat) : Int) =
      (n : Int) + (-((2 ^ (w - 1) : Nat) : Int)) * 2 := by
    rw [Int.sub_eq_add_neg, Int.neg_mul, Int.mul_comm]
  rw [h2, hsub, Int.add_mul_ediv_right _ _ (by decide),
    show (2 : Int) = ((2 : Nat) : Int) from rfl, ← Int.natCast_ediv, Int.add_neg_eq_sub]

theorem evalTwosComp_satAshr1 {w : Nat} (hw : 0 < w) {xs : List Nat}
    (hn : 0 < xs.length) (hxb : ∀ x ∈ xs, x < 2 ^ w) :
    evalTwosComp w (satAshr1 w xs) = evalTwosComp w xs / 2 := by
  have hne : xs ≠ [] := List.ne_nil_of_length_pos hn
  have hwn : 0 < w * xs.length := Nat.mul_pos hw hn
  unfold evalTwosComp
  rw [satAshr1_length, evalLimbs_satAshr1 w hw xs hne hxb]
  have hlt := evalLimbs_lt xs hxb
  have hpow : 2 ^ (w * xs.length) = 2 * 2 ^ (w * xs.length - 1) := pow2_split hwn
  have hhalf_lt : evalLimbs w xs / 2 < 2 ^ (w * xs.length - 1) :=
    (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ 1)).mpr (Nat.mul_comm 2 _ ▸ hpow ▸ hlt)
  cases hsign : decide (evalLimbs w xs < 2 ^ (w * xs.length - 1))
  · have hge_x : 2 ^ (w * xs.length - 1) ≤ evalLimbs w xs :=
      Nat.le_of_not_lt (of_decide_eq_false hsign)
    rw [Bool.cond_false]
    have hlt2 : evalLimbs w xs / 2 + 2 ^ (w * xs.length - 1) < 2 ^ (w * xs.length) := by
      rw [hpow, Nat.two_mul]; exact Nat.add_lt_add_right hhalf_lt _
    rw [twosComp_eq_neg (by rw [Nat.mod_eq_of_lt hlt2]; exact Nat.le_add_left _ _),
      twosComp_eq_neg (by rw [Nat.mod_eq_of_lt hlt]; exact hge_x),
      Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt, int_sub_two_pow_ediv2 hwn,
      Int.natCast_add, hpow, Nat.two_mul, Int.natCast_add, Int.add_sub_add_right]
  · have hlt_x : evalLimbs w xs < 2 ^ (w * xs.length - 1) := of_decide_eq_true hsign
    rw [Bool.cond_true, Nat.add_zero]
    have hlt2 : evalLimbs w xs / 2 < 2 ^ (w * xs.length) :=
      Nat.lt_of_lt_of_le hhalf_lt (hpow ▸ Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ 1))
    rw [twosComp_eq_pos (by rw [Nat.mod_eq_of_lt hlt2]; exact hhalf_lt),
      twosComp_eq_pos (by rw [Nat.mod_eq_of_lt hlt]; exact hlt_x),
      Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt]
    exact (Int.natCast_ediv (evalLimbs w xs) 2).symm

theorem evalTwosComp_satSelect (w : Nat) (c : Bool) (xs ys : List Nat) :
    evalTwosComp w (satSelect c xs ys) = cond c (evalTwosComp w ys) (evalTwosComp w xs) := by
  cases c <;> rfl

theorem evalTwosComp_satMod2 {w : Nat} (hw : 0 < w) {xs : List Nat} (hn : 0 < xs.length) :
    satMod2 xs = decide (evalTwosComp w xs % 2 = 1) := by
  unfold satMod2 evalTwosComp
  rw [twosComp_mod2 (Nat.mul_pos hw hn), evalLimbs_mod2 hw xs]
  rcases Nat.mod_two_eq_zero_or_one (xs.headD 0) with h | h <;> (rw [h]; rfl)

theorem evalTwosComp_satZero (w n : Nat) : evalTwosComp w (satZero n) = 0 := by
  unfold evalTwosComp satZero; rw [evalLimbs_replicate_zero, twosComp_zero]

end

/-! ## 4. Scalar Signed `BitVec w` Lemmas & Multi-Limb `limbsAshr1` -/

public section

theorem bv_toInt_eq_twosComp {w : Nat} (x : BitVec w) :
    x.toInt = twosComp w x.toNat := by
  cases w with
  | zero =>
    rw [Subsingleton.elim x 0#0, twosComp_zero_width]; rfl
  | succ k =>
    unfold twosComp
    dsimp only
    rw [Nat.mod_eq_of_lt x.isLt, BitVec.toInt_eq_msb_cond, BitVec.msb_eq_toNat]
    by_cases hlt : x.toNat < 2 ^ (k + 1 - 1)
    · rw [decide_eq_true hlt, decide_eq_false (Nat.not_le_of_lt hlt)]; rfl
    · rw [decide_eq_false hlt, decide_eq_true (Nat.le_of_not_lt hlt)]; rfl

theorem bv_slt_zero_iff {w : Nat} (d : BitVec w) :
    BitVec.slt 0 d = decide (0 < d.toInt) := by
  rw [BitVec.slt_eq_decide]
  change decide ((0#w).toInt < d.toInt) = decide (0 < d.toInt); rw [BitVec.toInt_zero]
theorem bv_and1_ne0_eq_decide {w : Nat} (hw : 0 < w) (x : BitVec w) :
    decide (x &&& 1 ≠ 0) = decide (x.toInt % 2 = 1) := by
  rw [bv_toInt_eq_twosComp, twosComp_mod2 hw]; exact decide_and1_ne0_eq_mod2 hw x
theorem bv_and1_bne0_eq_decide {w : Nat} (hw : 0 < w) (x : BitVec w) :
    (x &&& 1 != 0) = decide (x.toInt % 2 = 1) := by
  rw [← bv_and1_ne0_eq_decide hw x]; cases hb : (x &&& 1 != 0)
  · exact (decide_eq_false (fun h => h (bne_eq_false_iff_eq.mp hb))).symm
  · exact (decide_eq_true (bne_iff_ne.1 hb)).symm

private theorem int_bmod_eq_of_two_pow_bounds {w : Nat} (hw : 0 < w) {z : Int}
    (hlo : -((2 : Int) ^ (w - 1)) ≤ z) (hhi : z < (2 : Int) ^ (w - 1)) :
    z.bmod (2 ^ w) = z := by
  have hhalf : (2 ^ w : Nat) / 2 = 2 ^ (w - 1) := by
    rw [pow2_split hw, Nat.mul_div_right _ (Nat.zero_lt_succ 1)]
  have h1 : (2 ^ w + 1) / 2 = 2 ^ (w - 1) := by
    rw [pow2_split hw, Nat.mul_add_div (Nat.zero_lt_succ 1)]; exact Nat.add_zero _
  apply Int.bmod_eq_of_le
  · rw [show (2 : Int) = ((2 : Nat) : Int) from rfl, ← Int.natCast_ediv, hhalf, natCast_pow2]
    exact hlo
  · rw [show (1 : Int) = ((1 : Nat) : Int) from rfl, ← Int.natCast_add,
      show (2 : Int) = ((2 : Nat) : Int) from rfl, ← Int.natCast_ediv, h1, natCast_pow2]
    exact hhi

theorem bv_toInt_add_of_bounds {w : Nat} {x y : BitVec w}
    (hlo : -((2 : Int) ^ (w - 1)) ≤ x.toInt + y.toInt)
    (hhi : x.toInt + y.toInt < (2 : Int) ^ (w - 1)) :
    (x + y).toInt = x.toInt + y.toInt := by
  cases w with
  | zero => rw [Subsingleton.elim x 0#0, Subsingleton.elim y 0#0]; rfl
  | succ k =>
    rw [BitVec.toInt_add]
    exact int_bmod_eq_of_two_pow_bounds (Nat.zero_lt_succ k) hlo hhi

theorem bv_toInt_neg_of_ne_intMin {w : Nat} {x : BitVec w}
    (hnc : x.toInt ≠ -((2 : Int) ^ (w - 1))) :
    (-x).toInt = -x.toInt := by
  cases w with
  | zero => rw [Subsingleton.elim x 0#0]; rfl
  | succ k =>
    rw [BitVec.toInt_neg]
    have hlo : -((2 : Int) ^ (k + 1 - 1)) ≤ x.toInt := by
      have h := x.le_toInt; rw [Nat.add_sub_cancel] at h ⊢; exact h
    have hhi : x.toInt < (2 : Int) ^ (k + 1 - 1) := by
      have h := x.toInt_lt; rw [Nat.add_sub_cancel] at h ⊢; exact h
    have ⟨hn1, hn2⟩ := int_neg_bounds_of_ne_min hlo hhi hnc
    exact int_bmod_eq_of_two_pow_bounds (Nat.zero_lt_succ k) hn1 hn2

theorem bv_toInt_sshiftRight_one {w : Nat} (x : BitVec w) :
    (x.sshiftRight 1).toInt = x.toInt / 2 := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; rfl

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
    · rw [decide_eq_false (Nat.not_le_of_lt hiw), Bool.false_and, Bool.false_or]
      have hmod : (hi.toNat * 2 ^ w + lo.toNat) % 2 ^ w = lo.toNat := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlo]
      have htb1 : (hi.toNat * 2 ^ w + lo.toNat).testBit i =
          ((hi.toNat * 2 ^ w + lo.toNat) % 2 ^ w).testBit i := by
        rw [Nat.testBit_mod_two_pow, decide_eq_true hiw, Bool.true_and]
      rw [htb1, hmod]
    · have hge : w ≤ i := Nat.le_of_not_lt hiw
      have hlo0 : lo.toNat.testBit i = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hlo (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) hge))
      rw [decide_eq_true hge, Bool.true_and, hlo0, Bool.or_false,
        Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hpi : 2 ^ i = 2 ^ w * 2 ^ (i - w) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le hge]
      rw [hpi, ← Nat.div_div_eq_div_mul, Nat.mul_comm hi.toNat (2 ^ w),
        Nat.mul_add_div (Nat.two_pow_pos w), Nat.div_eq_of_lt hlo, Nat.add_zero]
  rw [h1]
  have hpow := pow2_split hw
  have hdiv : (hi.toNat * 2 ^ w + lo.toNat) / 2 = hi.toNat * 2 ^ (w - 1) + lo.toNat / 2 := by
    have : hi.toNat * 2 ^ w = 2 * (hi.toNat * 2 ^ (w - 1)) := by rw [hpow]; ac_rfl
    rw [this, Nat.mul_add_div (Nat.zero_lt_succ 1)]
  rw [hdiv]
  have h2 : hi.toNat * 2 ^ (w - 1) + lo.toNat / 2 =
      (lo.toNat / 2 + (hi.toNat % 2) * 2 ^ (w - 1)) + 2 ^ w * (hi.toNat / 2) := by
    calc hi.toNat * 2 ^ (w - 1) + lo.toNat / 2
        = (2 * (hi.toNat / 2) + hi.toNat % 2) * 2 ^ (w - 1) + lo.toNat / 2 := by
            rw [Nat.div_add_mod]
      _ = 2 * (hi.toNat / 2) * 2 ^ (w - 1) + (hi.toNat % 2) * 2 ^ (w - 1) + lo.toNat / 2 := by
          rw [Nat.add_mul]
      _ = (lo.toNat / 2 + (hi.toNat % 2) * 2 ^ (w - 1)) +
            2 * 2 ^ (w - 1) * (hi.toNat / 2) := by ac_rfl
      _ = (lo.toNat / 2 + (hi.toNat % 2) * 2 ^ (w - 1)) + 2 ^ w * (hi.toNat / 2) := by
          rw [← hpow]
  rw [h2, Nat.add_mul_mod_self_left]
  have hlo_div : lo.toNat / 2 < 2 ^ (w - 1) :=
    (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ 1)).mpr (Nat.mul_comm 2 _ ▸ hpow ▸ hlo)
  have hlt : lo.toNat / 2 + (hi.toNat % 2) * 2 ^ (w - 1) < 2 ^ w := by
    rw [hpow, Nat.two_mul]
    rcases Nat.mod_two_eq_zero_or_one hi.toNat with hm | hm
    · rw [hm, Nat.zero_mul, Nat.add_zero]
      exact Nat.lt_of_lt_of_le hlo_div (Nat.le_add_right _ _)
    · rw [hm, Nat.one_mul]; exact Nat.add_lt_add_right hlo_div _
  exact Nat.mod_eq_of_lt hlt

theorem bv_sshiftRight1_toNat {w : Nat} (hw : 0 < w) (x : BitVec w) :
    (x.sshiftRight 1).toNat =
      x.toNat / 2 + cond (decide (x.toNat < 2 ^ (w - 1))) 0 (2 ^ (w - 1)) := by
  have h1 := bv_toInt_sshiftRight_one x
  rw [bv_toInt_eq_twosComp, bv_toInt_eq_twosComp] at h1
  have hpow := pow2_split hw
  have hhalf_lt : x.toNat / 2 < 2 ^ (w - 1) :=
    (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ 1)).mpr (Nat.mul_comm 2 _ ▸ hpow ▸ x.isLt)
  have hrlt := (x.sshiftRight 1).isLt
  have hrmod := twosComp_mod_eq hw (x.sshiftRight 1).toNat
  rw [Nat.mod_eq_of_lt hrlt, h1] at hrmod
  cases hs : decide (x.toNat < 2 ^ (w - 1))
  · have hge : 2 ^ (w - 1) ≤ x.toNat := Nat.le_of_not_lt (of_decide_eq_false hs)
    rw [Bool.cond_false]
    rw [twosComp_eq_neg (by rw [Nat.mod_eq_of_lt x.isLt]; exact hge), Nat.mod_eq_of_lt x.isLt,
      int_sub_two_pow_ediv2 hw] at hrmod
    have hlt2 : x.toNat / 2 + 2 ^ (w - 1) < 2 ^ w := by
      rw [hpow, Nat.two_mul]; exact Nat.add_lt_add_right hhalf_lt _
    have hrew : ((x.toNat / 2 : Nat) : Int) - ((2 ^ (w - 1) : Nat) : Int) =
        (((x.toNat / 2 + 2 ^ (w - 1) : Nat) : Int) - ((2 ^ w : Nat) : Int)) := by
      rw [Int.natCast_add, hpow, Nat.two_mul, Int.natCast_add, Int.add_sub_add_right]
    rw [hrew, ← natCast_pow2 w, int_sub_emod_self,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt2)] at hrmod
    exact Int.ofNat.inj hrmod.symm
  · have hlt_x : x.toNat < 2 ^ (w - 1) := of_decide_eq_true hs
    rw [Bool.cond_true, Nat.add_zero]
    rw [twosComp_eq_pos (by rw [Nat.mod_eq_of_lt x.isLt]; exact hlt_x), Nat.mod_eq_of_lt x.isLt,
      ← natCast_pow2 w, show (2 : Int) = ((2 : Nat) : Int) from rfl, ← Int.natCast_ediv,
      Int.emod_eq_of_lt (Int.natCast_nonneg _)
        (Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le hhalf_lt
          (hpow ▸ Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ 1))))] at hrmod
    exact Int.ofNat.inj hrmod.symm

theorem limbsAshr1_length {w : Nat} (xs : List (BitVec w)) :
    (limbsAshr1 xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y rest' => exact congrArg Nat.succ ih

private theorem limbsVal_limbsAshr1 {w : Nat} (hw : 0 < w) (xs : List (BitVec w)) :
    limbsVal (limbsAshr1 xs) = evalLimbs w (satAshr1 w (xs.map BitVec.toNat)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil =>
      change (x.sshiftRight 1).toNat + 2 ^ w * 0 =
        (x.toNat / 2 + cond (x.toNat / 2 ^ (w - 1) == 0) 0 (2 ^ (w - 1))) + 2 ^ w * 0
      rw [bv_sshiftRight1_toNat hw, div_half_beq_zero_eq_decide_lt]
    | cons y rest' =>
      change (((y ++ x) >>> 1).extractLsb' 0 w).toNat + 2 ^ w * limbsVal (limbsAshr1 (y :: rest')) =
        (x.toNat / 2 + (y.toNat % 2) * 2 ^ (w - 1)) +
          2 ^ w * evalLimbs w (satAshr1 w ((y :: rest').map BitVec.toNat))
      rw [bv_fshr1_toNat hw, ih]

theorem limbsTwosComp_of_satAshr1 {w : Nat} (hw : 0 < w) {rs xs : List (BitVec w)}
    (hn : 0 < xs.length) (hrs : rs.length = xs.length)
    (hval : limbsVal rs = evalLimbs w (satAshr1 w (xs.map BitVec.toNat))) :
    limbsTwosComp rs = limbsTwosComp xs / 2 := by
  have hsat := evalTwosComp_satAshr1 hw (xs := xs.map BitVec.toNat)
    (List.length_map BitVec.toNat ▸ hn)
    (fun z hz => by rcases List.mem_map.mp hz with ⟨v, _, rfl⟩; exact v.isLt)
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
