/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Shared Saturated `64`-Bit Limb Pure Math Kit (`FiatCrypto.Kit.SatLimbMath`)

Pure `Nat`/`BitVec` saturated `64`-bit limb arithmetic (`<= std3`, zero Mathlib, zero IR/tactic
imports), unifying the limb definitions, chain combinators, algebraic carry/borrow/MAC identities,
and `[scoped grind hom]` / `[scoped grind hom_pred]` rules shared across Curve25519 (`4×64`),
NIST P-256 (`4×64`), NIST P-384 (`6×64`), and general multi-limb saturated crypto arithmetic.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Kit.SatLimbMath

@[expose] public section

/-! ## 1. Core `64`-Bit Saturated Limb Definitions -/

/-- `64`-bit word radix `2^64`. -/
def W64 : Nat := 2 ^ 64

/-- `(2^64)^n` computed recursively without exponents `> 64`. -/
def W64Pow : Nat → Nat
  | 0 => 1
  | n + 1 => 2 ^ 64 * W64Pow n

/-- Little-endian positional evaluation of `64`-bit saturated `Nat` limbs. -/
def evalSat : List Nat → Nat
  | [] => 0
  | x :: xs => x + 2 ^ 64 * evalSat xs

/-- Little-endian positional evaluation of `BitVec 64` limbs. -/
def evalBv64 : List (BitVec 64) → Nat
  | [] => 0
  | x :: xs => x.toNat + 2 ^ 64 * evalBv64 xs

/-- Convert `BitVec 64` limbs to `Nat` limbs. -/
def bvToLimbs64 (xs : List (BitVec 64)) : List Nat :=
  xs.map BitVec.toNat

/-- Convert `Nat` limbs to `BitVec 64` limbs. -/
def limbs64ToBv (xs : List Nat) : List (BitVec 64) :=
  xs.map (BitVec.ofNat 64)

/-- Predicate stating `xs` has `n` limbs, each strictly `< 2^64`. -/
def Limbs64 (n : Nat) (xs : List Nat) : Prop :=
  xs.length = n ∧ ∀ x ∈ xs, x < 2 ^ 64

/-- Safe `0`-default limb lookup. -/
def limb (xs : List Nat) (i : Nat) : Nat :=
  xs.getD i 0

/-- Pure `64×64 -> 128` widening unsigned multiply (`(lo, hi)`). -/
def mulSplit64 (a b : Nat) : Nat × Nat :=
  ((a * b) % (2 ^ 64), (a * b) / (2 ^ 64))

/-- Pure `64`-bit addition with carry (`(sum, carryOut)`). -/
def addCarry64 (c a b : Nat) : Nat × Nat :=
  ((c + a + b) % (2 ^ 64), (c + a + b) / (2 ^ 64))

/-- Pure `64`-bit subtraction with borrow (`(diff, borrowOut)`). -/
def subBorrow64 (b a y : Nat) : Nat × Nat :=
  if y + b ≤ a then (a - (y + b), 0) else (a + 2 ^ 64 - (y + b), 1)

/-- Constant-time word select (`if cond = 0 then ifZero else ifNonzero`). -/
def select64 (cond ifZero ifNonzero : Nat) : Nat :=
  if cond = 0 then ifZero else ifNonzero

/-- Constant-time `4`-limb conditional select. -/
def select4 (cond : Nat) (xs ys : List Nat) : List Nat :=
  [select64 cond (limb xs 0) (limb ys 0),
   select64 cond (limb xs 1) (limb ys 1),
   select64 cond (limb xs 2) (limb ys 2),
   select64 cond (limb xs 3) (limb ys 3)]

/-- `4`-limb addition with carry-out (`([s0, s1, s2, s3], c3)`). -/
def add4 (a b : List Nat) : List Nat × Nat :=
  let (s0, c0) := addCarry64 0 (limb a 0) (limb b 0)
  let (s1, c1) := addCarry64 c0 (limb a 1) (limb b 1)
  let (s2, c2) := addCarry64 c1 (limb a 2) (limb b 2)
  let (s3, c3) := addCarry64 c2 (limb a 3) (limb b 3)
  ([s0, s1, s2, s3], c3)

/-- `4`-limb subtraction with borrow-out (`([d0, d1, d2, d3], w3)`). -/
def sub4 (a b : List Nat) : List Nat × Nat :=
  let (d0, w0) := subBorrow64 0 (limb a 0) (limb b 0)
  let (d1, w1) := subBorrow64 w0 (limb a 1) (limb b 1)
  let (d2, w2) := subBorrow64 w1 (limb a 2) (limb b 2)
  let (d3, w3) := subBorrow64 w2 (limb a 3) (limb b 3)
  ([d0, d1, d2, d3], w3)

/-- Add a single `64`-bit scalar `k` into limb `0` of a `4`-limb value, propagating carry. -/
def addScalar4 (a : List Nat) (k : Nat) : List Nat × Nat :=
  let (s0, c0) := addCarry64 0 (limb a 0) k
  let (s1, c1) := addCarry64 c0 (limb a 1) 0
  let (s2, c2) := addCarry64 c1 (limb a 2) 0
  let (s3, c3) := addCarry64 c2 (limb a 3) 0
  ([s0, s1, s2, s3], c3)

/-- Subtract a single `64`-bit scalar `k` from limb `0` of a `4`-limb value, propagating borrow. -/
def subScalar4 (a : List Nat) (k : Nat) : List Nat × Nat :=
  let (d0, w0) := subBorrow64 0 (limb a 0) k
  let (d1, w1) := subBorrow64 w0 (limb a 1) 0
  let (d2, w2) := subBorrow64 w1 (limb a 2) 0
  let (d3, w3) := subBorrow64 w2 (limb a 3) 0
  ([d0, d1, d2, d3], w3)

/-- `4`-limb conditional subtraction of modulus `m`: returns `a - m` if `m ≤ a`, else `a`. -/
def condSub4 (a m : List Nat) : List Nat :=
  let (d, bw) := sub4 a m
  select4 bw d a

/-- `4×1 + 4 -> 5`-limb multiply-accumulate row (`b[0..3] * ai + acc[0..3]`). -/
def mulRowAcc4 (b0 b1 b2 b3 ai acc0 acc1 acc2 acc3 : Nat) : List Nat :=
  let (l0, h0) := mulSplit64 b0 ai
  let (o0, cx0) := addCarry64 0 acc0 l0
  let (l1, h1) := mulSplit64 b1 ai
  let (u1, ox0) := addCarry64 0 acc1 h0
  let (o1, cx1) := addCarry64 cx0 u1 l1
  let (l2, h2) := mulSplit64 b2 ai
  let (u2, ox1) := addCarry64 ox0 acc2 h1
  let (o2, cx2) := addCarry64 cx1 u2 l2
  let (l3, h3) := mulSplit64 b3 ai
  let (u3, ox2) := addCarry64 ox1 acc3 h2
  let (o3, cx3) := addCarry64 cx2 u3 l3
  let (u4, _)   := addCarry64 ox2 h3 0
  let (o4, _)   := addCarry64 cx3 u4 0
  [o0, o1, o2, o3, o4]

/-- Generic `n`-limb addition chain with carry-in and carry-out. -/
def addChain64 (cin : Nat) : List Nat → List Nat → List Nat × Nat
  | a :: as, b :: bs =>
    let (s, c1) := addCarry64 cin a b
    let (ss, cout) := addChain64 c1 as bs
    (s :: ss, cout)
  | _, _ => ([], cin)

/-- Generic `n`-limb subtraction chain with borrow-in and borrow-out. -/
def subChain64 (bin : Nat) : List Nat → List Nat → List Nat × Nat
  | a :: as, y :: ys =>
    let (d, w1) := subBorrow64 bin a y
    let (ds, wout) := subChain64 w1 as ys
    (d :: ds, wout)
  | _, _ => ([], bin)

/-- Generic `n`-limb constant-time conditional select. -/
def selectChain64 (cond : Nat) : List Nat → List Nat → List Nat
  | x :: xs, y :: ys => select64 cond x y :: selectChain64 cond xs ys
  | _, _ => []

/-- Dual-carry scalar multiply-accumulate chain (`acc + x * ys`). -/
def macChain64 (h c o x : Nat) : List Nat → List Nat → List Nat × (Nat × Nat × Nat)
  | a :: acc, y :: ys =>
    let (p, h') := mulSplit64 x y
    let (z1, c') := addCarry64 c a h
    let (z, o') := addCarry64 o z1 p
    let (zs, carries) := macChain64 h' c' o' x acc ys
    (z :: zs, carries)
  | _, _ => ([], (h, c, o))

/-- Multiply-accumulate `acc + x * ys` (`n` limbs -> `n + 1` limbs). -/
def macRow64 (acc : List Nat) (x : Nat) (ys : List Nat) : List Nat :=
  let (lo, (h', c', o')) := macChain64 0 0 0 x acc ys
  let (t1, _) := addCarry64 c' h' 0
  let (top, _) := addCarry64 o' t1 0
  lo ++ [top]

/-- Schoolbook `k × n -> k + n`-limb multiplication (`acc + xs * ys` with `n`-limb `acc`). -/
def mulAcc64 : List Nat → List Nat → List Nat → List Nat
  | acc, [], _ => acc
  | acc, x :: xs, ys =>
    let row := macRow64 acc x ys
    limb row 0 :: mulAcc64 row.tail xs ys

/-- `6×6 -> 12`-limb schoolbook multiplication (`36` `mulSplit64`s). -/
def mul6x6 (a b : List Nat) : List Nat :=
  mulAcc64 [0, 0, 0, 0, 0, 0] (a.take 6) (b.take 6)

end

/-! ## 2. Positional Evaluation & Homomorphism Lemmas -/

public section

@[simp] theorem evalSat_nil : evalSat [] = 0 := rfl

@[simp] theorem evalSat_cons (x : Nat) (xs : List Nat) :
    evalSat (x :: xs) = x + 2 ^ 64 * evalSat xs := rfl

@[simp] theorem evalBv64_nil : evalBv64 [] = 0 := rfl

@[simp] theorem evalBv64_cons (x : BitVec 64) (xs : List (BitVec 64)) :
    evalBv64 (x :: xs) = x.toNat + 2 ^ 64 * evalBv64 xs := rfl

@[simp] theorem bvToLimbs64_nil : bvToLimbs64 [] = [] := rfl

@[simp] theorem bvToLimbs64_cons (x : BitVec 64) (xs : List (BitVec 64)) :
    bvToLimbs64 (x :: xs) = x.toNat :: bvToLimbs64 xs := rfl

@[simp] theorem bvToLimbs64_length (xs : List (BitVec 64)) :
    (bvToLimbs64 xs).length = xs.length :=
  List.length_map _

theorem W64Pow_eq_two_pow (n : Nat) : W64Pow n = 2 ^ (64 * n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [W64Pow, ih, ← Nat.pow_add]
    congr 1; omega

theorem evalSat_append :
    ∀ (xs ys : List Nat), evalSat (xs ++ ys) = evalSat xs + W64Pow xs.length * evalSat ys
  | [], ys => by simp [W64Pow]
  | x :: xs, ys => by
    simp only [List.cons_append, List.length_cons, evalSat_cons, W64Pow, evalSat_append xs ys]
    generalize (2 : Nat) ^ 64 = B; grind

theorem evalBv64_eq_evalSat (xs : List (BitVec 64)) :
    evalBv64 xs = evalSat (bvToLimbs64 xs) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [evalBv64, bvToLimbs64, ih]

theorem limbs64_bvToLimbs64 (xs : List (BitVec 64)) :
    Limbs64 xs.length (bvToLimbs64 xs) := by
  refine ⟨by simp [bvToLimbs64], ?_⟩
  intro y hy
  simp only [bvToLimbs64, List.mem_map] at hy
  rcases hy with ⟨b, _, rfl⟩
  exact b.isLt

theorem bvToLimbs64_limbs64ToBv {n : Nat} {xs : List Nat} (h : Limbs64 n xs) :
    bvToLimbs64 (limbs64ToBv xs) = xs := by
  have hb := h.2
  clear h n
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx : x < 2 ^ 64 := hb x (.head _)
    have hrest : ∀ y ∈ rest, y < 2 ^ 64 := fun y hy => hb y (.tail _ hy)
    have ih' := ih hrest
    dsimp only [bvToLimbs64, limbs64ToBv] at ih' ⊢
    simp only [List.map_cons, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, ih']

theorem digit_pack_lt {d B hi R : Nat} (hd : d < B) (hhi : hi < R) :
    d + B * hi < B * R := by
  have h1 : d + B * hi < B + B * hi := Nat.add_lt_add_right hd _
  have h2 : B + B * hi ≤ B * R := by
    rw [Nat.add_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left B hhi
  exact Nat.lt_of_lt_of_le h1 h2

theorem evalSat_lt_W64Pow :
    ∀ {n : Nat} {xs : List Nat}, Limbs64 n xs → evalSat xs < W64Pow n
  | 0, [], _ => by decide
  | 0, _ :: _, ⟨hlen, _⟩ => by simp at hlen
  | _ + 1, [], ⟨hlen, _⟩ => by simp at hlen
  | _ + 1, x :: xs, ⟨hlen, hb⟩ =>
    digit_pack_lt (hb x (.head _))
      (evalSat_lt_W64Pow ⟨Nat.succ.inj hlen, fun y hy => hb y (.tail _ hy)⟩)

theorem evalBv64_lt_W64Pow (xs : List (BitVec 64)) :
    evalBv64 xs < W64Pow xs.length := by
  rw [evalBv64_eq_evalSat]
  exact evalSat_lt_W64Pow (limbs64_bvToLimbs64 xs)

theorem evalSat_lt_pow {n : Nat} {xs : List Nat} (h : Limbs64 n xs) :
    evalSat xs < 2 ^ (64 * n) := by
  rw [← W64Pow_eq_two_pow]
  exact evalSat_lt_W64Pow h

theorem eq_of_limbs64_evalSat_eq :
    ∀ {n : Nat} {xs ys : List Nat},
      Limbs64 n xs → Limbs64 n ys → evalSat xs = evalSat ys → xs = ys
  | 0, [], [], _, _, _ => rfl
  | 0, _ :: _, _, ⟨hlen, _⟩, _, _ => by simp at hlen
  | 0, [], _ :: _, _, ⟨hlen, _⟩, _ => by simp at hlen
  | _ + 1, [], _, ⟨hlen, _⟩, _, _ => by simp at hlen
  | _ + 1, _ :: _, [], _, ⟨hlen, _⟩, _ => by simp at hlen
  | _ + 1, x :: xs, y :: ys, ⟨hlenx, hbx⟩, ⟨hleny, hby⟩, hev => by
    have hx : x < 2 ^ 64 := hbx x (.head _)
    have hy : y < 2 ^ 64 := hby y (.head _)
    dsimp only [evalSat] at hev
    have hlo : x = y := by
      have h1 : (x + 2 ^ 64 * evalSat xs) % 2 ^ 64 = x := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      have h2 : (y + 2 ^ 64 * evalSat ys) % 2 ^ 64 = y := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
      rw [hev] at h1; exact h1.symm.trans h2
    subst hlo
    have hhi : evalSat xs = evalSat ys :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2 ^ 64) (Nat.add_left_cancel hev)
    exact congrArg (x :: ·) (eq_of_limbs64_evalSat_eq
      ⟨Nat.succ.inj hlenx, fun z hz => hbx z (.tail _ hz)⟩
      ⟨Nat.succ.inj hleny, fun z hz => hby z (.tail _ hz)⟩ hhi)

theorem B2_eq : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by rw [← Nat.pow_add]
theorem B3_eq : (2 : Nat) ^ 64 * (2 ^ 64 * 2 ^ 64) = 2 ^ 192 := by
  rw [← Nat.pow_add, ← Nat.pow_add]
theorem B4_eq : (2 : Nat) ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) = 2 ^ 256 := by
  rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]

theorem evalSat4_def (x0 x1 x2 x3 : Nat) :
    evalSat [x0, x1, x2, x3] = x0 + 2 ^ 64 * (x1 + 2 ^ 64 * (x2 + 2 ^ 64 * x3)) := by
  dsimp only [evalSat]; rw [Nat.mul_zero, Nat.add_zero]

theorem evalSat5_def (x0 x1 x2 x3 x4 : Nat) :
    evalSat [x0, x1, x2, x3, x4] =
      x0 + 2 ^ 64 * (x1 + 2 ^ 64 * (x2 + 2 ^ 64 * (x3 + 2 ^ 64 * x4))) := by
  dsimp only [evalSat]; rw [Nat.mul_zero, Nat.add_zero]

theorem evalSat8_def (x0 x1 x2 x3 x4 x5 x6 x7 : Nat) :
    evalSat [x0, x1, x2, x3, x4, x5, x6, x7] =
      x0 + 2 ^ 64 * (x1 + 2 ^ 64 * (x2 + 2 ^ 64 * (x3 +
        2 ^ 64 * (x4 + 2 ^ 64 * (x5 + 2 ^ 64 * (x6 + 2 ^ 64 * x7)))))) := by
  dsimp only [evalSat]; rw [Nat.mul_zero, Nat.add_zero]

theorem limbs64_append {m n : Nat} {xs ys : List Nat}
    (hx : Limbs64 m xs) (hy : Limbs64 n ys) : Limbs64 (m + n) (xs ++ ys) := by
  refine ⟨by rw [List.length_append, hx.1, hy.1], fun z hz => ?_⟩
  rcases List.mem_append.mp hz with h1 | h2
  · exact hx.2 z h1
  · exact hy.2 z h2

theorem limbs64_take {m : Nat} (k : Nat) {xs : List Nat} (h : Limbs64 m xs) (hk : k ≤ m) :
    Limbs64 k (xs.take k) :=
  ⟨by rw [List.length_take, h.1]; omega, fun z hz => h.2 z (List.mem_of_mem_take hz)⟩

theorem limbs64_drop :
    ∀ (k : Nat) {m : Nat} {xs : List Nat}, Limbs64 m xs → k ≤ m → Limbs64 (m - k) (xs.drop k)
  | 0, _, _, h, _ => h
  | _ + 1, 0, _, _, hk => by omega
  | _ + 1, _ + 1, [], ⟨hlen, _⟩, _ => by simp at hlen
  | k + 1, m + 1, _ :: xs, ⟨hlen, hb⟩, hk => by
    dsimp only [List.drop]
    have hxs : Limbs64 m xs := ⟨Nat.succ.inj hlen, fun z hz => hb z (.tail _ hz)⟩
    simpa [Nat.succ_sub_succ_eq_sub] using limbs64_drop k hxs (by omega)

theorem take_of_limbs64 {n : Nat} {xs : List Nat} (h : Limbs64 n xs) : xs.take n = xs :=
  List.take_of_length_le (Nat.le_of_eq h.1)

theorem limbs64_4_unpack {xs : List Nat} (h : Limbs64 4 xs) :
    ∃ x0 x1 x2 x3,
      xs = [x0, x1, x2, x3] ∧
      x0 < 2 ^ 64 ∧ x1 < 2 ^ 64 ∧ x2 < 2 ^ 64 ∧ x3 < 2 ^ 64 := by
  rcases h with ⟨hlen, hb⟩
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hlen
  exact ⟨x0, x1, x2, x3, rfl,
    hb x0 (by simp), hb x1 (by simp), hb x2 (by simp), hb x3 (by simp)⟩

theorem limbs64_5_unpack {xs : List Nat} (h : Limbs64 5 xs) :
    ∃ x0 x1 x2 x3 x4,
      xs = [x0, x1, x2, x3, x4] ∧
      x0 < 2 ^ 64 ∧ x1 < 2 ^ 64 ∧ x2 < 2 ^ 64 ∧ x3 < 2 ^ 64 ∧ x4 < 2 ^ 64 := by
  rcases h with ⟨hlen, hb⟩
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  exact ⟨x0, x1, x2, x3, x4, rfl,
    hb x0 (by simp), hb x1 (by simp), hb x2 (by simp), hb x3 (by simp), hb x4 (by simp)⟩

theorem limbs64_8_unpack {xs : List Nat} (h : Limbs64 8 xs) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7,
      xs = [x0, x1, x2, x3, x4, x5, x6, x7] ∧
      x0 < 2 ^ 64 ∧ x1 < 2 ^ 64 ∧ x2 < 2 ^ 64 ∧ x3 < 2 ^ 64 ∧
      x4 < 2 ^ 64 ∧ x5 < 2 ^ 64 ∧ x6 < 2 ^ 64 ∧ x7 < 2 ^ 64 := by
  rcases h with ⟨hlen, hb⟩
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3,
    _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl,
    hb x0 (by simp), hb x1 (by simp), hb x2 (by simp), hb x3 (by simp),
    hb x4 (by simp), hb x5 (by simp), hb x6 (by simp), hb x7 (by simp)⟩

theorem select64_zero_mul (c k : Nat) (hc : c ≤ 1) : select64 c 0 k = k * c := by
  cases c with
  | zero => simp [select64]
  | succ c' =>
    have h0 : c' = 0 := by omega
    subst h0; simp [select64]

/-! ## 3. Word & Chain Specifications -/

theorem mulSplit64_spec (a b : Nat) :
    (mulSplit64 a b).1 < 2 ^ 64 ∧
    (mulSplit64 a b).1 + 2 ^ 64 * (mulSplit64 a b).2 = a * b :=
  ⟨Nat.mod_lt _ (by decide), Nat.mod_add_div (a * b) (2 ^ 64)⟩

theorem mulSplit64_hi_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (mulSplit64 a b).2 < 2 ^ 64 :=
  Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt ha hb)

theorem mulSplit64_eq {a b lo hi : Nat} (h : mulSplit64 a b = (lo, hi)) :
    lo < 2 ^ 64 ∧ lo + 2 ^ 64 * hi = a * b := by
  have hs := mulSplit64_spec a b; rw [h] at hs; exact hs

theorem addCarry64_spec (c a b : Nat) :
    (addCarry64 c a b).1 < 2 ^ 64 ∧
    (addCarry64 c a b).1 + 2 ^ 64 * (addCarry64 c a b).2 = c + a + b :=
  ⟨Nat.mod_lt _ (by decide), Nat.mod_add_div (c + a + b) (2 ^ 64)⟩

theorem addCarry64_carry_le_one (c a b : Nat) (hc : c ≤ 1) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (addCarry64 c a b).2 ≤ 1 := by
  dsimp only [addCarry64]; omega

theorem addCarry64_eq {c a b s cout : Nat} (h : addCarry64 c a b = (s, cout)) :
    s < 2 ^ 64 ∧ s + 2 ^ 64 * cout = c + a + b := by
  have hs := addCarry64_spec c a b; rw [h] at hs; exact hs

theorem addCarry64_eq_le {c a b s cout : Nat} (h : addCarry64 c a b = (s, cout))
    (hc : c ≤ 1) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    s < 2 ^ 64 ∧ cout ≤ 1 ∧ s + 2 ^ 64 * cout = c + a + b := by
  have hs := addCarry64_spec c a b
  have hle := addCarry64_carry_le_one c a b hc ha hb
  rw [h] at hs hle
  exact ⟨hs.1, hle, hs.2⟩

theorem subBorrow64_spec (b a y : Nat) (hb : b ≤ 1) (ha : a < 2 ^ 64) (hy : y < 2 ^ 64) :
    (subBorrow64 b a y).1 < 2 ^ 64 ∧
    (subBorrow64 b a y).2 ≤ 1 ∧
    (subBorrow64 b a y).1 + y + b = a + (subBorrow64 b a y).2 * 2 ^ 64 := by
  dsimp only [subBorrow64]; split <;> omega

theorem subBorrow64_borrow_iff (b a y : Nat) :
    (subBorrow64 b a y).2 = 0 ↔ y + b ≤ a := by
  dsimp only [subBorrow64]; split <;> simp [*]

theorem subBorrow64_eq {b a y d w : Nat} (h : subBorrow64 b a y = (d, w))
    (hb : b ≤ 1) (ha : a < 2 ^ 64) (hy : y < 2 ^ 64) :
    d < 2 ^ 64 ∧ w ≤ 1 ∧ d + y + b = a + w * 2 ^ 64 := by
  have hs := subBorrow64_spec b a y hb ha hy
  rw [h] at hs
  exact hs

theorem addChain64_spec :
    ∀ {n : Nat} {cin : Nat} {xs ys : List Nat},
      cin ≤ 1 → Limbs64 n xs → Limbs64 n ys →
      Limbs64 n (addChain64 cin xs ys).1 ∧
      (addChain64 cin xs ys).2 ≤ 1 ∧
      evalSat (addChain64 cin xs ys).1 + W64Pow n * (addChain64 cin xs ys).2 =
        cin + evalSat xs + evalSat ys
  | 0, cin, [], [], hcin, _, _ => by simp [addChain64, Limbs64, W64Pow, hcin]
  | 0, _, _ :: _, _, _, ⟨hlen, _⟩, _ => by simp at hlen
  | 0, _, [], _ :: _, _, _, ⟨hlen, _⟩ => by simp at hlen
  | _ + 1, _, [], _, _, ⟨hlen, _⟩, _ => by simp at hlen
  | _ + 1, _, _ :: _, [], _, _, ⟨hlen, _⟩ => by simp at hlen
  | n + 1, cin, x :: xs, y :: ys, hcin, ⟨hlx, hbx⟩, ⟨hly, hby⟩ => by
    have hx : x < 2 ^ 64 := hbx x (.head _)
    have hy : y < 2 ^ 64 := hby y (.head _)
    have hxs : Limbs64 n xs := ⟨Nat.succ.inj hlx, fun z hz => hbx z (.tail _ hz)⟩
    have hys : Limbs64 n ys := ⟨Nat.succ.inj hly, fun z hz => hby z (.tail _ hz)⟩
    dsimp only [addChain64]
    rcases h0 : addCarry64 cin x y with ⟨s, c1⟩
    have hs_spec := addCarry64_spec cin x y
    have hc1_le := addCarry64_carry_le_one cin x y hcin hx hy
    rw [h0] at hs_spec hc1_le; rcases hs_spec with ⟨hs_lt, hs_eq⟩
    dsimp only at hs_lt hs_eq hc1_le
    rcases hrec : addChain64 c1 xs ys with ⟨ss, cout⟩
    have ih := addChain64_spec hc1_le hxs hys
    rw [hrec] at ih; rcases ih with ⟨hss_limbs, hcout_le, hss_eq⟩
    dsimp only at hss_limbs hcout_le hss_eq ⊢
    refine ⟨⟨by simp [hss_limbs.1], fun z hz => ?_⟩, hcout_le, ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hmem
      · exact hs_lt
      · exact hss_limbs.2 z hmem
    · dsimp only [evalSat, W64Pow]
      generalize (2 : Nat) ^ 64 = B at hs_eq ⊢
      generalize W64Pow n = Wn at hss_eq ⊢
      clear hbx hby hxs hys h0 hrec hss_limbs hs_lt hc1_le hcout_le hcin hx hy hlx hly
      grind

theorem subChain64_spec :
    ∀ {n : Nat} {bin : Nat} {xs ys : List Nat},
      bin ≤ 1 → Limbs64 n xs → Limbs64 n ys →
      Limbs64 n (subChain64 bin xs ys).1 ∧
      (subChain64 bin xs ys).2 ≤ 1 ∧
      evalSat (subChain64 bin xs ys).1 + evalSat ys + bin =
        evalSat xs + (subChain64 bin xs ys).2 * W64Pow n
  | 0, bin, [], [], hbin, _, _ => by simp [subChain64, Limbs64, W64Pow, hbin]
  | 0, _, _ :: _, _, _, ⟨hlen, _⟩, _ => by simp at hlen
  | 0, _, [], _ :: _, _, _, ⟨hlen, _⟩ => by simp at hlen
  | _ + 1, _, [], _, _, ⟨hlen, _⟩, _ => by simp at hlen
  | _ + 1, _, _ :: _, [], _, _, ⟨hlen, _⟩ => by simp at hlen
  | n + 1, bin, x :: xs, y :: ys, hbin, ⟨hlx, hbx⟩, ⟨hly, hby⟩ => by
    have hx : x < 2 ^ 64 := hbx x (.head _)
    have hy : y < 2 ^ 64 := hby y (.head _)
    have hxs : Limbs64 n xs := ⟨Nat.succ.inj hlx, fun z hz => hbx z (.tail _ hz)⟩
    have hys : Limbs64 n ys := ⟨Nat.succ.inj hly, fun z hz => hby z (.tail _ hz)⟩
    dsimp only [subChain64]
    rcases h0 : subBorrow64 bin x y with ⟨d, w1⟩
    have hd_spec := subBorrow64_spec bin x y hbin hx hy
    rw [h0] at hd_spec; rcases hd_spec with ⟨hd_lt, hw1_le, hd_eq⟩
    dsimp only at hd_lt hw1_le hd_eq
    rcases hrec : subChain64 w1 xs ys with ⟨ds, wout⟩
    have ih := subChain64_spec hw1_le hxs hys
    rw [hrec] at ih; rcases ih with ⟨hds_limbs, hwout_le, hds_eq⟩
    dsimp only at hds_limbs hwout_le hds_eq ⊢
    refine ⟨⟨by simp [hds_limbs.1], fun z hz => ?_⟩, hwout_le, ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hmem
      · exact hd_lt
      · exact hds_limbs.2 z hmem
    · dsimp only [evalSat, W64Pow]
      generalize (2 : Nat) ^ 64 = B at hd_eq ⊢
      generalize W64Pow n = Wn at hds_eq ⊢
      clear hbx hby hxs hys h0 hrec hds_limbs hd_lt hw1_le hwout_le hbin hx hy hlx hly
      grind

theorem selectChain64_eq :
    ∀ {n : Nat} (cond : Nat) {xs ys : List Nat},
      xs.length = n → ys.length = n →
      selectChain64 cond xs ys = if cond = 0 then xs else ys
  | 0, cond, [], [], _, _ => by by_cases h : cond = 0 <;> simp [selectChain64, h]
  | 0, _, _ :: _, _, hlen, _ => by simp at hlen
  | 0, _, [], _ :: _, _, hlen => by simp at hlen
  | _ + 1, _, [], _, hlen, _ => by simp at hlen
  | _ + 1, _, _ :: _, [], _, hlen => by simp at hlen
  | _ + 1, cond, x :: xs, y :: ys, hlx, hly => by
    have ih := selectChain64_eq cond (Nat.succ.inj hlx) (Nat.succ.inj hly)
    dsimp only [selectChain64, select64]; rw [ih]
    by_cases h : cond = 0 <;> simp [h]

theorem subChain64_borrow_iff {n : Nat} {xs ys : List Nat}
    (hx : Limbs64 n xs) (hy : Limbs64 n ys) :
    (subChain64 0 xs ys).2 = 0 ↔ evalSat ys ≤ evalSat xs := by
  have ⟨hd_limbs, hw_le, heq⟩ := subChain64_spec (Nat.zero_le 1) hx hy
  rw [Nat.add_zero] at heq
  have hd_lt : evalSat (subChain64 0 xs ys).1 < W64Pow n := evalSat_lt_W64Pow hd_limbs
  generalize evalSat (subChain64 0 xs ys).1 = D at hd_lt heq
  generalize evalSat xs = X at heq ⊢
  generalize evalSat ys = Y at heq ⊢
  generalize (subChain64 0 xs ys).2 = W at hw_le heq ⊢
  generalize W64Pow n = R at hd_lt heq
  clear hx hy hd_limbs
  refine ⟨fun h0 => ?_, fun hle => ?_⟩
  · rw [h0, Nat.zero_mul, Nat.add_zero] at heq; omega
  · rcases W with _ | w'
    · rfl
    · have hw' : w' = 0 := by omega
      subst hw'; rw [Nat.one_mul] at heq; omega

theorem macChain64_spec :
    ∀ {n : Nat} {h c o x : Nat} {acc ys : List Nat},
      h < 2 ^ 64 → c ≤ 1 → o ≤ 1 → x < 2 ^ 64 →
      Limbs64 n acc → Limbs64 n ys →
      Limbs64 n (macChain64 h c o x acc ys).1 ∧
      (macChain64 h c o x acc ys).2.1 < 2 ^ 64 ∧
      (macChain64 h c o x acc ys).2.2.1 ≤ 1 ∧
      (macChain64 h c o x acc ys).2.2.2 ≤ 1 ∧
      evalSat (macChain64 h c o x acc ys).1 +
          W64Pow n * ((macChain64 h c o x acc ys).2.1 +
            (macChain64 h c o x acc ys).2.2.1 + (macChain64 h c o x acc ys).2.2.2) =
        evalSat acc + h + c + o + x * evalSat ys
  | 0, h, c, o, _, [], [], hh, hc, ho, _, _, _ => by
    simp only [macChain64, Limbs64, List.length_nil, List.not_mem_nil, false_implies,
      implies_true, and_self, W64Pow, Nat.one_mul, evalSat_nil, Nat.mul_zero, Nat.add_zero]
    exact ⟨trivial, hh, hc, ho, by omega⟩
  | 0, _, _, _, _, _ :: _, _, _, _, _, _, ⟨hlen, _⟩, _ => by simp at hlen
  | 0, _, _, _, _, [], _ :: _, _, _, _, _, _, ⟨hlen, _⟩ => by simp at hlen
  | _ + 1, _, _, _, _, [], _, _, _, _, _, ⟨hlen, _⟩, _ => by simp at hlen
  | _ + 1, _, _, _, _, _ :: _, [], _, _, _, _, _, ⟨hlen, _⟩ => by simp at hlen
  | n + 1, h, c, o, x, a :: acc, y :: ys, hh, hc, ho, hx, ⟨hla, hba⟩, ⟨hly, hby⟩ => by
    have ha : a < 2 ^ 64 := hba a (.head _)
    have hy : y < 2 ^ 64 := hby y (.head _)
    have hacc : Limbs64 n acc := ⟨Nat.succ.inj hla, fun z hz => hba z (.tail _ hz)⟩
    have hys : Limbs64 n ys := ⟨Nat.succ.inj hly, fun z hz => hby z (.tail _ hz)⟩
    dsimp only [macChain64]
    rcases hm : mulSplit64 x y with ⟨p, h'⟩
    have hp_spec := mulSplit64_spec x y
    have hh'_lt := mulSplit64_hi_lt hx hy
    rw [hm] at hp_spec hh'_lt; rcases hp_spec with ⟨hp_lt, hp_eq⟩
    dsimp only at hp_lt hp_eq hh'_lt
    rcases fa1 : addCarry64 c a h with ⟨z1, c'⟩
    have hz1_spec := addCarry64_spec c a h
    have hc'_le := addCarry64_carry_le_one c a h hc ha hh
    rw [fa1] at hz1_spec hc'_le; rcases hz1_spec with ⟨hz1_lt, hz1_eq⟩
    dsimp only at hz1_lt hz1_eq hc'_le
    rcases fa2 : addCarry64 o z1 p with ⟨z, o'⟩
    have hz_spec := addCarry64_spec o z1 p
    have ho'_le := addCarry64_carry_le_one o z1 p ho hz1_lt hp_lt
    rw [fa2] at hz_spec ho'_le; rcases hz_spec with ⟨hz_lt, hz_eq⟩
    dsimp only at hz_lt hz_eq ho'_le
    rcases frec : macChain64 h' c' o' x acc ys with ⟨zs, ⟨hf, cf, of_⟩⟩
    have ih := macChain64_spec hh'_lt hc'_le ho'_le hx hacc hys
    rw [frec] at ih; rcases ih with ⟨hzs_limbs, hhf, hcf, hof, hzs_eq⟩
    dsimp only at hzs_limbs hhf hcf hof hzs_eq ⊢
    refine ⟨⟨by simp [hzs_limbs.1], fun w hw => ?_⟩, hhf, hcf, hof, ?_⟩
    · rcases List.mem_cons.mp hw with rfl | hmem
      · exact hz_lt
      · exact hzs_limbs.2 w hmem
    · dsimp only [evalSat, W64Pow]
      generalize (2 : Nat) ^ 64 = B at hp_eq hz1_eq hz_eq ⊢
      generalize W64Pow n = Wn at hzs_eq ⊢
      clear hba hby hacc hys hm fa1 fa2 frec hzs_limbs
        hh hc ho hx ha hy hp_lt hh'_lt hz1_lt hc'_le hz_lt ho'_le hhf hcf hof hla hly
      grind

theorem drop_carry_lt {c B lo rhs : Nat} (heq : lo + B * c = rhs) (hlt : rhs < B) :
    lo = rhs := by
  cases c with
  | zero => simpa using heq
  | succ c' =>
    have hge : B ≤ B * (c' + 1) := Nat.le_mul_of_pos_right B (Nat.succ_pos c')
    omega

theorem mul_add_lt_mul {A R b B acc : Nat}
    (hA : A < R) (hb : b < B) (hacc : acc < R) :
    A * b + acc < R * B := by
  have h1 : A * b + acc < R * b + R :=
    Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_of_lt hA)) hacc
  have h2 : R * b + R ≤ R * B := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left R hb
  exact Nat.lt_of_lt_of_le h1 h2

theorem macRow64_spec {n : Nat} {acc ys : List Nat} {x : Nat}
    (hacc : Limbs64 n acc) (hx : x < 2 ^ 64) (hys : Limbs64 n ys) :
    Limbs64 (n + 1) (macRow64 acc x ys) ∧
    evalSat (macRow64 acc x ys) = evalSat acc + x * evalSat ys := by
  dsimp only [macRow64]
  have hm := macChain64_spec (by decide : 0 < 2 ^ 64) (Nat.zero_le 1) (Nat.zero_le 1) hx hacc hys
  rcases hmc : macChain64 0 0 0 x acc ys with ⟨lo, ⟨h', c', o'⟩⟩
  rw [hmc] at hm; rcases hm with ⟨hlo_limbs, hh'_lt, hc'_le, ho'_le, hlo_eq⟩
  dsimp only at hlo_limbs hh'_lt hc'_le ho'_le hlo_eq ⊢
  rcases fa1 : addCarry64 c' h' 0 with ⟨t1, k1⟩
  have ht1_spec := addCarry64_spec c' h' 0
  rw [fa1] at ht1_spec; rcases ht1_spec with ⟨ht1_lt, ht1_eq⟩
  rcases fa2 : addCarry64 o' t1 0 with ⟨top, k2⟩
  have htop_spec := addCarry64_spec o' t1 0
  rw [fa2] at htop_spec; rcases htop_spec with ⟨htop_lt, htop_eq⟩
  dsimp only at ht1_lt ht1_eq htop_lt htop_eq ⊢
  have htop_limbs : Limbs64 1 [top] := ⟨rfl, fun z hz => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; subst hz; exact htop_lt⟩
  refine ⟨limbs64_append hlo_limbs htop_limbs, ?_⟩
  rw [evalSat_append, hlo_limbs.1]; dsimp only [evalSat]; rw [Nat.mul_zero, Nat.add_zero]
  have hrhs_lt : evalSat acc + x * evalSat ys < 2 ^ 64 * W64Pow n := by
    rw [Nat.mul_comm x (evalSat ys), Nat.mul_comm (2 ^ 64) (W64Pow n)]
    have h1 : evalSat acc + evalSat ys * x < W64Pow n + W64Pow n * x :=
      Nat.add_lt_add_of_lt_of_le (evalSat_lt_W64Pow hacc)
        (Nat.mul_le_mul_right x (Nat.le_of_lt (evalSat_lt_W64Pow hys)))
    have h2 : W64Pow n + W64Pow n * x ≤ W64Pow n * 2 ^ 64 := by
      rw [Nat.add_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hx
    exact Nat.lt_of_lt_of_le h1 h2
  have halg : (evalSat lo + W64Pow n * top) + (2 ^ 64 * W64Pow n) * (k1 + k2) =
      evalSat acc + x * evalSat ys := by
    generalize (2 : Nat) ^ 64 = B at ht1_eq htop_eq ⊢
    generalize W64Pow n = Wn at hlo_eq ⊢
    clear hacc hx hys hmc hlo_limbs hh'_lt hc'_le ho'_le fa1 ht1_lt fa2 htop_lt
      htop_limbs hrhs_lt
    grind
  exact drop_carry_lt halg hrhs_lt

theorem mulAcc64_spec :
    ∀ {k n : Nat} {acc xs ys : List Nat},
      Limbs64 n acc → Limbs64 k xs → Limbs64 n ys →
      Limbs64 (k + n) (mulAcc64 acc xs ys) ∧
      evalSat (mulAcc64 acc xs ys) = evalSat acc + evalSat xs * evalSat ys
  | 0, _, acc, [], _, hacc, _, _ => by
    dsimp only [mulAcc64, evalSat]
    rw [Nat.zero_add, Nat.zero_mul, Nat.add_zero]
    exact ⟨hacc, rfl⟩
  | 0, _, _, _ :: _, _, _, ⟨hlen, _⟩, _ => by simp at hlen
  | _ + 1, _, _, [], _, _, ⟨hlen, _⟩, _ => by simp at hlen
  | k + 1, n, acc, x :: xs, ys, hacc, ⟨hlx, hbx⟩, hys => by
    have hx : x < 2 ^ 64 := hbx x (.head _)
    have hxs : Limbs64 k xs := ⟨Nat.succ.inj hlx, fun z hz => hbx z (.tail _ hz)⟩
    dsimp only [mulAcc64]
    have ⟨hrow_limbs, hrow_eq⟩ := macRow64_spec hacc hx hys
    rcases hrow_cases : macRow64 acc x ys with _ | ⟨r0, rtail⟩
    · rw [hrow_cases] at hrow_limbs; exact absurd hrow_limbs.1 (by simp)
    · rw [hrow_cases] at hrow_limbs hrow_eq
      have hr0 : r0 < 2 ^ 64 := hrow_limbs.2 r0 (.head _)
      have hrtail_limbs : Limbs64 n rtail :=
        ⟨by have := hrow_limbs.1; simp at this; omega, fun z hz => hrow_limbs.2 z (.tail _ hz)⟩
      have ⟨hrec_limbs, hrec_eq⟩ := mulAcc64_spec hrtail_limbs hxs hys
      dsimp only [limb, List.getD, List.getElem?_cons_zero, Option.getD, List.tail_cons]
      refine ⟨⟨by simp [hrec_limbs.1]; omega, fun z hz => ?_⟩, ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hmem
        · exact hr0
        · exact hrec_limbs.2 z hmem
      · dsimp only [evalSat] at hrow_eq ⊢
        rw [hrec_eq]
        generalize (2 : Nat) ^ 64 = B at hrow_eq ⊢
        clear hacc hlx hbx hys hx hxs hrow_cases hr0 hrow_limbs hrtail_limbs hrec_limbs hrec_eq
        grind

theorem mul6x6_spec {a b : List Nat} (ha : Limbs64 6 a) (hb : Limbs64 6 b) :
    Limbs64 12 (mul6x6 a b) ∧ evalSat (mul6x6 a b) = evalSat a * evalSat b := by
  dsimp only [mul6x6]; rw [take_of_limbs64 ha, take_of_limbs64 hb]
  have hz : Limbs64 6 [0, 0, 0, 0, 0, 0] := ⟨rfl, fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩
  have ⟨hl, heq⟩ := mulAcc64_spec hz ha hb
  have hz_ev : evalSat [0, 0, 0, 0, 0, 0] = 0 := by decide
  rw [hz_ev, Nat.zero_add] at heq
  exact ⟨hl, heq⟩

/-! ## 4. Algebraic Carry, Borrow, & MAC Identities -/

theorem add_step_alg {B W cin s0 S c0 cN a0 A b0 Bv : Nat}
    (h0 : s0 + B * c0 = cin + a0 + b0)
    (htail : S + W * cN = c0 + A + Bv) :
    (s0 + B * S) + (B * W) * cN = cin + (a0 + B * A) + (b0 + B * Bv) := by
  grind

theorem add2_alg {B cin a0 a1 b0 b1 s0 s1 c0 c1 : Nat}
    (h0 : s0 + B * c0 = cin + a0 + b0)
    (h1 : s1 + B * c1 = c0 + a1 + b1) :
    (s0 + B * s1) + (B * B) * c1 = cin + (a0 + B * a1) + (b0 + B * b1) :=
  add_step_alg h0 h1

theorem add3_alg {B cin a0 a1 a2 b0 b1 b2 s0 s1 s2 c0 c1 c2 : Nat}
    (h0 : s0 + B * c0 = cin + a0 + b0)
    (h1 : s1 + B * c1 = c0 + a1 + b1)
    (h2 : s2 + B * c2 = c1 + a2 + b2) :
    (s0 + B * (s1 + B * s2)) + (B * (B * B)) * c2 =
      cin + (a0 + B * (a1 + B * a2)) + (b0 + B * (b1 + B * b2)) :=
  add_step_alg h0 (add2_alg h1 h2)

theorem add4_alg {B a0 a1 a2 a3 b0 b1 b2 b3 s0 s1 s2 s3 c0 c1 c2 c3 : Nat}
    (h0 : s0 + B * c0 = 0 + a0 + b0)
    (h1 : s1 + B * c1 = c0 + a1 + b1)
    (h2 : s2 + B * c2 = c1 + a2 + b2)
    (h3 : s3 + B * c3 = c2 + a3 + b3) :
    (s0 + B * (s1 + B * (s2 + B * s3))) + (B * (B * (B * B))) * c3 =
      (a0 + B * (a1 + B * (a2 + B * a3))) + (b0 + B * (b1 + B * (b2 + B * b3))) := by
  simpa only [Nat.zero_add] using add_step_alg h0 (add3_alg h1 h2 h3)

theorem add5_alg' {B a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 s0 s1 s2 s3 s4 c0 c1 c2 c3 c4 : Nat}
    (h0 : s0 + B * c0 = 0 + a0 + b0)
    (h1 : s1 + B * c1 = c0 + a1 + b1)
    (h2 : s2 + B * c2 = c1 + a2 + b2)
    (h3 : s3 + B * c3 = c2 + a3 + b3)
    (h4 : s4 + B * c4 = c3 + a4 + b4) :
    (s0 + B * (s1 + B * (s2 + B * (s3 + B * s4)))) + (B * (B * (B * (B * B)))) * c4 =
      (a0 + B * (a1 + B * (a2 + B * (a3 + B * a4)))) +
      (b0 + B * (b1 + B * (b2 + B * (b3 + B * b4)))) := by
  simpa only [Nat.zero_add] using add_step_alg h0 (add_step_alg h1 (add3_alg h2 h3 h4))

theorem sub4_alg {B a0 a1 a2 a3 b0 b1 b2 b3 d0 d1 d2 d3 w0 w1 w2 w3 : Nat}
    (h0 : d0 + b0 + 0 = a0 + w0 * B)
    (h1 : d1 + b1 + w0 = a1 + w1 * B)
    (h2 : d2 + b2 + w1 = a2 + w2 * B)
    (h3 : d3 + b3 + w2 = a3 + w3 * B) :
    (d0 + B * (d1 + B * (d2 + B * d3))) + (b0 + B * (b1 + B * (b2 + B * b3))) =
      (a0 + B * (a1 + B * (a2 + B * a3))) + w3 * (B * (B * (B * B))) := by
  grind

theorem mulRowAcc_alg
    {B a0 a1 a2 a3 bj acc0 acc1 acc2 acc3
     l0 h0 l1 h1 l2 h2 l3 h3 u1 u2 u3 u4 o0 o1 o2 o3 o4
     cx0 cx1 cx2 cx3 cx4 ox0 ox1 ox2 ox3 : Nat}
    (hm0 : l0 + B * h0 = a0 * bj)
    (hm1 : l1 + B * h1 = a1 * bj)
    (hm2 : l2 + B * h2 = a2 * bj)
    (hm3 : l3 + B * h3 = a3 * bj)
    (hcx0 : o0 + B * cx0 = 0 + acc0 + l0)
    (hox0 : u1 + B * ox0 = 0 + acc1 + h0)
    (hcx1 : o1 + B * cx1 = cx0 + u1 + l1)
    (hox1 : u2 + B * ox1 = ox0 + acc2 + h1)
    (hcx2 : o2 + B * cx2 = cx1 + u2 + l2)
    (hox2 : u3 + B * ox2 = ox1 + acc3 + h2)
    (hcx3 : o3 + B * cx3 = cx2 + u3 + l3)
    (hox3 : u4 + B * ox3 = ox2 + h3 + 0)
    (hcx4 : o4 + B * cx4 = cx3 + u4 + 0) :
    (o0 + B * (o1 + B * (o2 + B * (o3 + B * o4)))) +
      (B * (B * (B * (B * B)))) * (ox3 + cx4) =
      (a0 + B * (a1 + B * (a2 + B * a3))) * bj +
      (acc0 + B * (acc1 + B * (acc2 + B * acc3))) := by
  have hox := add4_alg hox0 hox1 hox2 hox3
  have hcx := add5_alg' hcx0 hcx1 hcx2 hcx3 hcx4
  have hU : acc0 + B * (u1 + B * (u2 + B * (u3 + B * u4))) +
      (l0 + B * (l1 + B * (l2 + B * (l3 + B * 0)))) + (B * (B * (B * (B * B)))) * ox3 =
      acc0 + B * ((u1 + B * (u2 + B * (u3 + B * u4))) + (B * (B * (B * B))) * ox3) +
      (l0 + B * (l1 + B * (l2 + B * (l3 + B * 0)))) := by
    clear hm0 hm1 hm2 hm3 hcx0 hcx1 hcx2 hcx3 hcx4 hox0 hox1 hox2 hox3 hox hcx; grind
  calc (o0 + B * (o1 + B * (o2 + B * (o3 + B * o4)))) + (B * (B * (B * (B * B)))) * (ox3 + cx4)
      = ((o0 + B * (o1 + B * (o2 + B * (o3 + B * o4)))) + (B * (B * (B * (B * B)))) * cx4) +
          (B * (B * (B * (B * B)))) * ox3 := by
          clear hm0 hm1 hm2 hm3 hcx0 hcx1 hcx2 hcx3 hcx4 hox0 hox1 hox2 hox3 hox hcx hU; grind
    _ = acc0 + B * ((u1 + B * (u2 + B * (u3 + B * u4))) + (B * (B * (B * B))) * ox3) +
          (l0 + B * (l1 + B * (l2 + B * (l3 + B * 0)))) := by rw [hcx, hU]
    _ = acc0 + B * ((acc1 + B * (acc2 + B * acc3)) + (h0 + B * (h1 + B * (h2 + B * h3)))) +
          (l0 + B * (l1 + B * (l2 + B * (l3 + B * 0)))) := by
          rw [hox]
          clear hm0 hm1 hm2 hm3 hcx0 hcx1 hcx2 hcx3 hcx4 hox0 hox1 hox2 hox3 hox hcx hU; grind
    _ = ((l0 + B * h0) + B * ((l1 + B * h1) + B * ((l2 + B * h2) + B * (l3 + B * h3)))) +
          (acc0 + B * (acc1 + B * (acc2 + B * acc3))) := by
          clear hm0 hm1 hm2 hm3 hcx0 hcx1 hcx2 hcx3 hcx4 hox0 hox1 hox2 hox3 hox hcx hU; grind
    _ = (a0 * bj + B * (a1 * bj + B * (a2 * bj + B * (a3 * bj)))) +
          (acc0 + B * (acc1 + B * (acc2 + B * acc3))) := by rw [hm0, hm1, hm2, hm3]
    _ = (a0 + B * (a1 + B * (a2 + B * a3))) * bj +
          (acc0 + B * (acc1 + B * (acc2 + B * acc3))) := by
          clear hm0 hm1 hm2 hm3 hcx0 hcx1 hcx2 hcx3 hcx4 hox0 hox1 hox2 hox3 hox hcx hU; grind

theorem add4_spec {a b : List Nat} (ha : Limbs64 4 a) (hb : Limbs64 4 b) :
    Limbs64 4 (add4 a b).1 ∧
    (add4 a b).2 ≤ 1 ∧
    evalSat (add4 a b).1 + 2 ^ 256 * (add4 a b).2 = evalSat a + evalSat b := by
  obtain ⟨a0, a1, a2, a3, rfl, ha0, ha1, ha2, ha3⟩ := limbs64_4_unpack ha
  obtain ⟨b0, b1, b2, b3, rfl, hb0, hb1, hb2, hb3⟩ := limbs64_4_unpack hb
  dsimp only [add4, limb, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD]
  rcases h0 : addCarry64 0 a0 b0 with ⟨s0, c0⟩
  obtain ⟨hs0, hc0, he0⟩ := addCarry64_eq_le h0 (Nat.zero_le 1) ha0 hb0
  rcases h1 : addCarry64 c0 a1 b1 with ⟨s1, c1⟩
  obtain ⟨hs1, hc1, he1⟩ := addCarry64_eq_le h1 hc0 ha1 hb1
  rcases h2 : addCarry64 c1 a2 b2 with ⟨s2, c2⟩
  obtain ⟨hs2, hc2, he2⟩ := addCarry64_eq_le h2 hc1 ha2 hb2
  rcases h3 : addCarry64 c2 a3 b3 with ⟨s3, c3⟩
  obtain ⟨hs3, hc3, he3⟩ := addCarry64_eq_le h3 hc2 ha3 hb3
  dsimp only
  refine ⟨⟨rfl, ?_⟩, hc3, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · rw [evalSat4_def, evalSat4_def, evalSat4_def, ← B4_eq]
    exact add4_alg he0 he1 he2 he3

theorem sub4_spec {a b : List Nat} (ha : Limbs64 4 a) (hb : Limbs64 4 b) :
    Limbs64 4 (sub4 a b).1 ∧
    (sub4 a b).2 ≤ 1 ∧
    evalSat (sub4 a b).1 + evalSat b = evalSat a + (sub4 a b).2 * 2 ^ 256 ∧
    ((sub4 a b).2 = 0 ↔ evalSat b ≤ evalSat a) := by
  obtain ⟨a0, a1, a2, a3, rfl, ha0, ha1, ha2, ha3⟩ := limbs64_4_unpack ha
  obtain ⟨b0, b1, b2, b3, rfl, hb0, hb1, hb2, hb3⟩ := limbs64_4_unpack hb
  dsimp only [sub4, limb, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD]
  rcases h0 : subBorrow64 0 a0 b0 with ⟨d0, w0⟩
  obtain ⟨hd0, hw0, he0⟩ := subBorrow64_eq h0 (Nat.zero_le 1) ha0 hb0
  rcases h1 : subBorrow64 w0 a1 b1 with ⟨d1, w1⟩
  obtain ⟨hd1, hw1, he1⟩ := subBorrow64_eq h1 hw0 ha1 hb1
  rcases h2 : subBorrow64 w1 a2 b2 with ⟨d2, w2⟩
  obtain ⟨hd2, hw2, he2⟩ := subBorrow64_eq h2 hw1 ha2 hb2
  rcases h3 : subBorrow64 w2 a3 b3 with ⟨d3, w3⟩
  obtain ⟨hd3, hw3, he3⟩ := subBorrow64_eq h3 hw2 ha3 hb3
  dsimp only
  have hlimbs : Limbs64 4 [d0, d1, d2, d3] := by
    refine ⟨rfl, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hlt : evalSat [d0, d1, d2, d3] < 2 ^ 256 := evalSat_lt_pow hlimbs
  have heq : evalSat [d0, d1, d2, d3] + evalSat [b0, b1, b2, b3] =
      evalSat [a0, a1, a2, a3] + w3 * 2 ^ 256 := by
    rw [evalSat4_def, evalSat4_def, evalSat4_def, ← B4_eq]
    exact sub4_alg he0 he1 he2 he3
  refine ⟨hlimbs, hw3, heq, ?_⟩
  generalize evalSat [d0, d1, d2, d3] = D at hlt heq
  generalize evalSat [a0, a1, a2, a3] = A at heq ⊢
  generalize evalSat [b0, b1, b2, b3] = Bv at heq ⊢
  generalize (2 : Nat) ^ 256 = R at hlt heq
  clear ha hb ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 h0 h1 h2 h3 hd0 hd1 hd2 hd3 hw0 hw1 hw2
    he0 he1 he2 he3 hlimbs
  constructor
  · intro hw3_0; rw [hw3_0, Nat.zero_mul, Nat.add_zero] at heq; omega
  · intro hle
    cases w3 with
    | zero => rfl
    | succ w' =>
      have hw' : w' = 0 := by omega
      subst hw'; rw [Nat.one_mul] at heq; omega

theorem addScalar4_spec {a : List Nat} {k : Nat} (ha : Limbs64 4 a) (hk : k < 2 ^ 64) :
    Limbs64 4 (addScalar4 a k).1 ∧
    (addScalar4 a k).2 ≤ 1 ∧
    evalSat (addScalar4 a k).1 + 2 ^ 256 * (addScalar4 a k).2 = evalSat a + k := by
  have heq : addScalar4 a k = add4 a [k, 0, 0, 0] := rfl
  rw [heq]
  have hk4 : Limbs64 4 [k, 0, 0, 0] := by
    refine ⟨rfl, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hk
    all_goals decide
  have ⟨hl, hc, hv⟩ := add4_spec ha hk4
  have hevk : evalSat [k, 0, 0, 0] = k := by rw [evalSat4_def]; simp
  rw [hevk] at hv
  exact ⟨hl, hc, hv⟩

theorem addScalar4_carry1_limb0_lt {u : List Nat} {k : Nat}
    (hu : Limbs64 4 u) (hk : k < 2 ^ 64) (hc : (addScalar4 u k).2 ≠ 0) :
    limb (addScalar4 u k).1 0 < k := by
  obtain ⟨u0, u1, u2, u3, rfl, hu0, hu1, hu2, hu3⟩ := limbs64_4_unpack hu
  dsimp only [addScalar4, limb, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD] at hc ⊢
  by_cases hc0 : (addCarry64 0 u0 k).2 = 0
  · exfalso; apply hc
    rw [hc0]
    have h1 : (addCarry64 0 u1 0).2 = 0 := by dsimp only [addCarry64]; omega
    rw [h1]
    have h2 : (addCarry64 0 u2 0).2 = 0 := by dsimp only [addCarry64]; omega
    rw [h2]
    dsimp only [addCarry64]; omega
  · dsimp only [addCarry64] at hc0 ⊢; omega

theorem subScalar4_spec {a : List Nat} {k : Nat} (ha : Limbs64 4 a) (hk : k < 2 ^ 64) :
    Limbs64 4 (subScalar4 a k).1 ∧
    (subScalar4 a k).2 ≤ 1 ∧
    evalSat (subScalar4 a k).1 + k = evalSat a + (subScalar4 a k).2 * 2 ^ 256 ∧
    ((subScalar4 a k).2 = 0 ↔ k ≤ evalSat a) := by
  have heq : subScalar4 a k = sub4 a [k, 0, 0, 0] := rfl
  rw [heq]
  have hk4 : Limbs64 4 [k, 0, 0, 0] := by
    refine ⟨rfl, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hk
    all_goals decide
  have ⟨hl, hw, hv, hiff⟩ := sub4_spec ha hk4
  have hevk : evalSat [k, 0, 0, 0] = k := by rw [evalSat4_def]; simp
  rw [hevk] at hv hiff
  exact ⟨hl, hw, hv, hiff⟩

theorem subScalar4_borrow1_limb0_ge {d : List Nat} {k : Nat}
    (hd : Limbs64 4 d) (hk : k < 2 ^ 64) (hbw : (subScalar4 d k).2 ≠ 0) :
    2 ^ 64 - k ≤ limb (subScalar4 d k).1 0 := by
  obtain ⟨d0, d1, d2, d3, rfl, hd0, hd1, hd2, hd3⟩ := limbs64_4_unpack hd
  dsimp only [subScalar4, limb, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD] at hbw ⊢
  by_cases hw0 : (subBorrow64 0 d0 k).2 = 0
  · exfalso; apply hbw
    rw [hw0]
    have h1 : (subBorrow64 0 d1 0).2 = 0 := by dsimp only [subBorrow64]; split <;> omega
    rw [h1]
    have h2 : (subBorrow64 0 d2 0).2 = 0 := by dsimp only [subBorrow64]; split <;> omega
    rw [h2]
    dsimp only [subBorrow64]; split <;> omega
  · dsimp only [subBorrow64] at hw0 ⊢
    split at hw0
    · exact absurd rfl hw0
    · split <;> omega

theorem select4_eq (cond : Nat) {xs ys : List Nat} (hx : Limbs64 4 xs) (hy : Limbs64 4 ys) :
    select4 cond xs ys = if cond = 0 then xs else ys := by
  obtain ⟨x0, x1, x2, x3, rfl, _⟩ := limbs64_4_unpack hx
  obtain ⟨y0, y1, y2, y3, rfl, _⟩ := limbs64_4_unpack hy
  by_cases h : cond = 0 <;> simp [select4, select64, limb, h]

theorem condSub4_spec {a m : List Nat} (ha : Limbs64 4 a) (hm : Limbs64 4 m)
    (hm_pos : 0 < evalSat m) (hlt2 : evalSat a < 2 * evalSat m) :
    Limbs64 4 (condSub4 a m) ∧
    evalSat (condSub4 a m) = evalSat a % evalSat m ∧
    evalSat (condSub4 a m) < evalSat m := by
  dsimp only [condSub4]
  rcases hsub : sub4 a m with ⟨d, bw⟩
  have hspec := sub4_spec ha hm
  rw [hsub] at hspec
  rcases hspec with ⟨hd, hbw, heq, hiff⟩
  rw [select4_eq bw hd ha]
  by_cases h0 : bw = 0
  · simp only [h0, ↓reduceIte]
    have hle : evalSat m ≤ evalSat a := hiff.mp h0
    rw [h0, Nat.zero_mul, Nat.add_zero] at heq
    refine ⟨hd, ?_, ?_⟩
    all_goals (
      generalize evalSat d = D at heq ⊢
      generalize evalSat a = A at hlt2 hle heq ⊢
      generalize evalSat m = M at hm_pos hlt2 hle heq ⊢
      clear ha hm hd hbw hiff h0 hsub
    )
    · have hdiff : D = A - M := by omega
      have hlt : A - M < M := by omega
      rw [hdiff]
      have hdecomp : A = (A - M) + M * 1 := by omega
      conv => rhs; rw [hdecomp]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    · omega
  · simp only [h0, ↓reduceIte]
    have hlt : evalSat a < evalSat m := by
      rcases Nat.lt_or_ge (evalSat a) (evalSat m) with h | h
      · exact h
      · exact absurd (hiff.mpr h) h0
    have _ := hm_pos
    exact ⟨ha, (Nat.mod_eq_of_lt hlt).symm, hlt⟩

theorem mulRowAcc4_spec {b0 b1 b2 b3 ai acc0 acc1 acc2 acc3 : Nat}
    (hb0 : b0 < 2 ^ 64) (hb1 : b1 < 2 ^ 64) (hb2 : b2 < 2 ^ 64) (hb3 : b3 < 2 ^ 64)
    (hai : ai < 2 ^ 64)
    (hacc0 : acc0 < 2 ^ 64) (hacc1 : acc1 < 2 ^ 64)
    (hacc2 : acc2 < 2 ^ 64) (hacc3 : acc3 < 2 ^ 64) :
    Limbs64 5 (mulRowAcc4 b0 b1 b2 b3 ai acc0 acc1 acc2 acc3) ∧
    evalSat (mulRowAcc4 b0 b1 b2 b3 ai acc0 acc1 acc2 acc3) =
      evalSat [b0, b1, b2, b3] * ai + evalSat [acc0, acc1, acc2, acc3] := by
  dsimp only [mulRowAcc4]
  rcases fm0 : mulSplit64 b0 ai with ⟨l0, h0⟩; obtain ⟨hl0, hm0⟩ := mulSplit64_eq fm0
  rcases fx0 : addCarry64 0 acc0 l0 with ⟨o0, cx0⟩; obtain ⟨ho0, hcx0⟩ := addCarry64_eq fx0
  rcases fm1 : mulSplit64 b1 ai with ⟨l1, h1⟩; obtain ⟨hl1, hm1⟩ := mulSplit64_eq fm1
  rcases fy0 : addCarry64 0 acc1 h0 with ⟨u1, ox0⟩; obtain ⟨hu1, hox0⟩ := addCarry64_eq fy0
  rcases fx1 : addCarry64 cx0 u1 l1 with ⟨o1, cx1⟩; obtain ⟨ho1, hcx1⟩ := addCarry64_eq fx1
  rcases fm2 : mulSplit64 b2 ai with ⟨l2, h2⟩; obtain ⟨hl2, hm2⟩ := mulSplit64_eq fm2
  rcases fy1 : addCarry64 ox0 acc2 h1 with ⟨u2, ox1⟩; obtain ⟨hu2, hox1⟩ := addCarry64_eq fy1
  rcases fx2 : addCarry64 cx1 u2 l2 with ⟨o2, cx2⟩; obtain ⟨ho2, hcx2⟩ := addCarry64_eq fx2
  rcases fm3 : mulSplit64 b3 ai with ⟨l3, h3⟩; obtain ⟨hl3, hm3⟩ := mulSplit64_eq fm3
  rcases fy2 : addCarry64 ox1 acc3 h2 with ⟨u3, ox2⟩; obtain ⟨hu3, hox2⟩ := addCarry64_eq fy2
  rcases fx3 : addCarry64 cx2 u3 l3 with ⟨o3, cx3⟩; obtain ⟨ho3, hcx3⟩ := addCarry64_eq fx3
  rcases fy3 : addCarry64 ox2 h3 0 with ⟨u4, ox3⟩; obtain ⟨hu4, hox3⟩ := addCarry64_eq fy3
  rcases fx4 : addCarry64 cx3 u4 0 with ⟨o4, cx4⟩; obtain ⟨ho4, hcx4⟩ := addCarry64_eq fx4
  dsimp only
  have hlimbs : Limbs64 5 [o0, o1, o2, o3, o4] := by
    refine ⟨rfl, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  refine ⟨hlimbs, ?_⟩
  have hb_lt : evalSat [b0, b1, b2, b3] < 2 ^ 256 :=
    evalSat_lt_pow ⟨rfl, by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption⟩
  have hacc_lt : evalSat [acc0, acc1, acc2, acc3] < 2 ^ 256 :=
    evalSat_lt_pow ⟨rfl, by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption⟩
  have hrhs_lt : evalSat [b0, b1, b2, b3] * ai + evalSat [acc0, acc1, acc2, acc3] <
      2 ^ 64 * 2 ^ 256 := by
    rw [Nat.mul_comm (2 ^ 64) (2 ^ 256)]
    exact mul_add_lt_mul hb_lt hai hacc_lt
  have halg : evalSat [o0, o1, o2, o3, o4] + (2 ^ 64 * 2 ^ 256) * (ox3 + cx4) =
      evalSat [b0, b1, b2, b3] * ai + evalSat [acc0, acc1, acc2, acc3] := by
    rw [evalSat5_def, evalSat4_def, evalSat4_def, ← B4_eq]
    exact mulRowAcc_alg hm0 hm1 hm2 hm3 hcx0 hox0 hcx1 hox1 hcx2 hox2 hcx3 hox3 hcx4
  exact drop_carry_lt halg hrhs_lt

theorem mul_mod_idemp_r (a b n : Nat) : (a * (b % n)) % n = (a * b) % n := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem mul_mod_idemp_l (a b n : Nat) : ((a % n) * b) % n = (a * b) % n := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem wbw_combined_bound {acc ai b q P B : Nat}
    (hacc : acc < 2 * P) (hai : ai < B) (hb : b < P) (hq : q < B) (hB : 2 ≤ B) :
    (acc + ai * b) + q * P < B * (2 * P) := by
  have hP : 0 < P := Nat.zero_lt_of_lt hb
  have h1 : ai * b ≤ (B - 1) * (P - 1) :=
    Nat.mul_le_mul (Nat.le_pred_of_lt hai) (Nat.le_pred_of_lt hb)
  have h2 : q * P ≤ (B - 1) * P := Nat.mul_le_mul_right P (Nat.le_pred_of_lt hq)
  obtain ⟨k, rfl⟩ : ∃ k, B = k + 2 := ⟨B - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, P = m + 1 := ⟨P - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1 h2
  have hacc' : acc ≤ 2 * (m + 1) - 1 := Nat.le_pred_of_lt hacc
  have hsum : (acc + ai * b) + q * (m + 1) ≤
      (2 * (m + 1) - 1) + (k + 1) * m + (k + 1) * (m + 1) :=
    Nat.add_le_add (Nat.add_le_add hacc' h1) h2
  have hlt : (2 * (m + 1) - 1) + (k + 1) * m + (k + 1) * (m + 1) <
      (k + 2) * (2 * (m + 1)) := by
    have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hsub]
    have heq : (2 * m + 1) + (k + 1) * m + (k + 1) * (m + 1) + (k + 2) =
        (k + 2) * (2 * (m + 1)) := by
      clear hacc hai hb hq hB hP h1 h2 hacc' hsum hsub; grind
    omega
  exact Nat.lt_of_le_of_lt hsum hlt

/-! ## 5. Scoped `grind` Registration -/

attribute [scoped grind hom]
  evalSat_nil evalSat_cons evalSat_append
  evalBv64_nil evalBv64_cons evalBv64_eq_evalSat
  bvToLimbs64_nil bvToLimbs64_cons bvToLimbs64_length

attribute [scoped grind hom_pred] evalBv64_lt_W64Pow

attribute [scoped grind →] evalSat_lt_W64Pow evalSat_lt_pow

end

end LeanQbe.T.Examples.FiatCrypto.Kit.SatLimbMath
