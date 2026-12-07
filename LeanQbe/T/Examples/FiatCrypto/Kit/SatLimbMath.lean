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

@[expose] public section

namespace LeanQbe.T.Examples.FiatCrypto.Kit.SatLimbMath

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

/-! ## 2. Positional Evaluation & Homomorphism Lemmas -/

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

private theorem digit_pack_lt {d B hi R : Nat} (hd : d < B) (hhi : hi < R) :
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

/-! ## 3. Word & Chain Specifications -/

theorem mulSplit64_spec (a b : Nat) :
    (mulSplit64 a b).1 < 2 ^ 64 ∧
    (mulSplit64 a b).1 + 2 ^ 64 * (mulSplit64 a b).2 = a * b :=
  ⟨Nat.mod_lt _ (by decide), Nat.mod_add_div (a * b) (2 ^ 64)⟩

theorem mulSplit64_hi_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (mulSplit64 a b).2 < 2 ^ 64 :=
  Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt ha hb)

theorem addCarry64_spec (c a b : Nat) :
    (addCarry64 c a b).1 < 2 ^ 64 ∧
    (addCarry64 c a b).1 + 2 ^ 64 * (addCarry64 c a b).2 = c + a + b :=
  ⟨Nat.mod_lt _ (by decide), Nat.mod_add_div (c + a + b) (2 ^ 64)⟩

theorem addCarry64_carry_le_one (c a b : Nat) (hc : c ≤ 1) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (addCarry64 c a b).2 ≤ 1 := by
  dsimp only [addCarry64]; omega

theorem subBorrow64_spec (b a y : Nat) (hb : b ≤ 1) (ha : a < 2 ^ 64) (hy : y < 2 ^ 64) :
    (subBorrow64 b a y).1 < 2 ^ 64 ∧
    (subBorrow64 b a y).2 ≤ 1 ∧
    (subBorrow64 b a y).1 + y + b = a + (subBorrow64 b a y).2 * 2 ^ 64 := by
  dsimp only [subBorrow64]; split <;> omega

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

/-! ## 5. Scoped `grind` Registration -/

attribute [scoped grind hom]
  evalSat_nil evalSat_cons evalSat_append
  evalBv64_nil evalBv64_cons evalBv64_eq_evalSat
  bvToLimbs64_nil bvToLimbs64_cons bvToLimbs64_length

attribute [scoped grind hom_pred] evalBv64_lt_W64Pow

attribute [scoped grind →] evalSat_lt_W64Pow evalSat_lt_pow

end LeanQbe.T.Examples.FiatCrypto.Kit.SatLimbMath

end
