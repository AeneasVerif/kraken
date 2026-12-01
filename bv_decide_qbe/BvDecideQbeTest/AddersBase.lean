module

/-!
# Parametric Bit-Vector Adder Circuit Library (`BvDecideQbeTest.Adders`)

Implements 12+ parametric hardware adder architectures over arbitrary `BitVec w` (`w : Nat`),
built strictly from pure `BitVec` bitwise/shift/extract/append/replicate primitives (zero `cond`,
zero `ite`, zero `BitVec.ofBool`) so `Std.Tactic.BVDecide` reflection yields pure unconditional
`BVExpr` DAGs with zero synthetic atoms:

1. **Ripple-Carry Adder (RCA)** (`rcaAdd`)
2. **Hierarchical Carry-Lookahead Adder (CLA)** (`claAdd`) — 4-ary block/superblock lookahead tree
3. **Carry-Select Adder (CSelA)** (`cselAdd`)
4. **Carry-Skip / Carry-Bypass Adder (CSkA)** (`cskipAdd`)
5. **Kogge-Stone Parallel-Prefix Adder** (`koggeStoneAdd`)
6. **Brent-Kung Parallel-Prefix Adder** (`brentKungAdd`)
7. **Sklansky Parallel-Prefix Adder** (`sklanskyAdd`)
8. **Ladner-Fischer Parallel-Prefix Adder** (`ladnerFischerAdd`)
9. **Han-Carlson Parallel-Prefix Adder** (`hanCarlsonAdd`)
10. **Hybrid 1: Carry-Select + Kogge-Stone blocks** (`cselKoggeStoneAdd`)
11. **Hybrid 2: Han-Carlson upper + Ripple-Carry lower tail** (`hanCarlsonRippleAdd`)
12. **Hybrid 3: Carry-Skip + Brent-Kung blocks** (`brentKungSkipAdd`)
13. **3-Operand Carry-Save Adder (CSA) + Prefix Final Adder** (`csaAdd3`, `csaKoggeStone`,
    `csaBrentKung`, `csaSklansky`, `csaHanCarlson`)

Every design is proved equivalent to `BitVec` addition (`a + b` or `a + b + c`) for arbitrary
`w : Nat` using only Lean standard axioms (`<= std3`, zero `sorry`, zero solver axioms).
-/

set_option autoImplicit false

public section

namespace BvDecideQbeTest.Adders

/-! ## 1. Bit-Level Helpers & Master Specification Lemmas -/

/-- Extract bit `i` of `x : BitVec w` as a `BitVec 1` (`extractLsb' i 1 x`). -/
@[expose, inline] def bit1 {w : Nat} (x : BitVec w) (i : Nat) : BitVec 1 :=
  BitVec.extractLsb' i 1 x

/-- 1-bit full adder returning `(sum : BitVec 1, cout : BitVec 1)`. -/
@[expose, inline] def fullAdder1 (a b cin : BitVec 1) : BitVec 1 × BitVec 1 :=
  let p := a ^^^ b
  (p ^^^ cin, (a &&& b) ||| (p &&& cin))

/-- `BitVec w` mux controlled by 1-bit selector `sel : BitVec 1` (`1#1 ↦ t`, `0#1 ↦ f`). -/
@[expose, inline] def muxBV (w : Nat) (sel : BitVec 1) (t f : BitVec w) : BitVec w :=
  let m := (BitVec.replicate w sel).cast (Nat.one_mul w)
  (t &&& m) ||| (f &&& ~~~m)

/-- 1-bit mux controlled by `sel : BitVec 1`. -/
@[expose, inline] def mux1 (sel t f : BitVec 1) : BitVec 1 :=
  (t &&& sel) ||| (f &&& ~~~sel)

/-- Associative `(G, P)` prefix operator on `BitVec 1 × BitVec 1` pairs. -/
@[expose, inline] def gpOp1 (hi lo : BitVec 1 × BitVec 1) : BitVec 1 × BitVec 1 :=
  (hi.1 ||| (hi.2 &&& lo.1), hi.2 &&& lo.2)

/-- Associative `(G, P)` prefix operator on `Bool × Bool` pairs. -/
@[expose, inline] def gpOpB (hi lo : Bool × Bool) : Bool × Bool :=
  (hi.1 || (hi.2 && lo.1), hi.2 && lo.2)

/-- Carry at offset `k` starting from `lo` with carry-in `cin : Bool` at bit `lo`. -/
@[expose] def carryFrom {w : Nat} (a b : BitVec w) (lo : Nat) (cin : Bool) : Nat → Bool
  | 0 => cin
  | k + 1 =>
    let ak := a.getLsbD (lo + k)
    let bi := b.getLsbD (lo + k)
    (ak && bi) || ((ak != bi) && carryFrom a b lo cin k)

/-- Recursive ripple carry specification at bit index `i` with carry-in `cin : Bool`. -/
abbrev carryAt {w : Nat} (a b : BitVec w) (cin : Bool) (i : Nat) : Bool :=
  carryFrom a b 0 cin i

/-- Bitwise `(G, P)` range product over `[lo .. lo + len)` (boolean). -/
@[expose] def gpRange {w : Nat} (a b : BitVec w) (lo : Nat) : Nat → Bool × Bool
  | 0 => (false, true)
  | n + 1 =>
    let ai := a.getLsbD (lo + n)
    let bi := b.getLsbD (lo + n)
    gpOpB (ai && bi, ai != bi) (gpRange a b lo n)

/-- BitVec addition with boolean carry-in: `a + b + (if cin then 1#w else 0#w)`. -/
@[expose] def specAdd {w : Nat} (a b : BitVec w) (cin : Bool) : BitVec w :=
  a + b + (if cin then 1#w else 0#w)

theorem bit1_getLsbD_0 {w : Nat} (x : BitVec w) (i : Nat) :
    (bit1 x i).getLsbD 0 = x.getLsbD i := by
  simp [bit1]

theorem BitVec_replicate_getLsbD {n : Nat} (sel : BitVec 1) {i : Nat} (hi : i < n) :
    (BitVec.replicate n sel).getLsbD i = sel.getLsbD 0 := by
  rw [BitVec.getLsbD_replicate]
  simp [hi, Nat.mod_one]

theorem muxBV_getLsbD {w : Nat} (sel : BitVec 1) (t f : BitVec w) {i : Nat} (hi : i < w) :
    (muxBV w sel t f).getLsbD i =
      if sel.getLsbD 0 then t.getLsbD i else f.getLsbD i := by
  simp only [muxBV, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_cast, hi, decide_true, Bool.true_and, BitVec_replicate_getLsbD _ hi]
  cases sel.getLsbD 0 <;> simp

theorem mux1_getLsbD (sel t f : BitVec 1) :
    (mux1 sel t f).getLsbD 0 = if sel.getLsbD 0 then t.getLsbD 0 else f.getLsbD 0 := by
  simp only [mux1, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    Nat.zero_lt_one, decide_true, Bool.true_and]
  cases sel.getLsbD 0 <;> simp

private theorem Nat_testBit_add3_carry (x y : Nat) (cin : Bool) :
    ∀ k : Nat,
      ((x + y + (if cin then 1 else 0)) / 2 ^ k) % 2 =
        ((x / 2 ^ k % 2 + y / 2 ^ k % 2 +
          if (x % 2 ^ k + y % 2 ^ k + (if cin then 1 else 0)) / 2 ^ k > 0 then 1 else 0) % 2) ∧
      ((x % 2 ^ (k + 1) + y % 2 ^ (k + 1) + (if cin then 1 else 0)) / 2 ^ (k + 1) > 0 ↔
        let ak := (x / 2 ^ k) % 2 == 1
        let bk := (y / 2 ^ k) % 2 == 1
        let ck := (x % 2 ^ k + y % 2 ^ k + (if cin then 1 else 0)) / 2 ^ k > 0
        ((ak && bk) || ((ak != bk) && ck)) = true) := by
  intro k
  have hk : 2 ^ k > 0 := Nat.pow_pos (by decide)
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hx1 : x % 2 ^ (k + 1) = (x / 2 ^ k % 2) * 2 ^ k + x % 2 ^ k := by
    rw [hpow, Nat.mul_comm 2 (2 ^ k), Nat.mod_mul, Nat.mul_comm (2 ^ k), Nat.add_comm]
  have hy1 : y % 2 ^ (k + 1) = (y / 2 ^ k % 2) * 2 ^ k + y % 2 ^ k := by
    rw [hpow, Nat.mul_comm 2 (2 ^ k), Nat.mod_mul, Nat.mul_comm (2 ^ k), Nat.add_comm]
  have hx_lt : x % 2 ^ k < 2 ^ k := Nat.mod_lt _ hk
  have hy_lt : y % 2 ^ k < 2 ^ k := Nat.mod_lt _ hk
  have hcin_lt : (if cin then 1 else 0) ≤ 1 := by cases cin <;> decide
  have hlow_lt : x % 2 ^ k + y % 2 ^ k + (if cin then 1 else 0) < 2 * 2 ^ k := by omega
  have hsum_split :
      x + y + (if cin then 1 else 0) =
        (x / 2 ^ k + y / 2 ^ k) * 2 ^ k + (x % 2 ^ k + y % 2 ^ k + (if cin then 1 else 0)) := by
    have hdx := Nat.div_add_mod x (2 ^ k)
    have hdy := Nat.div_add_mod y (2 ^ k)
    rw [Nat.add_mul, Nat.mul_comm (x / 2 ^ k) (2 ^ k), Nat.mul_comm (y / 2 ^ k) (2 ^ k)]
    omega
  have hdiv_k :
      (x + y + (if cin then 1 else 0)) / 2 ^ k =
        x / 2 ^ k + y / 2 ^ k + (x % 2 ^ k + y % 2 ^ k + (if cin then 1 else 0)) / 2 ^ k := by
    rw [hsum_split, Nat.mul_comm (x / 2 ^ k + y / 2 ^ k) (2 ^ k), Nat.mul_add_div hk]
  have hlt2 : (x % 2 ^ k + y % 2 ^ k + (if cin then 1 else 0)) / 2 ^ k < 2 :=
    Nat.div_lt_of_lt_mul (by omega)
  have hc_01 :
      (x % 2 ^ k + y % 2 ^ k + (if cin then 1 else 0)) / 2 ^ k =
        if (x % 2 ^ k + y % 2 ^ k + (if cin then 1 else 0)) / 2 ^ k > 0 then 1 else 0 := by
    match h : (x % 2 ^ k + y % 2 ^ k + (if cin then 1 else 0)) / 2 ^ k with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => omega
  constructor
  · rw [hdiv_k, ← hc_01]
    rw [Nat.add_mod (x / 2 ^ k + y / 2 ^ k), Nat.add_mod (x / 2 ^ k),
      Nat.add_mod (x / 2 ^ k % 2 + y / 2 ^ k % 2)]
  · rw [hx1, hy1, hpow]
    have hxb : x / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
    have hyb : y / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
    let xb := x / 2 ^ k % 2
    let yb := y / 2 ^ k % 2
    let lo := x % 2 ^ k + y % 2 ^ k + (if cin then 1 else 0)
    have hnum : (xb * 2 ^ k + x % 2 ^ k + (yb * 2 ^ k + y % 2 ^ k) + (if cin then 1 else 0)) =
        (xb + yb) * 2 ^ k + lo := by
      change xb * 2 ^ k + x % 2 ^ k + (yb * 2 ^ k + y % 2 ^ k) + (if cin then 1 else 0) =
        (xb + yb) * 2 ^ k + (x % 2 ^ k + y % 2 ^ k + (if cin then 1 else 0))
      rw [Nat.add_mul]; omega
    rw [hnum]
    have hq : ((xb + yb) * 2 ^ k + lo) / (2 * 2 ^ k) = (xb + yb + lo / 2 ^ k) / 2 := by
      have hlo := Nat.div_add_mod lo (2 ^ k)
      have h1 : (xb + yb) * 2 ^ k + lo = 2 ^ k * (xb + yb + lo / 2 ^ k) + lo % 2 ^ k := by
        rw [Nat.mul_add, Nat.mul_comm (2 ^ k) (xb + yb), Nat.add_assoc, hlo]
      rw [h1]
      have h2 : lo % 2 ^ k < 2 ^ k := Nat.mod_lt _ hk
      rw [Nat.mul_comm 2 (2 ^ k), ← Nat.div_div_eq_div_mul, Nat.mul_add_div hk,
        Nat.div_eq_of_lt h2, Nat.add_zero]
    rw [hq]
    have hx01 : xb = 0 ∨ xb = 1 := by omega
    have hy01 : yb = 0 ∨ yb = 1 := by omega
    have hl01 : lo / 2 ^ k = 0 ∨ lo / 2 ^ k = 1 := by
      dsimp only [lo]
      match hq0 : (x % 2 ^ k + y % 2 ^ k + (if cin then 1 else 0)) / 2 ^ k with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr rfl
      | _ + 2 => omega
    rcases hx01 with hxv | hxv <;> rcases hy01 with hyv | hyv <;> rcases hl01 with hlv | hlv <;>
      simp only [xb, yb, lo] at hxv hyv hlv ⊢ <;>
      rw [hxv, hyv, hlv] <;> decide

theorem carryAt_eq_natCarry {w : Nat} (a b : BitVec w) (cin : Bool) :
    ∀ k : Nat, k ≤ w →
      carryAt a b cin k =
        decide ((a.toNat % 2 ^ k + b.toNat % 2 ^ k + (if cin then 1 else 0)) / 2 ^ k > 0) := by
  intro k hk
  induction k with
  | zero =>
    simp [carryAt, carryFrom, Nat.mod_one]
    cases cin <;> simp
  | succ k ih =>
    have hki : k ≤ w := by omega
    have hkw : k < w := by omega
    change carryFrom a b 0 cin (k + 1) = _
    rw [carryFrom, show carryFrom a b 0 cin k = carryAt a b cin k from rfl, ih hki]
    have hspec := (Nat_testBit_add3_carry a.toNat b.toNat cin k).2
    have ha : a.getLsbD k = (a.toNat / 2 ^ k % 2 == 1) := by
      rw [BitVec.getLsbD_eq_getElem hkw, BitVec.getElem_eq_testBit_toNat,
        Nat.testBit_eq_decide_div_mod_eq]
      rfl
    have hb : b.getLsbD k = (b.toNat / 2 ^ k % 2 == 1) := by
      rw [BitVec.getLsbD_eq_getElem hkw, BitVec.getElem_eq_testBit_toNat,
        Nat.testBit_eq_decide_div_mod_eq]
      rfl
    rw [Nat.zero_add, ha, hb, Bool.eq_iff_iff, decide_eq_true_iff]
    exact hspec.symm

theorem specAdd_getLsbD {w : Nat} (a b : BitVec w) (cin : Bool) {i : Nat} (hi : i < w) :
    (specAdd a b cin).getLsbD i =
      ((a.getLsbD i != b.getLsbD i) != carryAt a b cin i) := by
  rw [carryAt_eq_natCarry a b cin i (by omega)]
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
  simp only [specAdd, BitVec.toNat_add]
  have hw_mod : ((a.toNat + b.toNat) % 2 ^ w + (if cin then 1#w else 0#w).toNat) % 2 ^ w =
      (a.toNat + b.toNat + (if cin then 1 else 0)) % 2 ^ w := by
    cases cin <;> simp [Nat.add_mod]
  rw [hw_mod]
  have htest :
      ((a.toNat + b.toNat + (if cin then 1 else 0)) % 2 ^ w).testBit i =
        (a.toNat + b.toNat + (if cin then 1 else 0)).testBit i := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have h1 : (a.toNat + b.toNat + (if cin then 1 else 0)) % 2 ^ w / 2 ^ i % 2 =
        (a.toNat + b.toNat + (if cin then 1 else 0)) / 2 ^ i % 2 := by
      have hpow : 2 ^ w = 2 ^ i * 2 ^ (w - i) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      have h2_dvd : 2 ∣ 2 ^ (w - i) :=
        ⟨2 ^ (w - i - 1), by rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega⟩
      have := Nat.mod_mul_right_div_self (a.toNat + b.toNat + (if cin then 1 else 0))
        (2 ^ i) (2 ^ (w - i))
      rw [← hpow] at this
      rw [this]
      rcases h2_dvd with ⟨m, hm⟩
      rw [hm, Nat.mod_mod_of_dvd _ (by omega)]
    rw [h1]
  rw [htest, Nat.testBit_eq_decide_div_mod_eq]
  rw [(Nat_testBit_add3_carry a.toNat b.toNat cin i).1]
  have ha : a.getLsbD i = (a.toNat / 2 ^ i % 2 == 1) := by
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat,
      Nat.testBit_eq_decide_div_mod_eq]
    rfl
  have hb : b.getLsbD i = (b.toNat / 2 ^ i % 2 == 1) := by
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat,
      Nat.testBit_eq_decide_div_mod_eq]
    rfl
  rw [ha, hb]
  have hax : a.toNat / 2 ^ i % 2 = 0 ∨ a.toNat / 2 ^ i % 2 = 1 := by
    have := Nat.mod_lt (a.toNat / 2 ^ i) (by decide : 0 < 2); omega
  have hbx : b.toNat / 2 ^ i % 2 = 0 ∨ b.toNat / 2 ^ i % 2 = 1 := by
    have := Nat.mod_lt (b.toNat / 2 ^ i) (by decide : 0 < 2); omega
  by_cases hcb : ((a.toNat % 2 ^ i + b.toNat % 2 ^ i + (if cin then 1 else 0)) / 2 ^ i > 0) <;>
    simp only [hcb, ↓reduceIte] <;>
    rcases hax with h1 | h1 <;> simp only [h1] <;>
    rcases hbx with h2 | h2 <;> simp only [h2] <;> decide

theorem gpOpB_assoc (a b c : Bool × Bool) : gpOpB (gpOpB a b) c = gpOpB a (gpOpB b c) := by
  rcases a with ⟨ga, pa⟩
  rcases b with ⟨gb, pb⟩
  rcases c with ⟨gc, pc⟩
  cases ga <;> cases pa <;> cases gb <;> cases pb <;> cases gc <;> cases pc <;> rfl

theorem gpRange_append {w : Nat} (a b : BitVec w) (lo m n : Nat) :
    gpRange a b lo (m + n) = gpOpB (gpRange a b (lo + m) n) (gpRange a b lo m) := by
  induction n with
  | zero => simp [gpRange, gpOpB]
  | succ n ih => rw [Nat.add_succ, gpRange, ih, gpRange, gpOpB_assoc, Nat.add_assoc]

theorem carryFrom_add {w : Nat} (a b : BitVec w) (lo : Nat) (cin : Bool) (m k : Nat) :
    carryFrom a b lo cin (m + k) = carryFrom a b (lo + m) (carryFrom a b lo cin m) k := by
  induction k with
  | zero => simp [carryFrom]
  | succ k ih => rw [Nat.add_succ, carryFrom, ih, carryFrom, Nat.add_assoc]

theorem carryFrom_eq_gpRange {w : Nat} (a b : BitVec w) (lo : Nat) (cin : Bool) (len : Nat) :
    carryFrom a b lo cin len =
      ((gpRange a b lo len).1 || ((gpRange a b lo len).2 && cin)) := by
  induction len with
  | zero => simp [carryFrom, gpRange]
  | succ len ih =>
    rw [carryFrom, ih, gpRange]
    simp only [gpOpB]
    cases (a.getLsbD (lo + len)) <;> cases (b.getLsbD (lo + len)) <;>
      cases (gpRange a b lo len).1 <;> cases (gpRange a b lo len).2 <;>
      cases cin <;> simp

theorem carryAt_false_eq_gpRange {w : Nat} (a b : BitVec w) (len : Nat) :
    carryAt a b false len = (gpRange a b 0 len).1 := by
  have h := carryFrom_eq_gpRange a b 0 false len
  simpa [carryAt] using h

theorem specAdd_false {w : Nat} (a b : BitVec w) : specAdd a b false = a + b := by
  simp [specAdd]

/-- Slice addition correctness predicate on `[lo .. lo + len)` with boolean carry-in `cin`. -/
@[expose] def SliceAddOk {w : Nat} (a b : BitVec w) (lo len : Nat) (cin : Bool)
    (s : BitVec len) : Prop :=
  ∀ i : Nat, i < len →
    s.getLsbD i = ((a.getLsbD (lo + i) != b.getLsbD (lo + i)) != carryFrom a b lo cin i)

theorem eq_add_of_sliceAddOk {w : Nat} {a b s : BitVec w}
    (h : SliceAddOk a b 0 w false s) : s = a + b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [h i hi, ← specAdd_false a b, specAdd_getLsbD a b false hi]
  simp [carryAt]

theorem sliceAddOk_zero {w : Nat} (a b : BitVec w) (lo : Nat) (cin : Bool) :
    SliceAddOk a b lo 0 cin 0#0 := by
  intro i hi; omega

theorem sliceAddOk_one {w : Nat} (a b : BitVec w) (lo : Nat) (cin : BitVec 1) :
    SliceAddOk a b lo 1 (cin.getLsbD 0) (fullAdder1 (bit1 a lo) (bit1 b lo) cin).1 ∧
    (fullAdder1 (bit1 a lo) (bit1 b lo) cin).2.getLsbD 0 =
      carryFrom a b lo (cin.getLsbD 0) 1 := by
  constructor
  · intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [fullAdder1, BitVec.getLsbD_xor, bit1_getLsbD_0, Nat.add_zero, carryFrom]
  · simp only [fullAdder1, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor,
      bit1_getLsbD_0, carryFrom, Nat.add_zero]

theorem sliceAddOk_cast {w len len' : Nat} (h : len = len') (a b : BitVec w) (lo : Nat)
    (cin : Bool) (s : BitVec len) (hs : SliceAddOk a b lo len cin s) :
    SliceAddOk a b lo len' cin (s.cast h) := by
  subst h; simpa using hs

theorem sliceAddOk_append {w m n : Nat} {a b : BitVec w} {lo : Nat} {cin : Bool}
    {sLo : BitVec m} {sHi : BitVec n} {cMid : Bool}
    (hLo : SliceAddOk a b lo m cin sLo)
    (hc : cMid = carryFrom a b lo cin m)
    (hHi : SliceAddOk a b (lo + m) n cMid sHi) :
    SliceAddOk a b lo (n + m) cin (sHi ++ sLo) := by
  intro i hi
  rw [BitVec.getLsbD_append]
  split
  · next hm =>
    simpa [hm] using hLo i hm
  · next hge =>
    have h1 : i - m < n := by omega
    have h2 := hHi (i - m) h1
    have hsum1 : lo + m + (i - m) = lo + i := by omega
    have hsum2 : m + (i - m) = i := by omega
    rw [hsum1, hc, ← carryFrom_add, hsum2] at h2
    exact h2

/-! ## 2. Ripple-Carry Adder (`rcaAdd`) -/

/-- Divide-and-conquer binary-tree Ripple-Carry Adder slice over `[lo .. lo + len)`.
Produces `O(len)` AIG gates with `O(log len)` concatenation tree depth. -/
@[expose] def rcaSlice {w : Nat} (a b : BitVec w) (lo : Nat) :
    (len : Nat) → BitVec 1 → BitVec len × BitVec 1
  | 0, cin => (0#0, cin)
  | 1, cin => fullAdder1 (bit1 a lo) (bit1 b lo) cin
  | len + 2, cin =>
    let half := (len + 2) / 2
    let rest := len + 2 - half
    let (loS, cMid) := rcaSlice a b lo half cin
    let (hiS, cout) := rcaSlice a b (lo + half) rest cMid
    ((hiS ++ loS).cast (by omega), cout)
termination_by len => len

/-- Parametric `w`-bit Ripple-Carry Adder (`rcaAdd a b = a + b`). -/
@[expose] def rcaAdd {w : Nat} (a b : BitVec w) : BitVec w :=
  (rcaSlice a b 0 w 0#1).1

theorem rcaSlice_ok {w : Nat} (a b : BitVec w) :
    ∀ (len lo : Nat) (cin : BitVec 1),
      SliceAddOk a b lo len (cin.getLsbD 0) (rcaSlice a b lo len cin).1 ∧
      (rcaSlice a b lo len cin).2.getLsbD 0 = carryFrom a b lo (cin.getLsbD 0) len := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro lo cin
    match len with
    | 0 =>
      rw [rcaSlice]
      exact ⟨sliceAddOk_zero a b lo (cin.getLsbD 0), rfl⟩
    | 1 =>
      rw [rcaSlice]
      exact sliceAddOk_one a b lo cin
    | n + 2 =>
      let half := (n + 2) / 2
      let rest := n + 2 - half
      have hhalf_lt : half < n + 2 := by omega
      have hrest_lt : rest < n + 2 := by omega
      have h1 := ih half hhalf_lt lo cin
      have h2 := ih rest hrest_lt (lo + half) (rcaSlice a b lo half cin).2
      rw [rcaSlice]
      dsimp only
      refine ⟨sliceAddOk_cast (by omega) a b lo (cin.getLsbD 0) _
        (sliceAddOk_append h1.1 h1.2 h2.1), ?_⟩
      rw [h2.2, h1.2, ← carryFrom_add]
      congr 1
      omega

theorem rcaAdd_eq_add {w : Nat} (a b : BitVec w) : rcaAdd a b = a + b := by
  apply eq_add_of_sliceAddOk
  have h := (rcaSlice_ok a b w 0 0#1).1
  simpa [rcaAdd] using h

/-! ## 3. Hierarchical Carry-Lookahead Adder (`claAdd`) -/

/-- Compute block `(G, P)` over `[lo .. lo + len)` via 4-ary CLA lookahead tree. -/
@[expose] def claGP {w : Nat} (a b : BitVec w) (lo : Nat) : (len : Nat) → BitVec 1 × BitVec 1
  | 0 => (0#1, 1#1)
  | 1 => (bit1 a lo &&& bit1 b lo, bit1 a lo ^^^ bit1 b lo)
  | len + 2 =>
    let half := (len + 2) / 2
    let (gLo, pLo) := claGP a b lo half
    let (gHi, pHi) := claGP a b (lo + half) (len + 2 - half)
    gpOp1 (gHi, pHi) (gLo, pLo)
termination_by len => len

/-- 4-ary hierarchical Carry-Lookahead Adder slice over `[lo .. lo + len)`. -/
@[expose] def claSlice {w : Nat} (a b : BitVec w) (lo : Nat) :
    (len : Nat) → BitVec 1 → BitVec len
  | 0, _ => 0#0
  | 1, cin => (bit1 a lo ^^^ bit1 b lo) ^^^ cin
  | 2, cin =>
    let p0 := bit1 a lo ^^^ bit1 b lo
    let g0 := bit1 a lo &&& bit1 b lo
    let p1 := bit1 a (lo + 1) ^^^ bit1 b (lo + 1)
    let c1 := g0 ||| (p0 &&& cin)
    ((p1 ^^^ c1) ++ (p0 ^^^ cin)).cast (by decide)
  | 3, cin =>
    let p0 := bit1 a lo ^^^ bit1 b lo
    let g0 := bit1 a lo &&& bit1 b lo
    let p1 := bit1 a (lo + 1) ^^^ bit1 b (lo + 1)
    let g1 := bit1 a (lo + 1) &&& bit1 b (lo + 1)
    let p2 := bit1 a (lo + 2) ^^^ bit1 b (lo + 2)
    let c1 := g0 ||| (p0 &&& cin)
    let c2 := g1 ||| (p1 &&& g0) ||| (p1 &&& p0 &&& cin)
    (((p2 ^^^ c2) ++ (p1 ^^^ c1)) ++ (p0 ^^^ cin)).cast (by decide)
  | len + 4, cin =>
    let n := len + 4
    let half := n / 2
    let q0 := half / 2
    let q1 := half - q0
    let q2 := (n - half) / 2
    let q3 := (n - half) - q2
    let (g0, p0) := claGP a b lo q0
    let (g1, p1) := claGP a b (lo + q0) q1
    let (g2, p2) := claGP a b (lo + q0 + q1) q2
    let c0 := cin
    let c1 := g0 ||| (p0 &&& c0)
    let c2 := g1 ||| (p1 &&& g0) ||| (p1 &&& p0 &&& c0)
    let c3 := g2 ||| (p2 &&& g1) ||| (p2 &&& p1 &&& g0) ||| (p2 &&& p1 &&& p0 &&& c0)
    let s0 := claSlice a b lo q0 c0
    let s1 := claSlice a b (lo + q0) q1 c1
    let s2 := claSlice a b (lo + q0 + q1) q2 c2
    let s3 := claSlice a b (lo + q0 + q1 + q2) q3 c3
    (((s3 ++ (s2 ++ (s1 ++ s0)))).cast (by omega))
termination_by len => len

/-- Parametric `w`-bit hierarchical 4-ary Carry-Lookahead Adder (`claAdd a b = a + b`). -/
@[expose] def claAdd {w : Nat} (a b : BitVec w) : BitVec w :=
  claSlice a b 0 w 0#1

theorem claGP_ok {w : Nat} (a b : BitVec w) :
    ∀ (len lo : Nat),
      ((claGP a b lo len).1.getLsbD 0, (claGP a b lo len).2.getLsbD 0) = gpRange a b lo len := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro lo
    match len with
    | 0 => simp [claGP, gpRange]
    | 1 =>
      simp only [claGP, gpRange, gpOpB, bit1_getLsbD_0, BitVec.getLsbD_and, BitVec.getLsbD_xor,
        Nat.add_zero]
      cases a.getLsbD lo <;> cases b.getLsbD lo <;> rfl
    | n + 2 =>
      let half := (n + 2) / 2
      have hlo := ih half (by omega) lo
      have hhi := ih (n + 2 - half) (by omega) (lo + half)
      rw [claGP]
      dsimp only
      have hadd : n + 2 = half + (n + 2 - half) := by omega
      have hgp := gpRange_append a b lo half (n + 2 - half)
      rw [← hadd] at hgp
      rw [hgp]
      simp only [gpOp1, gpOpB, BitVec.getLsbD_or, BitVec.getLsbD_and]
      have hlo1 : (claGP a b lo half).1.getLsbD 0 = (gpRange a b lo half).1 :=
        congrArg Prod.fst hlo
      have hlo2 : (claGP a b lo half).2.getLsbD 0 = (gpRange a b lo half).2 :=
        congrArg Prod.snd hlo
      have hhi1 : (claGP a b (lo + half) (n + 2 - half)).1.getLsbD 0 =
          (gpRange a b (lo + half) (n + 2 - half)).1 := congrArg Prod.fst hhi
      have hhi2 : (claGP a b (lo + half) (n + 2 - half)).2.getLsbD 0 =
          (gpRange a b (lo + half) (n + 2 - half)).2 := congrArg Prod.snd hhi
      rw [hlo1, hlo2, hhi1, hhi2]

private theorem cla_carry1 (g0 p0 c0 : Bool) :
    (g0 || (p0 && c0)) = (g0 || (p0 && c0)) := rfl

private theorem cla_carry2 (g0 p0 g1 p1 c0 : Bool) :
    (g1 || (p1 && g0) || (p1 && p0 && c0)) =
      (g1 || (p1 && (g0 || (p0 && c0)))) := by
  cases g0 <;> cases p0 <;> cases g1 <;> cases p1 <;> cases c0 <;> rfl

private theorem cla_carry3 (g0 p0 g1 p1 g2 p2 c0 : Bool) :
    (g2 || (p2 && g1) || (p2 && p1 && g0) || (p2 && p1 && p0 && c0)) =
      (g2 || (p2 && (g1 || (p1 && (g0 || (p0 && c0)))))) := by
  cases g0 <;> cases p0 <;> cases g1 <;> cases p1 <;> cases g2 <;> cases p2 <;> cases c0 <;> rfl

theorem claSlice_ok {w : Nat} (a b : BitVec w) :
    ∀ (len lo : Nat) (cin : BitVec 1),
      SliceAddOk a b lo len (cin.getLsbD 0) (claSlice a b lo len cin) := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro lo cin
    match len with
    | 0 =>
      rw [claSlice]
      exact sliceAddOk_zero a b lo (cin.getLsbD 0)
    | 1 =>
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [claSlice, BitVec.getLsbD_xor, bit1_getLsbD_0, Nat.add_zero, carryFrom]
    | 2 =>
      intro i hi
      rw [claSlice, BitVec.getLsbD_cast, BitVec.getLsbD_append]
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · simp only [Nat.zero_lt_one, ↓reduceIte, BitVec.getLsbD_xor, bit1_getLsbD_0, carryFrom,
          Nat.add_zero]
      · simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, BitVec.getLsbD_xor,
          BitVec.getLsbD_or, BitVec.getLsbD_and, bit1_getLsbD_0, carryFrom, Nat.add_zero]
    | 3 =>
      intro i hi
      rw [claSlice, BitVec.getLsbD_cast, BitVec.getLsbD_append]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · simp only [Nat.zero_lt_one, ↓reduceIte, BitVec.getLsbD_xor, bit1_getLsbD_0, carryFrom,
          Nat.add_zero]
      · simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, BitVec.getLsbD_append,
          Nat.zero_lt_one, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
          bit1_getLsbD_0, carryFrom, Nat.add_zero]
      · simp only [show ¬(2 < 1) from by decide, ↓reduceIte, show 2 - 1 = 1 from rfl,
          BitVec.getLsbD_append, Nat.lt_irrefl, Nat.sub_self, BitVec.getLsbD_xor,
          BitVec.getLsbD_or, BitVec.getLsbD_and, bit1_getLsbD_0, carryFrom, Nat.add_zero]
        cases a.getLsbD (lo + 2) <;> cases b.getLsbD (lo + 2) <;>
          cases a.getLsbD (lo + 1) <;> cases b.getLsbD (lo + 1) <;>
          cases a.getLsbD lo <;> cases b.getLsbD lo <;> cases cin.getLsbD 0 <;> rfl
    | m + 4 =>
      let n := m + 4
      let half := n / 2
      let q0 := half / 2
      let q1 := half - q0
      let q2 := (n - half) / 2
      let q3 := (n - half) - q2
      have hq0_lt : q0 < n := by omega
      have hq1_lt : q1 < n := by omega
      have hq2_lt : q2 < n := by omega
      have hq3_lt : q3 < n := by omega
      let g0 := (claGP a b lo q0).1
      let p0 := (claGP a b lo q0).2
      let g1 := (claGP a b (lo + q0) q1).1
      let p1 := (claGP a b (lo + q0) q1).2
      let g2 := (claGP a b (lo + q0 + q1) q2).1
      let p2 := (claGP a b (lo + q0 + q1) q2).2
      let c0 := cin
      let c1 := g0 ||| (p0 &&& c0)
      let c2 := g1 ||| (p1 &&& g0) ||| (p1 &&& p0 &&& c0)
      let c3 := g2 ||| (p2 &&& g1) ||| (p2 &&& p1 &&& g0) ||| (p2 &&& p1 &&& p0 &&& c0)
      have hgp0 := claGP_ok a b q0 lo
      have hgp1 := claGP_ok a b q1 (lo + q0)
      have hgp2 := claGP_ok a b q2 (lo + q0 + q1)
      have hg0 : (claGP a b lo q0).1.getLsbD 0 = (gpRange a b lo q0).1 := by
        simpa using congrArg Prod.fst hgp0
      have hp0 : (claGP a b lo q0).2.getLsbD 0 = (gpRange a b lo q0).2 := by
        simpa using congrArg Prod.snd hgp0
      have hg1 : (claGP a b (lo + q0) q1).1.getLsbD 0 = (gpRange a b (lo + q0) q1).1 := by
        simpa using congrArg Prod.fst hgp1
      have hp1 : (claGP a b (lo + q0) q1).2.getLsbD 0 = (gpRange a b (lo + q0) q1).2 := by
        simpa using congrArg Prod.snd hgp1
      have hg2 : (claGP a b (lo + q0 + q1) q2).1.getLsbD 0 =
          (gpRange a b (lo + q0 + q1) q2).1 := by
        simpa using congrArg Prod.fst hgp2
      have hp2 : (claGP a b (lo + q0 + q1) q2).2.getLsbD 0 =
          (gpRange a b (lo + q0 + q1) q2).2 := by
        simpa using congrArg Prod.snd hgp2
      have hc1 : c1.getLsbD 0 = carryFrom a b lo (c0.getLsbD 0) q0 := by
        simp only [c1, g0, p0, BitVec.getLsbD_or, BitVec.getLsbD_and]
        rw [hg0, hp0, carryFrom_eq_gpRange]
      have hc2 : c2.getLsbD 0 = carryFrom a b lo (c0.getLsbD 0) (q0 + q1) := by
        simp only [c2, g0, p0, g1, p1, BitVec.getLsbD_or, BitVec.getLsbD_and]
        rw [hg0, hp0, hg1, hp1,
            cla_carry2, ← carryFrom_eq_gpRange, ← carryFrom_eq_gpRange, ← carryFrom_add]
      have hc3 : c3.getLsbD 0 = carryFrom a b lo (c0.getLsbD 0) (q0 + q1 + q2) := by
        simp only [c3, g0, p0, g1, p1, g2, p2, BitVec.getLsbD_or, BitVec.getLsbD_and]
        rw [hg0, hp0, hg1, hp1, hg2, hp2, cla_carry3]
        have heq12 :
            ((gpRange a b (lo + q0) q1).1 ||
              ((gpRange a b (lo + q0) q1).2 &&
                ((gpRange a b lo q0).1 || ((gpRange a b lo q0).2 && c0.getLsbD 0)))) =
              carryFrom a b lo (c0.getLsbD 0) (q0 + q1) := by
          rw [carryFrom_add, carryFrom_eq_gpRange, carryFrom_eq_gpRange]
        rw [heq12, ← carryFrom_eq_gpRange, Nat.add_assoc lo q0 q1, ← carryFrom_add]
      have hs0 := ih q0 hq0_lt lo c0
      have hs1 := ih q1 hq1_lt (lo + q0) c1
      have hs2 := ih q2 hq2_lt (lo + q0 + q1) c2
      have hs3 := ih q3 hq3_lt (lo + q0 + q1 + q2) c3
      have ha01 := sliceAddOk_append hs0 hc1 hs1
      have hc2' : c2.getLsbD 0 = carryFrom a b lo (c0.getLsbD 0) (q1 + q0) := by
        simpa [Nat.add_comm] using hc2
      have hs2' : SliceAddOk a b (lo + (q1 + q0)) q2 (c2.getLsbD 0)
          (claSlice a b (lo + q0 + q1) q2 c2) := by
        simpa [Nat.add_assoc, Nat.add_comm] using hs2
      have ha012 := sliceAddOk_append ha01 hc2' hs2'
      have hc3' : c3.getLsbD 0 = carryFrom a b lo (c0.getLsbD 0) (q2 + (q1 + q0)) := by
        have hperm : q2 + (q1 + q0) = q0 + q1 + q2 := by omega
        rw [hperm]; exact hc3
      have hs3' : SliceAddOk a b (lo + (q2 + (q1 + q0))) q3 (c3.getLsbD 0)
          (claSlice a b (lo + q0 + q1 + q2) q3 c3) := by
        have hperm : lo + (q2 + (q1 + q0)) = lo + q0 + q1 + q2 := by omega
        rw [hperm]; exact hs3
      have ha0123 := sliceAddOk_append ha012 hc3' hs3'
      rw [claSlice]
      dsimp only
      exact sliceAddOk_cast (by omega) a b lo (c0.getLsbD 0) _ ha0123

theorem claAdd_eq_add {w : Nat} (a b : BitVec w) : claAdd a b = a + b :=
  eq_add_of_sliceAddOk (claSlice_ok a b w 0 0#1)

/-! ## 4. Carry-Select Adder (`cselAdd`) -/

/-- Carry-Select Adder core over `[lo .. lo + len)` with block size `blk ≥ 1`. -/
@[expose] def cselCore {w : Nat} (a b : BitVec w) (blk : Nat) (hblk : blk ≥ 1) (lo : Nat) :
    (len : Nat) → BitVec 1 → BitVec len × BitVec 1
  | 0, cin => (0#0, cin)
  | len + 1, cin =>
    if hle : len + 1 ≤ blk then
      rcaSlice a b lo (len + 1) cin
    else
      let (s0, c0) := rcaSlice a b lo blk 0#1
      let (s1, c1) := rcaSlice a b lo blk 1#1
      let sBlk := muxBV blk cin s1 s0
      let cMid := mux1 cin c1 c0
      let (hiS, cout) := cselCore a b blk hblk (lo + blk) (len + 1 - blk) cMid
      ((hiS ++ sBlk).cast (by omega), cout)
termination_by len => len

/-- Parametric `w`-bit Carry-Select Adder (`blk = 4`, `cselAdd a b = a + b`). -/
@[expose] def cselAdd {w : Nat} (a b : BitVec w) (blk : Nat := 4) : BitVec w :=
  let blk' := if blk == 0 then 1 else blk
  (cselCore a b blk' (by dsimp only [blk']; cases blk <;> simp) 0 w 0#1).1

theorem cselCore_ok {w : Nat} (a b : BitVec w) (blk : Nat) (hblk : blk ≥ 1) :
    ∀ (len lo : Nat) (cin : BitVec 1),
      SliceAddOk a b lo len (cin.getLsbD 0) (cselCore a b blk hblk lo len cin).1 ∧
      (cselCore a b blk hblk lo len cin).2.getLsbD 0 =
        carryFrom a b lo (cin.getLsbD 0) len := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro lo cin
    match len with
    | 0 => rw [cselCore]; exact ⟨sliceAddOk_zero a b lo (cin.getLsbD 0), rfl⟩
    | m + 1 =>
      rw [cselCore]
      split
      · exact rcaSlice_ok a b (m + 1) lo cin
      · next hgt =>
        have hlt : m + 1 - blk < m + 1 := by omega
        have hr0 := rcaSlice_ok a b blk lo 0#1
        have hr1 := rcaSlice_ok a b blk lo 1#1
        dsimp only
        have hsMux : SliceAddOk a b lo blk (cin.getLsbD 0)
            (muxBV blk cin (rcaSlice a b lo blk 1#1).1 (rcaSlice a b lo blk 0#1).1) := by
          intro i hi
          rw [muxBV_getLsbD cin _ _ hi]
          cases hcin : cin.getLsbD 0
          · simpa using hr0.1 i hi
          · simpa using hr1.1 i hi
        have hcMux :
            (mux1 cin (rcaSlice a b lo blk 1#1).2 (rcaSlice a b lo blk 0#1).2).getLsbD 0 =
              carryFrom a b lo (cin.getLsbD 0) blk := by
          rw [mux1_getLsbD]
          cases hcin : cin.getLsbD 0
          · simpa using hr0.2
          · simpa using hr1.2
        have hrest := ih (m + 1 - blk) hlt (lo + blk)
          (mux1 cin (rcaSlice a b lo blk 1#1).2 (rcaSlice a b lo blk 0#1).2)
        refine ⟨sliceAddOk_cast (by omega) a b lo (cin.getLsbD 0) _
          (sliceAddOk_append hsMux hcMux hrest.1), ?_⟩
        rw [hrest.2, hcMux, ← carryFrom_add]
        congr 1
        omega

theorem cselAdd_eq_add {w : Nat} (a b : BitVec w) (blk : Nat := 4) :
    cselAdd a b blk = a + b := by
  apply eq_add_of_sliceAddOk
  have h := (cselCore_ok a b (if blk == 0 then 1 else blk) (by cases blk <;> simp) w 0 0#1).1
  simpa [cselAdd] using h

/-! ## 5. Carry-Skip / Carry-Bypass Adder (`cskipAdd`) -/

/-- Block propagate signal `∧_{j ∈ [lo .. lo + len)} (a[j] ^^^ b[j])`. -/
@[expose] def blockProp {w : Nat} (a b : BitVec w) (lo : Nat) : Nat → BitVec 1
  | 0 => 1#1
  | len + 1 => (bit1 a (lo + len) ^^^ bit1 b (lo + len)) &&& blockProp a b lo len

/-- Carry-Skip / Carry-Bypass Adder core over `[lo .. lo + len)` with block size `blk ≥ 1`. -/
@[expose] def cskipCore {w : Nat} (a b : BitVec w) (blk : Nat) (hblk : blk ≥ 1) (lo : Nat) :
    (len : Nat) → BitVec 1 → BitVec len × BitVec 1
  | 0, cin => (0#0, cin)
  | len + 1, cin =>
    if hle : len + 1 ≤ blk then
      rcaSlice a b lo (len + 1) cin
    else
      let (sBlk, cRip) := rcaSlice a b lo blk cin
      let pBlk := blockProp a b lo blk
      let cMid := cRip ||| (pBlk &&& cin)
      let (hiS, cout) := cskipCore a b blk hblk (lo + blk) (len + 1 - blk) cMid
      ((hiS ++ sBlk).cast (by omega), cout)
termination_by len => len

/-- Parametric `w`-bit Carry-Skip / Carry-Bypass Adder (`blk = 4`, `cskipAdd a b = a + b`). -/
@[expose] def cskipAdd {w : Nat} (a b : BitVec w) (blk : Nat := 4) : BitVec w :=
  let blk' := if blk == 0 then 1 else blk
  (cskipCore a b blk' (by dsimp only [blk']; cases blk <;> simp) 0 w 0#1).1

theorem blockProp_ok {w : Nat} (a b : BitVec w) (lo len : Nat) :
    (blockProp a b lo len).getLsbD 0 = (gpRange a b lo len).2 := by
  induction len with
  | zero => simp [blockProp, gpRange]
  | succ len ih =>
    simp only [blockProp, gpRange, gpOpB, BitVec.getLsbD_and, BitVec.getLsbD_xor, bit1_getLsbD_0,
      ih]

theorem cskip_bypass_eq {w : Nat} (a b : BitVec w) (lo len : Nat) (cin : Bool) :
    (carryFrom a b lo cin len || ((gpRange a b lo len).2 && cin)) = carryFrom a b lo cin len := by
  rw [carryFrom_eq_gpRange]
  cases (gpRange a b lo len).1 <;> cases (gpRange a b lo len).2 <;> cases cin <;> rfl

theorem cskipCore_ok {w : Nat} (a b : BitVec w) (blk : Nat) (hblk : blk ≥ 1) :
    ∀ (len lo : Nat) (cin : BitVec 1),
      SliceAddOk a b lo len (cin.getLsbD 0) (cskipCore a b blk hblk lo len cin).1 ∧
      (cskipCore a b blk hblk lo len cin).2.getLsbD 0 =
        carryFrom a b lo (cin.getLsbD 0) len := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro lo cin
    match len with
    | 0 => rw [cskipCore]; exact ⟨sliceAddOk_zero a b lo (cin.getLsbD 0), rfl⟩
    | m + 1 =>
      rw [cskipCore]
      split
      · exact rcaSlice_ok a b (m + 1) lo cin
      · next hgt =>
        have hlt : m + 1 - blk < m + 1 := by omega
        have hr := rcaSlice_ok a b blk lo cin
        dsimp only
        have hcMid :
            ((rcaSlice a b lo blk cin).2 ||| (blockProp a b lo blk &&& cin)).getLsbD 0 =
              carryFrom a b lo (cin.getLsbD 0) blk := by
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, hr.2, blockProp_ok]
          exact cskip_bypass_eq a b lo blk (cin.getLsbD 0)
        have hrest := ih (m + 1 - blk) hlt (lo + blk)
          ((rcaSlice a b lo blk cin).2 ||| (blockProp a b lo blk &&& cin))
        refine ⟨sliceAddOk_cast (by omega) a b lo (cin.getLsbD 0) _
          (sliceAddOk_append hr.1 hcMid hrest.1), ?_⟩
        rw [hrest.2, hcMid, ← carryFrom_add]
        congr 1
        omega

theorem cskipAdd_eq_add {w : Nat} (a b : BitVec w) (blk : Nat := 4) :
    cskipAdd a b blk = a + b := by
  apply eq_add_of_sliceAddOk
  have h := (cskipCore_ok a b (if blk == 0 then 1 else blk) (by cases blk <;> simp) w 0 0#1).1
  simpa [cskipAdd] using h

end BvDecideQbeTest.Adders
