module

public import LeanQbe.T.Logic.C0StepRules
public import LeanQbe.T.Logic.C0StepAttr
public import LeanQbe.T.Logic.ControlComb
public import LeanQbe.T.Logic.MemLemmas
public import LeanQbe.T.Logic.ProofKitMasks

/-!
# `ProofKitRules`: Pure C0 / BitVec / U32 / Cursor / Loop Combinators

Pure definitions and theorems factored out of `LeanQbe.T.Logic.ProofKit`
(`0` `meta import`, `0` `Kraken.SeparationTactics`). Tactics live in
`LeanQbe.T.Logic.ProofKitTactics`.
-/

set_option autoImplicit false

namespace LeanQbe.T

@[expose] public section

/-- `ys` agrees with `xs` on the prefix `[0, n)`. -/
def PrefixAgrees {α : Type} (n : Nat) (xs ys : List α) : Prop :=
  ∀ i < n, ys[i]? = xs[i]?

namespace PrefixAgrees

theorem refl {α : Type} (n : Nat) (xs : List α) : PrefixAgrees n xs xs := fun _ _ => rfl

end PrefixAgrees

/-- `ys` agrees with `xs` everywhere outside `[lo, hi)`. -/
def OutsideSliceAgrees {α : Type} (lo hi : Nat) (xs ys : List α) : Prop :=
  ∀ i, (i < lo ∨ hi ≤ i) → ys[i]? = xs[i]?

namespace OutsideSliceAgrees

variable {α : Type} {lo hi lo' hi' : Nat} {xs ys zs : List α}

theorem refl (lo hi : Nat) (xs : List α) : OutsideSliceAgrees lo hi xs xs := fun _ _ => rfl

theorem trans (h₁ : OutsideSliceAgrees lo hi xs ys) (h₂ : OutsideSliceAgrees lo hi ys zs) :
    OutsideSliceAgrees lo hi xs zs :=
  fun i hne => (h₂ i hne).trans (h₁ i hne)

theorem mono (h : OutsideSliceAgrees lo hi xs ys) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    OutsideSliceAgrees lo' hi' xs ys :=
  fun i hor => h i (hor.elim (fun h1 => Or.inl (Nat.lt_of_lt_of_le h1 hlo))
    (fun h2 => Or.inr (Nat.le_trans hhi h2)))

theorem getElem?_lt (h : OutsideSliceAgrees lo hi xs ys) {i : Nat} (h1 : i < lo) :
    ys[i]? = xs[i]? :=
  h i (Or.inl h1)

theorem getElem?_ge (h : OutsideSliceAgrees lo hi xs ys) {i : Nat} (h2 : hi ≤ i) :
    ys[i]? = xs[i]? :=
  h i (Or.inr h2)

theorem set_of_mem (xs : List α) {k : Nat} (v : α) (h1 : lo ≤ k) (h2 : k < hi) :
    OutsideSliceAgrees lo hi xs (xs.set k v) :=
  fun i hor => List.getElem?_set_ne (by omega)

theorem update_set (h : OutsideSliceAgrees lo hi xs ys) {k : Nat} (v : α)
    (h1 : lo ≤ k) (h2 : k < hi) : OutsideSliceAgrees lo hi xs (ys.set k v) :=
  h.trans (set_of_mem ys v h1 h2)

theorem to_prefix (h : OutsideSliceAgrees lo hi xs ys) : PrefixAgrees lo xs ys :=
  fun _ h1 => h.getElem?_lt h1

end OutsideSliceAgrees

end

end LeanQbe.T

namespace LeanQbe.T.ProofKit

/-! ## 1. Pure Cursor Structures (`@[expose]`) -/

public section

/-- Read-only array scan invariant over index slice `[lo, hi)` of `xs` paired with
arbitrary extra loop state `st : α`. -/
structure ArrayCursorInv {β : Type} {α : Type _} (lo hi : Nat) (xs : List β)
    (Inv : Nat → α → Prop) (idx : Nat) (st : α) : Prop where
  lo_le : lo ≤ idx
  idx_le : idx ≤ hi
  hi_le : hi ≤ xs.length
  inv : Inv idx st

/-- Mutating array scan invariant over index slice `[lo, hi)` starting from `xs₀`,
tracking that length is preserved and elements outside `[lo, idx)` still match `xs₀`. -/
structure ArrayMutCursorInv {β : Type} {α : Type _} (lo hi : Nat) (xs₀ : List β)
    (Inv : Nat → List β → α → Prop) (idx : Nat) (xs : List β) (st : α) : Prop where
  lo_le : lo ≤ idx
  idx_le : idx ≤ hi
  hi_le : hi ≤ xs₀.length
  len_eq : xs.length = xs₀.length
  outside_eq : OutsideSliceAgrees lo idx xs₀ xs
  inv : Inv idx xs st

end

/-! ## 2. Additive `@[bv_c0]` Normalization Rules -/

public section

private theorem nat_pow_pos_two (k : Nat) : 0 < 2 ^ k :=
  Nat.pow_pos (by decide)

@[bv_c0] theorem bv_c0_toNat_ofNat_lit {w n : Nat} :
    (@OfNat.ofNat (BitVec w) n BitVec.instOfNat).toNat = n % 2 ^ w :=
  rfl

@[bv_c0] theorem bv_c0_toNat_zero {w : Nat} :
    (0 : BitVec w).toNat = 0 :=
  BitVec.toNat_zero

theorem bv_c0_toNat_setWidth_of_le {n w : Nat} (x : BitVec n) (hle : n ≤ w) :
    (x.setWidth w).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hle))

theorem bv_c0_toNat_setWidth_of_ble {n w : Nat} (x : BitVec n) (h : Nat.ble n w = true) :
    (x.setWidth w).toNat = x.toNat :=
  bv_c0_toNat_setWidth_of_le x (Nat.le_of_ble_eq_true h)

@[bv_c0 high] theorem bv_c0_zext1_32 (x : BitVec 1) : (x.setWidth 32).toNat = x.toNat :=
  bv_c0_toNat_setWidth_of_le x (by decide)

@[bv_c0 high] theorem bv_c0_zext1_64 (x : BitVec 1) : (x.setWidth 64).toNat = x.toNat :=
  bv_c0_toNat_setWidth_of_le x (by decide)

@[bv_c0 high] theorem bv_c0_zext8_16 (x : BitVec 8) : (x.setWidth 16).toNat = x.toNat :=
  bv_c0_toNat_setWidth_of_le x (by decide)

@[bv_c0 high] theorem bv_c0_zext_self {w : Nat} (x : BitVec w) :
    (x.setWidth w).toNat = x.toNat :=
  bv_c0_toNat_setWidth_of_le x (Nat.le_refl w)

@[bv_c0] theorem bv_c0_toNat_shiftLeft_nat {w : Nat} (x : BitVec w) (k : Nat) :
    (x <<< k).toNat = (x.toNat * 2 ^ k) % 2 ^ w := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

@[bv_c0] theorem bv_c0_toNat_shiftLeft_bv {w m : Nat} (x : BitVec w) (y : BitVec m) :
    (x <<< y).toNat = (x.toNat * 2 ^ y.toNat) % 2 ^ w := by
  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

@[bv_c0] theorem bv_c0_toNat_ushiftRight_nat {w : Nat} (x : BitVec w) (k : Nat) :
    (x >>> k).toNat = x.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

@[bv_c0] theorem bv_c0_toNat_ushiftRight_bv {w m : Nat} (x : BitVec w) (y : BitVec m) :
    (x >>> y).toNat = x.toNat / 2 ^ y.toNat := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

@[bv_c0] theorem bv_c0_toNat_udiv {w : Nat} (x y : BitVec w) :
    (x / y).toNat = x.toNat / y.toNat :=
  BitVec.toNat_udiv

@[bv_c0] theorem bv_c0_toNat_umod {w : Nat} (x y : BitVec w) :
    (x % y).toNat = x.toNat % y.toNat :=
  BitVec.toNat_umod

theorem bv_c0_toNat_and_one_of_le {w : Nat} (x : BitVec w) (hw : 1 ≤ w) :
    (x &&& 1#w).toNat = x.toNat % 2 := by
  rw [BitVec.toNat_and, BitVec.toNat_one hw]
  simp [Nat.and_two_pow_sub_one_eq_mod x.toNat 1]

@[bv_c0 high] theorem bv_c0_toNat_and_one_64 (x : BitVec 64) :
    (x &&& 1#64).toNat = x.toNat % 2 :=
  bv_c0_toNat_and_one_of_le x (by decide)

@[bv_c0 high] theorem bv_c0_toNat_and_one_32 (x : BitVec 32) :
    (x &&& 1#32).toNat = x.toNat % 2 :=
  bv_c0_toNat_and_one_of_le x (by decide)

@[bv_c0 high] theorem bv_c0_toNat_and_one_16 (x : BitVec 16) :
    (x &&& 1#16).toNat = x.toNat % 2 :=
  bv_c0_toNat_and_one_of_le x (by decide)

@[bv_c0 high] theorem bv_c0_toNat_and_one_8 (x : BitVec 8) :
    (x &&& 1#8).toNat = x.toNat % 2 :=
  bv_c0_toNat_and_one_of_le x (by decide)

@[bv_c0 high] theorem bv_c0_toNat_and_bv_one_64 (x : BitVec 64) :
    (x &&& BitVec.ofNat 64 1).toNat = x.toNat % 2 :=
  bv_c0_toNat_and_one_64 x

@[bv_c0 high] theorem bv_c0_toNat_and_bv_one_32 (x : BitVec 32) :
    (x &&& BitVec.ofNat 32 1).toNat = x.toNat % 2 :=
  bv_c0_toNat_and_one_32 x

private theorem testBit_two_mul (k j : Nat) : (2 * k).testBit (j + 1) = k.testBit j := by
  have : 2 * k = k <<< 1 := by rw [Nat.shiftLeft_eq]; omega
  rw [this, Nat.testBit_shiftLeft]
  simp

private theorem testBit_two_mul_add_one (k j : Nat) :
    (2 * k + 1).testBit (j + 1) = k.testBit j := by
  rw [Nat.testBit_succ, show (2 * k + 1) / 2 = k by omega]

private theorem nat_two_mul_or_one (k : Nat) : (2 * k) ||| 1 = 2 * k + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  cases i with
  | zero =>
    simp [Nat.testBit_zero]
  | succ j =>
    have h1 : (1 : Nat).testBit (j + 1) = false := by simp [Nat.testBit_succ]
    simp [testBit_two_mul, testBit_two_mul_add_one, h1]

theorem bv_c0_toNat_shl1_or_one_of_le {w : Nat} (x : BitVec w) (hw : 1 ≤ w) :
    ((x <<< 1) ||| 1#w).toNat = (2 * x.toNat + 1) % 2 ^ w := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_one hw]
  have hdvd : 2 ∣ 2 ^ w := by
    refine ⟨2 ^ (w - 1), ?_⟩
    have hw' : w = (w - 1) + 1 := by omega
    calc
      2 ^ w = 2 ^ ((w - 1) + 1) := by rw [← hw']
      _ = 2 ^ (w - 1) * 2 := Nat.pow_succ 2 (w - 1)
      _ = 2 * 2 ^ (w - 1) := Nat.mul_comm _ _
  obtain ⟨m, hm⟩ := hdvd
  have heven : (x.toNat * 2 ^ 1) % 2 ^ w = 2 * (x.toNat % m) := by
    rw [Nat.pow_one, Nat.mul_comm x.toNat 2, hm, Nat.mul_mod_mul_left]
  rw [heven, nat_two_mul_or_one]
  have hm_pos : 0 < m := by
    have hpos := nat_pow_pos_two w
    omega
  have hlt : 2 * (x.toNat % m) + 1 < 2 ^ w := by
    have hmod : x.toNat % m < m := Nat.mod_lt _ hm_pos
    omega
  have hmod2 : 2 * (x.toNat % m) = (2 * x.toNat) % (2 * m) :=
    (Nat.mul_mod_mul_left 2 x.toNat m).symm
  rw [← Nat.mod_eq_of_lt hlt, hm, Nat.add_mod (2 * (x.toNat % m)) 1 (2 * m), hmod2,
    Nat.mod_mod, ← Nat.add_mod (2 * x.toNat) 1 (2 * m)]

@[bv_c0 high] theorem bv_c0_toNat_shl1_or_one_64 (x : BitVec 64) :
    ((x <<< 1) ||| 1#64).toNat = (2 * x.toNat + 1) % 2 ^ 64 :=
  bv_c0_toNat_shl1_or_one_of_le x (by decide)

@[bv_c0 high] theorem bv_c0_toNat_shl1_or_one_32 (x : BitVec 32) :
    ((x <<< 1) ||| 1#32).toNat = (2 * x.toNat + 1) % 2 ^ 32 :=
  bv_c0_toNat_shl1_or_one_of_le x (by decide)

@[bv_c0 high] theorem bv_c0_toNat_zext32_shl1_or_one (x : BitVec 32) :
    ((x.setWidth 64 <<< 1) ||| 1#64).toNat = 2 * x.toNat + 1 := by
  rw [bv_c0_toNat_shl1_or_one_64, bv_c0_toNat_setWidth_of_le x (by decide)]
  exact Nat.mod_eq_of_lt (by have := x.isLt; omega)

private theorem nat_two_mul_xor_one (k : Nat) : (2 * k) ^^^ 1 = 2 * k + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ j =>
    have h1 : (1 : Nat).testBit (j + 1) = false := by simp [Nat.testBit_succ]
    simp [testBit_two_mul, testBit_two_mul_add_one, h1]

private theorem nat_two_mul_add_one_xor_one (k : Nat) : (2 * k + 1) ^^^ 1 = 2 * k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ j =>
    have h1 : (1 : Nat).testBit (j + 1) = false := by simp [Nat.testBit_succ]
    simp [testBit_two_mul, testBit_two_mul_add_one, h1]

theorem bv_c0_toNat_xor_one_of_le {w : Nat} (x : BitVec w) (hw : 1 ≤ w) :
    (x ^^^ 1#w).toNat = if x.toNat % 2 = 0 then x.toNat + 1 else x.toNat - 1 := by
  rw [BitVec.toNat_xor, BitVec.toNat_one hw]
  split
  · rename_i hm
    have hx : x.toNat = 2 * (x.toNat / 2) := by omega
    calc
      x.toNat ^^^ 1 = (2 * (x.toNat / 2)) ^^^ 1 := by rw [← hx]
      _ = 2 * (x.toNat / 2) + 1 := nat_two_mul_xor_one (x.toNat / 2)
      _ = x.toNat + 1 := by omega
  · rename_i hm
    have hx : x.toNat = 2 * (x.toNat / 2) + 1 := by omega
    calc
      x.toNat ^^^ 1 = (2 * (x.toNat / 2) + 1) ^^^ 1 := by rw [← hx]
      _ = 2 * (x.toNat / 2) := nat_two_mul_add_one_xor_one (x.toNat / 2)
      _ = x.toNat - 1 := by omega

@[bv_c0 high] theorem bv_c0_toNat_xor_one_ushiftRight {w : Nat} (x : BitVec w) (hw : 1 ≤ w) :
    ((x ^^^ 1#w) >>> 1).toNat = x.toNat / 2 := by
  rw [bv_c0_toNat_ushiftRight_nat, bv_c0_toNat_xor_one_of_le x hw, Nat.pow_one]
  split <;> omega

@[bv_c0 high] theorem bv_c0_toNat_xor_one_ushiftRight_64 (x : BitVec 64) :
    ((x ^^^ 1#64) >>> 1).toNat = x.toNat / 2 :=
  bv_c0_toNat_xor_one_ushiftRight x (by decide)

@[bv_c0 high] theorem bv_c0_toNat_xor_one_ushiftRight_32 (x : BitVec 32) :
    ((x ^^^ 1#32) >>> 1).toNat = x.toNat / 2 :=
  bv_c0_toNat_xor_one_ushiftRight x (by decide)

/-! ### `c0_bv_omega`-only equality & subtraction bridges (NOT in `@[bv_c0]`) -/

theorem bv_c0_eq_iff {w : Nat} (a b : BitVec w) : a = b ↔ a.toNat = b.toNat :=
  BitVec.toNat_eq

theorem bv_c0_ne_iff {w : Nat} (a b : BitVec w) : a ≠ b ↔ a.toNat ≠ b.toNat := by
  simp [BitVec.toNat_eq]

theorem bv_c0_lt_iff {w : Nat} (a b : BitVec w) : a < b ↔ a.toNat < b.toNat :=
  BitVec.lt_def

theorem bv_c0_le_iff {w : Nat} (a b : BitVec w) : a ≤ b ↔ a.toNat ≤ b.toNat :=
  BitVec.le_def

theorem bv_c0_toNat_sub_of_le_toNat {w : Nat} (x y : BitVec w) (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

theorem bv_c0_toNat_xor_one_64 (x : BitVec 64) :
    (x ^^^ 1#64).toNat = if x.toNat % 2 = 0 then x.toNat + 1 else x.toNat - 1 :=
  bv_c0_toNat_xor_one_of_le x (by decide)

theorem bv_c0_toNat_xor_one_32 (x : BitVec 32) :
    (x ^^^ 1#32).toNat = if x.toNat % 2 = 0 then x.toNat + 1 else x.toNat - 1 :=
  bv_c0_toNat_xor_one_of_le x (by decide)

theorem bv_c0_toNat_xor_one_8 (x : BitVec 8) :
    (x ^^^ 1#8).toNat = if x.toNat % 2 = 0 then x.toNat + 1 else x.toNat - 1 :=
  bv_c0_toNat_xor_one_of_le x (by decide)

theorem bv_c0_ult_iff_toNat {w : Nat} (a b : BitVec w) :
    BitVec.ult a b = true ↔ a.toNat < b.toNat :=
  ⟨of_decide_eq_true, decide_eq_true⟩

theorem bv_c0_ule_iff_toNat {w : Nat} (a b : BitVec w) :
    BitVec.ule a b = true ↔ a.toNat ≤ b.toNat :=
  ⟨of_decide_eq_true, decide_eq_true⟩

theorem bv_c0_toNat_sub_of_eq {w : Nat} (x y : BitVec w) {nx ny : Nat}
    (hx : x.toNat = nx) (hy : y.toNat = ny) (hle : ny ≤ nx) :
    (x - y).toNat = nx - ny := by
  subst hx; subst hy
  exact bv_c0_toNat_sub_of_le_toNat x y hle

@[bv_c0] theorem bv_c0_toNat_truncate {n w : Nat} (x : BitVec n) :
    (x.truncate w).toNat = x.toNat % 2 ^ w :=
  BitVec.toNat_setWidth (i := w) (x := x)

/- The `8/16/32 → 32/64` zero-extension rules live in `C0Step`; raise them to `high` here
instead of re-proving duplicates. -/
attribute [bv_c0 high] LeanQbe.T.bv_c0_zext8_32 LeanQbe.T.bv_c0_zext8_64
  LeanQbe.T.bv_c0_zext16_32 LeanQbe.T.bv_c0_zext16_64 LeanQbe.T.bv_c0_zext32_64

theorem bv_c0_toNat_signExtend_of_lt {n w : Nat} (x : BitVec n)
    (hx : x.toNat < 2 ^ (n - 1)) :
    (x.signExtend w).toNat = x.toNat % 2 ^ w := by
  have hmsb : x.msb = false := by
    rw [BitVec.msb_eq_toNat, decide_eq_false (Nat.not_le.mpr hx)]
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb, BitVec.toNat_setWidth]

theorem bv_c0_toNat_signExtend_of_lt_le {n w : Nat} (x : BitVec n)
    (hle : n ≤ w) (hx : x.toNat < 2 ^ (n - 1)) :
    (x.signExtend w).toNat = x.toNat := by
  rw [bv_c0_toNat_signExtend_of_lt x hx]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hle))

theorem bv_c0_toNat_signExtend_of_eq_lt {n w : Nat} (x : BitVec n) {nx : Nat}
    (hx : x.toNat = nx) (hle : n ≤ w) (hlt : nx < 2 ^ (n - 1)) :
    (x.signExtend w).toNat = nx := by
  subst hx
  exact bv_c0_toNat_signExtend_of_lt_le x hle hlt

theorem bv_c0_toNat_signExtend_of_eq_ble {n w : Nat} (x : BitVec n) {nx : Nat}
    (hx : x.toNat = nx) (hble : Nat.ble n w = true) (hlt : nx < 2 ^ (n - 1)) :
    (x.signExtend w).toNat = nx :=
  bv_c0_toNat_signExtend_of_eq_lt x hx (Nat.le_of_ble_eq_true hble) hlt

theorem bv_c0_toNat_truncate_of_ble {n w : Nat} (x : BitVec n) (h : Nat.ble n w = true) :
    (x.truncate w).toNat = x.toNat :=
  bv_c0_toNat_setWidth_of_ble x h

theorem list_getElem?_getD_of_lt {α : Type _} {xs : List α} {i : Nat}
    (hi : i < xs.length) (d : α) :
    xs[i]?.getD d = xs[i] := by
  simp [hi]

/-! ### `U32Kit`: 32-bit `BitVec` / `UInt32` Arithmetic & Widening/Narrowing Roundtrips -/

namespace U32Kit

theorem bv32_toNat_lt (x : BitVec 32) : x.toNat < 2 ^ 32 :=
  x.isLt

theorem bv32_toNat_le (x : BitVec 32) : x.toNat ≤ 0xFFFFFFFF := by
  have := x.isLt; omega

theorem u32_toNat_lt (x : UInt32) : x.toNat < 2 ^ 32 :=
  x.toBitVec.isLt

theorem u8_toNat_lt (x : UInt8) : x.toNat < 2 ^ 8 :=
  x.toBitVec.isLt

theorem u64_toNat_lt (x : UInt64) : x.toNat < 2 ^ 64 :=
  x.toBitVec.isLt

@[bv_c0] theorem u32_toNat_toBitVec (x : UInt32) : x.toBitVec.toNat = x.toNat :=
  UInt32.toNat_toBitVec x

@[bv_c0] theorem u32_ofNat_toBitVec (n : Nat) :
    (UInt32.ofNat n).toBitVec = BitVec.ofNat 32 n :=
  UInt32.toBitVec_ofNat n

@[bv_c0] theorem u32_ofNat_toNat (n : Nat) :
    (UInt32.ofNat n).toNat = n % 2 ^ 32 :=
  UInt32.toNat_ofNat'

@[bv_c0] theorem u32_ofNat_lit_toNat (n : Nat) :
    (OfNat.ofNat n : UInt32).toNat = n % 2 ^ 32 :=
  UInt32.toNat_ofNat'

@[bv_c0] theorem u8_ofNat_toNat (n : Nat) :
    (UInt8.ofNat n).toNat = n % 2 ^ 8 :=
  UInt8.toNat_ofNat'

@[bv_c0] theorem u8_ofNat_lit_toNat (n : Nat) :
    (OfNat.ofNat n : UInt8).toNat = n % 2 ^ 8 :=
  UInt8.toNat_ofNat'

@[bv_c0] theorem u64_ofNat_toNat (n : Nat) :
    (UInt64.ofNat n).toNat = n % 2 ^ 64 :=
  UInt64.toNat_ofNat'

@[bv_c0] theorem u64_ofNat_lit_toNat (n : Nat) :
    (OfNat.ofNat n : UInt64).toNat = n % 2 ^ 64 :=
  UInt64.toNat_ofNat'

theorem u8_eq_iff (a b : UInt8) : a = b ↔ a.toNat = b.toNat :=
  ⟨congrArg UInt8.toNat, fun h => UInt8.toBitVec_inj.mp
    (BitVec.eq_of_toNat_eq (by simpa [UInt8.toNat_toBitVec] using h))⟩

theorem u32_eq_iff (a b : UInt32) : a = b ↔ a.toNat = b.toNat :=
  ⟨congrArg UInt32.toNat, fun h => UInt32.toBitVec_inj.mp
    (BitVec.eq_of_toNat_eq (by simpa [UInt32.toNat_toBitVec] using h))⟩

theorem u64_eq_iff (a b : UInt64) : a = b ↔ a.toNat = b.toNat :=
  ⟨congrArg UInt64.toNat, fun h => UInt64.toBitVec_inj.mp
    (BitVec.eq_of_toNat_eq (by simpa [UInt64.toNat_toBitVec] using h))⟩

theorem u8_ne_iff (a b : UInt8) : a ≠ b ↔ a.toNat ≠ b.toNat := by
  simp [u8_eq_iff]

theorem u32_ne_iff (a b : UInt32) : a ≠ b ↔ a.toNat ≠ b.toNat := by
  simp [u32_eq_iff]

theorem u64_ne_iff (a b : UInt64) : a ≠ b ↔ a.toNat ≠ b.toNat := by
  simp [u64_eq_iff]

theorem u8_toNat_sub_of_eq (x y : UInt8) {nx ny : Nat}
    (hx : x.toNat = nx) (hy : y.toNat = ny) (hle : ny ≤ nx) :
    (x - y).toNat = nx - ny := by
  subst hx; subst hy
  exact UInt8.toNat_sub_of_le x y (UInt8.le_iff_toNat_le.mpr hle)

theorem u32_toNat_sub_of_eq (x y : UInt32) {nx ny : Nat}
    (hx : x.toNat = nx) (hy : y.toNat = ny) (hle : ny ≤ nx) :
    (x - y).toNat = nx - ny := by
  subst hx; subst hy
  exact UInt32.toNat_sub_of_le x y (UInt32.le_iff_toNat_le.mpr hle)

theorem u64_toNat_sub_of_eq (x y : UInt64) {nx ny : Nat}
    (hx : x.toNat = nx) (hy : y.toNat = ny) (hle : ny ≤ nx) :
    (x - y).toNat = nx - ny := by
  subst hx; subst hy
  exact UInt64.toNat_sub_of_le x y (UInt64.le_iff_toNat_le.mpr hle)

theorem bv32_toNat_add_of_lt {x y : BitVec 32} (h : x.toNat + y.toNat < 2 ^ 32) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem bv32_toNat_sub_of_le {x y : BitVec 32} (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat :=
  bv_c0_toNat_sub_of_le_toNat x y h

theorem bv32_toNat_mul_of_lt {x y : BitVec 32} (h : x.toNat * y.toNat < 2 ^ 32) :
    (x * y).toNat = x.toNat * y.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

theorem bv32_toNat_shl_of_lt {x : BitVec 32} {k : Nat} (h : x.toNat * 2 ^ k < 2 ^ 32) :
    (x <<< k).toNat = x.toNat * 2 ^ k := by
  rw [bv_c0_toNat_shiftLeft_nat, Nat.mod_eq_of_lt h]

theorem bv32_toNat_ushiftRight (x : BitVec 32) (k : Nat) :
    (x >>> k).toNat = x.toNat / 2 ^ k :=
  bv_c0_toNat_ushiftRight_nat x k

@[bv_c0 high] theorem bv32_setWidth64_toNat (x : BitVec 32) :
    (x.setWidth 64).toNat = x.toNat :=
  bv_c0_toNat_setWidth_of_le x (by decide)

@[bv_c0 high] theorem bv32_setWidth64_setWidth32 (x : BitVec 32) :
    (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, bv32_setWidth64_toNat, Nat.mod_eq_of_lt x.isLt]

@[bv_c0 high] theorem bv32_setWidth64_truncate32 (x : BitVec 32) :
    (x.setWidth 64).truncate 32 = x :=
  bv32_setWidth64_setWidth32 x

theorem bv64_setWidth32_setWidth64_of_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    (x.setWidth 32).setWidth 64 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [bv32_setWidth64_toNat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]

theorem bv64_truncate32_setWidth64_of_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    (x.truncate 32).setWidth 64 = x :=
  bv64_setWidth32_setWidth64_of_lt hx

theorem bv32_setWidth64_add_of_lt {x y : BitVec 32} (h : x.toNat + y.toNat < 2 ^ 32) :
    (x + y).setWidth 64 = x.setWidth 64 + y.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [bv32_setWidth64_toNat, BitVec.toNat_add, Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt (show x.toNat + y.toNat < 2 ^ 64 by omega)]

theorem bv32_setWidth64_sub_of_le {x y : BitVec 32} (h : y.toNat ≤ x.toNat) :
    (x - y).setWidth 64 = x.setWidth 64 - y.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have h64 : (y.setWidth 64).toNat ≤ (x.setWidth 64).toNat := by
    simp only [bv32_setWidth64_toNat]; exact h
  rw [bv32_setWidth64_toNat, bv32_toNat_sub_of_le h,
    bv_c0_toNat_sub_of_le_toNat _ _ h64, bv32_setWidth64_toNat, bv32_setWidth64_toNat]

theorem bv64_add_truncate32 (x y : BitVec 64) :
    (x + y).truncate 32 = x.truncate 32 + y.truncate 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  rw [Nat.mod_mod_of_dvd (x.toNat + y.toNat) (by decide), Nat.add_mod]

theorem bv64_add_setWidth32 (x y : BitVec 64) :
    (x + y).setWidth 32 = x.setWidth 32 + y.setWidth 32 :=
  bv64_add_truncate32 x y

theorem bv32_xor_one_lt {x : BitVec 32} {n : Nat} (hx : x.toNat < 2 * n) :
    (x ^^^ 1#32).toNat < 2 * n := by
  rw [bv_c0_toNat_xor_one_32]
  split <;> omega

theorem bv32_xor_one_self (x : BitVec 32) : (x ^^^ 1#32) ^^^ 1#32 = x := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem bv32_shl1_or_one_ushiftRight1 {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    (((x <<< 1) ||| 1#32) >>> 1).toNat = x.toNat := by
  rw [bv_c0_toNat_ushiftRight_nat, bv_c0_toNat_shl1_or_one_32, Nat.pow_one,
    Nat.mod_eq_of_lt (by omega)]
  omega

end U32Kit

end

public section

/-! ## 4. Structured While-State and Array-Cursor Combinators -/

theorem ArrayCursorInv.ofNat_add_one {w : Nat} (k : Nat) :
    BitVec.ofNat w k + (1 : BitVec w) = BitVec.ofNat w (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, bv_c0_toNat_ofNat_lit]
  rw [← Nat.add_mod]

theorem ArrayCursorInv.toNat_ofNat_lt {w k : Nat} (hk : k < 2 ^ w) :
    (BitVec.ofNat w k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

/-- Alias for `LeanQbe.T.wp_while_state` exported in `ProofKit`. -/
theorem c0_while_state {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    {α : Type _} (proj : α → Tup Val ts) (μ : α → Nat) (Inv : α → Mem 64 → Prop)
    (hentry : ∀ J : Cont ts, (∀ st m', Inv st m' → J (proj st) m') →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (st : α) (m' : Mem 64), Inv st m' →
      (∀ st' m'', μ st' < μ st → Inv st' m'' → J (proj st') m'') →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (proj st)) m') :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  LeanQbe.T.wp_while_state proj μ Inv hentry hbody

/-- `wp_while_state` with pure invariant `Inv : α → Prop` separated from spatial
separation-logic state `MemPred : α → Mem 64 → Prop` and caller frame `R`. -/
theorem wp_while_state_mem {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    {α : Type _} (proj : α → Tup Val ts) (μ : α → Nat)
    (Inv : α → Prop) (MemPred : α → Mem 64 → Prop) (R : Mem 64 → Prop)
    (hentry : ∀ J : Cont ts,
      (∀ st ml, Inv st → (MemPred st ⋆ R) ml → J (proj st) ml) →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (st : α) (ml : Mem 64),
      Inv st → (MemPred st ⋆ R) ml →
      (∀ st' ml', μ st' < μ st → Inv st' → (MemPred st' ⋆ R) ml' → J (proj st') ml') →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (proj st)) ml) :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  LeanQbe.T.wp_while_state proj μ (fun st ml => Inv st ∧ (MemPred st ⋆ R) ml)
    (fun J hJ => hentry J fun st ml hi hm => hJ st ml ⟨hi, hm⟩)
    (fun J st ml ⟨hi, hm⟩ hJ => hbody J st ml hi hm fun st' ml' hlt hi' hm' =>
      hJ st' ml' hlt ⟨hi', hm'⟩)

/-! ### `ArrayCursorInv` and `ArrayMutCursorInv` combinators -/

namespace ArrayCursorInv

theorem init {β : Type} {α : Type _} {lo hi : Nat} {xs : List β}
    {Inv : Nat → α → Prop} {st : α}
    (hle : lo ≤ hi) (hi_len : hi ≤ xs.length) (hinv : Inv lo st) :
    ArrayCursorInv lo hi xs Inv lo st :=
  ⟨Nat.le_refl lo, hle, hi_len, hinv⟩

theorem step {β : Type} {α : Type _} {lo hi idx : Nat} {xs : List β}
    {Inv : Nat → α → Prop} {st st' : α}
    (h : ArrayCursorInv lo hi xs Inv idx st) (hlt : idx < hi) (hinv : Inv (idx + 1) st') :
    ArrayCursorInv lo hi xs Inv (idx + 1) st' :=
  ⟨Nat.le_trans h.lo_le (Nat.le_succ idx), hlt, h.hi_le, hinv⟩

theorem idx_lt_length {β : Type} {α : Type _} {lo hi idx : Nat} {xs : List β}
    {Inv : Nat → α → Prop} {st : α}
    (h : ArrayCursorInv lo hi xs Inv idx st) (hlt : idx < hi) : idx < xs.length :=
  Nat.lt_of_lt_of_le hlt h.hi_le

theorem done {β : Type} {α : Type _} {lo hi idx : Nat} {xs : List β}
    {Inv : Nat → α → Prop} {st : α}
    (h : ArrayCursorInv lo hi xs Inv idx st) (hne : ¬ idx < hi) :
    idx = hi ∧ Inv hi st := by
  have heq : idx = hi := Nat.le_antisymm h.idx_le (Nat.not_lt.mp hne)
  subst heq
  exact ⟨rfl, h.inv⟩

end ArrayCursorInv

namespace ArrayMutCursorInv

theorem init {β : Type} {α : Type _} {lo hi : Nat} {xs₀ : List β}
    {Inv : Nat → List β → α → Prop} {st : α}
    (hle : lo ≤ hi) (hi_len : hi ≤ xs₀.length) (hinv : Inv lo xs₀ st) :
    ArrayMutCursorInv lo hi xs₀ Inv lo xs₀ st :=
  ⟨Nat.le_refl lo, hle, hi_len, rfl, OutsideSliceAgrees.refl lo lo xs₀, hinv⟩

theorem step_set {β : Type} {α : Type _} {lo hi idx : Nat} {xs₀ xs : List β}
    {Inv : Nat → List β → α → Prop} {st st' : α}
    (h : ArrayMutCursorInv lo hi xs₀ Inv idx xs st) (hlt : idx < hi) (v : β)
    (hinv : Inv (idx + 1) (xs.set idx v) st') :
    ArrayMutCursorInv lo hi xs₀ Inv (idx + 1) (xs.set idx v) st' := by
  have hmono : OutsideSliceAgrees lo (idx + 1) xs₀ xs :=
    h.outside_eq.mono (Nat.le_refl lo) (Nat.le_succ idx)
  refine ⟨Nat.le_trans h.lo_le (Nat.le_succ idx), hlt, h.hi_le, ?_, ?_, hinv⟩
  · simpa [List.length_set] using h.len_eq
  · exact hmono.update_set v h.lo_le (Nat.lt_succ_self idx)

theorem step_skip {β : Type} {α : Type _} {lo hi idx : Nat} {xs₀ xs : List β}
    {Inv : Nat → List β → α → Prop} {st st' : α}
    (h : ArrayMutCursorInv lo hi xs₀ Inv idx xs st) (hlt : idx < hi)
    (hinv : Inv (idx + 1) xs st') :
    ArrayMutCursorInv lo hi xs₀ Inv (idx + 1) xs st' :=
  ⟨Nat.le_trans h.lo_le (Nat.le_succ idx), hlt, h.hi_le, h.len_eq,
    h.outside_eq.mono (Nat.le_refl lo) (Nat.le_succ idx), hinv⟩

theorem idx_lt_length {β : Type} {α : Type _} {lo hi idx : Nat} {xs₀ xs : List β}
    {Inv : Nat → List β → α → Prop} {st : α}
    (h : ArrayMutCursorInv lo hi xs₀ Inv idx xs st) (hlt : idx < hi) : idx < xs.length := by
  rw [h.len_eq]
  exact Nat.lt_of_lt_of_le hlt h.hi_le

theorem get_unwritten {β : Type} {α : Type _} {lo hi idx : Nat} {xs₀ xs : List β}
    {Inv : Nat → List β → α → Prop} {st : α}
    (h : ArrayMutCursorInv lo hi xs₀ Inv idx xs st) {k : Nat} (hk : idx ≤ k) :
    xs[k]? = xs₀[k]? :=
  h.outside_eq.getElem?_ge hk

theorem prefix_eq {β : Type} {α : Type _} {lo hi idx : Nat} {xs₀ xs : List β}
    {Inv : Nat → List β → α → Prop} {st : α}
    (h : ArrayMutCursorInv lo hi xs₀ Inv idx xs st) :
    PrefixAgrees lo xs₀ xs :=
  h.outside_eq.to_prefix

theorem done {β : Type} {α : Type _} {lo hi idx : Nat} {xs₀ xs : List β}
    {Inv : Nat → List β → α → Prop} {st : α}
    (h : ArrayMutCursorInv lo hi xs₀ Inv idx xs st) (hne : ¬ idx < hi) :
    idx = hi ∧ xs.length = xs₀.length ∧ OutsideSliceAgrees lo hi xs₀ xs ∧ Inv hi xs st := by
  have heq : idx = hi := Nat.le_antisymm h.idx_le (Nat.not_lt.mp hne)
  subst heq
  exact ⟨rfl, h.len_eq, h.outside_eq, h.inv⟩

end ArrayMutCursorInv

/-- Read-only 64-bit array-cursor loop rule (`i64 :: tsRest`), managing index bounds
`ArrayCursorInv lo hi xs Inv idx st` and decreasing measure `hi - idx`. -/
theorem wp_while_cursor64 {Γ : Env} {rs tsRest : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64}
    {bodies : Tup Cont [i64 :: tsRest] → Blocks Val Cont rs [i64 :: tsRest]}
    {entry : Tup Cont [i64 :: tsRest] → Expr Val Cont rs}
    {β : Type} {α : Type _} (lo hi : Nat) (xs : List β) (proj : α → Tup Val tsRest)
    (Inv : Nat → α → Prop) (MemPred : Nat → α → Mem 64 → Prop) (R : Mem 64 → Prop)
    (hentry : ∀ J : Cont (i64 :: tsRest),
      (∀ idx st ml, ArrayCursorInv lo hi xs Inv idx st → (MemPred idx st ⋆ R) ml →
        J (BitVec.ofNat 64 idx, proj st) ml) →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont (i64 :: tsRest)) (idx : Nat) (st : α) (ml : Mem 64),
      ArrayCursorInv lo hi xs Inv idx st → (MemPred idx st ⋆ R) ml →
      (∀ idx' st' ml', hi - idx' < hi - idx → ArrayCursorInv lo hi xs Inv idx' st' →
        (MemPred idx' st' ⋆ R) ml' → J (BitVec.ofNat 64 idx', proj st') ml') →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (BitVec.ofNat 64 idx, proj st)) ml) :
    wp Γ Q X (.group (sig := [i64 :: tsRest]) bodies entry) m :=
  LeanQbe.T.wp_while_state
    (α := Nat × α)
    (fun p => (BitVec.ofNat 64 p.1, proj p.2))
    (fun p => hi - p.1)
    (fun p ml => ArrayCursorInv lo hi xs Inv p.1 p.2 ∧ (MemPred p.1 p.2 ⋆ R) ml)
    (fun J hJ => hentry J fun idx st ml hinv hm => hJ (idx, st) ml ⟨hinv, hm⟩)
    (fun J ⟨idx, st⟩ ml ⟨hinv, hm⟩ hJ =>
      hbody J idx st ml hinv hm fun idx' st' ml' hlt hinv' hm' =>
        hJ (idx', st') ml' hlt ⟨hinv', hm'⟩)

/-- Read-only 32-bit array-cursor loop rule (`i32 :: tsRest`), managing index bounds
`ArrayCursorInv lo hi xs Inv idx st` and decreasing measure `hi - idx`. -/
theorem wp_while_cursor32 {Γ : Env} {rs tsRest : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64}
    {bodies : Tup Cont [i32 :: tsRest] → Blocks Val Cont rs [i32 :: tsRest]}
    {entry : Tup Cont [i32 :: tsRest] → Expr Val Cont rs}
    {β : Type} {α : Type _} (lo hi : Nat) (xs : List β) (proj : α → Tup Val tsRest)
    (Inv : Nat → α → Prop) (MemPred : Nat → α → Mem 64 → Prop) (R : Mem 64 → Prop)
    (hentry : ∀ J : Cont (i32 :: tsRest),
      (∀ idx st ml, ArrayCursorInv lo hi xs Inv idx st → (MemPred idx st ⋆ R) ml →
        J (BitVec.ofNat 32 idx, proj st) ml) →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont (i32 :: tsRest)) (idx : Nat) (st : α) (ml : Mem 64),
      ArrayCursorInv lo hi xs Inv idx st → (MemPred idx st ⋆ R) ml →
      (∀ idx' st' ml', hi - idx' < hi - idx → ArrayCursorInv lo hi xs Inv idx' st' →
        (MemPred idx' st' ⋆ R) ml' → J (BitVec.ofNat 32 idx', proj st') ml') →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (BitVec.ofNat 32 idx, proj st)) ml) :
    wp Γ Q X (.group (sig := [i32 :: tsRest]) bodies entry) m :=
  LeanQbe.T.wp_while_state
    (α := Nat × α)
    (fun p => (BitVec.ofNat 32 p.1, proj p.2))
    (fun p => hi - p.1)
    (fun p ml => ArrayCursorInv lo hi xs Inv p.1 p.2 ∧ (MemPred p.1 p.2 ⋆ R) ml)
    (fun J hJ => hentry J fun idx st ml hinv hm => hJ (idx, st) ml ⟨hinv, hm⟩)
    (fun J ⟨idx, st⟩ ml ⟨hinv, hm⟩ hJ =>
      hbody J idx st ml hinv hm fun idx' st' ml' hlt hinv' hm' =>
        hJ (idx', st') ml' hlt ⟨hinv', hm'⟩)

/-- Mutating 64-bit array-cursor loop rule (`i64 :: tsRest`) carrying `ArrayMutCursorInv`
(length preservation and `OutsideSliceAgrees lo idx xs₀ xs`) and separated memory
predicate `MemPred idx xs st ⋆ R`. -/
theorem wp_while_mut_cursor64 {Γ : Env} {rs tsRest : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64}
    {bodies : Tup Cont [i64 :: tsRest] → Blocks Val Cont rs [i64 :: tsRest]}
    {entry : Tup Cont [i64 :: tsRest] → Expr Val Cont rs}
    {β : Type} {α : Type _} (lo hi : Nat) (xs₀ : List β) (proj : α → Tup Val tsRest)
    (Inv : Nat → List β → α → Prop) (MemPred : Nat → List β → α → Mem 64 → Prop)
    (R : Mem 64 → Prop)
    (hentry : ∀ J : Cont (i64 :: tsRest),
      (∀ idx xs st ml, ArrayMutCursorInv lo hi xs₀ Inv idx xs st →
        (MemPred idx xs st ⋆ R) ml → J (BitVec.ofNat 64 idx, proj st) ml) →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont (i64 :: tsRest)) (idx : Nat) (xs : List β) (st : α) (ml : Mem 64),
      ArrayMutCursorInv lo hi xs₀ Inv idx xs st → (MemPred idx xs st ⋆ R) ml →
      (∀ idx' xs' st' ml', hi - idx' < hi - idx →
        ArrayMutCursorInv lo hi xs₀ Inv idx' xs' st' → (MemPred idx' xs' st' ⋆ R) ml' →
        J (BitVec.ofNat 64 idx', proj st') ml') →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (BitVec.ofNat 64 idx, proj st)) ml) :
    wp Γ Q X (.group (sig := [i64 :: tsRest]) bodies entry) m :=
  LeanQbe.T.wp_while_state
    (α := Nat × List β × α)
    (fun p => (BitVec.ofNat 64 p.1, proj p.2.2))
    (fun p => hi - p.1)
    (fun p ml => ArrayMutCursorInv lo hi xs₀ Inv p.1 p.2.1 p.2.2 ∧
      (MemPred p.1 p.2.1 p.2.2 ⋆ R) ml)
    (fun J hJ => hentry J fun idx xs st ml hinv hm => hJ (idx, xs, st) ml ⟨hinv, hm⟩)
    (fun J ⟨idx, xs, st⟩ ml ⟨hinv, hm⟩ hJ =>
      hbody J idx xs st ml hinv hm fun idx' xs' st' ml' hlt hinv' hm' =>
        hJ (idx', xs', st') ml' hlt ⟨hinv', hm'⟩)

end

end LeanQbe.T.ProofKit
