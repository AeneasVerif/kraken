module

public import Kraken.ToBytes

/-!
# `framecalc` fast `BitVec` and `Nat` kernel proof-builder lemmas

Pure kernel-checked `BitVec` affine-normalisation (`FC.BV`) and `Nat` linear-sum, E-graph
transport, modulo-zero, and word-bound (`FC.NatFast`) lemmas referenced directly by
`LeanQbe.T.Logic.FrameCalc.FastPropBv` and `LeanQbe.T.Logic.FrameCalc.FastProp`.
-/

set_option autoImplicit false

public section

namespace FC.BV

theorem ofNat_mod (w n c : Nat) (h : n % 2 ^ w = c) :
    BitVec.ofNat w n = BitVec.ofNat w c := by
  subst h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]

theorem natCast_ofNat (w n c : Nat) (h : n % 2 ^ w = c) :
    (n : BitVec w) = BitVec.ofNat w c :=
  ofNat_mod w n c h

theorem neg_ofNat (w a c : Nat) (h : (2 ^ w - a % 2 ^ w) % 2 ^ w = c) :
    -BitVec.ofNat w a = BitVec.ofNat w c := by
  subst h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]

theorem ofNat_add (w a b c : Nat) (h : (a + b) % 2 ^ w = c) :
    BitVec.ofNat w a + BitVec.ofNat w b = BitVec.ofNat w c := by
  subst h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    ← Nat.add_mod, Nat.mod_mod]

theorem ofNat_sub (w a b c : Nat) (h : (a + (2 ^ w - b % 2 ^ w)) % 2 ^ w = c) :
    BitVec.ofNat w a - BitVec.ofNat w b = BitVec.ofNat w c := by
  subst h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.add_comm (2 ^ w - b % 2 ^ w), Nat.mod_add_mod, Nat.mod_mod]

theorem add_zero (w : Nat) (x : BitVec w) :
    x + BitVec.ofNat w 0 = x :=
  BitVec.add_zero x

theorem zero_add (w : Nat) (x : BitVec w) :
    BitVec.ofNat w 0 + x = x :=
  BitVec.zero_add x

theorem sub_zero (w : Nat) (x : BitVec w) :
    x - BitVec.ofNat w 0 = x :=
  BitVec.sub_zero x

theorem comm_add (w c : Nat) (x : BitVec w) :
    BitVec.ofNat w c + x = x + BitVec.ofNat w c :=
  BitVec.add_comm _ _

theorem add_add_ofNat (w : Nat) (x : BitVec w) (a b c : Nat) (h : (a + b) % 2 ^ w = c) :
    (x + BitVec.ofNat w a) + BitVec.ofNat w b = x + BitVec.ofNat w c := by
  rw [BitVec.add_assoc, ofNat_add w a b c h]

theorem add_add_ofNat_zero (w : Nat) (x : BitVec w) (a b : Nat) (h : (a + b) % 2 ^ w = 0) :
    (x + BitVec.ofNat w a) + BitVec.ofNat w b = x := by
  rw [add_add_ofNat w x a b 0 h, add_zero]

theorem ofNat_add_add (w : Nat) (x : BitVec w) (a b c : Nat) (h : (a + b) % 2 ^ w = c) :
    BitVec.ofNat w a + (x + BitVec.ofNat w b) = x + BitVec.ofNat w c := by
  rw [BitVec.add_comm (BitVec.ofNat w a),
      add_add_ofNat w x b a c (by rw [Nat.add_comm]; exact h)]

theorem ofNat_add_add_zero (w : Nat) (x : BitVec w) (a b : Nat) (h : (a + b) % 2 ^ w = 0) :
    BitVec.ofNat w a + (x + BitVec.ofNat w b) = x := by
  rw [ofNat_add_add w x a b 0 h, add_zero]

theorem sub_ofNat (w : Nat) (x : BitVec w) (b c : Nat)
    (h : (2 ^ w - b % 2 ^ w) % 2 ^ w = c) :
    x - BitVec.ofNat w b = x + BitVec.ofNat w c := by
  rw [BitVec.sub_eq_add_neg, neg_ofNat w b c h]

theorem add_sub_ofNat (w : Nat) (x : BitVec w) (a b c : Nat)
    (h : (a + (2 ^ w - b % 2 ^ w)) % 2 ^ w = c) :
    (x + BitVec.ofNat w a) - BitVec.ofNat w b = x + BitVec.ofNat w c := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  congr 1
  rw [← BitVec.sub_eq_add_neg, ofNat_sub w a b c h]

theorem add_sub_ofNat_zero (w : Nat) (x : BitVec w) (a b : Nat)
    (h : (a + (2 ^ w - b % 2 ^ w)) % 2 ^ w = 0) :
    (x + BitVec.ofNat w a) - BitVec.ofNat w b = x := by
  rw [add_sub_ofNat w x a b 0 h, add_zero]

theorem ofNat_ne (w a b : Nat) (ha : Nat.ble (a + 1) (2 ^ w) = true)
    (hb : Nat.ble (b + 1) (2 ^ w) = true) (hne : Nat.beq a b = false) :
    BitVec.ofNat w a ≠ BitVec.ofNat w b := by
  intro h
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.le_of_ble_eq_true ha),
      Nat.mod_eq_of_lt (Nat.le_of_ble_eq_true hb)] at h1
  exact Nat.ne_of_beq_eq_false hne h1

theorem add_ofNat_ne (w : Nat) (x : BitVec w) (a b : Nat)
    (ha : Nat.ble (a + 1) (2 ^ w) = true) (hb : Nat.ble (b + 1) (2 ^ w) = true)
    (hne : Nat.beq a b = false) :
    x + BitVec.ofNat w a ≠ x + BitVec.ofNat w b := by
  intro h
  have h1 := congrArg (· - x) h
  rw [BitVec.add_comm x, BitVec.add_sub_cancel, BitVec.add_comm x, BitVec.add_sub_cancel] at h1
  exact ofNat_ne w a b ha hb hne h1

theorem add_ofNat_ne_self (w : Nat) (x : BitVec w) (a : Nat)
    (ha : Nat.ble (a + 1) (2 ^ w) = true) (hne : Nat.beq a 0 = false) :
    x + BitVec.ofNat w a ≠ x := by
  intro h
  have h0 : x + BitVec.ofNat w a = x + BitVec.ofNat w 0 := by rw [add_zero]; exact h
  have h2 : Nat.ble (0 + 1) (2 ^ w) = true := Nat.ble_eq_true_of_le (Nat.two_pow_pos w)
  exact add_ofNat_ne w x a 0 ha h2 hne h0

theorem self_ne_add_ofNat (w : Nat) (x : BitVec w) (a : Nat)
    (ha : Nat.ble (a + 1) (2 ^ w) = true) (hne : Nat.beq a 0 = false) :
    x ≠ x + BitVec.ofNat w a :=
  fun h => add_ofNat_ne_self w x a ha hne h.symm

theorem setWidth_self (w : Nat) (x : BitVec w) :
    BitVec.setWidth w x = x :=
  BitVec.setWidth_eq x

theorem zeroExtend_self (w : Nat) (x : BitVec w) :
    BitVec.zeroExtend w x = x :=
  BitVec.setWidth_eq x

theorem truncate_self (w : Nat) (x : BitVec w) :
    BitVec.truncate w x = x := by
  rw [BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]

theorem ofNat_mul (w a b c : Nat) (h : (a * b) % 2 ^ w = c) :
    BitVec.ofNat w a * BitVec.ofNat w b = BitVec.ofNat w c := by
  subst h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    ← Nat.mul_mod, Nat.mod_mod]

theorem mul_zero_right (w : Nat) (x : BitVec w) :
    x * BitVec.ofNat w 0 = BitVec.ofNat w 0 :=
  BitVec.mul_zero

theorem mul_zero_left (w : Nat) (x : BitVec w) :
    BitVec.ofNat w 0 * x = BitVec.ofNat w 0 :=
  BitVec.zero_mul

theorem mul_one_right (w : Nat) (x : BitVec w) :
    x * BitVec.ofNat w 1 = x :=
  BitVec.mul_one x

theorem mul_one_left (w : Nat) (x : BitVec w) :
    BitVec.ofNat w 1 * x = x :=
  BitVec.one_mul x

theorem comm_mul (w c : Nat) (x : BitVec w) :
    BitVec.ofNat w c * x = x * BitVec.ofNat w c :=
  BitVec.mul_comm _ _

theorem add_mul_ofNat (w : Nat) (x : BitVec w) (a b c : Nat)
    (h : (a * b) % 2 ^ w = c) :
    (x + BitVec.ofNat w a) * BitVec.ofNat w b =
      x * BitVec.ofNat w b + BitVec.ofNat w c := by
  rw [BitVec.add_mul, ofNat_mul w a b c h]

theorem add_mul_ofNat_zero (w : Nat) (x : BitVec w) (a b : Nat)
    (h : (a * b) % 2 ^ w = 0) :
    (x + BitVec.ofNat w a) * BitVec.ofNat w b = x * BitVec.ofNat w b := by
  rw [add_mul_ofNat w x a b 0 h, add_zero]

theorem ofNat_mul_add (w : Nat) (x : BitVec w) (b a c : Nat)
    (h : (a * b) % 2 ^ w = c) :
    BitVec.ofNat w b * (x + BitVec.ofNat w a) =
      x * BitVec.ofNat w b + BitVec.ofNat w c := by
  rw [BitVec.mul_comm (BitVec.ofNat w b), add_mul_ofNat w x a b c h]

theorem ofNat_mul_add_zero (w : Nat) (x : BitVec w) (b a : Nat)
    (h : (a * b) % 2 ^ w = 0) :
    BitVec.ofNat w b * (x + BitVec.ofNat w a) = x * BitVec.ofNat w b := by
  rw [ofNat_mul_add w x b a 0 h, add_zero]

theorem shl_nat_eq_mul_pow2 (w : Nat) (x : BitVec w) (s p : Nat)
    (hp : (2 ^ s) % 2 ^ w = p) :
    x <<< s = x * BitVec.ofNat w p := by
  subst hp
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_mod, Nat.mul_mod x.toNat (2 ^ s), Nat.mul_mod x.toNat (2 ^ s % 2 ^ w), Nat.mod_mod]

theorem shl_bv_eq_shl_nat (w ws : Nat) (x : BitVec w) (s : Nat)
    (hs : Nat.ble (s + 1) (2 ^ ws) = true) :
    x <<< BitVec.ofNat ws s = x <<< s := by
  rw [BitVec.shiftLeft_eq', BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.le_of_ble_eq_true hs)]

theorem add_right_add (w : Nat) (x y : BitVec w) (b : Nat) :
    x + (y + BitVec.ofNat w b) = (x + y) + BitVec.ofNat w b :=
  (BitVec.add_assoc x y _).symm

theorem add_left_add (w : Nat) (x : BitVec w) (a : Nat) (y : BitVec w) :
    (x + BitVec.ofNat w a) + y = (x + y) + BitVec.ofNat w a := by
  rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat w a) y, ← BitVec.add_assoc]

theorem add_both_add (w : Nat) (x y : BitVec w) (a b c : Nat) (h : (a + b) % 2 ^ w = c) :
    (x + BitVec.ofNat w a) + (y + BitVec.ofNat w b) = (x + y) + BitVec.ofNat w c := by
  rw [add_left_add w x a (y + BitVec.ofNat w b), ← BitVec.add_assoc x y,
    add_add_ofNat w (x + y) b a c (by rw [Nat.add_comm]; exact h)]

theorem add_both_add_zero (w : Nat) (x y : BitVec w) (a b : Nat) (h : (a + b) % 2 ^ w = 0) :
    (x + BitVec.ofNat w a) + (y + BitVec.ofNat w b) = x + y := by
  rw [add_both_add w x y a b 0 h, add_zero]

end FC.BV

namespace FC.NatFast

theorem list_length_set.{u} (α : Type u) (xs : List α) (i : Nat) (v : α) :
    (xs.set i v).length = xs.length := List.length_set

theorem list_getElem_idx_eq.{u} (α : Type u) (xs : List α) (i j : Nat)
    (hi : i < xs.length) (hj : j < xs.length) (h : i = j) : xs[i]'hi = xs[j]'hj := by
  subst h; rfl

theorem mod_zero_of_eq (a' a n' n : Nat) (ha : a' = a) (hn : n' = n) (h : a' % n' = 0) :
    a % n = 0 := hn ▸ ha ▸ h

theorem mul_mod_zero_left (a b n : Nat) (h : a % n = 0) : (a * b) % n = 0 := by
  rw [Nat.mul_mod, h, Nat.zero_mul, Nat.zero_mod]

theorem mul_mod_zero_right (a b n : Nat) (h : b % n = 0) : (a * b) % n = 0 := by
  rw [Nat.mul_mod, h, Nat.mul_zero, Nat.zero_mod]

theorem add_mod_zero (a b n : Nat) (ha : a % n = 0) (hb : b % n = 0) : (a + b) % n = 0 := by
  rw [Nat.add_mod, ha, hb, Nat.zero_mod]

theorem sub_mod_zero (a b n : Nat) (ha : a % n = 0) (hb : b % n = 0) : (a - b) % n = 0 := by
  by_cases hn : n = 0
  · subst hn; simp only [Nat.mod_zero] at ha hb ⊢; omega
  · have ha' : a = n * (a / n) := by have := Nat.div_add_mod a n; omega
    have hb' : b = n * (b / n) := by have := Nat.div_add_mod b n; omega
    rw [ha', hb', ← Nat.mul_sub_left_distrib, Nat.mul_mod_right]

theorem eq_zero_add (c : Nat) : c = 0 + c := (Nat.zero_add c).symm
theorem eq_add_zero (s : Nat) : s = s + 0 := (Nat.add_zero s).symm

theorem add_add_const (x a b c : Nat) (h : a + b = c) : (x + a) + b = x + c := by
  rw [Nat.add_assoc, h]

theorem const_add_add (x a b c : Nat) (h : a + b = c) : a + (x + b) = x + c := by
  rw [Nat.add_comm a, Nat.add_assoc, Nat.add_comm b a, h]

theorem add_right_add (x y b : Nat) : x + (y + b) = (x + y) + b := (Nat.add_assoc x y b).symm

theorem add_left_add (x a y : Nat) : (x + a) + y = (x + y) + a := by
  rw [Nat.add_assoc, Nat.add_comm a y, ← Nat.add_assoc]

theorem add_both_add (x y a b c : Nat) (h : a + b = c) : (x + a) + (y + b) = (x + y) + c := by
  rw [add_left_add x a (y + b), ← Nat.add_assoc x y,
    add_add_const (x + y) b a c (by rw [Nat.add_comm]; exact h)]

theorem lt_of_not_le (a b : Nat) (h : ¬ b ≤ a) : a < b := Nat.lt_of_not_le h
theorem le_of_not_lt (a b : Nat) (h : ¬ b < a) : a ≤ b := Nat.le_of_not_lt h

theorem offset_le_of_le (a b s1 s2 c1 c2 : Nat) (h1 : a = s1 + c1) (h2 : b = s2 + c2)
    (h : a ≤ b) : s1 + c1 ≤ s2 + c2 := by subst h1; subst h2; exact h

theorem offset_le_of_lt (a b s1 s2 c1 c1' c2 : Nat) (h1 : a = s1 + c1) (h2 : b = s2 + c2)
    (hc : c1 + 1 = c1') (h : a < b) : s1 + c1' ≤ s2 + c2 := by
  subst h1; subst h2; subst hc; rw [← Nat.add_assoc]; exact h

theorem chain_offset_le (a b c c1 c2 d1 d2 e1 e2 : Nat)
    (he1 : c1 + d1 = e1) (he2 : c2 + d2 = e2)
    (h1 : a + c1 ≤ b + c2) (h2 : b + d1 ≤ c + d2) : a + e1 ≤ c + e2 := by
  subst he1; subst he2
  have h1' : (a + (c1 + d1)) + b ≤ (b + d1) + (b + c2) := by
    rw [← Nat.add_assoc a c1 d1, Nat.add_right_comm (a + c1) d1 b,
      Nat.add_comm (b + d1) (b + c2), ← Nat.add_assoc (b + c2) b d1]
    exact Nat.add_le_add_right (Nat.add_le_add_right h1 b) d1
  have h2' : (b + d1) + (b + c2) ≤ (c + (c2 + d2)) + b := by
    rw [← Nat.add_assoc c c2 d2, Nat.add_right_comm c c2 d2, Nat.add_assoc (c + d2) c2 b,
      Nat.add_comm c2 b]
    exact Nat.add_le_add_right h2 (b + c2)
  exact Nat.le_of_add_le_add_right (Nat.le_trans h1' h2')

theorem scale_offset_le (m x y c1 c2 mc1 mc2 : Nat)
    (hc1 : m * c1 = mc1) (hc2 : m * c2 = mc2) (h : x + c1 ≤ y + c2) :
    m * x + mc1 ≤ m * y + mc2 := by
  subst hc1; subst hc2; rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left m h

theorem scale_mul_offset_le (m m2 m12 x y c1 c2 mc1 mc2 : Nat)
    (hm : m * m2 = m12) (hc1 : m * c1 = mc1) (hc2 : m * c2 = mc2)
    (h : x + c1 ≤ m2 * y + c2) : m * x + mc1 ≤ m12 * y + mc2 := by
  subst hm; subst hc1; subst hc2
  rw [Nat.mul_assoc, ← Nat.mul_add, ← Nat.mul_add]
  exact Nat.mul_le_mul_left m h

theorem sub_offset_le (u v s off : Nat) (hu : u = s + off) : (u - v) + 0 ≤ s + off := by
  rw [Nat.add_zero, ← hu]; exact Nat.sub_le u v

theorem mul_div_offset_le (m u s off : Nat) (hu : u = s + off) : m * (u / m) + 0 ≤ s + off := by
  rw [Nat.add_zero, ← hu]; exact Nat.mul_div_le u m

theorem div_offset_le (m x y c1 c2 d : Nat)
    (hm : Nat.ble 1 m = true) (hd : Nat.ble (m * d + c2) (c1 + (m - 1)) = true)
    (h : x + c1 ≤ m * y + c2) : x / m + d ≤ y + 0 := by
  have hm' := Nat.le_of_ble_eq_true hm
  have hd' := Nat.le_of_ble_eq_true hd
  have hlt : x + m * d < m * (y + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have hdiv : (x + m * d) / m < y + 1 := Nat.div_lt_of_lt_mul hlt
  rw [Nat.add_mul_div_left _ _ hm'] at hdiv
  omega

private theorem le_shift_offsets (s1 s2 c1 c2 k1 k2 : Nat)
    (h : s1 + c1 ≤ s2 + c2) (hk : Nat.ble (k1 + c2) (c1 + k2) = true) :
    s1 + k1 ≤ s2 + k2 := by
  have hk' := Nat.le_of_ble_eq_true hk
  have h1 : (s1 + k1) + c2 ≤ (s1 + c1) + k2 := by
    rw [Nat.add_assoc, Nat.add_assoc]; exact Nat.add_le_add_left hk' s1
  have h2 : (s1 + c1) + k2 ≤ (s2 + k2) + c2 := by
    rw [Nat.add_right_comm s2 k2 c2]; exact Nat.add_le_add_right h k2
  exact Nat.le_of_add_le_add_right (Nat.le_trans h1 h2)

theorem le_of_offset_le (a b s1 s2 c1 c2 k1 k2 : Nat)
    (ha : a = s1 + k1) (hb : b = s2 + k2)
    (h : s1 + c1 ≤ s2 + c2) (hk : Nat.ble (k1 + c2) (c1 + k2) = true) : a ≤ b := by
  subst ha; subst hb; exact le_shift_offsets s1 s2 c1 c2 k1 k2 h hk

theorem lt_of_offset_le (a b s1 s2 c1 c2 k1 k2 : Nat)
    (ha : a = s1 + k1) (hb : b = s2 + k2)
    (h : s1 + c1 ≤ s2 + c2) (hk : Nat.ble ((k1 + 1) + c2) (c1 + k2) = true) : a < b := by
  have hle := le_shift_offsets s1 s2 c1 c2 (k1 + 1) k2 h hk
  subst ha; subst hb; rw [← Nat.add_assoc] at hle; exact hle

theorem bv_toNat_le_const (w c : Nat) (x : BitVec w) (hc : Nat.ble (2 ^ w - 1) c = true) :
    x.toNat ≤ c :=
  Nat.le_trans (Nat.le_sub_one_of_lt x.isLt) (Nat.le_of_ble_eq_true hc)

theorem bv_setWidth_toNat_le (v w : Nat) (x : BitVec v) (h : Nat.ble v w = true) :
    (x.setWidth w).toNat = x.toNat :=
  BitVec.toNat_setWidth_of_le (Nat.le_of_ble_eq_true h)

theorem bv_ushr_nat_toNat (w : Nat) (x : BitVec w) (s d : Nat) (hd : 2 ^ s = d) :
    (x >>> s).toNat = x.toNat / d := by
  subst hd; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem bv_ushr_bv_toNat (w ws : Nat) (x : BitVec w) (s d : Nat)
    (hs : Nat.ble (s + 1) (2 ^ ws) = true) (hd : 2 ^ s = d) :
    (x >>> BitVec.ofNat ws s).toNat = x.toNat / d := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.le_of_ble_eq_true hs), bv_ushr_nat_toNat w x s d hd]

theorem bv_and_mask_toNat (w m k p : Nat) (x : BitVec w)
    (hk : Nat.ble k w = true) (hp : 2 ^ k = p) (hm : m + 1 = p) :
    (x &&& BitVec.ofNat w m).toNat = x.toNat % p := by
  subst hp
  have hle : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (Nat.le_of_ble_eq_true hk)
  have hlt : m < 2 ^ w := show m + 1 ≤ 2 ^ w by rw [hm]; exact hle
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.eq_sub_of_add_eq hm,
    Nat.and_two_pow_sub_one_eq_mod]

theorem usize_toNat_le64 (x : USize) : x.toNat ≤ 18446744073709551615 :=
  Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le x.toNat_lt_size USize.size_le)

theorem bool_toNat_le (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem le_of_eq_le (a' a c : Nat) (ha : a' = a) (h : a' ≤ c) : a ≤ c := ha ▸ h

theorem add_le_const (a b ha hb c : Nat) (h1 : a ≤ ha) (h2 : b ≤ hb)
    (hc : Nat.ble (ha + hb) c = true) : a + b ≤ c :=
  Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_of_ble_eq_true hc)

theorem offset_le_of_eq (a b s1 s2 c1 c2 : Nat) (h1 : a = s1 + c1) (h2 : b = s2 + c2)
    (h : a = b) : s1 + c1 ≤ s2 + c2 := by
  subst h1; subst h2; exact Nat.le_of_eq h

theorem offset_le_of_eq_symm (a b s1 s2 c1 c2 : Nat) (h1 : a = s1 + c1) (h2 : b = s2 + c2)
    (h : b = a) : s1 + c1 ≤ s2 + c2 := by
  subst h1; subst h2; exact Nat.le_of_eq h.symm

theorem zero_offset_le (s : Nat) : 0 + 0 ≤ s + 0 := Nat.zero_le _

theorem add_right_le_offset (u v : Nat) : u + 0 ≤ (u + v) + 0 := by
  rw [Nat.add_zero, Nat.add_zero]; exact Nat.le_add_right u v

theorem add_left_le_offset (u v : Nat) : v + 0 ≤ (u + v) + 0 := by
  rw [Nat.add_zero, Nat.add_zero]; exact Nat.le_add_left v u

theorem add_left_offset_le (u x y c1 c2 : Nat) (h : x + c1 ≤ y + c2) :
    (u + x) + c1 ≤ (u + y) + c2 := by
  rw [Nat.add_assoc, Nat.add_assoc]; exact Nat.add_le_add_left h u

theorem add_right_offset_le (v x y c1 c2 : Nat) (h : x + c1 ≤ y + c2) :
    (x + v) + c1 ≤ (y + v) + c2 := by
  rw [Nat.add_right_comm x v c1, Nat.add_right_comm y v c2]; exact Nat.add_le_add_right h v

theorem add_left_comm_offset_le (u x y c1 c2 : Nat) (h : x + c1 ≤ y + c2) :
    (x + u) + c1 ≤ (u + y) + c2 := by
  rw [Nat.add_comm x u]; exact add_left_offset_le u x y c1 c2 h

theorem add_right_comm_offset_le (u x y c1 c2 : Nat) (h : x + c1 ≤ y + c2) :
    (u + x) + c1 ≤ (y + u) + c2 := by
  rw [Nat.add_comm y u]; exact add_left_offset_le u x y c1 c2 h

theorem add_left_zero_offset_le (u y c1 c2 : Nat) (h : 0 + c1 ≤ y + c2) :
    u + c1 ≤ (u + y) + c2 := by
  rw [Nat.zero_add] at h
  rw [Nat.add_assoc]; exact Nat.add_le_add_left h u

theorem add_right_zero_offset_le (u y c1 c2 : Nat) (h : 0 + c1 ≤ y + c2) :
    u + c1 ≤ (y + u) + c2 := by
  rw [Nat.add_comm y u]; exact add_left_zero_offset_le u y c1 c2 h

theorem mod_offset_le (u m s off : Nat) (hu : u = s + off) : (u % m) + 0 ≤ s + off := by
  rw [Nat.add_zero, ← hu]; exact Nat.mod_le u m

theorem nat_mod_eq_of_lt (a m : Nat) (h : a < m) : a % m = a :=
  Nat.mod_eq_of_lt h

theorem bv_ofNat_toNat_lit (w n c : Nat) (h : n % 2 ^ w = c) :
    (BitVec.ofNat w n).toNat = c := by
  rw [BitVec.toNat_ofNat, h]

theorem bv_ofNat_toNat_of_lt (w k : Nat) (h : k < 2 ^ w) :
    (BitVec.ofNat w k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem bv_ofNat_toNat_offset_le (w u s off : Nat) (hu : u = s + off) :
    (BitVec.ofNat w u).toNat + 0 ≤ s + off := by
  rw [Nat.add_zero, BitVec.toNat_ofNat, ← hu]; exact Nat.mod_le u (2 ^ w)

theorem bv_add_toNat_of_lt (w : Nat) (a b : BitVec w) (h : a.toNat + b.toNat < 2 ^ w) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem bv_add_toNat_offset_le (w : Nat) (a b : BitVec w) (s off : Nat)
    (h : a.toNat + b.toNat = s + off) : (a + b).toNat + 0 ≤ s + off := by
  rw [Nat.add_zero, BitVec.toNat_add, ← h]; exact Nat.mod_le _ _

theorem bv_mul_const_toNat_of_lt (w m : Nat) (x : BitVec w)
    (hm : Nat.ble (m + 1) (2 ^ w) = true) (h : m * x.toNat < 2 ^ w) :
    (x * BitVec.ofNat w m).toNat = m * x.toNat := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.le_of_ble_eq_true hm), Nat.mul_comm, Nat.mod_eq_of_lt h]

theorem bv_const_mul_toNat_of_lt (w m : Nat) (x : BitVec w)
    (hm : Nat.ble (m + 1) (2 ^ w) = true) (h : m * x.toNat < 2 ^ w) :
    (BitVec.ofNat w m * x).toNat = m * x.toNat := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.le_of_ble_eq_true hm), Nat.mod_eq_of_lt h]

theorem bv_mul_const_div_offset_le (w m : Nat) (x : BitVec w) (s off : Nat)
    (hm0 : Nat.ble 1 m = true) (hm : Nat.ble (m + 1) (2 ^ w) = true)
    (hx : x.toNat = s + off) :
    (x * BitVec.ofNat w m).toNat / m + 0 ≤ s + off := by
  rw [Nat.add_zero, ← hx, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.le_of_ble_eq_true hm)]
  have h1 : (x.toNat * m) % 2 ^ w / m ≤ (x.toNat * m) / m :=
    Nat.div_le_div_right (Nat.mod_le _ _)
  rwa [Nat.mul_div_cancel _ (Nat.le_of_ble_eq_true hm0)] at h1

theorem bv_const_mul_div_offset_le (w m : Nat) (x : BitVec w) (s off : Nat)
    (hm0 : Nat.ble 1 m = true) (hm : Nat.ble (m + 1) (2 ^ w) = true)
    (hx : x.toNat = s + off) :
    (BitVec.ofNat w m * x).toNat / m + 0 ≤ s + off := by
  rw [BitVec.mul_comm]; exact bv_mul_const_div_offset_le w m x s off hm0 hm hx

theorem bv_mul_pow2_toNat_mod (w m n : Nat) (x : BitVec w)
    (hm : Nat.ble (m + 1) (2 ^ w) = true) (hmn : m % n = 0) (hdvd : 2 ^ w % n = 0) :
    (x * BitVec.ofNat w m).toNat % n = 0 := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.le_of_ble_eq_true hm),
    Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hdvd),
    Nat.mul_mod, hmn, Nat.mul_zero, Nat.zero_mod]

theorem bv_const_mul_pow2_toNat_mod (w m n : Nat) (x : BitVec w)
    (hm : Nat.ble (m + 1) (2 ^ w) = true) (hmn : m % n = 0) (hdvd : 2 ^ w % n = 0) :
    (BitVec.ofNat w m * x).toNat % n = 0 := by
  rw [BitVec.mul_comm]; exact bv_mul_pow2_toNat_mod w m n x hm hmn hdvd

theorem bv_shl_nat_toNat_of_lt (w s p : Nat) (x : BitVec w) (hp : 2 ^ s = p)
    (h : p * x.toNat < 2 ^ w) : (x <<< s).toNat = p * x.toNat := by
  subst hp
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt h]

theorem bv_shl_nat_toNat_offset_le (w s p : Nat) (x : BitVec w) (t off : Nat)
    (hp : 2 ^ s = p) (ht : p * x.toNat = t + off) : (x <<< s).toNat + 0 ≤ t + off := by
  subst hp
  rw [Nat.add_zero, ← ht, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]
  exact Nat.mod_le _ _

theorem bv_shl_pow2_toNat_mod (w s m : Nat) (x : BitVec w)
    (hm : 2 ^ s % m = 0) (hdvd : 2 ^ w % m = 0) : (x <<< s).toNat % m = 0 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hdvd),
    Nat.mul_mod, hm, Nat.mul_zero, Nat.zero_mod]

theorem mul_div_cancel_left_nat (m x : Nat) (hm : Nat.ble 1 m = true) : (m * x) / m = x :=
  Nat.mul_div_cancel_left x (Nat.le_of_ble_eq_true hm)

theorem list_length_replicate.{u} (α : Type u) (n : Nat) (a : α) :
    (List.replicate n a).length = n := List.length_replicate

theorem list_length_ite_same.{u} (α : Type u) (p : Prop) [Decidable p] (xs ys : List α) (n : Nat)
    (hx : xs.length = n) (hy : ys.length = n) : (if p then xs else ys).length = n := by
  split <;> assumption

theorem list_length_take_of_le.{u} (α : Type u) (n : Nat) (xs : List α) (h : n ≤ xs.length) :
    (xs.take n).length = n := List.length_take_of_le h

theorem list_length_take_drop_of_le.{u} (α : Type u) (off len : Nat) (xs : List α)
    (h : off + len ≤ xs.length) : ((xs.drop off).take len).length = len := by
  rw [List.length_take_of_le (by rw [List.length_drop]; omega)]

theorem list_length_take_append_drop.{u} (α : Type u) (k : Nat) (xs ys : List α)
    (hx : k ≤ xs.length) (hy : k ≤ ys.length) :
    (xs.take k ++ ys.drop k).length = ys.length := by
  rw [List.length_append, List.length_take_of_le hx, List.length_drop, Nat.add_sub_of_le hy]

theorem list_length_drop_take_double.{u} (α : Type u) (n : Nat) (xs : List α)
    (h : 2 * n ≤ xs.length) : ((xs.take (2 * n)).drop n).length = n := by
  rw [List.length_drop, List.length_take_of_le h]; omega

theorem list_length_take_le_n.{u} (α : Type u) (n : Nat) (xs : List α) (s off : Nat)
    (hn : n = s + off) : (xs.take n).length + 0 ≤ s + off := by
  rw [Nat.add_zero, ← hn]; exact List.length_take_le n xs

theorem list_length_take_le_xs.{u} (α : Type u) (n : Nat) (xs : List α) (s off : Nat)
    (hx : xs.length = s + off) : (xs.take n).length + 0 ≤ s + off := by
  rw [Nat.add_zero, ← hx]; exact List.length_take_le' n xs

theorem list_length_drop_sub_eq.{u} (α : Type u) (n : Nat) (xs : List α) (a b : Nat)
    (hx : xs.length = a) (hn : n = b) : (xs.drop n).length = a - b := by
  subst hx; subst hn; exact List.length_drop

theorem list_length_drop_add_cancel.{u} (α : Type u) (n m : Nat) (xs : List α)
    (h : xs.length = n + m) : (xs.drop n).length = m := by
  rw [List.length_drop, h, Nat.add_sub_cancel_left]

theorem list_length_drop_two_mul.{u} (α : Type u) (n : Nat) (xs : List α)
    (h : xs.length = 2 * n) : (xs.drop n).length = n := by
  rw [List.length_drop, h]; omega

theorem offset_add_const_le_of_ub (u v hu hv : Nat) (h1 : u + 0 ≤ 0 + hu) (h2 : v + 0 ≤ 0 + hv)
    (sum : Nat) (hsum : hu + hv = sum) : (u + v) + 0 ≤ 0 + sum := by
  rw [Nat.add_zero, Nat.zero_add] at h1 h2 ⊢
  rw [← hsum]
  exact Nat.add_le_add h1 h2

theorem le_mul_const_offset (m x : Nat) (hm : Nat.ble 1 m = true) : x + 0 ≤ m * x + 0 := by
  rw [Nat.add_zero, Nat.add_zero]
  exact Nat.le_mul_of_pos_left x (Nat.le_of_ble_eq_true hm)

theorem le_of_le_eq (a b c : Nat) (h1 : a ≤ b) (h2 : c = b) : a ≤ c := h2.symm ▸ h1

end FC.NatFast

end
