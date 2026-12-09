module

public import Kraken.ToBytes
public meta import Lean.Elab.Tactic.Grind.Basic
public meta import Lean.Meta.Tactic.Grind.Main

/-!
# `framecalc` fast E-graph `Nat` and affine `BitVec` decision procedures

Read-only decision procedures over a `Meta.Grind.Goal` E-graph, avoiding `Meta.Grind.solve` on
common ground `Nat` and affine `BitVec` side conditions:

* `FC.BV`: small kernel-checked `BitVec` affine-normalisation and inequality lemmas.
* `FC.NatFast`: closed `Nat` linear-sum, E-graph transport, modulo-zero, and word-bound lemmas.
* `FC.FastProp.evalNatViaEGraph?`: evaluates `Nat` expressions via literals, E-graph equivalence
  classes, `Nat` arithmetic, and `List.length` lemmas.
* `FC.FastProp.fastBitVecEq?`: decides exact affine `BitVec` equalities/disequalities.
* `FC.FastProp.fastProp?`: decides E-graph-known propositions, ground and E-graph-transported
  symbolic `Nat` relations, modulo-zero guards, symbolic word/upper bounds, and affine `BitVec`
  equalities/disequalities without mutating the E-graph.
-/

set_option autoImplicit false

public section

namespace FC.BV

theorem ofNat_mod (w n c : Nat) (h : n % 2 ^ w = c) :
    BitVec.ofNat w n = BitVec.ofNat w c := by
  subst h
  apply BitVec.eq_of_toNat_eq
  simp

theorem natCast_ofNat (w n c : Nat) (h : n % 2 ^ w = c) :
    (n : BitVec w) = BitVec.ofNat w c := by
  subst h
  apply BitVec.eq_of_toNat_eq
  simp

theorem neg_ofNat (w a c : Nat) (h : (2 ^ w - a % 2 ^ w) % 2 ^ w = c) :
    -BitVec.ofNat w a = BitVec.ofNat w c := by
  subst h
  apply BitVec.eq_of_toNat_eq
  simp

theorem ofNat_add (w a b c : Nat) (h : (a + b) % 2 ^ w = c) :
    BitVec.ofNat w a + BitVec.ofNat w b = BitVec.ofNat w c := by
  subst h
  apply BitVec.eq_of_toNat_eq
  simp [Nat.add_mod]

theorem ofNat_sub (w a b c : Nat) (h : (a + (2 ^ w - b % 2 ^ w)) % 2 ^ w = c) :
    BitVec.ofNat w a - BitVec.ofNat w b = BitVec.ofNat w c := by
  subst h
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, Nat.add_comm, Nat.add_mod]

theorem add_zero (w : Nat) (x : BitVec w) :
    x + BitVec.ofNat w 0 = x := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem zero_add (w : Nat) (x : BitVec w) :
    BitVec.ofNat w 0 + x = x := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem sub_zero (w : Nat) (x : BitVec w) :
    x - BitVec.ofNat w 0 = x := by
  apply BitVec.eq_of_toNat_eq
  simp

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
  simp only [BitVec.toNat_ofNat] at h1
  rw [Nat.mod_eq_of_lt (Nat.le_of_ble_eq_true ha),
      Nat.mod_eq_of_lt (Nat.le_of_ble_eq_true hb)] at h1
  exact Nat.ne_of_beq_eq_false hne h1

theorem add_ofNat_ne (w : Nat) (x : BitVec w) (a b : Nat)
    (ha : Nat.ble (a + 1) (2 ^ w) = true) (hb : Nat.ble (b + 1) (2 ^ w) = true)
    (hne : Nat.beq a b = false) :
    x + BitVec.ofNat w a ≠ x + BitVec.ofNat w b := by
  intro h
  have h1 : BitVec.ofNat w a = BitVec.ofNat w b := by
    have := congrArg (fun y => y - x) h
    simpa [BitVec.add_comm] using this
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
    BitVec.setWidth w x = x := by
  simp

theorem zeroExtend_self (w : Nat) (x : BitVec w) :
    BitVec.zeroExtend w x = x := by
  simp

theorem truncate_self (w : Nat) (x : BitVec w) :
    BitVec.truncate w x = x := by
  simp [BitVec.truncate_eq_setWidth]

theorem ofNat_mul (w a b c : Nat) (h : (a * b) % 2 ^ w = c) :
    BitVec.ofNat w a * BitVec.ofNat w b = BitVec.ofNat w c := by
  subst h
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mul_mod]

theorem mul_zero_right (w : Nat) (x : BitVec w) :
    x * BitVec.ofNat w 0 = BitVec.ofNat w 0 := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem mul_zero_left (w : Nat) (x : BitVec w) :
    BitVec.ofNat w 0 * x = BitVec.ofNat w 0 := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem mul_one_right (w : Nat) (x : BitVec w) :
    x * BitVec.ofNat w 1 = x := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem mul_one_left (w : Nat) (x : BitVec w) :
    BitVec.ofNat w 1 * x = x := by
  apply BitVec.eq_of_toNat_eq
  simp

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
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_mod]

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
    (hc : c1 + 1 = c1') (h : a < b) : s1 + c1' ≤ s2 + c2 := by subst h1; subst h2; subst hc; omega

theorem chain_offset_le (a b c c1 c2 d1 d2 e1 e2 : Nat)
    (he1 : c1 + d1 = e1) (he2 : c2 + d2 = e2)
    (h1 : a + c1 ≤ b + c2) (h2 : b + d1 ≤ c + d2) : a + e1 ≤ c + e2 := by
  subst he1; subst he2
  have := Nat.add_le_add_right h1 d1
  have := Nat.add_le_add_right h2 c2
  omega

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
  have := Nat.le_of_ble_eq_true hk; omega

theorem le_of_offset_le (a b s1 s2 c1 c2 k1 k2 : Nat)
    (ha : a = s1 + k1) (hb : b = s2 + k2)
    (h : s1 + c1 ≤ s2 + c2) (hk : Nat.ble (k1 + c2) (c1 + k2) = true) : a ≤ b := by
  subst ha; subst hb; exact le_shift_offsets s1 s2 c1 c2 k1 k2 h hk

theorem lt_of_offset_le (a b s1 s2 c1 c2 k1 k2 : Nat)
    (ha : a = s1 + k1) (hb : b = s2 + k2)
    (h : s1 + c1 ≤ s2 + c2) (hk : Nat.ble ((k1 + 1) + c2) (c1 + k2) = true) : a < b := by
  have := le_shift_offsets s1 s2 c1 c2 (k1 + 1) k2 h hk; subst ha; subst hb; omega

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
  have hlt : m < 2 ^ w := by omega
  have hmeq : m = 2 ^ k - 1 := by omega
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hmeq,
    Nat.and_two_pow_sub_one_eq_mod]

theorem usize_toNat_le64 (x : USize) : x.toNat ≤ 18446744073709551615 :=
  Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le x.toNat_lt_size USize.size_le)
theorem bool_toNat_le (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem le_of_eq_le (a' a c : Nat) (ha : a' = a) (h : a' ≤ c) : a ≤ c := ha ▸ h

theorem add_le_const (a b ha hb c : Nat) (h1 : a ≤ ha) (h2 : b ≤ hb)
    (hc : Nat.ble (ha + hb) c = true) : a + b ≤ c :=
  Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_of_ble_eq_true hc)

end FC.NatFast

end

public meta section

namespace FC.FastProp

open Lean Meta
open Lean.Elab.Tactic.Grind (GrindTacticM)

/-! ### Fast E-graph `Nat` evaluation and proposition decision -/

@[noinline] private def runGoalM {α : Type} (egoal : Meta.Grind.Goal)
    (k : Meta.Grind.GoalM α) : GrindTacticM α := do
  let (res, _) ← Lean.Elab.Tactic.Grind.liftGrindM (Meta.Grind.GoalM.run egoal k)
  return res

@[noinline] private def isAppArity (e : Expr) (n : Name) (k : Nat) : Bool :=
  e.isAppOfArity n k

@[noinline] private def k0 (n : Name) : Expr :=
  mkConst n

@[noinline] private def mkNatRefl (a : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) a

@[noinline] private def mkNatTrans (a b c h1 h2 : Expr) : Expr :=
  mkApp6 (mkConst ``Eq.trans [Level.one]) (mkConst ``Nat) a b c h1 h2

@[noinline] private def mkBoolRefl (b : Name) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst b)

@[noinline] private def mkStdNatBinFn (hCls instCls instNat : Name) : Expr :=
  let nat := k0 ``Nat
  mkApp4 (mkConst hCls [Level.zero, Level.zero, Level.zero]) nat nat nat
    (mkApp2 (mkConst instCls [Level.zero]) nat (k0 instNat))

@[noinline] private def evalFixedOrReflLenPure? (env : Environment) (xs : Expr) :
    Option (Nat × Option Expr) :=
  let fixedWord? : Option (Name × Nat) :=
    if isAppArity xs `UInt64.toBytes 1 then some (`UInt64.toBytes_length, 8)
    else if isAppArity xs `UInt32.toBytes 1 then some (`UInt32.toBytes_length, 4)
    else if isAppArity xs `UInt16.toBytes 1 then some (`UInt16.toBytes_length, 2)
    else if isAppArity xs `UInt8.toBytes 1 then some (`UInt8.toBytes_length, 1)
    else none
  if let some (thmNm, sz) := fixedWord? then
    if env.contains thmNm then some (sz, some (mkApp (k0 thmNm) xs.appArg!)) else none
  else if xs.isApp && xs.appFn!.isConst then
    let fnNm := xs.appFn!.constName!
    let thmNm := fnNm.appendAfter "_length"
    match env.find? thmNm with
    | some ci =>
      if ci.levelParams.isEmpty then
        match ci.type with
        | .forallE _ _ body _ =>
          match body.eq? with
          | some (_, lhs, rhs) =>
            if isAppArity lhs ``List.length 2 && isAppArity lhs.appArg! fnNm 1 &&
                lhs.appArg!.appArg! == mkBVar 0 then
              (rhs.nat? <|> rhs.rawNatLit?).map fun sz => (sz, some (mkApp (k0 thmNm) xs.appArg!))
            else none
          | none => none
        | _ => none
      else none
    | none => none
  else none

/-- True when `egoal` is still in its initial empty state (no user terms or facts added). -/
@[inline] private def isEmptyEGoal (g : Meta.Grind.Goal) : Bool :=
  g.nextIdx ≤ 6 && g.facts.isEmpty && !g.inconsistent

/-- Read-only lookup of `e`'s internalized key in the E-graph. Never mutates `egoal`. -/
@[noinline] private def findKey? (e : Expr) (useCanon : Bool := true) :
    Meta.Grind.GoalM (Option Expr) := do
  let g ← get
  if g.nextIdx ≤ 6 && g.facts.isEmpty && !g.inconsistent then return none
  if e.hasExprMVar then return none
  let k ← Meta.Grind.shareCommon e
  if ← Meta.Grind.alreadyInternalized k then return some k
  if !useCanon then return none
  unless e.isApp || e.isProj || e.isMData do return none
  let ec ← Meta.Grind.canon e
  if ec == e then return none
  let k' ← Meta.Grind.shareCommon ec
  if ← Meta.Grind.alreadyInternalized k' then return some k'
  return none

/-- Single shared read-only E-graph equivalence-class node collector (up to `limit` nodes). -/
@[noinline] private def collectEqcNodes (key : Expr) (limit : Nat := 64) :
    Meta.Grind.GoalM (Array Expr) := do
  let (acc, _) ← Meta.Grind.foldEqc key ((#[], 0) : Array Expr × Nat) fun node (a, n) => do
    if n ≥ limit then return (a, n)
    return (a.push node.self, n + 1)
  return acc

/-- Read-only lookup of a `Nat` literal in an already-internalized `key`'s equivalence class. -/
@[noinline] private def egraphNatKeyGoal? (key : Expr) :
    Meta.Grind.GoalM (Option (Nat × Expr)) := do
  let nodes ← collectEqcNodes key 64
  let rec findLit (i : Nat) : Option (Nat × Expr) :=
    if h : i < nodes.size then
      let cand := nodes[i]
      match cand.nat? <|> cand.rawNatLit? with
      | some v => some (v, cand)
      | none => findLit (i + 1)
    else none
  let some (v, lit) := findLit 0 | return none
  return some (v, ← Meta.Grind.mkEqProof key lit)

/-- Read-only lookup of a `Nat` literal in `e`'s E-graph equivalence class inside `GoalM`. -/
@[noinline] private def egraphNatGoal? (e : Expr) : Meta.Grind.GoalM (Option (Nat × Expr)) := do
  let some key ← findKey? e | return none
  egraphNatKeyGoal? key

/-- Combine proofs `a = a'` and `b = b'` for a binary `Nat → Nat → Nat` operation `f`. -/
@[noinline] private def combineBinNatEq (f a a' b b' : Expr) (ha? hb? : Option Expr) :
    Option Expr :=
  let natTy := mkConst ``Nat
  let natFnTy := mkForall `_ .default natTy natTy
  match ha?, hb? with
  | none, none => none
  | some ha, none =>
    let hf := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) natTy natFnTy a a' f ha
    let beta := Expr.lam `_ natTy natTy .default
    some <| mkApp6 (mkConst ``congrFun [Level.one, Level.one])
      natTy beta (mkApp f a) (mkApp f a') hf b
  | none, some hb =>
    some <| mkApp6 (mkConst ``congrArg [Level.one, Level.one]) natTy natTy b b' (mkApp f a) hb
  | some ha, some hb =>
    let hf := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) natTy natFnTy a a' f ha
    some <| mkApp8 (mkConst ``congr [Level.one, Level.one])
      natTy natTy (mkApp f a) (mkApp f a') b b' hf hb

/-- Combine proofs `a = na` and `b = nb` for a binary `Nat → Nat → Nat` operation `f`. -/
private def combineBinNat (f a b : Expr) (na nb : Nat) (ha? hb? : Option Expr) : Option Expr :=
  combineBinNatEq f a (mkNatLit na) b (mkNatLit nb) ha? hb?

@[noinline] private def finishBinListLen (e binFn a b hLem : Expr) (res na nb : Nat)
    (ha? hb? : Option Expr) : Nat × Option Expr :=
  match combineBinNat binFn a b na nb ha? hb? with
  | none => (res, some hLem)
  | some h2 => (res, some (mkNatTrans e (mkApp2 binFn a b) (mkNatLit res) hLem h2))

/-- Evaluate a `Nat`-typed expression `e` inside `GoalM` using literals, read-only E-graph
equivalence-class lookup, `Nat` arithmetic, and common `List.length` lemmas. -/
private partial def evalNatGoal? (e : Expr) : Meta.Grind.GoalM (Option (Nat × Option Expr)) := do
  if let some n := e.nat? <|> e.rawNatLit? then
    return some (n, none)
  if let some (n, pf) ← egraphNatGoal? e then
    return some (n, some pf)
  if e.isAppOfArity ``List.length 2 then
    return ← evalListLength? e
  if e.isAppOfArity ``Nat.succ 1 then
    let a := e.appArg!
    let some (na, ha?) ← evalNatGoal? a | return none
    let pf? := ha?.map fun ha =>
      mkApp6 (mkConst ``congrArg [Level.one, Level.one])
        (mkConst ``Nat) (mkConst ``Nat) a (mkNatLit na) (mkConst ``Nat.succ) ha
    return some (na + 1, pf?)
  let some (fn, a, b, isPow) := natBinOp? e | return none
  let some (na, ha?) ← evalNatGoal? a | return none
  let some (nb, hb?) ← evalNatGoal? b | return none
  if isPow && nb > 128 then return none
  let f := e.appFn!.appFn!
  return some (fn na nb, combineBinNat f a b na nb ha? hb?)
where
  natBinOp? (e : Expr) : Option ((Nat → Nat → Nat) × Expr × Expr × Bool) :=
    let fn := e.getAppFn
    let args := e.getAppArgs
    if args.size == 6 && args[0]!.isConstOf ``Nat && args[1]!.isConstOf ``Nat &&
        args[2]!.isConstOf ``Nat then
      let a := args[4]!
      let b := args[5]!
      if fn.isConstOf ``HAdd.hAdd then some ((· + ·), a, b, false)
      else if fn.isConstOf ``HSub.hSub then some ((· - ·), a, b, false)
      else if fn.isConstOf ``HMul.hMul then some ((· * ·), a, b, false)
      else if fn.isConstOf ``HDiv.hDiv then some ((· / ·), a, b, false)
      else if fn.isConstOf ``HMod.hMod then some ((· % ·), a, b, false)
      else if fn.isConstOf ``HPow.hPow then some ((· ^ ·), a, b, true)
      else none
    else if args.size == 4 && args[0]!.isConstOf ``Nat then
      let a := args[2]!
      let b := args[3]!
      if fn.isConstOf ``Min.min then some (min, a, b, false)
      else if fn.isConstOf ``Max.max then some (max, a, b, false)
      else none
    else if args.size == 2 then
      let a := args[0]!
      let b := args[1]!
      if fn.isConstOf ``Nat.add then some ((· + ·), a, b, false)
      else if fn.isConstOf ``Nat.sub then some ((· - ·), a, b, false)
      else if fn.isConstOf ``Nat.mul then some ((· * ·), a, b, false)
      else if fn.isConstOf ``Nat.div then some ((· / ·), a, b, false)
      else if fn.isConstOf ``Nat.mod then some ((· % ·), a, b, false)
      else if fn.isConstOf ``Nat.pow then some ((· ^ ·), a, b, true)
      else none
    else none
  evalListLength? (e : Expr) : Meta.Grind.GoalM (Option (Nat × Option Expr)) := do
    let u := e.getAppFn.constLevels![0]!
    let α := e.appFn!.appArg!
    let xs := e.appArg!
    let mkLen (l : Expr) := mkApp2 (mkConst ``List.length [u]) α l
    if isAppArity xs ``List.nil 1 then
      return some (0, some (mkApp (mkConst ``List.length_nil [u]) α))
    if isAppArity xs ``List.set 4 then
      let l := xs.getArg! 1
      let i := xs.getArg! 2
      let v := xs.getArg! 3
      let lLen := mkLen l
      let some (n, h?) ← evalNatGoal? lLen | return none
      let hSet := mkApp4 (mkConst ``FC.NatFast.list_length_set [u]) α l i v
      match h? with
      | none => return some (n, some hSet)
      | some h => return some (n, some (mkNatTrans e lLen (mkNatLit n) hSet h))
    if isAppArity xs ``List.cons 3 then
      let a := xs.appFn!.appArg!
      let as := xs.appArg!
      let asLen := mkLen as
      let some (n, h?) ← evalNatGoal? asLen | return none
      let hCons := mkApp3 (mkConst ``List.length_cons [u]) α a as
      let addFn := mkStdNatBinFn ``HAdd.hAdd ``instHAdd ``instAddNat
      return some (finishBinListLen e addFn asLen (mkNatLit 1) hCons (n + 1) n 1 h? none)
    if isAppArity xs ``HAppend.hAppend 6 then
      let listTy := mkApp (mkConst ``List [u]) α
      let stdInst := mkApp2 (mkConst ``instHAppendOfAppend [u]) listTy
        (mkApp (mkConst ``List.instAppend [u]) α)
      if xs.getArg! 0 == listTy && xs.getArg! 1 == listTy && xs.getArg! 2 == listTy &&
          xs.getArg! 3 == stdInst then
        let as := xs.getArg! 4
        let bs := xs.getArg! 5
        let asLen := mkLen as
        let bsLen := mkLen bs
        let some (na, ha?) ← evalNatGoal? asLen | return none
        let some (nb, hb?) ← evalNatGoal? bsLen | return none
        let hApp := mkApp3 (mkConst ``List.length_append [u]) α as bs
        let addFn := mkStdNatBinFn ``HAdd.hAdd ``instHAdd ``instAddNat
        return some (finishBinListLen e addFn asLen bsLen hApp (na + nb) na nb ha? hb?)
    if isAppArity xs ``List.take 3 then
      let i := xs.appFn!.appArg!
      let l := xs.appArg!
      let lLen := mkLen l
      let some (ni, hi?) ← evalNatGoal? i | return none
      let some (nl, hl?) ← evalNatGoal? lLen | return none
      let hTake := mkApp3 (mkConst ``List.length_take [u]) α i l
      let minFn := mkApp2 (mkConst ``Min.min [Level.zero]) (k0 ``Nat) (k0 ``instMinNat)
      return some (finishBinListLen e minFn i lLen hTake (min ni nl) ni nl hi? hl?)
    if isAppArity xs ``List.drop 3 then
      let i := xs.appFn!.appArg!
      let l := xs.appArg!
      let lLen := mkLen l
      let some (ni, hi?) ← evalNatGoal? i | return none
      let some (nl, hl?) ← evalNatGoal? lLen | return none
      let hDrop := mkApp3 (mkConst ``List.length_drop [u]) α i l
      let subFn := mkStdNatBinFn ``HSub.hSub ``instHSub ``instSubNat
      return some (finishBinListLen e subFn lLen i hDrop (nl - ni) nl ni hl? hi?)
    let env ← getEnv
    if isAppArity xs `Int.toBytes 2 || isAppArity xs `Nat.toBytes 2 then
      let thmNm := xs.getAppFn.constName!.appendAfter "_length"
      if env.contains thmNm then
        let k := xs.appFn!.appArg!
        let some (nk, hk?) ← evalNatGoal? k | return none
        let hLen := mkApp2 (k0 thmNm) k xs.appArg!
        return some <| match hk? with
          | none => (nk, some hLen)
          | some hk => (nk, some (mkNatTrans e k (mkNatLit nk) hLen hk))
    return evalFixedOrReflLenPure? env xs

/-- Evaluate a `Nat`-typed expression `e` using literals, read-only E-graph equivalence-class
lookup, `Nat` arithmetic, and common `List.length` lemmas. Returns `(n, pf?)` where `none` means
`e` is already defEq to `mkNatLit n`, and `some pf` is a kernel proof of `e = mkNatLit n`. -/
def evalNatViaEGraph? (egoal : Meta.Grind.Goal) (e : Expr) :
    GrindTacticM (Option (Nat × Option Expr)) := do
  if let some n := e.nat? <|> e.rawNatLit? then
    return some (n, none)
  runGoalM egoal (evalNatGoal? e)

/-- Read-only check whether `prop` is already equivalent to `True` or `False` in `egoal`. -/
@[noinline] private def egraphProp? (egoal : Meta.Grind.Goal) (prop : Expr) :
    GrindTacticM (Option (Bool × Expr)) := do
  if isEmptyEGoal egoal then return none
  runGoalM egoal do
    let some key ← findKey? prop | return none
    if ← Meta.Grind.isEqTrue key then
      return some (true, mkApp2 (mkConst ``of_eq_true) key (← Meta.Grind.mkEqTrueProof key))
    if ← Meta.Grind.isEqFalse key then
      return some (false, mkApp2 (mkConst ``of_eq_false) key (← Meta.Grind.mkEqFalseProof key))
    return none

/-- Transport a proof of `rel (mkNatLit na) (mkNatLit nb)` (or its negation when `neg`) along
side equalities `a = mkNatLit na` and `b = mkNatLit nb`. -/
private def transportNatRel (rel a b : Expr) (na nb : Nat) (ha? hb? : Option Expr)
    (litPf : Expr) (neg : Bool) : Expr :=
  let natTy := mkConst ``Nat
  let propTy := mkSort Level.zero
  let relPropTy := mkForall `_ .default natTy propTy
  let la := mkNatLit na
  let lb := mkNatLit nb
  let hEq? : Option Expr := match ha?, hb? with
    | none, none => none
    | some ha, none =>
      let hf := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) natTy relPropTy a la rel ha
      let beta := Expr.lam `_ natTy propTy .default
      some <| mkApp6 (mkConst ``congrFun [Level.one, Level.one])
        natTy beta (mkApp rel a) (mkApp rel la) hf b
    | none, some hb =>
      some <| mkApp6 (mkConst ``congrArg [Level.one, Level.one]) natTy propTy b lb (mkApp rel a) hb
    | some ha, some hb =>
      let hf := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) natTy relPropTy a la rel ha
      some <| mkApp8 (mkConst ``congr [Level.one, Level.one])
        natTy propTy (mkApp rel a) (mkApp rel la) b lb hf hb
  match hEq? with
  | none => litPf
  | some hEq =>
    let lhsP := mkApp2 rel a b
    let rhsP := mkApp2 rel la lb
    if !neg then
      mkApp4 (mkConst ``Eq.mpr [Level.zero]) lhsP rhsP hEq litPf
    else
      let mp := mkApp4 (mkConst ``Eq.mp [Level.zero]) lhsP rhsP hEq (mkBVar 0)
      Expr.lam `h lhsP (mkApp litPf mp) .default

/-! ### Fast direct proof builder for exact affine `BitVec` equalities -/

def bitVecWidth? (ty : Expr) : Option Nat :=
  if ty.isAppOfArity ``BitVec 1 then
    match ty.appArg!.nat? <|> ty.appArg!.rawNatLit? with
    | some w => if w > 0 && w ≤ 128 then some w else none
    | none => none
  else none

/-- Read-only E-graph check whether `a` and `b` are already in the same equivalence class.
Never mutates `egoal`. -/
def egraphSameClass? (egoal : Meta.Grind.Goal) (a b : Expr) :
    GrindTacticM (Option Expr) := do
  if isEmptyEGoal egoal then return none
  runGoalM egoal do
    let some ka ← findKey? a | return none
    let some kb ← findKey? b | return none
    unless ← Meta.Grind.isEqv ka kb do return none
    return some (← Meta.Grind.mkEqProof ka kb)

/-- Read-only batched E-graph root lookup for `es`. Never mutates `egoal`. -/
def egraphRoots (egoal : Meta.Grind.Goal) (es : Array Expr) :
    GrindTacticM (Array (Option Expr)) := do
  if es.isEmpty then return #[]
  if isEmptyEGoal egoal then return es.map fun _ => none
  runGoalM egoal <| es.mapM fun e => do
    let some k ← findKey? e | return none
    return some (← Meta.Grind.getRoot k)

private initialize egraphAddrClassesHookRef :
    IO.Ref (Meta.Grind.Goal → Array Expr → Nat →
      GrindTacticM (Array (Option (Expr × Array Expr)))) ←
  IO.mkRef fun _ es _ => pure (es.map fun _ => none)

/-- Read-only batched E-graph lookup: for each `e` in `es`, returns `some (root, siblings)` if `e`
is internalized, where `siblings` are up to `limit` address-like expressions (`HAdd`/`HSub`/
`BitVec.ofInt`/`BitVec.setWidth`) in `e`'s equivalence class. Never mutates `egoal`. -/
def egraphAddrClasses (egoal : Meta.Grind.Goal) (es : Array Expr) (limit : Nat := 16) :
    GrindTacticM (Array (Option (Expr × Array Expr))) := do
  if es.isEmpty then return #[]
  if isEmptyEGoal egoal then return es.map fun _ => none
  (← egraphAddrClassesHookRef.get) egoal es limit

private initialize fastBitVecEqHookRef :
    IO.Ref (Meta.Grind.Goal → Nat → Expr → Expr → GrindTacticM (Option (Bool × Expr))) ←
  IO.mkRef fun _ _ _ _ => pure none

/-- Decide exact affine `BitVec w` equality `a = b` without invoking `Meta.Grind.solve` or mutating
`egoal`. Returns `some (true, pf)` with `pf : a = b`, `some (false, npf)` with `npf : ¬(a = b)`,
or `none` if undecided. -/
def fastBitVecEq? (egoal : Meta.Grind.Goal) (w : Nat) (a b : Expr) :
    GrindTacticM (Option (Bool × Expr)) := do
  unless w > 0 && w ≤ 128 do return none
  (← fastBitVecEqHookRef.get) egoal w a b

/-- Kind tags for `fastPropSymHookRef`: `0 = Eq`, `1 = Ne`, `2 = LE`, `3 = LT` on `Nat`. -/
private initialize fastPropSymHookRef :
    IO.Ref (Meta.Grind.Goal → UInt8 → Expr → Expr → Expr → GrindTacticM (Option (Bool × Expr))) ←
  IO.mkRef fun _ _ _ _ _ => pure none

@[noinline] private def decideNatRel? (egoal : Meta.Grind.Goal) (tag : UInt8) (prop a b : Expr) :
    GrindTacticM (Option (Bool × Expr)) := do
  if let some (na, ha?) ← evalNatViaEGraph? egoal a then
    if let some (nb, hb?) ← evalNatViaEGraph? egoal b then
      let rel := prop.appFn!.appFn!
      let la := mkNatLit na
      let lb := mkNatLit nb
      let (ok, litPf) : Bool × Expr :=
        if tag == 0 then
          if na == nb then (true, mkNatRefl la)
          else (false, mkApp3 (mkConst ``Nat.ne_of_beq_eq_false) la lb (mkBoolRefl ``Bool.false))
        else if tag == 1 then
          if na != nb then
            (true, mkApp3 (mkConst ``Nat.ne_of_beq_eq_false) la lb (mkBoolRefl ``Bool.false))
          else
            (false, Expr.lam `h (mkApp2 rel la lb) (mkApp (mkBVar 0) (mkNatRefl la)) .default)
        else if tag == 2 then
          if na ≤ nb then
            (true, mkApp3 (mkConst ``Nat.le_of_ble_eq_true) la lb (mkBoolRefl ``Bool.true))
          else
            let hgt := mkApp3 (mkConst ``Nat.le_of_ble_eq_true)
              (mkNatLit (nb + 1)) la (mkBoolRefl ``Bool.true)
            (false, mkApp3 (mkConst ``Nat.not_le_of_gt) la lb hgt)
        else
          if na < nb then
            let litPf := mkApp3 (mkConst ``Nat.le_of_ble_eq_true)
              (mkNatLit (na + 1)) lb (mkBoolRefl ``Bool.true)
            (true, litPf)
          else
            let hge := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) lb la (mkBoolRefl ``Bool.true)
            (false, mkApp3 (mkConst ``Nat.not_lt_of_ge) lb la hge)
      return some (ok, transportNatRel rel a b na nb ha? hb? litPf (!ok))
  (← fastPropSymHookRef.get) egoal tag prop a b

/-- Fast E-graph, ground/symbolic `Nat`, and affine `BitVec` decision procedure: returns
`some (true, pf)` with `pf : prop`, `some (false, npf)` with `npf : ¬prop`, or `none` if
undecided. Never mutates `egoal` or invokes `Meta.Grind.solve`. -/
partial def fastProp? (egoal : Meta.Grind.Goal) (prop : Expr) :
    GrindTacticM (Option (Bool × Expr)) := do
  if prop.isConstOf ``True then
    return some (true, mkConst ``True.intro)
  if prop.isConstOf ``False then
    return some (false, Expr.lam `h (mkConst ``False) (mkBVar 0) .default)
  if let some r ← egraphProp? egoal prop then
    return some r
  if isAppArity prop ``Not 1 then
    let p := prop.appArg!
    match ← fastProp? egoal p with
    | some (false, npf) => return some (true, npf)
    | some (true, pf) =>
      return some (false, Expr.lam `h (mkNot p) (mkApp (mkBVar 0) pf) .default)
    | none => return none
  if isAppArity prop ``And 2 then
    let p := prop.getArg! 0
    let q := prop.getArg! 1
    match ← fastProp? egoal p with
    | some (false, npf) =>
      let hLeft := mkApp3 (mkConst ``And.left) p q (mkBVar 0)
      return some (false, Expr.lam `h prop (mkApp npf hLeft) .default)
    | some (true, pfP) =>
      match ← fastProp? egoal q with
      | some (true, pfQ) => return some (true, mkApp4 (mkConst ``And.intro) p q pfP pfQ)
      | some (false, npfQ) =>
        let hRight := mkApp3 (mkConst ``And.right) p q (mkBVar 0)
        return some (false, Expr.lam `h prop (mkApp npfQ hRight) .default)
      | none => return none
    | none => return none
  if isAppArity prop ``Eq 3 then
    let u := prop.getAppFn.constLevels![0]!
    let α := prop.getArg! 0
    let a := prop.getArg! 1
    let b := prop.getArg! 2
    if a == b then
      return some (true, mkApp2 (mkConst ``Eq.refl [u]) α a)
    if α.isConstOf ``Nat then
      return ← decideNatRel? egoal 0 prop a b
    if let some w := bitVecWidth? α then
      return ← fastBitVecEq? egoal w a b
    if let some pf ← egraphSameClass? egoal a b then
      return some (true, pf)
    return none
  if isAppArity prop ``Ne 3 then
    let α := prop.appFn!.appFn!.appArg!
    let a := prop.appFn!.appArg!
    let b := prop.appArg!
    if α.isConstOf ``Nat then
      return ← decideNatRel? egoal 1 prop a b
    if let some w := bitVecWidth? α then
      if let some (ok, pf) ← fastBitVecEq? egoal w a b then
        if !ok then return some (true, pf)
        else return some (false, Expr.lam `h prop (mkApp (mkBVar 0) pf) .default)
      return none
    if let some pf ← egraphSameClass? egoal a b then
      return some (false, Expr.lam `h prop (mkApp (mkBVar 0) pf) .default)
    return none
  if (isAppArity prop ``LE.le 4 && (prop.getArg! 0).isConstOf ``Nat &&
      (prop.getArg! 1).isConstOf ``instLENat) || isAppArity prop ``Nat.le 2 then
    let (a, b) := if isAppArity prop ``LE.le 4 then (prop.getArg! 2, prop.getArg! 3)
                  else (prop.getArg! 0, prop.getArg! 1)
    return ← decideNatRel? egoal 2 prop a b
  if (isAppArity prop ``LT.lt 4 && (prop.getArg! 0).isConstOf ``Nat &&
      (prop.getArg! 1).isConstOf ``instLTNat) || isAppArity prop ``Nat.lt 2 then
    let (a, b) := if isAppArity prop ``LT.lt 4 then (prop.getArg! 2, prop.getArg! 3)
                  else (prop.getArg! 0, prop.getArg! 1)
    return ← decideNatRel? egoal 3 prop a b
  return none

end FC.FastProp

end

meta section

namespace FC.FastProp

open Lean Meta
open Lean.Elab.Tactic.Grind (GrindTacticM)

/-! ### Private meta `BitVec` affine normalizer & E-graph address classes -/

@[noinline] private def fcBV (s : String) : Expr := mkConst (.mkStr3 "FC" "BV" s)
@[noinline] private def fcNat (s : String) : Expr := mkConst (.mkStr3 "FC" "NatFast" s)
@[noinline] private def mkBVTy (w : Nat) : Expr := mkApp (mkConst ``BitVec) (mkNatLit w)
@[noinline] private def mkBVOfNat (w n : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n)

@[noinline] private def mkBVAddFn (w : Nat) : Expr :=
  let bvTy := mkBVTy w
  let inst := mkApp2 (mkConst ``instHAdd [Level.zero]) bvTy
    (mkApp (mkConst ``BitVec.instAdd) (mkNatLit w))
  mkApp4 (mkConst ``HAdd.hAdd [Level.zero, Level.zero, Level.zero]) bvTy bvTy bvTy inst

@[noinline] private def mkBVAdd (w : Nat) (x y : Expr) : Expr := mkApp2 (mkBVAddFn w) x y

@[noinline] private def mkBVMulFn (w : Nat) : Expr :=
  let bvTy := mkBVTy w
  let inst := mkApp2 (mkConst ``instHMul [Level.zero]) bvTy
    (mkApp (mkConst ``BitVec.instMul) (mkNatLit w))
  mkApp4 (mkConst ``HMul.hMul [Level.zero, Level.zero, Level.zero]) bvTy bvTy bvTy inst

@[noinline] private def mkBVMul (w : Nat) (x y : Expr) : Expr := mkApp2 (mkBVMulFn w) x y

@[noinline] private def mkBVNatShlFn (w : Nat) : Expr :=
  let bvTy := mkBVTy w
  let inst := mkApp (mkConst ``BitVec.instHShiftLeftNat) (mkNatLit w)
  mkApp4 (mkConst ``HShiftLeft.hShiftLeft [Level.zero, Level.zero, Level.zero])
    bvTy (mkConst ``Nat) bvTy inst

@[noinline] private def mkBVBvShlFn (w ws : Nat) : Expr :=
  let bvTy := mkBVTy w
  let sTy := mkBVTy ws
  let inst := mkApp2 (mkConst ``BitVec.instHShiftLeft) (mkNatLit w) (mkNatLit ws)
  mkApp4 (mkConst ``HShiftLeft.hShiftLeft [Level.zero, Level.zero, Level.zero]) bvTy sTy bvTy inst

@[noinline] private def mkBVRefl (bvTy a : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) bvTy a
@[noinline] private def mkBVSymm (bvTy a b h : Expr) : Expr :=
  mkApp4 (mkConst ``Eq.symm [Level.one]) bvTy a b h
@[noinline] private def mkBVTrans (bvTy a b c h1 h2 : Expr) : Expr :=
  mkApp6 (mkConst ``Eq.trans [Level.one]) bvTy a b c h1 h2

private def chainBVEq (bvTy a b c : Expr) (h1? h2? : Option Expr) : Option Expr :=
  match h1?, h2? with
  | none, none => none | some h1, none => some h1 | none, some h2 => some h2
  | some h1, some h2 => some (mkBVTrans bvTy a b c h1 h2)

@[noinline] private def combineBinBV (bvTy f a a' b b' : Expr) (ha? hb? : Option Expr) :
    Option Expr :=
  let bvFnTy := mkForall `_ .default bvTy bvTy
  match ha?, hb? with
  | none, none => none
  | some ha, none =>
    let hf := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) bvTy bvFnTy a a' f ha
    let beta := Expr.lam `_ bvTy bvTy .default
    some <| mkApp6 (mkConst ``congrFun [Level.one, Level.one])
      bvTy beta (mkApp f a) (mkApp f a') hf b
  | none, some hb =>
    some <| mkApp6 (mkConst ``congrArg [Level.one, Level.one]) bvTy bvTy b b' (mkApp f a) hb
  | some ha, some hb =>
    let hf := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) bvTy bvFnTy a a' f ha
    some <| mkApp8 (mkConst ``congr [Level.one, Level.one])
      bvTy bvTy (mkApp f a) (mkApp f a') b b' hf hb

private def isBVLitHead (w : Nat) (e : Expr) : Bool :=
  (e.isAppOfArity ``OfNat.ofNat 3 && bitVecWidth? (e.getArg! 0) == some w) ||
  (e.isAppOfArity ``BitVec.ofNat 2 &&
    ((e.getArg! 0).nat? <|> (e.getArg! 0).rawNatLit?) == some w) ||
  ((e.isAppOfArity ``Nat.cast 3 || e.isAppOfArity ``NatCast.natCast 3) &&
    bitVecWidth? (e.getArg! 0) == some w)

private def isBVAddSub (w : Nat) (e : Expr) : Bool :=
  (e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6) &&
    bitVecWidth? (e.getArg! 0) == some w &&
    e.getArg! 1 == e.getArg! 0 && e.getArg! 2 == e.getArg! 0

private def egraphAddrClassesImpl (egoal : Meta.Grind.Goal) (es : Array Expr) (limit : Nat) :
    GrindTacticM (Array (Option (Expr × Array Expr))) :=
  runGoalM egoal <| es.mapM fun e => do
    let some k ← findKey? e | return none
    let root ← Meta.Grind.getRoot k
    let nodes ← collectEqcNodes k limit
    let rec filterSibs (i : Nat) (acc : Array Expr) : Array Expr :=
      if h : i < nodes.size then
        let cand := nodes[i]
        let acc :=
          if cand != k && cand != e &&
              (isAppArity cand ``HAdd.hAdd 6 || isAppArity cand ``HSub.hSub 6 ||
               isAppArity cand ``BitVec.ofInt 2 || isAppArity cand ``BitVec.setWidth 3) then
            acc.push cand
          else acc
        filterSibs (i + 1) acc
      else acc
    return some (root, filterSibs 0 #[])

@[noinline] private def egraphBVAlias? (egoal : Meta.Grind.Goal) (w : Nat) (e : Expr) :
    GrindTacticM (Option (Expr × Expr)) := do
  if isEmptyEGoal egoal then return none
  runGoalM egoal do
    let some key ← findKey? e | return none
    let nodes ← collectEqcNodes key 64
    let rec pickAlt (i : Nat) (addSub? : Option Expr) : Option Expr :=
      if h : i < nodes.size then
        let cand := nodes[i]
        if cand == key || cand == e then pickAlt (i + 1) addSub?
        else if isBVLitHead w cand then some cand
        else if addSub?.isNone && isBVAddSub w cand &&
            cand.getArg! 4 != key && cand.getArg! 4 != e &&
            cand.getArg! 5 != key && cand.getArg! 5 != e then
          pickAlt (i + 1) (some cand)
        else pickAlt (i + 1) addSub?
      else addSub?
    let some alt := pickAlt 0 none | return none
    return some (alt, ← Meta.Grind.mkEqProof key alt)

private structure AffineNorm where
  base? : Option Expr
  off   : Nat
  pf?   : Option Expr

private def AffineNorm.normExpr (w : Nat) (n : AffineNorm) : Expr :=
  match n.base? with
  | none => mkBVOfNat w n.off
  | some b => if n.off == 0 then b else mkBVAdd w b (mkBVOfNat w n.off)

@[noinline] private def foldBVAddPure? (w : Nat) (e : Expr) (na nb : AffineNorm) :
    Option AffineNorm :=
  let bvTy := mkBVTy w
  let mod := 2 ^ w
  let wLit := mkNatLit w
  let a := e.getArg! 4
  let b := e.getArg! 5
  let f := e.appFn!.appFn!
  let a' := na.normExpr w
  let b' := nb.normExpr w
  let hCongr? := combineBinBV bvTy f a a' b b' na.pf? nb.pf?
  let mid := mkApp2 f a' b'
  match na.base?, nb.base? with
  | none, none =>
    let c := (na.off + nb.off) % mod
    let hFold := mkApp5 (fcBV "ofNat_add") wLit (mkNatLit na.off) (mkNatLit nb.off)
      (mkNatLit c) (mkNatRefl (mkNatLit c))
    some { base? := none, off := c,
           pf? := chainBVEq bvTy e mid (mkBVOfNat w c) hCongr? (some hFold) }
  | some x, none =>
    if nb.off == 0 then
      let hFold := mkApp2 (fcBV "add_zero") wLit a'
      some { base? := some x, off := na.off,
             pf? := chainBVEq bvTy e mid a' hCongr? (some hFold) }
    else if na.off == 0 then
      some { base? := some x, off := nb.off, pf? := hCongr? }
    else
      let c := (na.off + nb.off) % mod
      if c == 0 then
        let hFold := mkApp5 (fcBV "add_add_ofNat_zero") wLit x
          (mkNatLit na.off) (mkNatLit nb.off) (mkNatRefl (mkNatLit 0))
        some { base? := some x, off := 0, pf? := chainBVEq bvTy e mid x hCongr? (some hFold) }
      else
        let hFold := mkApp6 (fcBV "add_add_ofNat") wLit x
          (mkNatLit na.off) (mkNatLit nb.off) (mkNatLit c) (mkNatRefl (mkNatLit c))
        some { base? := some x, off := c,
               pf? := chainBVEq bvTy e mid (mkBVAdd w x (mkBVOfNat w c)) hCongr? (some hFold) }
  | none, some x =>
    if na.off == 0 then
      let hFold := mkApp2 (fcBV "zero_add") wLit b'
      some { base? := some x, off := nb.off,
             pf? := chainBVEq bvTy e mid b' hCongr? (some hFold) }
    else if nb.off == 0 then
      let hFold := mkApp3 (fcBV "comm_add") wLit (mkNatLit na.off) x
      some { base? := some x, off := na.off,
             pf? := chainBVEq bvTy e mid (mkBVAdd w x (mkBVOfNat w na.off)) hCongr? (some hFold) }
    else
      let c := (na.off + nb.off) % mod
      if c == 0 then
        let hFold := mkApp5 (fcBV "ofNat_add_add_zero") wLit x
          (mkNatLit na.off) (mkNatLit nb.off) (mkNatRefl (mkNatLit 0))
        some { base? := some x, off := 0, pf? := chainBVEq bvTy e mid x hCongr? (some hFold) }
      else
        let hFold := mkApp6 (fcBV "ofNat_add_add") wLit x
          (mkNatLit na.off) (mkNatLit nb.off) (mkNatLit c) (mkNatRefl (mkNatLit c))
        some { base? := some x, off := c,
               pf? := chainBVEq bvTy e mid (mkBVAdd w x (mkBVOfNat w c)) hCongr? (some hFold) }
  | some x1, some x2 =>
    if f == mkBVAddFn w && (na.pf?.isSome || nb.pf?.isSome || na.off != 0 || nb.off != 0) then
      let sumBase := mkBVAdd w x1 x2
      match na.off == 0, nb.off == 0 with
      | true, true => some { base? := some sumBase, off := 0, pf? := hCongr? }
      | true, false =>
        let hFold := mkApp4 (fcBV "add_right_add") wLit x1 x2 (mkNatLit nb.off)
        some { base? := some sumBase, off := nb.off,
               pf? := chainBVEq bvTy e mid (mkBVAdd w sumBase (mkBVOfNat w nb.off))
                 hCongr? (some hFold) }
      | false, true =>
        let hFold := mkApp4 (fcBV "add_left_add") wLit x1 (mkNatLit na.off) x2
        some { base? := some sumBase, off := na.off,
               pf? := chainBVEq bvTy e mid (mkBVAdd w sumBase (mkBVOfNat w na.off))
                 hCongr? (some hFold) }
      | false, false =>
        let c := (na.off + nb.off) % mod
        if c == 0 then
          let hFold := mkApp6 (fcBV "add_both_add_zero") wLit x1 x2
            (mkNatLit na.off) (mkNatLit nb.off) (mkNatRefl (mkNatLit 0))
          some { base? := some sumBase, off := 0,
                 pf? := chainBVEq bvTy e mid sumBase hCongr? (some hFold) }
        else
          let hFold := mkApp7 (fcBV "add_both_add") wLit x1 x2
            (mkNatLit na.off) (mkNatLit nb.off) (mkNatLit c) (mkNatRefl (mkNatLit c))
          some { base? := some sumBase, off := c,
                 pf? := chainBVEq bvTy e mid (mkBVAdd w sumBase (mkBVOfNat w c))
                   hCongr? (some hFold) }
    else none

@[noinline] private def foldBVSubPure? (w : Nat) (e : Expr) (na nb : AffineNorm) :
    Option AffineNorm :=
  let bvTy := mkBVTy w
  let mod := 2 ^ w
  let wLit := mkNatLit w
  let a := e.getArg! 4
  let b := e.getArg! 5
  let f := e.appFn!.appFn!
  let a' := na.normExpr w
  let b' := nb.normExpr w
  let hCongr? := combineBinBV bvTy f a a' b b' na.pf? nb.pf?
  let mid := mkApp2 f a' b'
  match na.base?, nb.base? with
  | none, none =>
    let c := (na.off + (mod - nb.off)) % mod
    let hFold := mkApp5 (fcBV "ofNat_sub") wLit (mkNatLit na.off) (mkNatLit nb.off)
      (mkNatLit c) (mkNatRefl (mkNatLit c))
    some { base? := none, off := c,
           pf? := chainBVEq bvTy e mid (mkBVOfNat w c) hCongr? (some hFold) }
  | some x, none =>
    if nb.off == 0 then
      let hFold := mkApp2 (fcBV "sub_zero") wLit a'
      some { base? := some x, off := na.off,
             pf? := chainBVEq bvTy e mid a' hCongr? (some hFold) }
    else if na.off == 0 then
      let c := (mod - nb.off) % mod
      let hFold := mkApp5 (fcBV "sub_ofNat") wLit x (mkNatLit nb.off)
        (mkNatLit c) (mkNatRefl (mkNatLit c))
      some { base? := some x, off := c,
             pf? := chainBVEq bvTy e mid (mkBVAdd w x (mkBVOfNat w c)) hCongr? (some hFold) }
    else
      let c := (na.off + (mod - nb.off)) % mod
      if c == 0 then
        let hFold := mkApp5 (fcBV "add_sub_ofNat_zero") wLit x
          (mkNatLit na.off) (mkNatLit nb.off) (mkNatRefl (mkNatLit 0))
        some { base? := some x, off := 0, pf? := chainBVEq bvTy e mid x hCongr? (some hFold) }
      else
        let hFold := mkApp6 (fcBV "add_sub_ofNat") wLit x
          (mkNatLit na.off) (mkNatLit nb.off) (mkNatLit c) (mkNatRefl (mkNatLit c))
        some { base? := some x, off := c,
               pf? := chainBVEq bvTy e mid (mkBVAdd w x (mkBVOfNat w c)) hCongr? (some hFold) }
  | _, some _ => none

@[noinline] private def foldBVMulPure? (w : Nat) (e : Expr) (na nb : AffineNorm) :
    Option AffineNorm :=
  let bvTy := mkBVTy w
  let mod := 2 ^ w
  let wLit := mkNatLit w
  let a := e.getArg! 4
  let b := e.getArg! 5
  let f := e.appFn!.appFn!
  let a' := na.normExpr w
  let b' := nb.normExpr w
  let hCongr? := combineBinBV bvTy f a a' b b' na.pf? nb.pf?
  let mid := mkApp2 f a' b'
  match na.base?, nb.base? with
  | none, none =>
    let c := (na.off * nb.off) % mod
    let hFold := mkApp5 (fcBV "ofNat_mul") wLit (mkNatLit na.off) (mkNatLit nb.off)
      (mkNatLit c) (mkNatRefl (mkNatLit c))
    some { base? := none, off := c,
           pf? := chainBVEq bvTy e mid (mkBVOfNat w c) hCongr? (some hFold) }
  | some x, none =>
    if nb.off == 0 then
      let hFold := mkApp2 (fcBV "mul_zero_right") wLit a'
      some { base? := none, off := 0,
             pf? := chainBVEq bvTy e mid (mkBVOfNat w 0) hCongr? (some hFold) }
    else if nb.off == 1 then
      let hFold := mkApp2 (fcBV "mul_one_right") wLit a'
      some { base? := some x, off := na.off,
             pf? := chainBVEq bvTy e mid a' hCongr? (some hFold) }
    else
      let scaled := mkBVMul w x (mkBVOfNat w nb.off)
      if na.off == 0 then some { base? := some scaled, off := 0, pf? := hCongr? }
      else
        let c := (na.off * nb.off) % mod
        if c == 0 then
          let hFold := mkApp5 (fcBV "add_mul_ofNat_zero") wLit x
            (mkNatLit na.off) (mkNatLit nb.off) (mkNatRefl (mkNatLit 0))
          some { base? := some scaled, off := 0,
                 pf? := chainBVEq bvTy e mid scaled hCongr? (some hFold) }
        else
          let hFold := mkApp6 (fcBV "add_mul_ofNat") wLit x
            (mkNatLit na.off) (mkNatLit nb.off) (mkNatLit c) (mkNatRefl (mkNatLit c))
          some { base? := some scaled, off := c,
                 pf? := chainBVEq bvTy e mid (mkBVAdd w scaled (mkBVOfNat w c))
                   hCongr? (some hFold) }
  | none, some x =>
    if na.off == 0 then
      let hFold := mkApp2 (fcBV "mul_zero_left") wLit b'
      some { base? := none, off := 0,
             pf? := chainBVEq bvTy e mid (mkBVOfNat w 0) hCongr? (some hFold) }
    else if na.off == 1 then
      let hFold := mkApp2 (fcBV "mul_one_left") wLit b'
      some { base? := some x, off := nb.off,
             pf? := chainBVEq bvTy e mid b' hCongr? (some hFold) }
    else
      let scaled := mkBVMul w x (mkBVOfNat w na.off)
      if nb.off == 0 then
        let hFold := mkApp3 (fcBV "comm_mul") wLit (mkNatLit na.off) x
        some { base? := some scaled, off := 0,
               pf? := chainBVEq bvTy e mid scaled hCongr? (some hFold) }
      else
        let c := (nb.off * na.off) % mod
        if c == 0 then
          let hFold := mkApp5 (fcBV "ofNat_mul_add_zero") wLit x
            (mkNatLit na.off) (mkNatLit nb.off) (mkNatRefl (mkNatLit 0))
          some { base? := some scaled, off := 0,
                 pf? := chainBVEq bvTy e mid scaled hCongr? (some hFold) }
        else
          let hFold := mkApp6 (fcBV "ofNat_mul_add") wLit x
            (mkNatLit na.off) (mkNatLit nb.off) (mkNatLit c) (mkNatRefl (mkNatLit c))
          some { base? := some scaled, off := c,
                 pf? := chainBVEq bvTy e mid (mkBVAdd w scaled (mkBVOfNat w c))
                   hCongr? (some hFold) }
  | some _, some _ => none

@[noinline] private def stepBVPreRecPure? (w : Nat) (e : Expr) (fuel : Nat) :
    Option (AffineNorm ⊕ (Expr × Expr)) :=
  let mod := 2 ^ w
  let wLit := mkNatLit w
  if isAppArity e ``OfNat.ofNat 3 && bitVecWidth? (e.getArg! 0) == some w &&
      (e.getArg! 2).isAppOf ``BitVec.instOfNat then
    match (e.getArg! 1).nat? <|> (e.getArg! 1).rawNatLit? with
    | some n =>
      if n < mod then some (.inl { base? := none, off := n, pf? := none })
      else
        let c := n % mod
        let pf := mkApp4 (fcBV "ofNat_mod") wLit (mkNatLit n) (mkNatLit c) (mkNatRefl (mkNatLit c))
        some (.inl { base? := none, off := c, pf? := some pf })
    | none => none
  else if fuel > 0 && isAppArity e ``BitVec.ofInt 2 &&
      ((e.getArg! 0).nat? <|> (e.getArg! 0).rawNatLit?) == some w then
    let arg := e.getArg! 1
    if isAppArity arg ``Int.ofBytes 1 && isAppArity arg.appArg! ``Int.toBytes 2 then
      let bs := arg.appArg!
      match (bs.getArg! 0).nat? <|> (bs.getArg! 0).rawNatLit? with
      | some n =>
        let vInt := bs.getArg! 1
        if w == 8 * n && isAppArity vInt ``BitVec.toInt 2 &&
            ((vInt.getArg! 0).nat? <|> (vInt.getArg! 0).rawNatLit?) == some w then
          let x := vInt.getArg! 1
          some (.inr (x, mkApp4 (k0 ``BitVec.ofInt_ofBytes_toBytes)
            wLit (mkNatLit n) (mkNatRefl wLit) x))
        else none
      | none => none
    else none
  else if fuel > 0 && (isAppArity e ``BitVec.setWidth 3 ||
      isAppArity e ``BitVec.zeroExtend 3 || isAppArity e ``BitVec.truncate 3) &&
      ((e.getArg! 0).nat? <|> (e.getArg! 0).rawNatLit?) == some w &&
      ((e.getArg! 1).nat? <|> (e.getArg! 1).rawNatLit?) == some w then
    let x := e.getArg! 2
    let thm :=
      if isAppArity e ``BitVec.setWidth 3 then "setWidth_self"
      else if isAppArity e ``BitVec.zeroExtend 3 then "zeroExtend_self"
      else "truncate_self"
    some (.inr (x, mkApp2 (fcBV thm) wLit x))
  else none

@[noinline] private def mkBVShlToMulPure (w : Nat) (ws? : Option Nat) (e a sArg f : Expr)
    (sVal : Nat) (hs? : Option Expr) : Expr × Option Expr :=
  let bvTy := mkBVTy w
  let wLit := mkNatLit w
  let p := (2 ^ sVal) % (2 ^ w)
  let mulExpr := mkBVMul w a (mkBVOfNat w p)
  let hToMul := mkApp5 (fcBV "shl_nat_eq_mul_pow2") wLit a
    (mkNatLit sVal) (mkNatLit p) (mkNatRefl (mkNatLit p))
  match ws? with
  | none =>
    let shlLit := mkApp2 f a (mkNatLit sVal)
    let hSh? := hs?.map fun hs =>
      mkApp6 (mkConst ``congrArg [Level.one, Level.one]) (k0 ``Nat) bvTy
        sArg (mkNatLit sVal) (mkApp f a) hs
    (mulExpr, chainBVEq bvTy e shlLit mulExpr hSh? (some hToMul))
  | some ws =>
    let sBvLit := mkBVOfNat ws sVal
    let shlBvLit := mkApp2 f a sBvLit
    let hShBv? := hs?.map fun hs =>
      mkApp6 (mkConst ``congrArg [Level.one, Level.one]) (mkBVTy ws) bvTy
        sArg sBvLit (mkApp f a) hs
    let shlNat := mkApp2 (mkBVNatShlFn w) a (mkNatLit sVal)
    let hBvToNat := mkApp5 (fcBV "shl_bv_eq_shl_nat") wLit (mkNatLit ws) a
      (mkNatLit sVal) (mkBoolRefl ``Bool.true)
    let h1 := chainBVEq bvTy e shlBvLit shlNat hShBv? (some hBvToNat)
    (mulExpr, chainBVEq bvTy e shlNat mulExpr h1 (some hToMul))

private partial def affineNorm (egoal : Meta.Grind.Goal) (w : Nat) (e : Expr) (fuel : Nat := 4)
    (visited : Array Expr := #[]) : GrindTacticM AffineNorm := do
  let bvTy := mkBVTy w
  let mod := 2 ^ w
  let wLit := mkNatLit w
  match stepBVPreRecPure? w e fuel with
  | some (.inl done) => return done
  | some (.inr (x, h)) =>
    let nx ← affineNorm egoal w x (fuel - 1) visited
    return { nx with pf? := chainBVEq bvTy e x (nx.normExpr w) (some h) nx.pf? }
  | none => pure ()
  if isAppArity e ``BitVec.ofNat 2 &&
      ((e.getArg! 0).nat? <|> (e.getArg! 0).rawNatLit?) == some w then
    let nExpr := e.appArg!
    if let some (n, hn?) ← evalNatViaEGraph? egoal nExpr then
      let c := n % mod
      let h1? := hn?.map fun hn =>
        mkApp6 (mkConst ``congrArg [Level.one, Level.one]) (k0 ``Nat) bvTy
          nExpr (mkNatLit n) (mkApp (k0 ``BitVec.ofNat) wLit) hn
      if n < mod then return { base? := none, off := n, pf? := h1? }
      let h2 := mkApp4 (fcBV "ofNat_mod") wLit (mkNatLit n) (mkNatLit c) (mkNatRefl (mkNatLit c))
      return { base? := none, off := c,
               pf? := chainBVEq bvTy e (mkBVOfNat w n) (mkBVOfNat w c) h1? (some h2) }
  if (isAppArity e ``Nat.cast 3 || isAppArity e ``NatCast.natCast 3) &&
      bitVecWidth? (e.getArg! 0) == some w then
    let nExpr := e.appArg!
    if let some (n, hn?) ← evalNatViaEGraph? egoal nExpr then
      let c := n % mod
      let castFn := e.appFn!
      let h1? := hn?.map fun hn =>
        mkApp6 (mkConst ``congrArg [Level.one, Level.one]) (k0 ``Nat) bvTy
          nExpr (mkNatLit n) castFn hn
      let h2 := mkApp4 (fcBV "natCast_ofNat") wLit (mkNatLit n) (mkNatLit c)
        (mkNatRefl (mkNatLit c))
      return { base? := none, off := c,
               pf? := chainBVEq bvTy e (mkApp castFn (mkNatLit n)) (mkBVOfNat w c) h1? (some h2) }
  if isAppArity e ``Neg.neg 3 && bitVecWidth? (e.getArg! 0) == some w then
    let a := e.appArg!
    let na ← affineNorm egoal w a fuel visited
    if na.base?.isNone then
      let c := (mod - na.off) % mod
      let h1? := na.pf?.map fun ha =>
        mkApp6 (mkConst ``congrArg [Level.one, Level.one]) bvTy bvTy
          a (mkBVOfNat w na.off) e.appFn! ha
      let h2 := mkApp4 (fcBV "neg_ofNat") wLit (mkNatLit na.off) (mkNatLit c)
        (mkNatRefl (mkNatLit c))
      return { base? := none, off := c,
               pf? := chainBVEq bvTy e (mkApp e.appFn! (mkBVOfNat w na.off))
                 (mkBVOfNat w c) h1? (some h2) }
  if isAppArity e ``HAdd.hAdd 6 && bitVecWidth? (e.getArg! 0) == some w &&
      e.getArg! 1 == e.getArg! 0 && e.getArg! 2 == e.getArg! 0 then
    let na ← affineNorm egoal w (e.getArg! 4) fuel visited
    let nb ← affineNorm egoal w (e.getArg! 5) fuel visited
    if let some r := foldBVAddPure? w e na nb then return r
  if isAppArity e ``HSub.hSub 6 && bitVecWidth? (e.getArg! 0) == some w &&
      e.getArg! 1 == e.getArg! 0 && e.getArg! 2 == e.getArg! 0 then
    let na ← affineNorm egoal w (e.getArg! 4) fuel visited
    let nb ← affineNorm egoal w (e.getArg! 5) fuel visited
    if let some r := foldBVSubPure? w e na nb then return r
  if isAppArity e ``HMul.hMul 6 && bitVecWidth? (e.getArg! 0) == some w &&
      e.getArg! 1 == e.getArg! 0 && e.getArg! 2 == e.getArg! 0 &&
      e.appFn!.appFn! == mkBVMulFn w then
    let na ← affineNorm egoal w (e.getArg! 4) fuel visited
    let nb ← affineNorm egoal w (e.getArg! 5) fuel visited
    if let some r := foldBVMulPure? w e na nb then return r
  if fuel > 0 && isAppArity e ``HShiftLeft.hShiftLeft 6 &&
      bitVecWidth? (e.getArg! 0) == some w && e.getArg! 2 == e.getArg! 0 then
    let a := e.getArg! 4
    let sArg := e.getArg! 5
    let sTy := e.getArg! 1
    let f := e.appFn!.appFn!
    if sTy.isConstOf ``Nat && f == mkBVNatShlFn w then
      if let some (sVal, hs?) ← evalNatViaEGraph? egoal sArg then
        if sVal < w then
          let (mulExpr, hStep) := mkBVShlToMulPure w none e a sArg f sVal hs?
          let nMul ← affineNorm egoal w mulExpr (fuel - 1) visited
          return { nMul with pf? := chainBVEq bvTy e mulExpr (nMul.normExpr w) hStep nMul.pf? }
    else if let some ws := bitVecWidth? sTy then
      if f == mkBVBvShlFn w ws then
        let ns ← affineNorm egoal ws sArg (fuel - 1) visited
        if ns.base?.isNone && ns.off < w then
          let (mulExpr, hStep) := mkBVShlToMulPure w (some ws) e a sArg f ns.off ns.pf?
          let nMul ← affineNorm egoal w mulExpr (fuel - 1) visited
          return { nMul with pf? := chainBVEq bvTy e mulExpr (nMul.normExpr w) hStep nMul.pf? }
  if fuel > 0 && !visited.contains e then
    if let some (alt, hEq) ← egraphBVAlias? egoal w e then
      let nAlt ← affineNorm egoal w alt (fuel - 1) (visited.push e)
      if nAlt.base? != some e then
        return { nAlt with pf? := chainBVEq bvTy e alt (nAlt.normExpr w) (some hEq) nAlt.pf? }
  return { base? := some e, off := 0, pf? := none }

private def mkBVNegProof (bvTy a b a' b' : Expr) (hA? hB? : Option Expr) (hNe : Expr) : Expr :=
  let eqAB := mkApp3 (mkConst ``Eq [Level.one]) bvTy a b
  let step1 := match hA? with
    | none => mkBVar 0
    | some hA => mkBVTrans bvTy a' a b (mkBVSymm bvTy a a' hA) (mkBVar 0)
  let step2 := match hB? with
    | none => step1
    | some hB => mkBVTrans bvTy a' b b' step1 hB
  Expr.lam `h eqAB (mkApp hNe step2) .default

@[noinline] private def finishBVBaseEqPure (w : Nat) (a b baseA baseB : Expr)
    (na nb : AffineNorm) (hBase? : Option Expr) : Bool × Expr :=
  let bvTy := mkBVTy w
  let wLit := mkNatLit w
  let a' := na.normExpr w
  let b' := nb.normExpr w
  let hMid? : Option Expr := match hBase? with
    | none => none
    | some hBase =>
      if na.off == 0 then some hBase
      else
        let cLit := mkBVOfNat w na.off
        combineBinBV bvTy (mkBVAddFn w) baseA baseB cLit cLit (some hBase) none
  let h1? := chainBVEq bvTy a a' (if na.off == nb.off then b' else
    if na.off == 0 then baseB else mkBVAdd w baseB (mkBVOfNat w na.off)) na.pf? hMid?
  if na.off == nb.off then
    let h2? := chainBVEq bvTy a b' b h1? (nb.pf?.map (mkBVSymm bvTy b b' ·))
    (true, h2?.getD (mkBVRefl bvTy a))
  else
    let a'' := if na.off == 0 then baseB else mkBVAdd w baseB (mkBVOfNat w na.off)
    let bt := mkBoolRefl ``Bool.true
    let bf := mkBoolRefl ``Bool.false
    let hNe :=
      if na.off == 0 then mkApp5 (fcBV "self_ne_add_ofNat") wLit baseB (mkNatLit nb.off) bt bf
      else if nb.off == 0 then mkApp5 (fcBV "add_ofNat_ne_self") wLit baseB (mkNatLit na.off) bt bf
      else mkApp7 (fcBV "add_ofNat_ne") wLit baseB (mkNatLit na.off) (mkNatLit nb.off) bt bt bf
    (false, mkBVNegProof bvTy a b a'' b' h1? nb.pf? hNe)

private def fastBitVecEqImpl? (egoal : Meta.Grind.Goal) (w : Nat) (a b : Expr) :
    GrindTacticM (Option (Bool × Expr)) := do
  let na ← affineNorm egoal w a
  let nb ← affineNorm egoal w b
  match na.base?, nb.base? with
  | none, none =>
    let bvTy := mkBVTy w
    let a' := na.normExpr w
    let b' := nb.normExpr w
    if na.off == nb.off then
      let h? := chainBVEq bvTy a a' b na.pf? (nb.pf?.map (mkBVSymm bvTy b b' ·))
      return some (true, h?.getD (mkBVRefl bvTy a))
    let hNe := mkApp6 (fcBV "ofNat_ne") (mkNatLit w) (mkNatLit na.off) (mkNatLit nb.off)
      (mkBoolRefl ``Bool.true) (mkBoolRefl ``Bool.true) (mkBoolRefl ``Bool.false)
    return some (false, mkBVNegProof bvTy a b a' b' na.pf? nb.pf? hNe)
  | some baseA, some baseB =>
    let baseEq? : Option (Option Expr) ←
      if baseA == baseB then pure (some none)
      else pure ((← egraphSameClass? egoal baseA baseB).map some)
    let some hBase? := baseEq? | return none
    return some (finishBVBaseEqPure w a b baseA baseB na nb hBase?)
  | _, _ => return none

/-! ### Private meta symbolic `Nat` affine sums, E-graph `lctx` transport, mod-zero, & bounds -/

@[noinline] private def mkNatSymm (a b h : Expr) : Expr :=
  mkApp4 (mkConst ``Eq.symm [Level.one]) (k0 ``Nat) a b h

private def chainNatEq (a b c : Expr) (h1? h2? : Option Expr) : Option Expr :=
  match h1?, h2? with
  | none, none => none | some h1, none => some h1 | none, some h2 => some h2
  | some h1, some h2 => some (mkNatTrans a b c h1 h2)

@[noinline] private def mkNatAdd (a b : Expr) : Expr :=
  mkApp2 (mkStdNatBinFn ``HAdd.hAdd ``instHAdd ``instAddNat) a b
@[noinline] private def mkNatMul (a b : Expr) : Expr :=
  mkApp2 (mkStdNatBinFn ``HMul.hMul ``instHMul ``instMulNat) a b
@[noinline] private def mkNatDiv (a b : Expr) : Expr :=
  mkApp2 (mkStdNatBinFn ``HDiv.hDiv ``instHDiv ``Nat.instDiv) a b
@[noinline] private def mkNatMod (a b : Expr) : Expr :=
  mkApp2 (mkStdNatBinFn ``HMod.hMod ``instHMod ``Nat.instMod) a b

@[noinline] private def natBinSides? (hCls instCls instNat natFn : Name) (e : Expr) :
    Option (Expr × Expr) :=
  if isAppArity e hCls 6 && e.appFn!.appFn! == mkStdNatBinFn hCls instCls instNat then
    some (e.getArg! 4, e.getArg! 5)
  else if isAppArity e natFn 2 then some (e.getArg! 0, e.getArg! 1)
  else none

private abbrev natAddSides? (e : Expr) :=
  natBinSides? ``HAdd.hAdd ``instHAdd ``instAddNat ``Nat.add e
private abbrev natSubSides? (e : Expr) :=
  natBinSides? ``HSub.hSub ``instHSub ``instSubNat ``Nat.sub e
private abbrev natMulSides? (e : Expr) :=
  natBinSides? ``HMul.hMul ``instHMul ``instMulNat ``Nat.mul e
private abbrev natDivSides? (e : Expr) :=
  natBinSides? ``HDiv.hDiv ``instHDiv ``Nat.instDiv ``Nat.div e
private abbrev natModSides? (e : Expr) :=
  natBinSides? ``HMod.hMod ``instHMod ``Nat.instMod ``Nat.mod e

@[noinline] private def natOrdSides? (cls revCls instNm natFn : Name) (e : Expr) :
    Option (Expr × Expr) :=
  if isAppArity e cls 4 && (e.getArg! 0).isConstOf ``Nat && (e.getArg! 1).isConstOf instNm then
    some (e.getArg! 2, e.getArg! 3)
  else if isAppArity e revCls 4 && (e.getArg! 0).isConstOf ``Nat &&
      (e.getArg! 1).isConstOf instNm then
    some (e.getArg! 3, e.getArg! 2)
  else if isAppArity e natFn 2 then some (e.getArg! 0, e.getArg! 1)
  else none

private abbrev natLeSides? (e : Expr) := natOrdSides? ``LE.le ``GE.ge ``instLENat ``Nat.le e
private abbrev natLtSides? (e : Expr) := natOrdSides? ``LT.lt ``GT.gt ``instLTNat ``Nat.lt e

/-- Peel outer `List.set` wrappers from `List.length α xs`, returning `(List.length α xs₀, pf?)`. -/
@[noinline] private partial def peelListSetLength (u : Level) (α xs : Expr) : Expr × Option Expr :=
  let mkLen (l : Expr) := mkApp2 (mkConst ``List.length [u]) α l
  if isAppArity xs ``List.set 4 then
    let l := xs.getArg! 1
    let h1 := mkApp4 (mkConst ``FC.NatFast.list_length_set [u]) α l (xs.getArg! 2) (xs.getArg! 3)
    let (res, h2?) := peelListSetLength u α l
    (res, chainNatEq (mkLen xs) (mkLen l) res (some h1) h2?)
  else (mkLen xs, none)

/-- Pure recursive mod-zero prover (`a % n = 0`) using closed divisibility lemmas. -/
@[noinline] private partial def proveNatModZeroPure? (a n : Expr) (nn? : Option Nat)
    (fuel : Nat := 6) : Option Expr := do
  guard (fuel > 0)
  if let some na := a.nat? <|> a.rawNatLit? then
    if na == 0 then return mkApp (k0 ``Nat.zero_mod) n
    if let some nn := nn? then
      if na % nn == 0 then return mkNatRefl (mkNatLit 0) else failure
  if nn? == some 1 then return mkApp (k0 ``Nat.mod_one) a
  if let some (x, y) := natMulSides? a then
    if x == n then return mkApp2 (k0 ``Nat.mul_mod_right) n y
    if y == n then return mkApp2 (k0 ``Nat.mul_mod_left) x n
    if let some hx := proveNatModZeroPure? x n nn? (fuel - 1) then
      return mkApp4 (fcNat "mul_mod_zero_left") x y n hx
    if let some hy := proveNatModZeroPure? y n nn? (fuel - 1) then
      return mkApp4 (fcNat "mul_mod_zero_right") x y n hy
  if let some (x, y) := natAddSides? a then
    let hx ← proveNatModZeroPure? x n nn? (fuel - 1)
    let hy ← proveNatModZeroPure? y n nn? (fuel - 1)
    return mkApp5 (fcNat "add_mod_zero") x y n hx hy
  if let some (x, y) := natSubSides? a then
    let hx ← proveNatModZeroPure? x n nn? (fuel - 1)
    let hy ← proveNatModZeroPure? y n nn? (fuel - 1)
    return mkApp5 (fcNat "sub_mod_zero") x y n hx hy
  failure

private structure NatAffine where
  base? : Option Expr
  off   : Nat
  pf?   : Option Expr

private def NatAffine.normExpr (n : NatAffine) : Expr :=
  match n.base? with
  | none => mkNatLit n.off
  | some s => if n.off == 0 then s else mkNatAdd s (mkNatLit n.off)

@[noinline] private def NatAffine.toBasePlusOff (e : Expr) (n : NatAffine) : Expr × Nat × Expr :=
  let ne := n.normExpr
  let z := mkNatLit 0
  match n.base? with
  | none =>
    let c := mkNatLit n.off
    let h0 := mkApp (fcNat "eq_zero_add") c
    (z, n.off, (chainNatEq e ne (mkNatAdd z c) n.pf? (some h0)).getD h0)
  | some s =>
    if n.off == 0 then
      let h0 := mkApp (fcNat "eq_add_zero") s
      (s, 0, (chainNatEq e ne (mkNatAdd s z) n.pf? (some h0)).getD h0)
    else (s, n.off, n.pf?.getD (mkNatRefl ne))

@[noinline] private def foldNatAdd (e f a b : Expr) (na nb : NatAffine) : NatAffine :=
  let a' := na.normExpr
  let b' := nb.normExpr
  let hCongr? := combineBinNatEq f a a' b b' na.pf? nb.pf?
  let mid := mkApp2 f a' b'
  match na.base?, nb.base? with
  | none, none => { base? := none, off := na.off + nb.off, pf? := hCongr? }
  | some x, none =>
    if nb.off == 0 then
      { base? := some x, off := na.off,
        pf? := chainNatEq e mid a' hCongr? (some (mkApp (k0 ``Nat.add_zero) a')) }
    else if na.off == 0 then { base? := some x, off := nb.off, pf? := hCongr? }
    else
      let c := na.off + nb.off
      let cLit := mkNatLit c
      let hF := mkApp5 (fcNat "add_add_const") x
        (mkNatLit na.off) (mkNatLit nb.off) cLit (mkNatRefl cLit)
      { base? := some x, off := c,
        pf? := chainNatEq e mid (mkNatAdd x cLit) hCongr? (some hF) }
  | none, some x =>
    if na.off == 0 then
      { base? := some x, off := nb.off,
        pf? := chainNatEq e mid b' hCongr? (some (mkApp (k0 ``Nat.zero_add) b')) }
    else if nb.off == 0 then
      let hF := mkApp2 (k0 ``Nat.add_comm) (mkNatLit na.off) x
      { base? := some x, off := na.off,
        pf? := chainNatEq e mid (mkNatAdd x (mkNatLit na.off)) hCongr? (some hF) }
    else
      let c := na.off + nb.off
      let cLit := mkNatLit c
      let hF := mkApp5 (fcNat "const_add_add") x
        (mkNatLit na.off) (mkNatLit nb.off) cLit (mkNatRefl cLit)
      { base? := some x, off := c,
        pf? := chainNatEq e mid (mkNatAdd x cLit) hCongr? (some hF) }
  | some x1, some x2 =>
    let totOff := na.off + nb.off
    let sumBase := mkNatAdd x1 x2
    let (pulledE, hPull?) : Expr × Option Expr :=
      match na.off == 0, nb.off == 0 with
      | true, true => (sumBase, none)
      | true, false =>
        (mkNatAdd sumBase (mkNatLit nb.off),
         some (mkApp3 (fcNat "add_right_add") x1 x2 (mkNatLit nb.off)))
      | false, true =>
        (mkNatAdd sumBase (mkNatLit na.off),
         some (mkApp3 (fcNat "add_left_add") x1 (mkNatLit na.off) x2))
      | false, false =>
        let cLit := mkNatLit totOff
        (mkNatAdd sumBase cLit,
         some (mkApp6 (fcNat "add_both_add") x1 x2
           (mkNatLit na.off) (mkNatLit nb.off) cLit (mkNatRefl cLit)))
    let h1? := chainNatEq e mid pulledE hCongr? hPull?
    if (natAddSides? x1).isNone && (natAddSides? x2).isNone && Expr.lt x2 x1 then
      let sortedBase := mkNatAdd x2 x1
      let hComm := mkApp2 (k0 ``Nat.add_comm) x1 x2
      let out : NatAffine := { base? := some sortedBase, off := totOff, pf? := none }
      let hLift :=
        if totOff == 0 then hComm
        else
          let cLit := mkNatLit totOff
          let addFn := mkStdNatBinFn ``HAdd.hAdd ``instHAdd ``instAddNat
          (combineBinNatEq addFn sumBase sortedBase cLit cLit (some hComm) none).get!
      { out with pf? := chainNatEq e pulledE out.normExpr h1? (some hLift) }
    else
      { base? := some sumBase, off := totOff, pf? := h1? }

private def natMulConstAtom? (e : Expr) : Option (Nat × Expr) :=
  match natMulSides? e with
  | some (cE, x) =>
    match cE.nat? <|> cE.rawNatLit? with
    | some c => if c ≥ 2 then some (c, x) else none
    | none => none
  | none => none

@[noinline] private def directWordUpper? (e : Expr) : Option (Nat × Expr) :=
  let mkBvUb (w : Nat) (wE bvE : Expr) : Nat × Expr :=
    let hi := 2 ^ w - 1
    (hi, mkApp4 (fcNat "bv_toNat_le_const") wE (mkNatLit hi) bvE (mkBoolRefl ``Bool.true))
  if isAppArity e ``BitVec.toNat 2 then
    match (e.getArg! 0).nat? <|> (e.getArg! 0).rawNatLit? with
    | some w => if w ≤ 128 then some (mkBvUb w (e.getArg! 0) (e.getArg! 1)) else none
    | none => none
  else if !e.isApp || !e.appFn!.isConst then none
  else
    let fn := e.appFn!.constName!
    let x := e.appArg!
    if fn == ``UInt8.toNat then some (mkBvUb 8 (mkNatLit 8) (mkApp (k0 ``UInt8.toBitVec) x))
    else if fn == ``UInt16.toNat then
      some (mkBvUb 16 (mkNatLit 16) (mkApp (k0 ``UInt16.toBitVec) x))
    else if fn == ``UInt32.toNat then
      some (mkBvUb 32 (mkNatLit 32) (mkApp (k0 ``UInt32.toBitVec) x))
    else if fn == ``UInt64.toNat then
      some (mkBvUb 64 (mkNatLit 64) (mkApp (k0 ``UInt64.toBitVec) x))
    else if fn == ``USize.toNat then
      some (18446744073709551615, mkApp (fcNat "usize_toNat_le64") x)
    else if fn == ``Bool.toNat then some (1, mkApp (fcNat "bool_toNat_le") x)
    else none

private def pickTighterUpper (cur? cand? : Option (Nat × Expr)) : Option (Nat × Expr) :=
  match cur?, cand? with
  | none, c | c, none => c
  | some (h1, p1), some (h2, p2) => if h2 < h1 then some (h2, p2) else some (h1, p1)

private abbrev OffsetMap := Array (Expr × Nat × Nat × Expr)

@[noinline] private partial def OffsetMap.find? (m : OffsetMap) (k : Expr) (i : Nat := 0) :
    Option (Nat × Nat × Expr) :=
  if h : i < m.size then
    let (e, c1, c2, pf) := m[i]
    if e == k then some (c1, c2, pf) else OffsetMap.find? m k (i + 1)
  else none

@[noinline] private partial def OffsetMap.upsertIfTighter (m : OffsetMap) (k : Expr)
    (c1 c2 : Nat) (pf : Expr) (i : Nat := 0) : OffsetMap × Bool :=
  if h : i < m.size then
    let (e, oc1, oc2, _) := m[i]
    if e == k then
      if (c1 : Int) - c2 > (oc1 : Int) - oc2 then (m.set i (k, c1, c2, pf), true)
      else (m, false)
    else OffsetMap.upsertIfTighter m k c1 c2 pf (i + 1)
  else (m.push (k, c1, c2, pf), true)

private structure OffsetEdge where
  src : Expr
  c1  : Nat
  dst : Expr
  c2  : Nat
  pf  : Expr

@[noinline] private def mkWordOffEdge (s : Expr) (hi : Nat) (pfHi : Expr) : OffsetEdge :=
  let z := mkNatLit 0; let hiLit := mkNatLit hi
  let pfOff := mkApp (mkApp8 (fcNat "offset_le_of_le")
      s hiLit s z z hiLit (mkApp (fcNat "eq_add_zero") s) (mkApp (fcNat "eq_zero_add") hiLit)) pfHi
  { src := s, c1 := 0, dst := z, c2 := hi, pf := pfOff }

@[noinline] private def finishOffProof (a b sA sB : Expr) (nc1 nc2 kA kB : Nat)
    (hA hB npf : Expr) (strict : Bool) : Expr :=
  let thm := if strict then "lt_of_offset_le" else "le_of_offset_le"
  mkApp4 (mkApp8 (fcNat thm) a b sA sB (mkNatLit nc1) (mkNatLit nc2) (mkNatLit kA) (mkNatLit kB))
    hA hB npf (mkBoolRefl ``Bool.true)

/-- Unified pure offset-graph and ground-upper-bound (`sB = 0`) solver. -/
@[noinline] private partial def solveOffsetGraphPure (a b sA sB : Expr) (kA kB : Nat) (hA hB : Expr)
    (strict : Bool) (baseEdges monoEdges : Array OffsetEdge) : Option Expr :=
  if baseEdges.isEmpty && monoEdges.isEmpty then none else
  let z := mkNatLit 0; let need := if strict then kA + 1 else kA
  let sA0? := (natMulConstAtom? sA).map (·.2); let sB0? := (natMulConstAtom? sB).map (·.2)
  let sU? := if h : 0 < monoEdges.size then some monoEdges[0].dst else none
  let sU0? := sU?.bind fun su => (natMulConstAtom? su).map (·.2)
  let monoDirect := sU? == some sB
  let canLeaveStart := monoDirect || baseEdges.any fun e =>
    e.src == sA || some e.src == sA0? || some e.src == sU? || some e.src == sU0?
  let canReachEnd := monoDirect || baseEdges.any fun e =>
    e.dst == sB || (e.dst != z && (some e.dst == sB0? ||
      (sB0?.isSome && (natMulConstAtom? e.dst).map (·.2) == sB0?)))
  if !canLeaveStart || !canReachEnd then none
  else
  let pushStride (t : Expr) (acc : Array Nat) : Array Nat :=
    match natMulConstAtom? t with
    | some (m, _) => if m ≤ 2 ^ 32 && !acc.contains m && acc.size < 4 then acc.push m else acc
    | none => acc
  let rec collectStrides (i : Nat) (acc : Array Nat) : Array Nat :=
    if h : i < baseEdges.size then
      let e : OffsetEdge := baseEdges[i]
      collectStrides (i + 1) (pushStride e.src (pushStride e.dst acc))
    else acc
  let strides := collectStrides 0 (pushStride sA (pushStride sB #[]))
  let isScalable (t : Expr) : Bool :=
    t != z && (natMulConstAtom? t).isNone && (natAddSides? t).isNone
  let rec addScaledFor (m : Nat) (mLit : Expr) (j : Nat) (acc : Array OffsetEdge) :
      Array OffsetEdge :=
    if h : j < baseEdges.size then
      let e : OffsetEdge := baseEdges[j]
      let acc :=
        if isScalable e.src then
          let mc1 := m * e.c1
          let mc2 := m * e.c2
          if mc1 ≤ 2 ^ 128 && mc2 ≤ 2 ^ 128 then
            if e.dst == z || isScalable e.dst then
              let dstE := if e.dst == z then z else mkNatMul mLit e.dst
              let pfS := mkApp2 (mkApp8 (fcNat "scale_offset_le")
                  mLit e.src e.dst (mkNatLit e.c1) (mkNatLit e.c2) (mkNatLit mc1) (mkNatLit mc2)
                  (mkNatRefl (mkNatLit mc1)))
                (mkNatRefl (mkNatLit mc2)) e.pf
              acc.push { src := mkNatMul mLit e.src, c1 := mc1, dst := dstE, c2 := mc2, pf := pfS }
            else match natMulConstAtom? e.dst with
              | some (m2, y) =>
                let m12 := m * m2
                if isScalable y && m12 ≤ 2 ^ 32 then
                  let m2Lit := mkNatLit m2
                  let m12Lit := mkNatLit m12
                  let pfS := mkApp5 (mkApp8 (fcNat "scale_mul_offset_le")
                      mLit m2Lit m12Lit e.src y (mkNatLit e.c1) (mkNatLit e.c2) (mkNatLit mc1))
                    (mkNatLit mc2) (mkNatRefl m12Lit) (mkNatRefl (mkNatLit mc1))
                    (mkNatRefl (mkNatLit mc2)) e.pf
                  acc.push { src := mkNatMul mLit e.src, c1 := mc1,
                             dst := mkNatMul m12Lit y, c2 := mc2, pf := pfS }
                else acc
              | none => acc
          else acc
        else acc
      addScaledFor m mLit (j + 1) acc
    else acc
  let rec addAllScaled (si : Nat) (acc : Array OffsetEdge) : Array OffsetEdge :=
    if h : si < strides.size then
      let m := strides[si]
      addAllScaled (si + 1) (addScaledFor m (mkNatLit m) 0 acc)
    else acc
  let edges := addAllScaled 0 (baseEdges ++ monoEdges)
  if edges.isEmpty then none
  else
    let rec relaxPass (i : Nat) (dist : OffsetMap) (changed : Bool) :
        Option Expr ⊕ (OffsetMap × Bool) :=
      if h : i < edges.size then
        let e : OffsetEdge := edges[i]
        match dist.find? e.src with
        | none => relaxPass (i + 1) dist changed
        | some (uc1, uc2, upf) =>
          let nc1 := uc1 + e.c1
          let nc2 := uc2 + e.c2
          if nc1 ≤ 2 ^ 128 && nc2 ≤ 2 ^ 128 then
            let npf :=
              if e.src == sA && uc1 == 0 && uc2 == 0 then e.pf
              else mkApp5 (mkApp8 (fcNat "chain_offset_le")
                  sA e.src e.dst (mkNatLit uc1) (mkNatLit uc2)
                  (mkNatLit e.c1) (mkNatLit e.c2) (mkNatLit nc1))
                (mkNatLit nc2) (mkNatRefl (mkNatLit nc1)) (mkNatRefl (mkNatLit nc2)) upf e.pf
            let (dist', upd) := dist.upsertIfTighter e.dst nc1 nc2 npf
            if upd then
              if e.dst == sB && need + nc2 ≤ nc1 + kB then
                .inl (some (finishOffProof a b sA sB nc1 nc2 kA kB hA hB npf strict))
              else relaxPass (i + 1) dist' true
            else relaxPass (i + 1) dist changed
          else relaxPass (i + 1) dist changed
      else .inr (dist, changed)
    let rec runRelax (rounds : Nat) (dist : OffsetMap) : Option Expr :=
      if rounds == 0 then none
      else match relaxPass 0 dist false with
        | .inl done => done
        | .inr (dist', true) => runRelax (rounds - 1) dist'
        | .inr (_, false) => none
    runRelax 4 #[(sA, 0, 0, mkApp (k0 ``Nat.le_refl) (mkNatAdd sA z))]

/-! ### Thin `GoalM` E-graph adapter (minimal monadic footprint) -/

@[inline] private def mayContainNatIneq (ty : Expr) : Bool :=
  match ty.getAppFn with
  | .const nm _ =>
    nm == ``LT.lt || nm == ``LE.le || nm == ``And || nm == ``Not ||
    nm == ``GT.gt || nm == ``GE.ge || nm == ``Nat.lt || nm == ``Nat.le
  | _ => false

@[noinline] private def collectCleanLCtxHyps : Meta.Grind.GoalM (Array (Expr × Expr)) := do
  return (← getLCtx).decls.foldl (init := #[]) fun out decl? =>
    match decl? with
    | some decl =>
      if !decl.isImplementationDetail then
        let ty := decl.type.consumeMData
        if mayContainNatIneq ty && !ty.hasExprMVar then out.push (ty, decl.toExpr) else out
      else out
    | none => out

private def unfoldLetFVar? (e : Expr) : MetaM (Option Expr) := do
  let .fvar fid := e.consumeMData | return none
  let some valRaw ← fid.getValue? | return none
  let val := valRaw.consumeMData
  if val.isLambda then return none
  if val.approxDepth > 32 && !isAppArity val ``GetElem.getElem 8 &&
      !(isAppArity val ``BitVec.toNat 2 &&
        isAppArity (val.getArg! 1).consumeMData ``GetElem.getElem 8) then return none
  return some val

private def bvLitVal? (ws : Nat) (c : Expr) : Option Nat :=
  let ok? (e : Expr) := match e.nat? <|> e.rawNatLit? with
    | some n => if n < 2 ^ ws then some n else none | none => none
  if isAppArity c ``OfNat.ofNat 3 && bitVecWidth? (c.getArg! 0) == some ws &&
      (c.getArg! 2).isAppOf ``BitVec.instOfNat then ok? (c.getArg! 1)
  else if isAppArity c ``BitVec.ofNat 2 &&
      ((c.getArg! 0).nat? <|> (c.getArg! 0).rawNatLit?) == some ws then ok? (c.getArg! 1)
  else none

@[noinline] private def stepBVToNatPure? (w : Nat) (wE arg : Expr) : Option (Expr × Expr) :=
  let bt := mkBoolRefl ``Bool.true
  if isAppArity arg ``BitVec.setWidth 3 || isAppArity arg ``BitVec.zeroExtend 3 then
    match (arg.getArg! 0).nat? <|> (arg.getArg! 0).rawNatLit?,
          (arg.getArg! 1).nat? <|> (arg.getArg! 1).rawNatLit? with
    | some v, some w' =>
      if w' == w && v ≤ w then
        let vE := arg.getArg! 0; let x := arg.getArg! 2
        some (mkApp2 (k0 ``BitVec.toNat) vE x, mkApp4 (fcNat "bv_setWidth_toNat_le") vE wE x bt)
      else none
    | _, _ => none
  else if isAppArity arg ``HShiftRight.hShiftRight 6 &&
      bitVecWidth? (arg.getArg! 0) == some w && arg.getArg! 2 == arg.getArg! 0 then
    let sTy := arg.getArg! 1; let inst := arg.getArg! 3
    let x := arg.getArg! 4; let sArg := arg.getArg! 5
    if sTy.isConstOf ``Nat && inst == mkApp (k0 ``BitVec.instHShiftRightNat) (mkNatLit w) then
      match sArg.nat? <|> sArg.rawNatLit? with
      | some s => if s ≤ 64 then
          let sLit := mkNatLit s; let dLit := mkNatLit (2 ^ s)
          some (mkNatDiv (mkApp2 (k0 ``BitVec.toNat) wE x) dLit,
            mkApp5 (fcNat "bv_ushr_nat_toNat") wE x sLit dLit (mkNatRefl dLit))
        else none
      | none => none
    else match bitVecWidth? sTy with
      | some ws =>
        if inst == mkApp2 (k0 ``BitVec.instHShiftRight) (mkNatLit w) (mkNatLit ws) then
          match bvLitVal? ws sArg with
          | some s => if s ≤ 64 then
              let sLit := mkNatLit s; let dLit := mkNatLit (2 ^ s)
              some (mkNatDiv (mkApp2 (k0 ``BitVec.toNat) wE x) dLit,
                mkApp7 (fcNat "bv_ushr_bv_toNat") wE (mkNatLit ws) x sLit dLit bt (mkNatRefl dLit))
            else none
          | none => none
        else none
      | none => none
  else if isAppArity arg ``HAnd.hAnd 6 &&
      bitVecWidth? (arg.getArg! 0) == some w && arg.getArg! 1 == arg.getArg! 0 &&
      arg.getArg! 2 == arg.getArg! 0 &&
      arg.getArg! 3 == mkApp2 (mkConst ``instHAndOfAndOp [Level.zero]) (mkBVTy w)
        (mkApp (k0 ``BitVec.instAndOp) (mkNatLit w)) then
    let x := arg.getArg! 4
    match bvLitVal? w (arg.getArg! 5) with
    | some m =>
      let p := m + 1; let k := p.log2
      if m > 0 && k ≤ w && 2 ^ k == p then
        let pLit := mkNatLit p
        some (mkNatMod (mkApp2 (k0 ``BitVec.toNat) wE x) pLit,
          mkApp8 (fcNat "bv_and_mask_toNat") wE (mkNatLit m) (mkNatLit k) pLit x
            bt (mkNatRefl pLit) (mkNatRefl pLit))
      else none
    | none => none
  else none

private structure ElemEntry where
  prefix5 : Expr
  isList  : Bool
  xs      : Expr
  iOrig   : Expr
  iNorm   : NatAffine
  hBound  : Expr
  fullE   : Expr

private partial def findElemExact? (tab : Array ElemEntry) (p5 xs idx : Expr) (i : Nat := 0) :
    Option ElemEntry :=
  if h : i < tab.size then
    let d : ElemEntry := tab[i]
    if d.prefix5 == p5 && d.xs == xs && d.iOrig == idx then some d
    else findElemExact? tab p5 xs idx (i + 1)
  else none

private partial def findElemByNorm? (tab : Array ElemEntry) (p5 xs : Expr) (ni : NatAffine)
    (i : Nat := 0) : Option ElemEntry :=
  if h : i < tab.size then
    let d : ElemEntry := tab[i]
    if d.isList && d.prefix5 == p5 && d.xs == xs &&
        d.iNorm.base? == ni.base? && d.iNorm.off == ni.off then some d
    else findElemByNorm? tab p5 xs ni (i + 1)
  else none

@[noinline] private def unaryToNatInfo? (e : Expr) : Option (Level × Expr × Expr × Expr × Bool) :=
  if isAppArity e ``BitVec.toNat 2 then
    match (e.getArg! 0).nat? <|> (e.getArg! 0).rawNatLit? with
    | some w => if w ≤ 128 then some (Level.one, mkBVTy w, e.appFn!, e.appArg!, false) else none
    | none => none
  else if isAppArity e ``List.length 2 then
    let lvl := e.getAppFn.constLevels![0]!
    some (lvl.succ, mkApp (mkConst ``List [lvl]) (e.getArg! 0), e.appFn!, e.appArg!, true)
  else if !e.isApp || !e.appFn!.isConst then none
  else
    let fn := e.appFn!.constName!
    let ty? : Option Expr :=
      if fn == ``UInt8.toNat then some (k0 ``UInt8)
      else if fn == ``UInt16.toNat then some (k0 ``UInt16)
      else if fn == ``UInt32.toNat then some (k0 ``UInt32)
      else if fn == ``UInt64.toNat then some (k0 ``UInt64)
      else if fn == ``USize.toNat then some (k0 ``USize) else none
    ty?.map (Level.one, ·, e.appFn!, e.appArg!, false)

/-- Best word upper bound across `s` and its E-graph equivalence class. -/
@[noinline] private partial def bestEqcWordUpper? (s : Expr) :
    Meta.Grind.GoalM (Option (Nat × Expr)) := do
  let best0? := directWordUpper? s
  let some ks ← findKey? s false | return best0?
  let nodes ← collectEqcNodes ks 10
  let rec go (i : Nat) (cur? : Option (Nat × Expr)) : Meta.Grind.GoalM (Option (Nat × Expr)) := do
    if i < nodes.size then
      let cand := nodes[i]!
      if cand != s then
        if let some (hiC, pfC) := directWordUpper? cand then
          let pfS := mkApp5 (fcNat "le_of_eq_le") cand s (mkNatLit hiC)
            (← Meta.Grind.mkEqProof cand ks) pfC
          return ← go (i + 1) (pickTighterUpper cur? (some (hiC, pfS)))
      go (i + 1) cur?
    else return cur?
  go 0 best0?

@[noinline] private def stepUnaryEqcGoal? (orig curE : Expr) (hCur? : Option Expr)
    (uLvl : Level) (uTy f uRaw u : Expr) (isLen : Bool) (useCanon : Bool := true) :
    Meta.Grind.GoalM (Option (Bool × Expr × Option Expr)) := do
  let some ku ← findKey? u useCanon | return none
  let nodes ← collectEqcNodes ku 10
  if nodes.size ≤ 1 && u == uRaw && !(isLen && isAppArity ku ``List.set 4) then return none
  let mkCongr (src dst hU : Expr) : Expr :=
    mkApp6 (mkConst ``congrArg [uLvl, Level.one]) uTy (k0 ``Nat) src dst f hU
  let rec findApplied (i : Nat) : Meta.Grind.GoalM (Option (Expr × Option Expr)) := do
    if i < nodes.size then
      let cand := nodes[i]!
      if cand != uRaw then
        if (← findKey? (mkApp f cand) false).isSome then return some (cand, none)
      if isLen && isAppArity cand ``List.set 4 then
        let (peeled, hP?) := peelListSetLength curE.getAppFn.constLevels![0]! (curE.getArg! 0) cand
        if (← findKey? peeled false).isSome then return some (cand, hP?)
      findApplied (i + 1)
    else return none
  if let some (cand, hPeel?) := ← findApplied 0 then
    let fCand := mkApp f cand
    let hStep? ← if cand == ku then pure none
      else pure (some (mkCongr u cand (← Meta.Grind.mkEqProof ku cand)))
    let h1? := chainNatEq orig curE fCand hCur? hStep?
    return some <| match hPeel? with
      | none => (false, fCand, h1?)
      | some hP =>
        let (peeled, _) := peelListSetLength curE.getAppFn.constLevels![0]! (curE.getArg! 0) cand
        (false, peeled, chainNatEq orig fCand peeled h1? (some hP))
  let ru ← Meta.Grind.getRoot ku
  if ru != ku && (← inferType ru) == uTy then
    let fRu := mkApp f ru
    return some (true, fRu,
      chainNatEq orig curE fRu hCur? (some (mkCongr u ru (← Meta.Grind.mkEqProof ku ru))))
  return none

@[inline] private def isOtherGroundNatBinHead (e : Expr) : Bool :=
  match e.getAppFn with
  | .const nm _ =>
    nm == ``HDiv.hDiv || nm == ``HMod.hMod || nm == ``HPow.hPow ||
    nm == ``Min.min || nm == ``Max.max ||
    nm == ``Nat.div || nm == ``Nat.mod || nm == ``Nat.pow
  | _ => false

@[noinline] private def finishNatBinStepPure? (op : UInt8) (e a b : Expr) (na nb : NatAffine) :
    Option (NatAffine ⊕ (Expr × Option Expr)) :=
  let f := e.appFn!.appFn!
  if na.base?.isNone && nb.base?.isNone then
    let v := if op == 0 then na.off * nb.off
      else if op == 1 then na.off - nb.off
      else if op == 2 then na.off / nb.off
      else na.off % nb.off
    some (.inl { base? := none, off := v,
                 pf? := combineBinNat f a b na.off nb.off na.pf? nb.pf? })
  else if op == 0 then
    if na.base?.isNone && na.off ≥ 2 then
      let cLit := mkNatLit na.off
      let b' := nb.normExpr
      let hc? := na.pf? <|> (if a == cLit then none else some (mkNatRefl cLit))
      some (.inr (mkNatMul cLit b', combineBinNatEq f a cLit b b' hc? nb.pf?))
    else if nb.base?.isNone && nb.off ≥ 2 then
      let cLit := mkNatLit nb.off
      let a' := na.normExpr
      let hc? := nb.pf? <|> (if b == cLit then none else some (mkNatRefl cLit))
      let h1? := combineBinNatEq f a a' b cLit na.pf? hc?
      let hComm := mkApp2 (k0 ``Nat.mul_comm) a' cLit
      some (.inr (mkNatMul cLit a',
        chainNatEq e (mkApp2 f a' cLit) (mkNatMul cLit a') h1? (some hComm)))
    else none
  else if op == 1 then
    (combineBinNatEq f a na.normExpr b nb.normExpr na.pf? nb.pf?).map fun hC =>
      .inr (mkApp2 f na.normExpr nb.normExpr, some hC)
  else if nb.base?.isNone && nb.off ≥ 2 then
    let mLit := mkNatLit nb.off
    let a' := na.normExpr
    let hm? := nb.pf? <|> (if b == mLit then none else some (mkNatRefl mLit))
    let hC? := combineBinNatEq f a a' b mLit na.pf? hm?
    let out := if op == 2 then mkNatDiv a' mLit else mkNatMod a' mLit
    let hOut? := match hC? with
      | some hC => some hC
      | none => if e == out then none else some (mkNatRefl out)
    some (.inr (out, hOut?))
  else none

@[noinline] private def isFastListLenInner (xs : Expr) : Bool :=
  isAppArity xs ``List.nil 1 || isAppArity xs ``List.cons 3 ||
    isAppArity xs ``HAppend.hAppend 6 || isAppArity xs ``List.take 3 ||
    isAppArity xs ``List.drop 3 || isAppArity xs `Int.toBytes 2 ||
    isAppArity xs `Nat.toBytes 2

@[noinline] private def classifyNatBinOp? (e : Expr) : Option (UInt8 × Expr × Expr) :=
  if let some (a, b) := natMulSides? e then some (0, a, b)
  else if let some (a, b) := natSubSides? e then some (1, a, b)
  else if let some (a, b) := natDivSides? e then some (2, a, b)
  else if let some (a, b) := natModSides? e then some (3, a, b)
  else none

/-- Normalize a `Nat` expression into `NatAffine` using read-only E-graph roots, local `let`
unfolding, and proof-irrelevant / E-graph-indexed `GetElem.getElem` canonicalization. -/
private partial def normNatAffGoal (elemRef : IO.Ref (Array ElemEntry)) (e0 : Expr)
    (fuel : Nat := 5) (useCanon : Bool := true) : Meta.Grind.GoalM NatAffine := do
  let e := e0.consumeMData
  if let some n := e.nat? <|> e.rawNatLit? then return { base? := none, off := n, pf? := none }
  if fuel > 0 then
    if let some val ← unfoldLetFVar? e then return ← normNatAffGoal elemRef val (fuel - 1) useCanon
    if isAppArity e ``Nat.succ 1 then
      return ← normNatAffGoal elemRef (mkNatAdd e.appArg! (mkNatLit 1)) (fuel - 1) useCanon
    if isAppArity e ``BitVec.toNat 2 then
      if let some w := (e.getArg! 0).nat? <|> (e.getArg! 0).rawNatLit? then
        if w ≤ 128 then
          let argRaw := (e.getArg! 1).consumeMData
          let arg := (← unfoldLetFVar? argRaw).getD argRaw
          if let some (rhs, hStep) := stepBVToNatPure? w (e.getArg! 0) arg then
            let nr ← normNatAffGoal elemRef rhs (fuel - 1) useCanon
            return { nr with pf? := chainNatEq e rhs nr.normExpr (some hStep) nr.pf? }
  if let some (a, b) := natAddSides? e then
    let na ← normNatAffGoal elemRef a fuel useCanon; let nb ← normNatAffGoal elemRef b fuel useCanon
    let res := foldNatAdd e e.appFn!.appFn! a b na nb
    if let some s := res.base? then
      if !(isEmptyEGoal (← get)) then
        if res.off == 0 && fuel > 0 then
          if s != e then
            if let some k ← findKey? e useCanon then
              if (← Meta.Grind.getRoot k) != k then return ← canonLeaf e e none (fuel - 1)
          return ← canonLeaf e s res.pf? (fuel - 1)
        if let some k ← findKey? e useCanon then
          if let some (n, pf) ← egraphNatKeyGoal? k then
            return { base? := none, off := n, pf? := some pf }
    return res
  if isAppArity e ``List.length 2 then
    let xs := e.getArg! 1
    if fuel > 0 && isAppArity xs ``List.set 4 then
      let (rhs, hStep?) := peelListSetLength e.getAppFn.constLevels![0]! (e.getArg! 0) xs
      let nr ← normNatAffGoal elemRef rhs (fuel - 1) useCanon
      return { nr with pf? := chainNatEq e rhs nr.normExpr hStep? nr.pf? }
    if isFastListLenInner xs then
      if let some (n, hn?) ← evalNatGoal? e then return { base? := none, off := n, pf? := hn? }
    else if let some (n, hn?) := evalFixedOrReflLenPure? (← getEnv) xs then
      return { base? := none, off := n, pf? := hn? }
  else if fuel > 0 then
    if let some (op, a, b) := classifyNatBinOp? e then
      let na ← normNatAffGoal elemRef a (fuel - 1) useCanon
      let nb ← normNatAffGoal elemRef b (fuel - 1) useCanon
      match finishNatBinStepPure? op e a b na nb with
      | some (.inl done) => return done
      | some (.inr (out, hOut?)) => return ← canonLeaf e out hOut? (fuel - 1)
      | none => pure ()
    else if isOtherGroundNatBinHead e then
      if let some (n, hn?) ← evalNatGoal? e then return { base? := none, off := n, pf? := hn? }
  else if isOtherGroundNatBinHead e then
    if let some (n, hn?) ← evalNatGoal? e then return { base? := none, off := n, pf? := hn? }
  canonLeaf e e none fuel
where
  canonLeaf (orig cur : Expr) (hToCur? : Option Expr) (remFuel : Nat) :
      Meta.Grind.GoalM NatAffine := do
    if let some k ← findKey? cur useCanon then
      if let some (n, hLit) ← egraphNatKeyGoal? k then
        return { base? := none, off := n,
                 pf? := chainNatEq orig cur (mkNatLit n) hToCur? (some hLit) }
      let root ← Meta.Grind.getRoot k
      if root == k then return { base? := some k, off := 0, pf? := hToCur? }
      if (← inferType root).isConstOf ``Nat then
        let hTot? := chainNatEq orig cur root hToCur? (some (← Meta.Grind.mkEqProof k root))
        if remFuel > 0 && root != cur && root != orig then
          let nr ← normNatAffGoal elemRef root (remFuel - 1) useCanon
          return { nr with pf? := chainNatEq orig root nr.normExpr hTot? nr.pf? }
        return { base? := some root, off := 0, pf? := hTot? }
      return { base? := some k, off := 0, pf? := hToCur? }
    if let some (uLvl, uTy, f, uRaw0, isLen) := unaryToNatInfo? cur then
      let uRaw := uRaw0.consumeMData; let u0 := (← unfoldLetFVar? uRaw).getD uRaw
      let cur0 := if u0 == uRaw then cur else mkApp f u0
      let (u, curE, hCur?) ←
        if remFuel > 0 && isAppArity u0 ``GetElem.getElem 8 then
          dedupGetElem orig cur0 hToCur? uLvl uTy f u0 (remFuel - 1)
        else pure (u0, cur0, hToCur?)
      if let some (done, outE, hOut?) ←
          stepUnaryEqcGoal? orig curE hCur? uLvl uTy f uRaw u isLen useCanon then
        if !done && remFuel > 0 && outE != orig then
          let nr ← normNatAffGoal elemRef outE (remFuel - 1) useCanon
          return { nr with pf? := chainNatEq orig outE nr.normExpr hOut? nr.pf? }
        return { base? := some outE, off := 0, pf? := hOut? }
      return { base? := some curE, off := 0, pf? := hCur? }
    return { base? := some cur, off := 0, pf? := hToCur? }
  @[noinline] dedupGetElem (orig cur0 : Expr) (hToCur? : Option Expr)
      (uLvl : Level) (uTy f u0 : Expr) (subFuel : Nat) :
      Meta.Grind.GoalM (Expr × Expr × Option Expr) := do
    let p5 := u0.appFn!.appFn!.appFn!
    let xsRaw := (u0.getArg! 5).consumeMData; let xs := (← unfoldLetFVar? xsRaw).getD xsRaw
    let idx := (u0.getArg! 6).consumeMData; let hb := u0.getArg! 7
    if let some ent := findElemExact? (← elemRef.get) p5 xs idx then
      return (ent.fullE, mkApp f ent.fullE, hToCur?)
    let coll := u0.getArg! 0; let elemTy := u0.getArg! 2
    let isList := isAppArity coll ``List 1 &&
      u0.getArg! 4 == mkApp (mkConst ``List.instGetElemNatLtLength
        [coll.getAppFn.constLevels![0]!]) elemTy
    if isList then
      let lLvl := coll.getAppFn.constLevels![0]!
      let ni ← normNatAffGoal elemRef idx subFuel useCanon
      if let some ent := findElemByNorm? (← elemRef.get) p5 xs ni then
        let midI := ni.normExpr
        let hIdx := (chainNatEq idx midI ent.iOrig ni.pf?
          (ent.iNorm.pf?.map (mkNatSymm ent.iOrig midI ·))).getD (mkNatRefl idx)
        let hEl := mkApp7 (mkConst ``FC.NatFast.list_getElem_idx_eq [lLvl])
          elemTy xs idx ent.iOrig hb ent.hBound hIdx
        let nextE := mkApp f ent.fullE
        let hCongr := mkApp6 (mkConst ``congrArg [uLvl, Level.one])
          uTy (k0 ``Nat) u0 ent.fullE f hEl
        return (ent.fullE, nextE, chainNatEq orig cur0 nextE hToCur? (some hCongr))
      elemRef.modify (·.push {
        prefix5 := p5, isList := true, xs, iOrig := idx, iNorm := ni, hBound := hb, fullE := u0 })
      return (u0, cur0, hToCur?)
    elemRef.modify (·.push {
      prefix5 := p5, isList := false,
      xs, iOrig := idx, iNorm := { base? := none, off := 0, pf? := none },
      hBound := hb, fullE := u0 })
    return (u0, cur0, hToCur?)

@[noinline] private def proveNatModZeroGoal? (a n : Expr) : Meta.Grind.GoalM (Option Expr) := do
  let nn? := (← evalNatGoal? n).map (·.1) <|> n.nat? <|> n.rawNatLit?
  if let some pf := proveNatModZeroPure? a n nn? then return some pf
  let z := mkNatLit 0
  if let some (na, ha?) ← evalNatGoal? a then
    if na == 0 then
      let h0 := mkApp (k0 ``Nat.zero_mod) n
      return some <| match ha? with
        | none => h0
        | some ha =>
          mkApp7 (fcNat "mod_zero_of_eq") z a n n (mkNatSymm a z ha) (mkNatRefl n) h0
  let some ka ← findKey? a | return none
  for cand in (← collectEqcNodes ka 8) do
    if cand != a then
      if let some hC := proveNatModZeroPure? cand n nn? 4 then
        return some <| mkApp7 (fcNat "mod_zero_of_eq") cand a n n
          (← Meta.Grind.mkEqProof cand ka) (mkNatRefl n) hC
  return none

private abbrev LCtxIneq := Expr × Expr × Expr × Bool

@[noinline] private partial def collectLCtxIneqs : Meta.Grind.GoalM (Array LCtxIneq) := do
  let rec visit (ty pf : Expr) (fuel : Nat) (acc : Array LCtxIneq) : Array LCtxIneq :=
    if fuel == 0 then acc else
    let ty := ty.consumeMData
    if isAppArity ty ``And 2 then
      let p1 := ty.getArg! 0; let p2 := ty.getArg! 1
      visit p2 (mkApp3 (k0 ``And.right) p1 p2 pf) (fuel - 1)
        (visit p1 (mkApp3 (k0 ``And.left) p1 p2 pf) (fuel - 1) acc)
    else if let some (a, b) := natLtSides? ty then acc.push (a, b, pf, true)
    else if let some (a, b) := natLeSides? ty then acc.push (a, b, pf, false)
    else if isAppArity ty ``Not 1 then
      let inner := (ty.getArg! 0).consumeMData
      if let some (b, a) := natLeSides? inner then
        acc.push (a, b, mkApp3 (fcNat "lt_of_not_le") a b pf, true)
      else if let some (b, a) := natLtSides? inner then
        acc.push (a, b, mkApp3 (fcNat "le_of_not_lt") a b pf, false)
      else acc
    else acc
  return (← collectCleanLCtxHyps).foldl (init := #[]) fun acc (ty, pf) => visit ty pf 8 acc

@[noinline] private def sameNatFast? (x y : Expr) : Meta.Grind.GoalM Bool := do
  if x == y then return true
  if isAppArity x ``List.length 2 && isAppArity y ``List.length 2 then
    if x.appArg! == y.appArg! then return true
  if x.isFVar || y.isFVar ||
      (isAppArity x ``BitVec.toNat 2 && (y.nat?.isSome || y.rawNatLit?.isSome)) ||
      (isAppArity y ``BitVec.toNat 2 && (x.nat?.isSome || x.rawNatLit?.isSome)) ||
      (x.getAppFn == y.getAppFn && (x.hasFVar || y.hasFVar)) then
    return ← withReducible (isDefEq x y)
  return false

@[noinline] private def tryDirectLCtxIneq? (ineqs : Array LCtxIneq) (a b : Expr) (strict : Bool) :
    Meta.Grind.GoalM (Option Expr) := do
  let liftPf (a' b' pf : Expr) (isStrict : Bool) : Expr :=
    if isStrict && !strict then mkApp3 (k0 ``Nat.le_of_lt) a' b' pf else pf
  for (a', b', pf, isStrict) in ineqs do
    if isStrict || !strict then
      if (← sameNatFast? b' b) && (← sameNatFast? a' a) then
        return some (liftPf a' b' pf isStrict)
  if isEmptyEGoal (← get) then return none
  let rel := if strict then mkApp2 (mkConst ``LT.lt [Level.zero]) (k0 ``Nat) (k0 ``instLTNat)
             else mkApp2 (mkConst ``LE.le [Level.zero]) (k0 ``Nat) (k0 ``instLENat)
  let natTy := k0 ``Nat; let propTy := mkSort Level.zero
  let ka? ← findKey? a; let kb? ← findKey? b
  for (a', b', pf, isStrict) in ineqs do
    if isStrict || !strict then
      if let some ka := ka? then
        if ← sameNatFast? b' b then
          if let some ka' ← findKey? a' false then
            if ← Meta.Grind.isEqv ka' ka then
              let hA ← Meta.Grind.mkEqProof ka' ka
              let hf := mkApp6 (mkConst ``congrArg [Level.one, Level.one])
                natTy (mkForall `_ .default natTy propTy) a' a rel hA
              let hEq := mkApp6 (mkConst ``congrFun [Level.one, Level.one])
                natTy (Expr.lam `_ natTy propTy .default) (mkApp rel a') (mkApp rel a) hf b
              return some (mkApp4 (mkConst ``Eq.mp [Level.zero])
                (mkApp2 rel a' b) (mkApp2 rel a b) hEq (liftPf a' b' pf isStrict))
      if let some kb := kb? then
        if ← sameNatFast? a' a then
          if let some kb' ← findKey? b' false then
            if ← Meta.Grind.isEqv kb' kb then
              let hB ← Meta.Grind.mkEqProof kb' kb
              let hEq := mkApp6 (mkConst ``congrArg [Level.one, Level.one])
                natTy propTy b' b (mkApp rel a) hB
              return some (mkApp4 (mkConst ``Eq.mp [Level.zero])
                (mkApp2 rel a b') (mkApp2 rel a b) hEq (liftPf a' b' pf isStrict))
  return none

@[noinline] private partial def harvestOffsetEdges (elemRef : IO.Ref (Array ElemEntry))
    (ineqs : Array LCtxIneq) : Meta.Grind.GoalM (Array OffsetEdge) := do
  let z := mkNatLit 0
  let seedWord (s : Expr) (acc : Array OffsetEdge) (seen : Array Expr) :
      Meta.Grind.GoalM (Array OffsetEdge × Array Expr) := do
    if s == z || seen.contains s then return (acc, seen)
    let seen := seen.push s
    let some (hi, pfHi) ← bestEqcWordUpper? s | return (acc, seen)
    return (acc.push (mkWordOffEdge s hi pfHi), seen)
  let mut acc : Array OffsetEdge := #[]; let mut seen : Array Expr := #[]
  for (a, b, h, strict) in ineqs do
    let na ← normNatAffGoal elemRef a 5 false; let nb ← normNatAffGoal elemRef b 5 false
    let (s1, c1, h1) := na.toBasePlusOff a; let (s2, c2, h2) := nb.toBasePlusOff b
    if s1 == s2 && (!strict && c1 ≤ c2) then continue
    let edge : OffsetEdge := if strict then
        let c1' := c1 + 1
        { src := s1, c1 := c1', dst := s2, c2,
          pf := mkApp3 (mkApp8 (fcNat "offset_le_of_lt")
              a b s1 s2 (mkNatLit c1) (mkNatLit c1') (mkNatLit c2) h1)
            h2 (mkNatRefl (mkNatLit c1')) h }
      else
        { src := s1, c1, dst := s2, c2,
          pf := mkApp (mkApp8 (fcNat "offset_le_of_le")
              a b s1 s2 (mkNatLit c1) (mkNatLit c2) h1 h2) h }
    (acc, seen) ← seedWord s1 (acc.push edge) seen
    (acc, seen) ← seedWord s2 acc seen
  return acc

@[noinline] private def directBaseUpper? (s : Expr) : Meta.Grind.GoalM (Option (Nat × Expr)) := do
  if let some r ← bestEqcWordUpper? s then return some r
  if let some (u, v) := natAddSides? s then
    if let some (hu, pfu) ← bestEqcWordUpper? u then
      if let some (hv, pfv) ← bestEqcWordUpper? v then
        if hu + hv ≤ 2 ^ 128 then
          return some (hu + hv, mkApp8 (fcNat "add_le_const") u v (mkNatLit hu) (mkNatLit hv)
            (mkNatLit (hu + hv)) pfu pfv (mkBoolRefl ``Bool.true))
  return none

private abbrev SymEdges := Array OffsetEdge × Array ElemEntry
private structure SymGoalKey where
  mvarId : MVarId
  nextIdx : Nat
  numFacts : Nat
  lctxNumIndices : Nat
  lastFVarId : Option FVarId
  deriving BEq, Nonempty
private structure SymGoalCache where
  key : SymGoalKey
  edges? : Option SymEdges
  queries : Array (Expr × Option (Bool × Expr))
  deriving Nonempty

private initialize symGoalCacheRef : IO.Ref (Array SymGoalCache) ← IO.mkRef #[]

@[inline] private def lastLCtxFVarId? (lctx : LocalContext) : Option FVarId :=
  let rec go : Nat → Option FVarId
    | 0 => none
    | n + 1 => match lctx.decls[n]! with | some d => some d.fvarId | none => go n
  go lctx.decls.size

private def findSymCache? (arr : Array SymGoalCache) (m : MVarId) : Option (Fin arr.size) :=
  let rec go : Nat → Option (Fin arr.size)
    | 0 => none
    | n + 1 => if h : n < arr.size then
        if arr[n].key.mvarId == m then some ⟨n, h⟩ else go n else go n
  go arr.size

@[noinline] private partial def findSymQuery? (qs : Array (Expr × Option (Bool × Expr)))
    (prop : Expr) (i : Nat := 0) : Option (Option (Bool × Expr)) :=
  if h : i < qs.size then
    let (p, r) := qs[i]; if p == prop then some r else findSymQuery? qs prop (i + 1)
  else none

@[noinline] private def syncSymGoalCache : Meta.Grind.GoalM SymGoalCache := do
  let g ← get; let lctx ← getLCtx
  let key : SymGoalKey := {
    mvarId := g.mvarId, nextIdx := g.nextIdx, numFacts := g.facts.size,
    lctxNumIndices := lctx.numIndices, lastFVarId := lastLCtxFVarId? lctx }
  let arr ← symGoalCacheRef.get
  if let some idx := findSymCache? arr key.mvarId then
    if arr[idx].key == key then return arr[idx]
  symGoalCacheRef.modifyGet fun cur =>
    let fresh : SymGoalCache := { key, edges? := none, queries := #[] }
    match findSymCache? cur key.mvarId with
    | some idx =>
      let e := cur[idx]; if e.key == key then (e, cur) else (fresh, cur.set idx fresh)
    | none =>
      (fresh, (if cur.size < 32 then cur else cur.extract 1 cur.size).push fresh)

@[noinline] private def commitSymGoalCache (key : SymGoalKey) (newEdges? : Option SymEdges)
    (newQuery? : Option (Expr × Option (Bool × Expr))) : IO Unit :=
  symGoalCacheRef.modify fun cur =>
    if let some idx := findSymCache? cur key.mvarId then
      let e := cur[idx]
      if e.key != key then cur else
        let edges? := newEdges? <|> e.edges?
        let queries := match newQuery? with
          | some q => if e.queries.size < 64 then e.queries.push q else e.queries
          | none => e.queries
        cur.set idx { e with edges?, queries }
    else cur

@[noinline] private def monoUpperTargetPure? (sA : Expr) :
    Option (Expr × (Expr → Nat → Expr → Expr)) :=
  if let some (u, v) := natSubSides? sA then
    some (u, fun sU offU hU => mkApp5 (fcNat "sub_offset_le") u v sU (mkNatLit offU) hU)
  else if let some (m, q) := natMulConstAtom? sA then
    match natDivSides? q with
    | some (u, dE) => if (dE.nat? <|> dE.rawNatLit?) == some m then
        some (u, fun sU offU hU =>
          mkApp5 (fcNat "mul_div_offset_le") (mkNatLit m) u sU (mkNatLit offU) hU) else none
    | none => none
  else none

@[noinline] private def appendDivEdgesPure (sA : Expr) (baseEdges : Array OffsetEdge) :
    Array OffsetEdge :=
  match natDivSides? sA with
  | some (u, dE) => match dE.nat? <|> dE.rawNatLit? with
    | some m => if !(m ≥ 2 && m ≤ 2 ^ 32) then baseEdges else
      let mLit := mkNatLit m; let bt := mkBoolRefl ``Bool.true
      baseEdges.foldl (init := baseEdges) fun acc e =>
        if e.src == u && e.c1 + (m - 1) ≥ e.c2 then
          match natMulConstAtom? e.dst with
          | some (m', y) => if m' == m then
              let d := (e.c1 + (m - 1) - e.c2) / m
              let pfD := mkApp3 (mkApp6 (fcNat "div_offset_le")
                  mLit u y (mkNatLit e.c1) (mkNatLit e.c2) (mkNatLit d)) bt bt e.pf
              acc.push { src := sA, c1 := d, dst := y, c2 := 0, pf := pfD }
            else acc
          | none => acc
        else acc
    | none => baseEdges
  | none => baseEdges

@[noinline] private def proveNatIneqGoal? (cachedEdges? : Option SymEdges) (a b : Expr)
    (strict : Bool) : Meta.Grind.GoalM (Option Expr × Option SymEdges) := do
  let ineqs ← collectLCtxIneqs
  if let some pf ← tryDirectLCtxIneq? ineqs a b strict then return (some pf, none)
  let z := mkNatLit 0; let mut newEdges? : Option SymEdges := none
  let elemRef ← IO.mkRef (match cachedEdges? with | some (_, es) => es | none => #[])
  let mut na ← normNatAffGoal elemRef a; let mut nb ← normNatAffGoal elemRef b
  let (sA0, kA0, hA0) := na.toBasePlusOff a; let (sB0, kB0, hB0) := nb.toBasePlusOff b
  let need0 := if strict then kA0 + 1 else kA0
  if sA0 == sB0 && need0 ≤ kB0 then
    let hRefl := mkApp (k0 ``Nat.le_refl) (mkNatAdd sA0 z)
    return (some (finishOffProof a b sA0 sB0 0 0 kA0 kB0 hA0 hB0 hRefl strict), none)
  let mut sAUb? : Option OffsetEdge := none
  if sB0 == z && sA0 != z then
    if let some (hi, pfHi) ← directBaseUpper? sA0 then
      let e0 := mkWordOffEdge sA0 hi pfHi
      if need0 + hi ≤ kB0 then
        return (some (finishOffProof a b sA0 z 0 hi kA0 kB0 hA0 hB0 e0.pf strict), none)
      sAUb? := some e0
  let mut baseEdges ← match cachedEdges? with
    | some (es, _) => pure es
    | none =>
      let qHadElems := !(← elemRef.get).isEmpty
      let hElemRef ← IO.mkRef (#[] : Array ElemEntry)
      let es ← harvestOffsetEdges hElemRef ineqs; let hElems ← hElemRef.get
      newEdges? := some (es, hElems)
      if qHadElems && !hElems.isEmpty then
        let reRef ← IO.mkRef hElems
        na ← normNatAffGoal reRef a; nb ← normNatAffGoal reRef b
        elemRef.set (← reRef.get)
      else elemRef.set hElems
      pure es
  let (sA, kA, hA) := na.toBasePlusOff a; let (sB, kB, hB) := nb.toBasePlusOff b
  let need := if strict then kA + 1 else kA
  if sA == sB && need ≤ kB then
    let hRefl := mkApp (k0 ``Nat.le_refl) (mkNatAdd sA z)
    return (some (finishOffProof a b sA sB 0 0 kA kB hA hB hRefl strict), newEdges?)
  if let some e0 := sAUb? then
    if e0.src == sA then baseEdges := baseEdges.push e0
    else if sB == z && sA != z then
      if let some (hi, pfHi) ← directBaseUpper? sA then
        baseEdges := baseEdges.push (mkWordOffEdge sA hi pfHi)
  if sB == z then
    if let some (_, u) := natMulConstAtom? sA then
      if let some (hi, pfHi) ← bestEqcWordUpper? u then
        baseEdges := baseEdges.push (mkWordOffEdge u hi pfHi)
  let mut monoEdges : Array OffsetEdge := #[]
  if let some (u, mkPf) := monoUpperTargetPure? sA then
    let nu ← normNatAffGoal elemRef u 3
    let (sU, offU, hU) := nu.toBasePlusOff u
    monoEdges := monoEdges.push { src := sA, c1 := 0, dst := sU, c2 := offU, pf := mkPf sU offU hU }
    if sB == z && sU != z then
      if let some (hi, pfHi) ← directBaseUpper? sU then
        baseEdges := baseEdges.push (mkWordOffEdge sU hi pfHi)
  else baseEdges := appendDivEdgesPure sA baseEdges
  return (solveOffsetGraphPure a b sA sB kA kB hA hB strict baseEdges monoEdges, newEdges?)

@[noinline] private def fastPropSymGoalCore? (cachedEdges? : Option SymEdges) (tag : UInt8)
    (prop a b : Expr) : Meta.Grind.GoalM (Option (Bool × Expr) × Option SymEdges) := do
  if tag ≥ 2 then
    let (pf?, newEdges?) ← proveNatIneqGoal? cachedEdges? a b (tag == 3)
    return (pf?.map (true, ·), newEdges?)
  if tag == 0 then
    if b.nat? == some 0 || b.rawNatLit? == some 0 then
      if let some (lhs, modN) := natModSides? a then
        if let some pf ← proveNatModZeroGoal? lhs modN then return (some (true, pf), none)
    if a.nat? == some 0 || a.rawNatLit? == some 0 then
      if let some (rhs, modN) := natModSides? b then
        if let some pf ← proveNatModZeroGoal? rhs modN then
          return (some (true, mkNatSymm b (mkNatLit 0) pf), none)
  let mut pf? : Option Expr := none
  if let some ka ← findKey? a then
    if let some kb ← findKey? b then
      if ← Meta.Grind.isEqv ka kb then pf? := some (← Meta.Grind.mkEqProof ka kb)
  if pf?.isNone then
    let elemRef ← IO.mkRef (match cachedEdges? with | some (_, es) => es | none => #[])
    let na ← normNatAffGoal elemRef a 5 false; let nb ← normNatAffGoal elemRef b 5 false
    if na.base? == nb.base? && na.off == nb.off then
      let mid := na.normExpr
      pf? := some ((chainNatEq a mid b na.pf?
        (nb.pf?.map (mkNatSymm b mid ·))).getD (mkNatRefl a))
  let out := pf?.map fun pf =>
    if tag == 0 then (true, pf) else (false, Expr.lam `h prop (mkApp (mkBVar 0) pf) .default)
  return (out, none)

@[noinline] private def fastPropSymGoal? (tag : UInt8) (prop a b : Expr) :
    Meta.Grind.GoalM (Option (Bool × Expr)) := do
  let c ← syncSymGoalCache
  let ok := !prop.hasExprMVar
  if ok then if let some cached := findSymQuery? c.queries prop then return cached
  let (res, newEdges?) ← fastPropSymGoalCore? c.edges? tag prop a b
  if newEdges?.isSome || ok then
    commitSymGoalCache c.key newEdges? (if ok then some (prop, res) else none)
  return res

private def fastPropSymImpl? (egoal : Meta.Grind.Goal) (tag : UInt8) (prop a b : Expr) :
    GrindTacticM (Option (Bool × Expr)) := do
  if tag == 2 then
    if a == b then return some (true, mkApp (k0 ``Nat.le_refl) a)
    if (a.nat? <|> a.rawNatLit?) == some 0 then return some (true, mkApp (k0 ``Nat.zero_le) b)
  runGoalM egoal (fastPropSymGoal? tag prop a b)

initialize
  egraphAddrClassesHookRef.set egraphAddrClassesImpl
  fastBitVecEqHookRef.set fastBitVecEqImpl?
  fastPropSymHookRef.set fastPropSymImpl?

end FC.FastProp

end
