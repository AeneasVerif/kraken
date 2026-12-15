module

public import LeanQbe.T.Ty

/-!
# Lemmas about `LeanQbe.T.Ty`

* Vector size, mask, and leaf-predicate properties (`vec_size`, `hasFloat_vec`, `isFloatTree_vec`).
* Bit-view round-trip theorems (`ofBits_toBits`, `toBits_ofBits`, `bitcastVal_self`,
  `bitcastVal_bitcastVal`) and byte-width bounds (`size_le_eight_bytes`, `setWidth_bytes_size`).
* Tuple and context helper lemmas (`Tup.get_map`, `TRel.mono`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-! ## Vector and size lemmas -/

theorem Ty.vec_size (k : Nat) (t : Ty) : (Ty.vec k t).size = 2 ^ k * t.size := by
  induction k with
  | zero => exact (Nat.one_mul t.size).symm
  | succ k ih =>
    change (Ty.vec k t).size + (Ty.vec k t).size = 2 ^ (k + 1) * t.size
    rw [ih, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, Nat.two_mul]

@[simp] theorem Ty.hasFloat_vec (k : Nat) (t : Ty) : (Ty.vec k t).hasFloat = t.hasFloat := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((Ty.vec k t).hasFloat || (Ty.vec k t).hasFloat) = t.hasFloat
    rw [ih, Bool.or_self]

@[simp] theorem Ty.isFloatTree_vec (k : Nat) (t : Ty) :
    (Ty.vec k t).isFloatTree = t.isFloatTree := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((Ty.vec k t).isFloatTree && (Ty.vec k t).isFloatTree) = t.isFloatTree
    rw [ih, Bool.and_self]

@[simp] theorem Ty.bswapOk_vec (k : Nat) (t : Ty) : (Ty.vec k t).bswapOk = t.bswapOk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((Ty.vec k t).bswapOk && (Ty.vec k t).bswapOk) = t.bswapOk
    rw [ih, Bool.and_self]

theorem Ty.size_le_eight_bytes (t : Ty) : t.size ≤ 8 * t.bytes := by
  change t.size ≤ 8 * ((t.size + 7) / 8)
  have hlt : (t.size + 7) % 8 ≤ 7 := Nat.le_of_lt_succ (Nat.mod_lt (t.size + 7) (by decide))
  have hle := Nat.add_le_add_left hlt (8 * ((t.size + 7) / 8))
  rw [Nat.div_add_mod] at hle
  exact Nat.le_of_add_le_add_right hle

theorem setWidth_bytes_size (t : Ty) (x : BitVec t.size) :
    (x.setWidth (8 * t.bytes)).setWidth t.size = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (Ty.size_le_eight_bytes t), BitVec.setWidth_eq]

/-! ## `toBits` / `ofBits` round-trips -/

theorem ofBits_toBits : ∀ (t : Ty) (v : Val t), ofBits t (toBits t v) = v := by
  intro t
  induction t with
  | bool => intro b; cases b <;> rfl
  | bits _ => intro _; rfl
  | float _ => intro _; rfl
  | pair a b iha ihb =>
    rintro ⟨x, y⟩
    dsimp only [toBits, ofBits]
    have h1 : ((toBits b y ++ toBits a x).cast (Nat.add_comm b.size a.size)).extractLsb' 0 a.size =
        toBits a x := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      rw [BitVec.getElem_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append, Nat.zero_add,
        ite_eq_left hi, BitVec.getLsbD_eq_getElem hi]
    have h2 :
        ((toBits b y ++ toBits a x).cast (Nat.add_comm b.size a.size)).extractLsb' a.size b.size =
          toBits b y := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      rw [BitVec.getElem_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
        ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right a.size i)), Nat.add_sub_cancel_left,
        BitVec.getLsbD_eq_getElem hi]
    rw [h1, h2, iha x, ihb y]

theorem toBits_ofBits : ∀ (t : Ty) (x : BitVec t.size), toBits t (ofBits t x) = x := by
  intro t
  induction t with
  | bool =>
    intro x
    apply BitVec.eq_of_getElem_eq
    intro i hi
    cases Nat.lt_one_iff.mp hi
    rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
    dsimp only [ofBits, toBits]
    cases x.getLsbD 0 <;> rfl
  | bits _ => intro _; rfl
  | float _ => intro _; rfl
  | pair a b iha ihb =>
    intro x
    dsimp only [ofBits, toBits]
    rw [iha, ihb]
    apply BitVec.eq_of_getElem_eq
    intro i hi
    rw [BitVec.getElem_cast, BitVec.getElem_append]
    by_cases h : i < a.size
    · rw [dite_eq_left h, BitVec.getElem_extractLsb', Nat.zero_add, BitVec.getLsbD_eq_getElem hi]
    · have hle : a.size ≤ i := Nat.le_of_not_lt h
      have hsub : a.size + (i - a.size) = i := Nat.add_sub_of_le hle
      rw [dite_eq_right h, BitVec.getElem_extractLsb', hsub, BitVec.getLsbD_eq_getElem hi]

theorem toBits_inj {t : Ty} {x y : Val t} (h : toBits t x = toBits t y) : x = y := by
  rw [← ofBits_toBits t x, h, ofBits_toBits t y]

theorem ofBits_inj {t : Ty} {x y : BitVec t.size} (h : ofBits t x = ofBits t y) : x = y := by
  rw [← toBits_ofBits t x, h, toBits_ofBits t y]

@[simp] theorem bitcastVal_self (t : Ty) (x : Val t) : bitcastVal t t rfl x = x :=
  ofBits_toBits t x

theorem bitcastVal_bitcastVal {t u w : Ty} (h1 : t.size = u.size) (h2 : u.size = w.size)
    (x : Val t) :
    bitcastVal u w h2 (bitcastVal t u h1 x) = bitcastVal t w (h1.trans h2) x := by
  dsimp only [bitcastVal]
  rw [toBits_ofBits]
  rfl

/-! ## Tuple and context lemmas -/

@[simp] theorem Tup.get_map {α : Type} {f g : α → Type} (h : ∀ a, f a → g a) :
    {as : List α} → {a : α} → (xs : Tup f as) → (i : Member a as) →
    (xs.map h).get i = h a (xs.get i) := by
  intro as a xs i
  induction i with
  | here => rfl
  | there i ih => exact ih xs.2

theorem TRel.mono {α : Type} {f g : α → Type} {R S : ∀ a, f a → g a → Prop}
    (h : ∀ a x y, R a x y → S a x y) :
    {as : List α} → {xs : Tup f as} → {ys : Tup g as} → TRel R xs ys → TRel S xs ys := by
  intro as xs ys hrel
  induction hrel with
  | nil => exact .nil
  | cons hr _ ih => exact .cons (h _ _ _ hr) ih

end LeanQbe.T
