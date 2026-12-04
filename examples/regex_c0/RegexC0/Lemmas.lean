module

public import RegexC0.Model

/-!
# `RegexC0.Lemmas`: shared facts about the arena and language equivalence

* `den_zero`, `den_one`: node 0 is `∅`, node 1 is `ε`.
* `RE.Equiv` is a congruence for every constructor (`Equiv.cat`, …).
* The identities the smart constructors use: units and zeros of `·`, `compl (compl a) ≈ a`,
  `∅* ≈ ε`, `ε* ≈ ε`, `a** ≈ a*`, commutativity, associativity and idempotence of `|` and `&`,
  distributivity of `·` and `&` over `|`.
-/

set_option autoImplicit false

namespace RegexC0

open RegexSpec

/-! ## Nodes 0 and 1 -/

public theorem den_zero {ws : List (BitVec 64)} {n cap : Nat} (h : ArenaOk ws n cap) :
    den ws 0 = .empty := by
  rw [den_eq]; simp only [Nat.mul_zero, h.tag0]; rfl

public theorem den_one {ws : List (BitVec 64)} {n cap : Nat} (h : ArenaOk ws n cap) :
    den ws 1 = .eps := by
  rw [den_eq]; simp only [Nat.mul_one, h.tag1]; rfl

public theorem nodeRE_cat (a b : Nat) (d : Nat → RE) : nodeRE 3 a b d = .cat (d a) (d b) := rfl
public theorem nodeRE_alt (a b : Nat) (d : Nat → RE) : nodeRE 4 a b d = .alt (d a) (d b) := rfl
public theorem nodeRE_inter (a b : Nat) (d : Nat → RE) : nodeRE 5 a b d = .inter (d a) (d b) := rfl
public theorem nodeRE_compl (a b : Nat) (d : Nat → RE) : nodeRE 6 a b d = .compl (d a) := rfl
public theorem nodeRE_star (a b : Nat) (d : Nat → RE) : nodeRE 7 a b d = .star (d a) := rfl
public theorem nodeRE_range (a b : Nat) (d : Nat → RE) : nodeRE 2 a b d = .range a b := rfl

/-! ## Congruence -/

namespace RE.Equiv

public theorem cat {a a' b b' : RE} (ha : a.Equiv a') (hb : b.Equiv b') :
    (RE.cat a b).Equiv (RE.cat a' b') := fun w => by
  simp only [RE.lang]
  exact ⟨fun ⟨u, v, h, hu, hv⟩ => ⟨u, v, h, (ha u).mp hu, (hb v).mp hv⟩,
    fun ⟨u, v, h, hu, hv⟩ => ⟨u, v, h, (ha u).mpr hu, (hb v).mpr hv⟩⟩

public theorem alt {a a' b b' : RE} (ha : a.Equiv a') (hb : b.Equiv b') :
    (RE.alt a b).Equiv (RE.alt a' b') := fun w => by
  simp only [RE.lang]; rw [ha w, hb w]

public theorem inter {a a' b b' : RE} (ha : a.Equiv a') (hb : b.Equiv b') :
    (RE.inter a b).Equiv (RE.inter a' b') := fun w => by
  simp only [RE.lang]; rw [ha w, hb w]

public theorem compl {a a' : RE} (ha : a.Equiv a') : (RE.compl a).Equiv (RE.compl a') :=
  fun w => by simp only [RE.lang]; rw [ha w]

private theorem star_mono {L L' : Lang} (h : ∀ w, L w → L' w) : ∀ w, Star L w → Star L' w := by
  intro w hw
  induction hw with
  | nil => exact Star.nil
  | cons hu _ ih => exact Star.cons (h _ hu) ih

public theorem star {a a' : RE} (ha : a.Equiv a') : (RE.star a).Equiv (RE.star a') :=
  fun w => by
    simp only [RE.lang]
    exact ⟨star_mono (fun w => (ha w).mp) w, star_mono (fun w => (ha w).mpr) w⟩

/-- `deriv` by a character respects equivalence. -/
public theorem deriv {a a' : RE} (ha : a.Equiv a') (c : Char) :
    (a.deriv c.toNat).Equiv (a'.deriv c.toNat) := fun w => by
  rw [lang_deriv, lang_deriv]; exact ha _

end RE.Equiv

/-! ## Identities -/

public theorem cat_empty_left (b : RE) : (RE.cat .empty b).Equiv .empty := fun w => by
  simp [RE.lang]

public theorem cat_empty_right (a : RE) : (RE.cat a .empty).Equiv .empty := fun w => by
  simp [RE.lang]

public theorem cat_eps_left (b : RE) : (RE.cat .eps b).Equiv b := fun w => by
  simp only [RE.lang]
  constructor
  · rintro ⟨u, v, rfl, rfl, hv⟩; simpa using hv
  · intro h; exact ⟨[], w, rfl, rfl, h⟩

public theorem cat_eps_right (a : RE) : (RE.cat a .eps).Equiv a := fun w => by
  simp only [RE.lang]
  constructor
  · rintro ⟨u, v, rfl, hu, rfl⟩; simpa using hu
  · intro h; exact ⟨w, [], by simp, h, rfl⟩

public theorem compl_compl (a : RE) : (RE.compl (.compl a)).Equiv a := fun w => by
  simp [RE.lang]

private theorem star_append {L : Lang} {u v : List Char} (hu : Star L u) (hv : Star L v) :
    Star L (u ++ v) := by
  induction hu with
  | nil => exact hv
  | cons hx _ ih => rw [List.append_assoc]; exact Star.cons hx ih

public theorem star_star (a : RE) : (RE.star (.star a)).Equiv (.star a) := fun w => by
  simp only [RE.lang]
  constructor
  · intro h
    induction h with
    | nil => exact Star.nil
    | cons hu _ ih => exact star_append hu ih
  · intro h
    simpa using Star.cons (L := Star a.lang) h Star.nil

public theorem star_empty : (RE.star .empty).Equiv .eps := fun w => by
  simp only [RE.lang]
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons hu _ _ => exact hu.elim
  · rintro rfl; exact Star.nil

public theorem star_eps : (RE.star .eps).Equiv .eps := fun w => by
  simp only [RE.lang]
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons hu _ ih => subst hu; simpa using ih
  · rintro rfl; exact Star.nil

public theorem alt_comm (a b : RE) : (RE.alt a b).Equiv (.alt b a) := fun w => by
  simp only [RE.lang]; exact Or.comm

public theorem alt_assoc (a b c : RE) : (RE.alt (.alt a b) c).Equiv (.alt a (.alt b c)) :=
  fun w => by simp only [RE.lang]; exact or_assoc

public theorem alt_self (a : RE) : (RE.alt a a).Equiv a := fun w => by
  simp only [RE.lang]; exact or_self_iff

public theorem alt_empty_left (b : RE) : (RE.alt .empty b).Equiv b := fun w => by
  simp [RE.lang]

public theorem alt_empty_right (a : RE) : (RE.alt a .empty).Equiv a := fun w => by
  simp [RE.lang]

public theorem inter_comm (a b : RE) : (RE.inter a b).Equiv (.inter b a) := fun w => by
  simp only [RE.lang]; exact And.comm

public theorem inter_assoc (a b c : RE) :
    (RE.inter (.inter a b) c).Equiv (.inter a (.inter b c)) := fun w => by
  simp only [RE.lang]; exact and_assoc

public theorem inter_self (a : RE) : (RE.inter a a).Equiv a := fun w => by
  simp only [RE.lang]; exact and_self_iff

public theorem inter_empty_left (b : RE) : (RE.inter .empty b).Equiv .empty := fun w => by
  simp [RE.lang]

public theorem inter_empty_right (a : RE) : (RE.inter a .empty).Equiv .empty := fun w => by
  simp [RE.lang]

public theorem cat_alt_left (a a' b : RE) :
    (RE.cat (.alt a a') b).Equiv (.alt (.cat a b) (.cat a' b)) := fun w => by
  simp only [RE.lang]
  constructor
  · rintro ⟨u, v, h, hu | hu, hv⟩
    · exact Or.inl ⟨u, v, h, hu, hv⟩
    · exact Or.inr ⟨u, v, h, hu, hv⟩
  · rintro (⟨u, v, h, hu, hv⟩ | ⟨u, v, h, hu, hv⟩)
    · exact ⟨u, v, h, Or.inl hu, hv⟩
    · exact ⟨u, v, h, Or.inr hu, hv⟩

public theorem inter_alt_left (a a' b : RE) :
    (RE.inter (.alt a a') b).Equiv (.alt (.inter a b) (.inter a' b)) := fun w => by
  simp only [RE.lang]
  constructor
  · rintro ⟨hu | hu, hv⟩
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact ⟨Or.inl hu, hv⟩
    · exact ⟨Or.inr hu, hv⟩

public theorem inter_alt_right (a b b' : RE) :
    (RE.inter a (.alt b b')).Equiv (.alt (.inter a b) (.inter a b')) := fun w => by
  simp only [RE.lang]
  constructor
  · rintro ⟨hu, hv | hv⟩
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact ⟨hu, Or.inl hv⟩
    · exact ⟨hu, Or.inr hv⟩

end RegexC0
