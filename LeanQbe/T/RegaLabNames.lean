module

public import LeanQbe.T.RegaLabelClean

/-!
# Label Names & Label-Range Invariant (`T.RegaLabNames`)

* `lname_inj` / `lname_ne`: injectivity and freshness of generated block labels `lname fn j`.
* `lrange` and `LabOk` (label uniqueness + label-set bound) with `clean`/`mono`/`single`/`append`/
  `pre` combinators used by `T.RegaLabClean`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T
namespace Rega

section Labels
variable {I : Isa}

/-! ### Label names -/
private def digF (a : Nat) (c : Char) : Nat := a * 10 + (c.toNat - 48)
private theorem hc_dig : ∀ d < 10, (Char.ofNat (48 + d)).toNat - 48 = d := by decide

private theorem natDigits_fold : ∀ (fuel n : Nat) (acc : List Char), n < fuel →
    (natDigits fuel n acc).foldl digF 0 = acc.foldl digF n
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, n, acc, h => by
    dsimp only [natDigits]; cases h10 : Nat.ble 10 n with
    | true =>
      have hge : 10 ≤ n := Nat.le_of_ble_eq_true h10
      have hdiv : n / 10 < fuel :=
        Nat.lt_of_lt_of_le (Nat.div_lt_self (Nat.lt_of_lt_of_le (by decide) hge) (by decide))
          (Nat.le_of_lt_succ h)
      change List.foldl digF 0 (natDigits fuel (n / 10) (Char.ofNat (48 + n % 10) :: acc)) = _
      rw [natDigits_fold fuel (n / 10) _ hdiv]; dsimp only [List.foldl, digF]
      rw [hc_dig _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod' n 10]
    | false =>
      have hlt : n < 10 := Nat.lt_of_not_le fun hle => by
        rw [Nat.ble_eq_true_of_le hle] at h10; cases h10
      change List.foldl digF 0 (Char.ofNat (48 + n % 10) :: acc) = _
      dsimp only [List.foldl, digF]
      rw [Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hlt, hc_dig n hlt]

private theorem lname_toList (fn : Sym) (a : Nat) :
    (lname fn a).toList = (".L" ++ fn ++ ".").toList ++ natDigits (a + 1) a [] := by
  dsimp only [lname]; rw [String.toList_append, String.toList_ofList]

theorem lname_inj {fn : Sym} {a b : Nat} (h : lname fn a = lname fn b) : a = b := by
  have h' := congrArg String.toList h; rw [lname_toList, lname_toList] at h'
  have h'' := congrArg (List.foldl digF 0) (List.append_cancel_left h')
  rwa [natDigits_fold _ _ _ (Nat.lt_succ_self a), natDigits_fold _ _ _ (Nat.lt_succ_self b)] at h''
theorem lname_ne {fn : Sym} {a : Nat} : lname fn a ≠ fn := fun h => by
  have hl := congrArg String.length h; dsimp only [lname] at hl
  rw [String.length_append, String.length_append, String.length_append] at hl
  have h2 : ".L".length = 2 := rfl; rw [h2] at hl
  have hgt : fn.length < ((2 + fn.length) + ".".length) +
      (String.ofList (natDigits (a + 1) a [])).length :=
    Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (by decide : 0 < 2)) (Nat.le_add_right _ _))
      (Nat.le_add_right _ _)
  exact Nat.ne_of_gt hgt hl
/-- Labels `lname fn j` with `a ≤ j < b`. -/
@[expose] def lrange (fn : Sym) (a b : Nat) (l : Sym) : Prop := ∃ j, a ≤ j ∧ j < b ∧ l = lname fn j
theorem lrange_disj {fn : Sym} {a b a' b' : Nat} {l : Sym} (h : lrange fn a b l)
    (h' : lrange fn a' b' l) (hd : b ≤ a' ∨ b' ≤ a) : False := by
  obtain ⟨j, h1, h2, rfl⟩ := h; obtain ⟨j', h1', h2', he⟩ := h'
  cases lname_inj he
  exact hd.elim (fun hba => Nat.lt_irrefl j (Nat.lt_of_lt_of_le h2 (Nat.le_trans hba h1')))
    (fun hba => Nat.lt_irrefl j (Nat.lt_of_lt_of_le h2' (Nat.le_trans hba h1)))
theorem lrange_mono {fn : Sym} {a b a' b' : Nat} {l : Sym} (h : lrange fn a b l) (ha : a' ≤ a)
    (hb : b ≤ b') : lrange fn a' b' l := by
  obtain ⟨j, h1, h2, rfl⟩ := h; exact ⟨j, Nat.le_trans ha h1, Nat.lt_of_lt_of_le h2 hb, rfl⟩
/-! ### Label-range invariant -/
/-- Equal labels of `c` sit at equal positions, and all labels satisfy `S`. -/
@[expose] def LabOk (I : Isa) (S : Sym → Prop) (c : List I.Directive) : Prop :=
  (∀ (i j : Nat) l, c[i]? = some (I.frame.label l) → c[j]? = some (I.frame.label l) → i = j) ∧
  ∀ l, I.frame.label l ∈ c → S l
theorem LabOk.clean {S : Sym → Prop} {c : List I.Directive} (h : NoLab I c) : LabOk I S c :=
  ⟨fun _ _ l hi _ => absurd (List.mem_of_getElem? hi) (h l), fun l hl => absurd hl (h l)⟩
theorem LabOk.mono {S S' : Sym → Prop} {c : List I.Directive} (h : LabOk I S c)
    (hs : ∀ l, S l → S' l) : LabOk I S' c := ⟨h.1, fun l hl => hs l (h.2 l hl)⟩
theorem LabOk.single (hcl : LabelClean I) (l : Sym) : LabOk I (· = l) [I.frame.label l] := by
  refine ⟨fun i j l' hi hj => ?_, fun l' hl => hcl.label_inj _ _ (List.mem_singleton.mp hl)⟩
  cases i with | zero => (cases j with | zero => rfl | succ _ => cases hj) | succ _ => cases hi
theorem LabOk.append {S₁ S₂ S : Sym → Prop} {c₁ c₂ : List I.Directive} (h₁ : LabOk I S₁ c₁)
    (h₂ : LabOk I S₂ c₂) (hd : ∀ l, S₁ l → S₂ l → False) (hs : ∀ l, S₁ l ∨ S₂ l → S l) :
    LabOk I S (c₁ ++ c₂) := by
  refine ⟨fun i j l hi hj => ?_, fun l hl => hs l ((List.mem_append.mp hl).imp (h₁.2 l) (h₂.2 l))⟩
  cases Nat.lt_or_ge i c₁.length with
  | inl hli =>
    rw [List.getElem?_append_left hli] at hi
    cases Nat.lt_or_ge j c₁.length with
    | inl hlj => rw [List.getElem?_append_left hlj] at hj; exact h₁.1 i j l hi hj
    | inr hgj =>
      rw [List.getElem?_append_right hgj] at hj
      exact (hd l (h₁.2 l (List.mem_of_getElem? hi)) (h₂.2 l (List.mem_of_getElem? hj))).elim
  | inr hgi =>
    rw [List.getElem?_append_right hgi] at hi
    cases Nat.lt_or_ge j c₁.length with
    | inl hlj =>
      rw [List.getElem?_append_left hlj] at hj
      exact (hd l (h₁.2 l (List.mem_of_getElem? hj)) (h₂.2 l (List.mem_of_getElem? hi))).elim
    | inr hgj =>
      rw [List.getElem?_append_right hgj] at hj
      have heq := h₂.1 _ _ l hi hj; rw [← Nat.add_sub_of_le hgi, heq, Nat.add_sub_of_le hgj]
theorem LabOk.pre {S : Sym → Prop} {a c : List I.Directive} (ha : NoLab I a) (h : LabOk I S c) :
    LabOk I S (a ++ c) :=
  (LabOk.clean (S := fun _ => False) ha).append h (fun _ h _ => h) (fun _ h => h.elim False.elim id)

end Labels

end Rega
end LeanQbe.T
