module

public import Kraken.Separation
import LeanQbe.T.Logic.MemLemmas

/-!
# `framecalc`: kernel lemmas

Domain-agnostic separation-logic lemmas the kernel needs, generic over Kraken's `⋆` on
`Std.ExtHashMap key value`. Nothing here mentions bytes, addresses or `Mem 64`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

namespace LeanQbe.T.FC

/-- Marks a rule hypothesis as an **obligation** (§15): it may be queued as a residual goal,
coupled to the target, when it cannot be decided at the time the rule fires (typically a length
whose list is still an unknown). Every other rule hypothesis is a **guard**: it must be proved when
the rule fires, or the rule does not fire (Bedrock's trigger conditions). -/
abbrev Later (P : Prop) : Prop := P

open Std Std.ExtHashMap

variable {key value : Type} [BEq key] [EquivBEq key] [Hashable key] [LawfulHashable key]
  [LawfulBEq key]

/-- Containment `m =*> P`: `P` holds of a sub-heap of `m`. Used for aliased read-only facts. -/
def contains (m : ExtHashMap key value) (P : ExtHashMap key value → Prop) : Prop :=
  ∃ F : ExtHashMap key value → Prop, (P ⋆ F) m

scoped notation:70 m " =*> " P => LeanQbe.T.FC.contains m P

/-- Lightweight predicate transport `P = Q → P x → Q x` (avoids `Eq.mp (congrFun h x)` bloat). -/
theorem pred_cast {α : Type} {P Q : α → Prop} {x : α} (h : P = Q) (hp : P x) : Q x :=
  h ▸ hp

/-- Frame-preserving forward implication on the first atom. -/
theorem sep_imp_l {H Q R : ExtHashMap key value → Prop} {m : ExtHashMap key value}
    (hf : ∀ m', H m' → Q m') (h : (H ⋆ R) m) : (Q ⋆ R) m := by
  obtain ⟨a, b, hu, hd, ha, hb⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨a, b, hu, hd, hf a ha, hb⟩

/-- `sep_ex_l` for a forward rule `H m → ∃ x, Q x m` (no pure conjunct). -/
theorem sep_ex_l' {α : Sort _} {H R : ExtHashMap key value → Prop}
    {Q : α → ExtHashMap key value → Prop} {m : ExtHashMap key value}
    (hf : ∀ m', H m' → ∃ x, Q x m') (h : (H ⋆ R) m) : ∃ x, (Q x ⋆ R) m := by
  obtain ⟨a, b, hu, hd, ha, hb⟩ := sep_iff.mp h
  obtain ⟨x, hq⟩ := hf a ha
  exact ⟨x, sep_iff.mpr ⟨a, b, hu, hd, hq, hb⟩⟩

/-- Frame-preserving forward implication whose conclusion opens an existential with a pure
side fact. -/
theorem sep_ex_l {α : Sort _} {H R : ExtHashMap key value → Prop} {P : α → Prop}
    {Q : α → ExtHashMap key value → Prop} {m : ExtHashMap key value}
    (hf : ∀ m', H m' → ∃ x, P x ∧ Q x m') (h : (H ⋆ R) m) : ∃ x, P x ∧ (Q x ⋆ R) m := by
  obtain ⟨a, b, hu, hd, ha, hb⟩ := sep_iff.mp h
  obtain ⟨x, hp, hq⟩ := hf a ha
  exact ⟨x, hp, sep_iff.mpr ⟨a, b, hu, hd, hq, hb⟩⟩

/-- `m =*> P` from a framed fact. -/
theorem contains_of_sep {P F : ExtHashMap key value → Prop} {m : ExtHashMap key value}
    (h : (P ⋆ F) m) : m =*> P := ⟨F, h⟩

/-! ## Reflective `O(N)` `⋆`-tree flattener and permutation evaluator -/

/-- Total 0-based lookup into a list, zero typeclasses. -/
def sepLookup {α : Type} (dflt : α) : List α → Nat → α
  | p :: _, 0 => p
  | _ :: ps, i + 1 => sepLookup dflt ps i
  | [], _ => dflt

/-- Right-associated fold matching `SepCtx.canon` (`dflt` on `[]`, no trailing identity on
non-empty lists), zero typeclasses. -/
def sepFold {α : Type} (f : α → α → α) (dflt : α) : List α → α
  | [] => dflt
  | [p] => p
  | p :: q :: ps => f p (sepFold f dflt (q :: ps))

/-- Balanced binary lookup tree for `O(log N)` kernel `Nat.ble`/`Nat.sub` lookup without carrying
map lawfulness instances. -/
inductive SepTree (α : Type) where
  | empty
  | leaf (v : α)
  | node (half : Nat) (l r : SepTree α)

/-- `O(log N)` lookup using native kernel `Nat.ble` and `Nat.sub` primitives. -/
def SepTree.get {α : Type} (dflt : α) : SepTree α → Nat → α
  | .leaf v, _ => v
  | .node half l r, i =>
    match Nat.ble (i + 1) half with
    | true => l.get dflt i
    | false => r.get dflt (i - half)
  | .empty, _ => dflt

/-- Reflected syntax of a `⋆`/`emp` tree over `SepTree` atom indices. -/
inductive SepExpr where
  | emp
  | atom (idx : Nat)
  | sep (l r : SepExpr)

/-- Accumulator helper for `O(N)` left-to-right leaf flattening (zero `List.append`). -/
def SepExpr.flattenAux : SepExpr → List Nat → List Nat
  | .emp, acc => acc
  | .atom i, acc => i :: acc
  | .sep l r, acc => l.flattenAux (r.flattenAux acc)

/-- Left-to-right leaf index list of a `SepExpr` in `O(N)`. -/
def SepExpr.flatten (e : SepExpr) : List Nat :=
  e.flattenAux []

omit [EquivBEq key] [LawfulHashable key] [LawfulBEq key] in
/-- Right-associated separating conjunction matching `SepCtx.canon`. -/
def sepList (xs : List (ExtHashMap key value → Prop)) : ExtHashMap key value → Prop :=
  sepFold sep emp xs

omit [EquivBEq key] [LawfulHashable key] [LawfulBEq key] in
/-- Reflected separating conjunction picking atoms by index from a `List`. -/
def sepPick (atoms : List (ExtHashMap key value → Prop)) (idxs : List Nat) :
    ExtHashMap key value → Prop :=
  sepList (idxs.map (sepLookup emp atoms))

omit [EquivBEq key] [LawfulHashable key] [LawfulBEq key] in
/-- Reflected separating conjunction picking atoms in `O(log N)` from a `SepTree`. -/
def sepTreePick (t : SepTree (ExtHashMap key value → Prop)) (idxs : List Nat) :
    ExtHashMap key value → Prop :=
  sepList (idxs.map (t.get emp))

omit [EquivBEq key] [LawfulHashable key] [LawfulBEq key] in
/-- Evaluate a reflected `SepExpr` over a `SepTree` of heap predicates. -/
def SepExpr.eval (t : SepTree (ExtHashMap key value → Prop)) :
    SepExpr → ExtHashMap key value → Prop
  | .emp => Std.ExtHashMap.emp
  | .atom i => t.get Std.ExtHashMap.emp i
  | .sep l r => l.eval t ⋆ r.eval t

/-- Remove the first occurrence of `x` from `ys`, if present. -/
def eraseNat : Nat → List Nat → Option (List Nat)
  | _, [] => none
  | x, y :: ys =>
    match Nat.beq x y with
    | true => some ys
    | false =>
      match eraseNat x ys with
      | some zs => some (y :: zs)
      | none => none

/-- Boolean multiset-equality check on index lists, decidable by kernel `rfl`. -/
def isPermBool : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, ys =>
    match eraseNat x ys with
    | some ys' => isPermBool xs ys'
    | none => false
  | _, _ => false

theorem sepList_cons (p : ExtHashMap key value → Prop)
    (ps : List (ExtHashMap key value → Prop)) :
    sepList (p :: ps) = p ⋆ sepList ps := by
  cases ps with
  | nil => exact (sep_emp p).symm
  | cons _ _ => rfl

theorem sepList_append : ∀ (xs ys : List (ExtHashMap key value → Prop)),
    sepList (xs ++ ys) = sepList xs ⋆ sepList ys
  | [], ys => (emp_sep (sepList ys)).symm
  | p :: ps, ys => by
    rw [List.cons_append, sepList_cons, sepList_cons, sepList_append ps ys, sep_assoc]

private theorem eraseNat_sepMap (f : Nat → ExtHashMap key value → Prop) (x : Nat) :
    ∀ (ys ys' : List Nat), eraseNat x ys = some ys' →
      sepList (ys.map f) = f x ⋆ sepList (ys'.map f)
  | [], _, h => nomatch h
  | y :: ys, ys', h => by
    unfold eraseNat at h
    cases hxy : Nat.beq x y with
    | true =>
      rw [hxy] at h
      injection h with hEq
      subst hEq
      rw [Nat.eq_of_beq_eq_true hxy]
      exact sepList_cons _ _
    | false =>
      rw [hxy] at h
      cases he : eraseNat x ys with
      | none => rw [he] at h; nomatch h
      | some zs =>
        rw [he] at h
        injection h with hEq
        subst hEq
        change sepList (f y :: ys.map f) = f x ⋆ sepList (f y :: zs.map f)
        rw [sepList_cons, eraseNat_sepMap f x ys zs he, sep_comm_l, ← sepList_cons]

private theorem sepMap_eq_of_perm (f : Nat → ExtHashMap key value → Prop) :
    ∀ (l r : List Nat), isPermBool l r = true → sepList (l.map f) = sepList (r.map f)
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | x :: xs, r, h => by
    unfold isPermBool at h
    cases he : eraseNat x r with
    | none => rw [he] at h; nomatch h
    | some r' =>
      rw [he] at h
      change sepList (f x :: xs.map f) = sepList (r.map f)
      rw [sepList_cons, sepMap_eq_of_perm f xs r' h, ← eraseNat_sepMap f x r r' he]

/-- Reflective `O(N)` `⋆`-permutation equality over a `List` of atoms. -/
theorem sepPick_eq_of_perm (atoms : List (ExtHashMap key value → Prop)) (l r : List Nat)
    (h : isPermBool l r = true) : sepPick atoms l = sepPick atoms r :=
  sepMap_eq_of_perm (sepLookup emp atoms) l r h

/-- Reflective `O(N)` `⋆`-permutation equality over a `SepTree` of atoms. -/
theorem sepTreePick_eq_of_perm (t : SepTree (ExtHashMap key value → Prop)) (l r : List Nat)
    (h : isPermBool l r = true) : sepTreePick t l = sepTreePick t r :=
  sepMap_eq_of_perm (t.get emp) l r h

private theorem sepExpr_flattenAux_eq : ∀ (e : SepExpr) (acc : List Nat),
    e.flattenAux acc = e.flattenAux [] ++ acc
  | .emp, _ => rfl
  | .atom _, _ => rfl
  | .sep l r, acc => by
    dsimp only [SepExpr.flattenAux]
    rw [sepExpr_flattenAux_eq r acc, sepExpr_flattenAux_eq l (r.flattenAux [] ++ acc),
      sepExpr_flattenAux_eq l (r.flattenAux []), List.append_assoc]

/-- Reflective `O(N)` `⋆`-tree flattening into canonical right-associated form. -/
theorem sepExpr_to_treePick (t : SepTree (ExtHashMap key value → Prop)) :
    ∀ (e : SepExpr), e.eval t = sepTreePick t e.flatten
  | .emp => rfl
  | .atom _ => rfl
  | .sep l r => by
    have hfl : (SepExpr.sep l r).flatten = l.flatten ++ r.flatten :=
      sepExpr_flattenAux_eq l (r.flattenAux [])
    change l.eval t ⋆ r.eval t = sepTreePick t (SepExpr.sep l r).flatten
    rw [hfl]
    change l.eval t ⋆ r.eval t = sepList ((l.flatten ++ r.flatten).map (t.get Std.ExtHashMap.emp))
    rw [sepExpr_to_treePick t l, sepExpr_to_treePick t r, List.map_append, sepList_append]
    rfl

/-- Single-term reflective `O(N)` `⋆`-tree AC equality between any two `⋆`/`emp` trees. -/
theorem sepExpr_eq_of_perm (t : SepTree (ExtHashMap key value → Prop)) (l r : SepExpr)
    (h : isPermBool l.flatten r.flatten = true) : l.eval t = r.eval t := by
  rw [sepExpr_to_treePick t l, sepExpr_to_treePick t r]
  exact sepTreePick_eq_of_perm t l.flatten r.flatten h

end LeanQbe.T.FC
