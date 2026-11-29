module

public import Kraken.Layout
public import LeanQbe.T.Target

/-!
# Arch-Free `CleanCode` and `TRel` Inversion Helpers

Pure, `Lean.Elab`-free target-neutral instruction-selection helpers shared by `Amd64` and `Arm64`
without co-importing `Kraken.X64`, `Kraken.AArch64`, or `Lean.Elab.Tactic`:

* `trel{1,2,3}_inv_generic`: arity-1/2/3 `TRel` inversions.
* `emitClean` / `emitClean_noLab` / `emitCleanOpt` / `emitCleanPair`: lift `List Instr` to
  `List (Kraken.Directive Instr Const)` with zero `.label` directives by construction.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-! ## 1. Target-Generic `TRel` Inversion Combinators -/

theorem trel1_inv_generic {R V C : Type} {P : ∀ t, PArg R V C t → Val t → Prop} {t : Ty}
    {pa : PArg R V C t} {v : Val t}
    (h : TRel P (as := [t]) (pa, ()) (v, ())) : P t pa v := by
  cases h with | cons hx _ => exact hx

theorem trel2_inv_generic {R V C : Type} {P : ∀ t, PArg R V C t → Val t → Prop} {t₁ t₂ : Ty}
    {pa : PArg R V C t₁} {pb : PArg R V C t₂} {va : Val t₁} {vb : Val t₂}
    (h : TRel P (as := [t₁, t₂]) (pa, pb, ()) (va, vb, ())) : P t₁ pa va ∧ P t₂ pb vb := by
  cases h with | cons hx h2 => cases h2 with | cons hy _ => exact ⟨hx, hy⟩

theorem trel3_inv_generic {R V C : Type} {P : ∀ t, PArg R V C t → Val t → Prop}
    {t₁ t₂ t₃ : Ty} {pa : PArg R V C t₁} {pb : PArg R V C t₂} {pc : PArg R V C t₃}
    {va : Val t₁} {vb : Val t₂} {vc : Val t₃}
    (h : TRel P (as := [t₁, t₂, t₃]) (pa, pb, pc, ()) (va, vb, vc, ())) :
    P t₁ pa va ∧ P t₂ pb vb ∧ P t₃ pc vc := by
  cases h with
  | cons hx h2 => cases h2 with | cons hy h3 => cases h3 with | cons hz _ => exact ⟨hx, hy, hz⟩

/-! ## 2. `CleanCode`: `NoLab`-by-Construction on `Kraken.Directive` -/

/-- Lift a straight-line instruction list to `List (Kraken.Directive I D)` with zero `.label`
directives by construction. -/
@[expose] def emitClean {I D : Type} (ins : List I) : List (Kraken.Directive I D) :=
  ins.map Kraken.Directive.instr

theorem emitClean_nil {I D : Type} :
    emitClean (I := I) (D := D) [] = [] := rfl

theorem emitClean_cons {I D : Type} (i : I) (is : List I) :
    emitClean (D := D) (i :: is) = Kraken.Directive.instr i :: emitClean is := rfl

theorem emitClean_append {I D : Type} (a b : List I) :
    emitClean (D := D) (a ++ b) = emitClean a ++ emitClean b :=
  List.map_append

theorem emitClean_ite {I D : Type} (p : Prop) [Decidable p] (a b : List I) :
    emitClean (D := D) (if p then a else b) = if p then emitClean a else emitClean b := by
  split <;> rfl

theorem emitClean_noLab {I D : Type} (ins : List I) (l : String) :
    (Kraken.Directive.label l : Kraken.Directive I D) ∉ emitClean ins := by
  intro hm
  rcases List.mem_map.mp hm with ⟨_, _, heq⟩
  cases heq

/-- Lift an optional straight-line instruction list to `Option (List (Kraken.Directive I D))`. -/
@[expose] def emitCleanOpt {I D : Type} (x : Option (List I)) :
    Option (List (Kraken.Directive I D)) :=
  x.map emitClean

/-- Lift an optional `(List I × α)` result to `Option (List (Kraken.Directive I D) × α)`. -/
@[expose] def emitCleanPair {I D α : Type} (x : Option (List I × α)) :
    Option (List (Kraken.Directive I D) × α) :=
  x.map fun (is, a) => (emitClean is, a)

theorem emitCleanOpt_noLab {I D : Type} {x : Option (List I)}
    {c : List (Kraken.Directive I D)} (h : emitCleanOpt x = some c) (l : String) :
    (Kraken.Directive.label l : Kraken.Directive I D) ∉ c := by
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩
  exact emitClean_noLab _ l

theorem emitCleanPair_noLab {I D α : Type} {x : Option (List I × α)}
    {c : List (Kraken.Directive I D)} {a : α}
    (h : emitCleanPair x = some (c, a)) (l : String) :
    (Kraken.Directive.label l : Kraken.Directive I D) ∉ c := by
  rcases Option.map_eq_some_iff.mp h with ⟨⟨_, _⟩, _, h1⟩
  obtain ⟨rfl, -⟩ := Prod.mk.inj h1
  exact emitClean_noLab _ l

theorem emitCleanOpt_eq_some {I D : Type} {x : Option (List I)}
    {c : List (Kraken.Directive I D)} :
    emitCleanOpt x = some c ↔ ∃ ci, x = some ci ∧ c = emitClean ci := by
  simp only [emitCleanOpt, Option.map_eq_some_iff]
  exact ⟨fun ⟨ci, h, hc⟩ => ⟨ci, h, hc.symm⟩, fun ⟨ci, h, hc⟩ => ⟨ci, h, hc.symm⟩⟩

theorem emitCleanPair_eq_some {I D α : Type} {x : Option (List I × α)}
    {c : List (Kraken.Directive I D)} {a : α} :
    emitCleanPair x = some (c, a) ↔ ∃ ci, x = some (ci, a) ∧ c = emitClean ci := by
  constructor
  · intro h
    rcases Option.map_eq_some_iff.mp h with ⟨⟨ci, ai⟩, hci, h1⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    exact ⟨ci, hci, rfl⟩
  · rintro ⟨ci, hci, rfl⟩
    simp [emitCleanPair, hci]

theorem emitCleanPair_isSome {I D α : Type} (x : Option (List I × α)) :
    (emitCleanPair (D := D) x).isSome = x.isSome := by
  cases x <;> rfl

namespace IselClean
attribute [scoped simp] emitClean_nil emitClean_cons emitClean_append emitClean_ite
  emitCleanPair_isSome
end IselClean

end LeanQbe.T
