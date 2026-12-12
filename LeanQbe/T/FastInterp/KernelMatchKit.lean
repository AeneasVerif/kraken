/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr

/-!
# Shared `Instr`-Peeling Match Combinators & Tactic Macros (`LeanQbe.T.FastInterp.KernelMatchKit`)

Unified `Option`/`ite` eliminators, single-instruction pattern extractors (`km*`, `km*_eq`), and
`km_pg` / `km_po` / `km_p0` peeling macros shared across `LimbAddKernelLemmas`,
`ScanKernelDecLemmas`, `ScanKernelLemmas`, and `SortShiftKernelLemmas` without synthesizing
`Instr.match_*` splitters in `.olean` files (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-! ## 1. Core `Option` & `ite` Peeling Combinators -/

public theorem km_none_elim {α : Type} {P : Prop} {d : α} (h : (none : Option α) = some d) : P :=
  nomatch h

public theorem km_ite_none {c : Bool} {α : Type} {e : Option α} {d : α}
    (h : (if c then none else e) = some d) : c = false ∧ e = some d := by
  cases c with | true => cases h | false => exact ⟨rfl, h⟩

public theorem km_opt_bind {α β : Type} {o : Option α} {f : α → Option β} {d : β}
    (h : (match o with | some v => f v | _ => none) = some d) :
    ∃ v, o = some v ∧ f v = some d := by
  cases o with | none => cases h | some v => exact ⟨v, rfl, h⟩

public theorem km_ite_bind {c : Bool} {α : Type} {t : Option α} {d : α}
    (h : (if c then t else none) = some d) : c = true ∧ t = some d := by
  cases c with | false => cases h | true => exact ⟨rfl, h⟩

public theorem km_prop_ite {P : Prop} [Decidable P] {α : Type} {t : Option α} {d : α}
    (h : (if P then t else none) = some d) : P ∧ t = some d := by
  by_cases hp : P
  · rw [ite_eq_left hp] at h; exact ⟨hp, h⟩
  · rw [ite_eq_right hp] at h; cases h

public theorem km_ite_some {c : Bool} {α : Type} {x y : α}
    (h : (if c then some x else none) = some y) : c = true ∧ x = y := by
  cases c with | false => cases h | true => exact ⟨rfl, Option.some.inj h⟩

public theorem km_and_eq_true_left {a b : Bool} (h : (a && b) = true) : a = true :=
  (Bool.and_eq_true a b).mp h |>.1

public theorem km_and_eq_true_right {a b : Bool} (h : (a && b) = true) : b = true :=
  (Bool.and_eq_true a b).mp h |>.2

public theorem km_beq_right {α : Type} [BEq α] [LawfulBEq α] {x : Bool} {a b : α}
    (h : (x && (a == b)) = true) : a = b :=
  beq_iff_eq.mp (km_and_eq_true_right h)

public theorem km_bind1 {α β : Type} {o : Option α} {f : α → Option β} {y : β} {R : Prop}
    (h : (o >>= f) = some y) (k : ∀ a, o = some a → f a = some y → R) : R := by
  cases o with | none => cases h | some a => exact k a rfl h

public theorem km_bind2 {α₁ α₂ β : Type} {o : Option (α₁ × α₂)} {f : α₁ × α₂ → Option β}
    {y : β} {R : Prop} (h : (o >>= f) = some y)
    (k : ∀ a₁ a₂, o = some (a₁, a₂) → f (a₁, a₂) = some y → R) : R := by
  cases o with | none => cases h | some p => rcases p with ⟨a₁, a₂⟩; exact k a₁ a₂ rfl h

public theorem km_bind3 {α₁ α₂ α₃ β : Type} {o : Option (α₁ × α₂ × α₃)}
    {f : α₁ × α₂ × α₃ → Option β} {y : β} {R : Prop} (h : (o >>= f) = some y)
    (k : ∀ a₁ a₂ a₃, o = some (a₁, a₂, a₃) → f (a₁, a₂, a₃) = some y → R) : R := by
  cases o with | none => cases h | some p => rcases p with ⟨a₁, a₂, a₃⟩; exact k a₁ a₂ a₃ rfl h

public theorem km_bind4 {α₁ α₂ α₃ α₄ β : Type} {o : Option (α₁ × α₂ × α₃ × α₄)}
    {f : α₁ × α₂ × α₃ × α₄ → Option β} {y : β} {R : Prop} (h : (o >>= f) = some y)
    (k : ∀ a₁ a₂ a₃ a₄, o = some (a₁, a₂, a₃, a₄) → f (a₁, a₂, a₃, a₄) = some y → R) : R := by
  cases o with
  | none => cases h
  | some p => rcases p with ⟨a₁, a₂, a₃, a₄⟩; exact k a₁ a₂ a₃ a₄ rfl h

public theorem km_bind5 {α₁ α₂ α₃ α₄ α₅ β : Type} {o : Option (α₁ × α₂ × α₃ × α₄ × α₅)}
    {f : α₁ × α₂ × α₃ × α₄ × α₅ → Option β} {y : β} {R : Prop} (h : (o >>= f) = some y)
    (k : ∀ a₁ a₂ a₃ a₄ a₅, o = some (a₁, a₂, a₃, a₄, a₅) →
      f (a₁, a₂, a₃, a₄, a₅) = some y → R) : R := by
  cases o with
  | none => cases h
  | some p => rcases p with ⟨a₁, a₂, a₃, a₄, a₅⟩; exact k a₁ a₂ a₃ a₄ a₅ rfl h

public theorem km_peel_opt {α β : Type} {f : Option α → Option β} {x : Option α} {d : β}
    {R : Prop} (hn : f none = none) (k : ∀ v, x = some v → f (some v) = some d → R) :
    ∀ o, x = o → f o = some d → R := by
  rintro (_ | v) rfl h; · rw [hn] at h; cases h
  exact k v rfl h

public theorem km_dn {α : Type} {Q : Prop} [Decidable Q] {t : Q → Option α}
    (h : ∀ (hq : Q), t hq = none) : dite Q t (fun _ => none) = none :=
  if hq : Q then (dite_eq_left hq).trans (h hq) else dite_eq_right hq

public theorem km_peel_g {α β : Type} {f : Option Instr → Option α} {x : Option Instr} {d : α}
    {R : Prop} (p : Instr → Option β) (hn : f none = none)
    (hd : ∀ ins, p ins = none → f (some ins) = none)
    (k : ∀ ins v, x = some ins → p ins = some v → f (some ins) = some d → R) :
    ∀ o, x = o → f o = some d → R := by
  rintro (_ | ins) rfl h; · rw [hn] at h; cases h
  cases hp : p ins with
  | none => rw [hd ins hp] at h; cases h
  | some v => exact k ins v rfl hp h

public theorem km_eq1 {α β : Type} {a b : α} [BEq α] [LawfulBEq α] {x y : β}
    (h : (if a == b then some x else none) = some y) : a = b ∧ x = y :=
  let ⟨hc, hq⟩ := km_ite_some h; ⟨beq_iff_eq.mp hc, hq⟩

public theorem km_eq2 {α β γ : Type} {a b : α} [BEq α] [LawfulBEq α]
    {c d : γ} [BEq γ] [LawfulBEq γ] {x y : β}
    (h : (if (a == b && c == d) then some x else none) = some y) : (a = b ∧ c = d) ∧ x = y :=
  let ⟨hc, hq⟩ := km_ite_some h; let ⟨h1, h2⟩ := Bool.and_eq_true .. |>.mp hc
  ⟨⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩, hq⟩

/-! ## 2. Shared `Instr` Pattern Extractors -/

public abbrev kmAny (i : Instr) : Option Instr := some i
public theorem kmAny_eq {i j : Instr} (h : kmAny i = some j) : i = j := Option.some.inj h

public abbrev kmMov : Instr → Option (Slot × Slot)
  | .mov d a => some (d, a) | _ => none
public theorem kmMov_eq {i d a} : kmMov i = some (d, a) → i = .mov d a := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨⟩ := Option.some.inj h; rfl

public abbrev kmMovI0 : Instr → Option Slot
  | .movI d m => if m == 0 then some d else none | _ => none
public theorem kmMovI0_eq {i d} : kmMovI0 i = some d → i = .movI d 0 := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨rfl, rfl⟩ := km_eq1 h; rfl

public abbrev kmShlI : Instr → Option (Slot × Slot × UInt8 × UInt64)
  | .shlI d a s m => some (d, a, s, m) | _ => none
public theorem kmShlI_eq {i d a s m} : kmShlI i = some (d, a, s, m) → i = .shlI d a s m := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨⟩ := Option.some.inj h; rfl

public abbrev kmShlI3 : Instr → Option (Slot × Slot)
  | .shlI d a s m => if s == 3 && m == 0xffffffffffffffff then some (d, a) else none | _ => none
public theorem kmShlI3_eq {i d a} :
    kmShlI3 i = some (d, a) → i = .shlI d a 3 0xffffffffffffffff := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨⟨rfl, rfl⟩, ⟨⟩⟩ := km_eq2 h; rfl

public abbrev kmLshrI : Instr → Option (Slot × Slot × UInt8)
  | .lshrI d a s => some (d, a, s) | _ => none
public theorem kmLshrI_eq {i d a s} : kmLshrI i = some (d, a, s) → i = .lshrI d a s := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨⟩ := Option.some.inj h; rfl

public abbrev kmLshrI1 : Instr → Option (Slot × Slot)
  | .lshrI d a s => if s == 1 then some (d, a) else none | _ => none
public theorem kmLshrI1_eq {i d a} : kmLshrI1 i = some (d, a) → i = .lshrI d a 1 := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨rfl, ⟨⟩⟩ := km_eq1 h; rfl

public abbrev kmAddM64 : Instr → Option (Slot × Slot × Slot)
  | .addM d a b m => if m == 0xffffffffffffffff then some (d, a, b) else none | _ => none
public theorem kmAddM64_eq {i d a b} :
    kmAddM64 i = some (d, a, b) → i = .addM d a b 0xffffffffffffffff := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨rfl, ⟨⟩⟩ := km_eq1 h; rfl

public abbrev kmAddI1 : Instr → Option (Slot × Slot × UInt64)
  | .addI d a imm m => if imm == 1 then some (d, a, m) else none | _ => none
public theorem kmAddI1_eq {i d a m} : kmAddI1 i = some (d, a, m) → i = .addI d a 1 m := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨rfl, ⟨⟩⟩ := km_eq1 h; rfl

public abbrev kmAddI1_64 : Instr → Option (Slot × Slot)
  | .addI d a k m => if k == 1 && m == 0xffffffffffffffff then some (d, a) else none | _ => none
public theorem kmAddI1_64_eq {i d a} :
    kmAddI1_64 i = some (d, a) → i = .addI d a 1 0xffffffffffffffff := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨⟨rfl, rfl⟩, ⟨⟩⟩ := km_eq2 h; rfl

public abbrev kmSubI1 : Instr → Option (Slot × Slot × UInt64)
  | .subI d a k m => if k == 1 then some (d, a, m) else none | _ => none
public theorem kmSubI1_eq {i d a m} : kmSubI1 i = some (d, a, m) → i = .subI d a 1 m := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨rfl, ⟨⟩⟩ := km_eq1 h; rfl

public abbrev kmSubI64 (k : UInt64) : Instr → Option (Slot × Slot)
  | .subI d a imm m =>
    if imm == k && m == 0xffffffffffffffff then some (d, a) else none
  | _ => none
public theorem kmSubI64_eq {k : UInt64} {i d a} :
    kmSubI64 k i = some (d, a) → i = .subI d a k 0xffffffffffffffff := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨⟨rfl, rfl⟩, ⟨⟩⟩ := km_eq2 h; rfl

public abbrev kmMulI10 : Instr → Option (Slot × Slot)
  | .mulI d a k m => if k == 10 && m == 0xffffffffffffffff then some (d, a) else none | _ => none
public theorem kmMulI10_eq {i d a} :
    kmMulI10 i = some (d, a) → i = .mulI d a 10 0xffffffffffffffff := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨⟨rfl, rfl⟩, ⟨⟩⟩ := km_eq2 h; rfl

public abbrev kmAnd : Instr → Option (Slot × Slot × Slot)
  | .and d a b => some (d, a, b) | _ => none
public theorem kmAnd_eq {i d a b} : kmAnd i = some (d, a, b) → i = .and d a b := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨⟩ := Option.some.inj h; rfl

public abbrev kmOr : Instr → Option (Slot × Slot × Slot)
  | .or d a b => some (d, a, b) | _ => none
public theorem kmOr_eq {i d a b} : kmOr i = some (d, a, b) → i = .or d a b := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨⟩ := Option.some.inj h; rfl

public abbrev kmCmp0 : Instr → Option (Slot × Slot × Slot × UInt8)
  | .cmp c d a b sh => if c == 0 then some (d, a, b, sh) else none | _ => none
public theorem kmCmp0_eq {i d a b sh} : kmCmp0 i = some (d, a, b, sh) → i = .cmp 0 d a b sh := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨rfl, ⟨⟩⟩ := km_eq1 h; rfl

public abbrev kmCmpI_c (c0 : CmpCode) : Instr → Option (Slot × Slot × UInt64 × UInt8)
  | .cmpI c d a imm sh => if c == c0 then some (d, a, imm, sh) else none | _ => none
public theorem kmCmpI_c_eq {c0 : CmpCode} {i d a imm sh} :
    kmCmpI_c c0 i = some (d, a, imm, sh) → i = .cmpI c0 d a imm sh := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨rfl, ⟨⟩⟩ := km_eq1 h; rfl

public abbrev kmCmpI_ci (c0 : CmpCode) (imm0 : UInt64) : Instr → Option (Slot × Slot × UInt8)
  | .cmpI c d a imm sh => if c == c0 && imm == imm0 then some (d, a, sh) else none | _ => none
public theorem kmCmpI_ci_eq {c0 : CmpCode} {imm0 : UInt64} {i d a sh} :
    kmCmpI_ci c0 imm0 i = some (d, a, sh) → i = .cmpI c0 d a imm0 sh := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨⟨rfl, rfl⟩, ⟨⟩⟩ := km_eq2 h; rfl

public abbrev kmLd1_255 : Instr → Option (Slot × Slot)
  | .ld1 d a m => if m == 255 then some (d, a) else none | _ => none
public theorem kmLd1_255_eq {i d a} : kmLd1_255 i = some (d, a) → i = .ld1 d a 255 := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨rfl, ⟨⟩⟩ := km_eq1 h; rfl

public abbrev kmLd8_64 : Instr → Option (Slot × Slot)
  | .ld8 d a m => if m == 0xffffffffffffffff then some (d, a) else none | _ => none
public theorem kmLd8_64_eq {i d a} :
    kmLd8_64 i = some (d, a) → i = .ld8 d a 0xffffffffffffffff := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨rfl, ⟨⟩⟩ := km_eq1 h; rfl

public abbrev kmLd4x0 : Instr → Option (Slot × Slot × Slot)
  | .ld4x d b j dp m => if dp == 0 && m == 0xffffffff then some (d, b, j) else none | _ => none
public theorem kmLd4x0_eq {i d b j} :
    kmLd4x0 i = some (d, b, j) → i = .ld4x d b j 0 0xffffffff := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨⟨rfl, rfl⟩, ⟨⟩⟩ := km_eq2 h; rfl

public abbrev kmLd8x0 : Instr → Option (Slot × Slot × Slot)
  | .ld8x d b j dp m =>
    if dp == 0 && m == 0xffffffffffffffff then some (d, b, j) else none
  | _ => none
public theorem kmLd8x0_eq {i d b j} :
    kmLd8x0 i = some (d, b, j) → i = .ld8x d b j 0 0xffffffffffffffff := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨⟨rfl, rfl⟩, ⟨⟩⟩ := km_eq2 h; rfl

public abbrev kmSt8 : Instr → Option (Slot × Slot)
  | .st8 v a => some (v, a) | _ => none
public theorem kmSt8_eq {i v a} : kmSt8 i = some (v, a) → i = .st8 v a := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨⟩ := Option.some.inj h; rfl

public abbrev kmSt4x0 : Instr → Option (Slot × Slot × Slot)
  | .st4x v b j dp => if dp == 0 then some (v, b, j) else none | _ => none
public theorem kmSt4x0_eq {i v b j} : kmSt4x0 i = some (v, b, j) → i = .st4x v b j 0 := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨rfl, ⟨⟩⟩ := km_eq1 h; rfl

public abbrev kmJmp : Instr → Option UInt32
  | .jmp t => some t | _ => none
public theorem kmJmp_eq {i t} : kmJmp i = some t → i = .jmp t := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨⟩ := Option.some.inj h; rfl

public abbrev kmJnz : Instr → Option (Slot × UInt32)
  | .jnz c t => some (c, t) | _ => none
public theorem kmJnz_eq {i c t} : kmJnz i = some (c, t) → i = .jnz c t := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨⟩ := Option.some.inj h; rfl

public abbrev kmJeq : Instr → Option (Slot × Slot × UInt32)
  | .jeq a b t => some (a, b, t) | _ => none
public theorem kmJeq_eq {i a b t} : kmJeq i = some (a, b, t) → i = .jeq a b t := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨⟩ := Option.some.inj h; rfl

public abbrev kmJeqI0 : Instr → Option (Slot × UInt32)
  | .jeqI a imm t => if imm == 0 then some (a, t) else none | _ => none
public theorem kmJeqI0_eq {i a t} : kmJeqI0 i = some (a, t) → i = .jeqI a 0 t := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨rfl, ⟨⟩⟩ := km_eq1 h; rfl

public abbrev kmJneI : Instr → Option (Slot × UInt64 × UInt32)
  | .jneI a imm t => some (a, imm, t) | _ => none
public theorem kmJneI_eq {i a imm t} : kmJneI i = some (a, imm, t) → i = .jneI a imm t := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨⟩ := Option.some.inj h; rfl

public abbrev kmJult : Instr → Option (Slot × Slot × UInt32)
  | .jult a b t => some (a, b, t) | _ => none
public theorem kmJult_eq {i a b t} : kmJult i = some (a, b, t) → i = .jult a b t := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨⟩ := Option.some.inj h; rfl

public abbrev kmJuge : Instr → Option (Slot × Slot × UInt32)
  | .juge a b t => some (a, b, t) | _ => none
public theorem kmJuge_eq {i a b t} : kmJuge i = some (a, b, t) → i = .juge a b t := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨⟩ := Option.some.inj h; rfl

public abbrev kmIncjlt : Instr → Option (Slot × Slot × UInt32)
  | .incjlt a b t => some (a, b, t) | _ => none
public theorem kmIncjlt_eq {i a b t} : kmIncjlt i = some (a, b, t) → i = .incjlt a b t := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨⟩ := Option.some.inj h; rfl

public abbrev kmAddc64 : Instr → Option (Slot × Slot × Slot × Slot × Slot)
  | .addc d0 d1 a b c n m =>
    if n == 64 && m == 0xffffffffffffffff then some (d0, d1, a, b, c) else none
  | _ => none
public theorem kmAddc64_eq {i d0 d1 a b c} :
    kmAddc64 i = some (d0, d1, a, b, c) → i = .addc d0 d1 a b c 64 0xffffffffffffffff := by
  (induction i <;> intro h <;> try exact km_none_elim h); obtain ⟨⟨rfl, rfl⟩, ⟨⟩⟩ := km_eq2 h; rfl

/-! ## 3. Shared `Instr`-Peeling Tactic Macros -/

public section

macro "km_p0 " o:ident h:ident : tactic =>
  `(tactic| (rcases $o:ident with _ | ins_tmp; · exact km_none_elim $h:ident
             cases ins_tmp <;> try exact km_none_elim $h:ident))

macro "km_pg " e:term " , " p:term " , " peq:term " => "
    v:rintroPat " , " h:ident : tactic =>
  `(tactic| ((try dsimp only); generalize h_g : $e = o_g; revert o_g h_g
             refine km_peel_g $p (Eq.refl none)
               (by intro ins; induction ins <;> intro hp <;>
                   first | exact Eq.refl none |
                     (repeat' (first | exact km_none_elim hp.symm |
                                 (apply km_dn; intro h_eq; subst h_eq)))) ?_
             rintro ins_g $v $h:ident hp_g; have he_g := $peq hp_g; subst ins_g; clear hp_g))

macro "km_po " e:term " => " v:rintroPat " , " h:ident : tactic =>
  `(tactic| ((try (set_option smartUnfolding true in conv => arg 1; lhs; whnf))
             (try dsimp only); generalize h_o : $e = o_o; revert o_o h_o
             refine km_peel_opt (Eq.refl none) ?_; rintro $v $h:ident))

end

end LeanQbe.T.FastInterp
