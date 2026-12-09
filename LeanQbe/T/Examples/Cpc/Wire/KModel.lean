/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Wire.KModelCore
import Init.Omega

/-!
# Kernel-Fast `CPC1` Model & `evalNodesK` Proofs (`Cpc.Wire.KModel`)

Re-exports `Cpc.Wire.KModelCore` (`BinTrie`, `dacFoldK`, `KModel`, `ValK`, `fitsK`, `romSliceK`,
`evalNodesK`, `SizedBytes`) and provides the `<= std3` specification and equivalence theorems.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Wire

open LeanQbe.T.Native
open LeanQbe.T.Examples.Cpc.SmtLib2

universe u

/-! ## 6. `BinTrie`, `dacFoldK`, Bit-Stream, `romSliceK`, & `fitsK` Theorems (`<= std3`) -/


public theorem condK_true {α : Sort u} (t f : α) : condK true t f = t := rfl
public theorem condK_false {α : Sort u} (t f : α) : condK false t f = f := rfl
public theorem andK_eq_and (a b : Bool) : andK a b = (a && b) := by cases a <;> cases b <;> rfl
public theorem notK_eq_not (a : Bool) : notK a = !a := by cases a <;> rfl

public theorem evalBlock0K_eq_mux16K (tm₀ : TheoryModel) (lo : Nat)
    (vals₀ : List (DynVal tm₀.R tm₀.U tm₀.D)) :
    evalBlock0K tm₀ lo vals₀ =
      (mux16K (α := ∀ (tm : TheoryModel),
          List (DynVal tm.R tm.U tm.D) → Option (DynVal tm.R tm.U tm.D)) lo
        (fun _ _ => none) (fun _ _ => none) (fun _ _ => some ⟨.bool, True⟩)
        (fun _ _ => some ⟨.bool, False⟩) (fun _ _ => none) (fun _ _ => none)
        (fun _ _ => none) (fun _ _ => none)
        (fun _ v => match castDynListFast? .bool v with
          | some [P] => some ⟨.bool, Ops.Core.smtNot P⟩ | _ => none)
        (fun _ v => match castDynListFast? .bool v with
          | some ps => some ⟨.bool, foldLeft1K Ops.Core.smtAnd True ps⟩ | none => none)
        (fun _ v => match castDynListFast? .bool v with
          | some ps => some ⟨.bool, foldLeft1K Ops.Core.smtOr False ps⟩ | none => none)
        (fun _ v => match castDynListFast? .bool v with
          | some ps => some ⟨.bool, foldLeft1K Ops.Core.smtXor False ps⟩ | none => none)
        (fun _ v => match castDynListFast? .bool v with
          | some [P, Q] => some ⟨.bool, Ops.Core.smtImp P Q⟩ | _ => none)
        (fun _ v => match v with
          | ⟨σ, _⟩ :: _ => match castDynListFast? σ v with
            | some [a, b] => some ⟨.bool, a = b⟩
            | some xs => some ⟨.bool, Ops.Core.smtEqChain xs⟩ | none => none
          | [] => none)
        (fun _ v => match v with
          | ⟨σ, _⟩ :: _ => match castDynListFast? σ v with
            | some xs => some ⟨.bool, Ops.Core.smtDistinct xs⟩ | none => none
          | [] => none)
        (fun _ v => match v with
          | [dvC, ⟨σ, t⟩, dvE] => match castDynToSort? .bool dvC, castDynToSort? σ dvE with
            | some c, some e => some ⟨σ, Ops.Core.smtIte c t e⟩ | _, _ => none
          | _ => none)) tm₀ vals₀ := rfl

public theorem evalPureOpK_eq_mux16K (tm₀ : TheoryModel) (natTrie₀ : BinTrie (Option Nat))
    (opCode : Nat) (declSort₀ : SmtSort) (children₀ : List Nat)
    (vals₀ : List (DynVal tm₀.R tm₀.U tm₀.D)) :
    evalPureOpK tm₀ natTrie₀ opCode declSort₀ children₀ vals₀ =
      condK (Nat.beq (Nat.shiftRight opCode 8) 0)
        ((mux16K (α := ∀ (tm : TheoryModel), BinTrie (Option Nat) → Nat → SmtSort → List Nat →
            List (DynVal tm.R tm.U tm.D) → Option (DynVal tm.R tm.U tm.D))
          (Nat.shiftRight opCode 4)
          (fun tm _ lo _ _ vals => evalBlock0K tm lo vals) (fun _ _ _ _ _ _ => none)
          (fun tm _ lo _ _ vals => evalBlock2K tm lo vals)
          (fun tm _ lo _ _ vals => evalBlock3K tm lo vals)
          (fun tm _ lo _ _ vals => evalBlock4K tm lo vals)
          (fun tm nt lo _ ch vals => evalBlock5K tm nt lo ch vals)
          (fun tm nt lo _ ch vals => evalBlock6K tm nt lo ch vals)
          (fun _ _ _ _ _ _ => none)
          (fun tm _ lo ds _ vals => evalBlock89BK tm 8 lo ds vals)
          (fun tm _ lo ds _ vals => evalBlock89BK tm 9 lo ds vals)
          (fun _ _ _ _ _ _ => none)
          (fun tm _ lo ds _ vals => evalBlock89BK tm 11 lo ds vals)
          (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none)
          (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none))
          tm₀ natTrie₀ (Nat.land opCode 15) declSort₀ children₀ vals₀) none := rfl
public theorem nat_beq_true_iff (a b : Nat) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩

public theorem nat_beq_false_iff (a b : Nat) : Nat.beq a b = false ↔ a ≠ b := by
  refine ⟨fun h heq => by subst heq; simp at h, fun hne => ?_⟩
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) hne

public theorem natLeK_eq_true_iff (a b : Nat) : natLeK a b = true ↔ a ≤ b := by
  change Nat.beq (a - b) 0 = true ↔ a ≤ b; rw [nat_beq_true_iff]; omega
public theorem natLeK_eq_false_iff (a b : Nat) : natLeK a b = false ↔ b < a := by
  change Nat.beq (a - b) 0 = false ↔ b < a; rw [nat_beq_false_iff]; omega
public theorem natLtK_eq_true_iff (a b : Nat) : natLtK a b = true ↔ a < b := by
  change Nat.beq ((a + 1) - b) 0 = true ↔ a < b; rw [nat_beq_true_iff]; omega

public theorem align8K_eq_align8 (n : Nat) : align8K n = align8 n := by
  unfold align8K align8; change 8 * ((n + 7) >>> 3) = ((n + 7) / 8) * 8
  rw [Nat.shiftRight_eq_div_pow]; exact Nat.mul_comm _ _

public theorem smtSortBeq_eq_true_iff (s1 s2 : SmtSort) :
    smtSortBeq s1 s2 = true ↔ s1 = s2 := by
  induction s1 generalizing s2 with
  | bool | int | real | char | regLan =>
    cases s2 <;> first
      | exact ⟨fun _ => rfl, fun _ => rfl⟩
      | exact ⟨fun h => False.elim (Bool.false_ne_true h), fun h => (by cases h)⟩
  | bv w1 =>
    cases s2 with
    | bv w2 =>
      change Nat.beq w1 w2 = true ↔ SmtSort.bv w1 = SmtSort.bv w2
      rw [nat_beq_true_iff]
      exact ⟨congrArg SmtSort.bv, fun h => (by cases h; rfl)⟩
    | _ => exact ⟨fun h => False.elim (Bool.false_ne_true h), fun h => (by cases h)⟩
  | usort w1 =>
    cases s2 with
    | usort w2 =>
      change Nat.beq w1 w2 = true ↔ SmtSort.usort w1 = SmtSort.usort w2
      rw [nat_beq_true_iff]
      exact ⟨congrArg SmtSort.usort, fun h => (by cases h; rfl)⟩
    | _ => exact ⟨fun h => False.elim (Bool.false_ne_true h), fun h => (by cases h)⟩
  | dt w1 =>
    cases s2 with
    | dt w2 =>
      change Nat.beq w1 w2 = true ↔ SmtSort.dt w1 = SmtSort.dt w2
      rw [nat_beq_true_iff]
      exact ⟨congrArg SmtSort.dt, fun h => (by cases h; rfl)⟩
    | _ => exact ⟨fun h => False.elim (Bool.false_ne_true h), fun h => (by cases h)⟩
  | array i1 e1 ihI ihE =>
    cases s2 with
    | array i2 e2 =>
      change andK (smtSortBeq i1 i2) (smtSortBeq e1 e2) = true ↔
        SmtSort.array i1 e1 = SmtSort.array i2 e2
      rw [andK_eq_and, Bool.and_eq_true, ihI, ihE, SmtSort.array.injEq]
    | _ => exact ⟨fun h => False.elim (Bool.false_ne_true h), fun h => (by cases h)⟩
  | seq e1 ihE =>
    cases s2 with
    | seq e2 =>
      change smtSortBeq e1 e2 = true ↔ SmtSort.seq e1 = SmtSort.seq e2
      rw [ihE, SmtSort.seq.injEq]
    | _ => exact ⟨fun h => False.elim (Bool.false_ne_true h), fun h => (by cases h)⟩

private theorem smtSortEq?_self (s : SmtSort) : smtSortEq? s s = some (PLift.up rfl) := by
  induction s with
  | bool | int | real | char | regLan => rfl
  | bv w | usort w | dt w =>
    dsimp only [smtSortEq?]; split
    · rfl
    · rename_i h; rw [Nat.beq_refl] at h; cases h
  | array _ _ ihI ihE => dsimp only [smtSortEq?] at ihI ihE ⊢; rw [ihI, ihE]
  | seq _ ihE => dsimp only [smtSortEq?] at ihE ⊢; rw [ihE]

public theorem castDynToSort?_eq_castDynVal? {R : Type} {U D : Nat → Type}
    (σ : SmtSort) (dv : DynVal R U D) :
    castDynToSort? σ dv = castDynVal? σ dv := by
  rcases dv with ⟨σ', v⟩; unfold castDynToSort? castDynVal?; dsimp only
  cases h : smtSortEq? σ' σ with
  | some p => rcases p with ⟨hp⟩; subst hp; simp
  | none =>
    have hne : σ' ≠ σ := fun heq => by subst heq; rw [smtSortEq?_self] at h; cases h
    simp [hne]

public theorem castDynListFast?_eq_castDynList? {R : Type} {U D : Nat → Type}
    (σ : SmtSort) (dvs : List (DynVal R U D)) :
    castDynListFast? σ dvs = castDynList? σ dvs := by
  induction dvs with
  | nil => rfl
  | cons dv dvs ih =>
    change Option.rec (motive := fun _ => Option (List (Value R U D σ))) none
      (fun x => Option.rec (motive := fun _ => Option (List (Value R U D σ))) none
        (fun xs => some (x :: xs)) (castDynListFast? σ dvs)) (castDynToSort? σ dv) =
      Option.bind (castDynVal? σ dv) (fun x =>
        Option.bind (castDynList? σ dvs) (fun xs => some (x :: xs)))
    rw [castDynToSort?_eq_castDynVal?]
    cases castDynVal? σ dv with
    | none => rfl | some _ => rw [ih]; cases castDynList? σ dvs <;> rfl

public theorem castDynArgsFast?_eq_castDynArgs? {R : Type} {U D : Nat → Type}
    (dom : List SmtSort) (dvs : List (DynVal R U D)) :
    castDynArgsFast? dom dvs = castDynArgs? dom dvs := by
  induction dom generalizing dvs with
  | nil => cases dvs <;> rfl
  | cons σ σs ih =>
    cases dvs with
    | nil => rfl
    | cons dv dvs =>
      change Option.rec (motive := fun _ => Option (ArgsVal R U D (σ :: σs))) none
        (fun x => Option.rec (motive := fun _ => Option (ArgsVal R U D (σ :: σs))) none
          (fun tail => some (.cons x tail)) (castDynArgsFast? σs dvs)) (castDynToSort? σ dv) =
        Option.bind (castDynVal? σ dv) (fun x =>
          Option.bind (castDynArgs? σs dvs) (fun tail => some (.cons x tail)))
      rw [castDynToSort?_eq_castDynVal?]
      cases castDynVal? σ dv with
      | none => rfl | some _ => rw [ih dvs]; cases castDynArgs? σs dvs <;> rfl

/-! ### `BinTrie` Lookup/Insert Specification -/

private theorem land1_eq_mod2 (n : Nat) : Nat.land n 1 = n % 2 := by
  change n &&& (2 ^ 1 - 1) = n % 2
  exact Nat.and_two_pow_sub_one_eq_mod n 1

private theorem shr1_eq_div2 (n : Nat) : Nat.shiftRight n 1 = n / 2 := by
  change n >>> 1 = n / 2
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]

public theorem BinTrie.getK_empty {α : Type u} (dflt : α) (j : Nat) :
    BinTrie.getK dflt .empty j = dflt := rfl

public theorem BinTrie.getK_node_split {α : Type u} (dflt w : α) (l r : BinTrie α) (j : Nat) :
    BinTrie.getK dflt (.node w l r) j =
      if j = 0 then w
      else if j % 2 = 0 then BinTrie.getK dflt l (j / 2) else BinTrie.getK dflt r (j / 2) := by
  by_cases hj : j = 0
  · subst hj; rfl
  · have hb0 : Nat.beq j 0 = false := (nat_beq_false_iff j 0).mpr hj
    change Bool.rec (motive := fun _ => α)
      (Bool.rec (motive := fun _ => α) (BinTrie.getK dflt r (Nat.shiftRight j 1))
        (BinTrie.getK dflt l (Nat.shiftRight j 1)) (Nat.beq (Nat.land j 1) 0))
      w (Nat.beq j 0) = _
    rw [hb0, shr1_eq_div2]; dsimp only
    by_cases hev : j % 2 = 0
    · rw [(nat_beq_true_iff _ _).mpr (by rw [land1_eq_mod2]; exact hev)]; simp [hj, hev]
    · rw [(nat_beq_false_iff _ _).mpr (by rw [land1_eq_mod2]; omega)]; simp [hj, hev]

private theorem setAuxK_succ_zero {α : Type u} (dflt v : α) (d : Nat) (t : BinTrie α) :
    BinTrie.setAuxK dflt v (d + 1) 0 t =
      match t with | .empty => .node v .empty .empty | .node _ l r => .node v l r := by
  cases t <;> rfl

private theorem setAuxK_succ_branch {α : Type u} (dflt v : α) (d i : Nat) (t : BinTrie α)
    (hi : i ≠ 0) :
    BinTrie.setAuxK dflt v (d + 1) i t =
      if i % 2 = 0 then match t with
        | .empty => .node dflt (BinTrie.setAuxK dflt v d (i / 2) .empty) .empty
        | .node w l r => .node w (BinTrie.setAuxK dflt v d (i / 2) l) r
      else match t with
        | .empty => .node dflt .empty (BinTrie.setAuxK dflt v d (i / 2) .empty)
        | .node w l r => .node w l (BinTrie.setAuxK dflt v d (i / 2) r) := by
  have hb0 : Nat.beq i 0 = false := (nat_beq_false_iff i 0).mpr hi
  cases t with
  | empty =>
    change Bool.rec (motive := fun _ => BinTrie α) (Bool.rec (motive := fun _ => BinTrie α)
      (.node dflt .empty (BinTrie.setAuxK dflt v d (Nat.shiftRight i 1) .empty))
      (.node dflt (BinTrie.setAuxK dflt v d (Nat.shiftRight i 1) .empty) .empty)
      (Nat.beq (Nat.land i 1) 0)) (.node v .empty .empty) (Nat.beq i 0) = _
    rw [hb0, shr1_eq_div2, land1_eq_mod2]; dsimp only
    by_cases hev : i % 2 = 0
    · rw [(nat_beq_true_iff _ _).mpr hev]; simp [hev]
    · rw [(nat_beq_false_iff _ _).mpr hev]; simp [hev]
  | node w l r =>
    change Bool.rec (motive := fun _ => BinTrie α) (Bool.rec (motive := fun _ => BinTrie α)
      (.node w l (BinTrie.setAuxK dflt v d (Nat.shiftRight i 1) r))
      (.node w (BinTrie.setAuxK dflt v d (Nat.shiftRight i 1) l) r)
      (Nat.beq (Nat.land i 1) 0)) (.node v l r) (Nat.beq i 0) = _
    rw [hb0, shr1_eq_div2, land1_eq_mod2]; dsimp only
    by_cases hev : i % 2 = 0
    · rw [(nat_beq_true_iff _ _).mpr hev]; simp [hev]
    · rw [(nat_beq_false_iff _ _).mpr hev]; simp [hev]

public theorem BinTrie.getK_setAuxK {α : Type u} (dflt v : α) :
    ∀ (d i j : Nat) (t : BinTrie α), 1 ≤ d → i < 2 ^ (d - 1) →
      (BinTrie.setAuxK dflt v d i t).getK dflt j = if j = i then v else t.getK dflt j
  | 0, _, _, _, hd, _ => by omega
  | d + 1, i, j, t, _, hi => by
    by_cases hi0 : i = 0
    · subst hi0; rw [setAuxK_succ_zero]
      cases t <;> rw [BinTrie.getK_node_split] <;> (try rw [BinTrie.getK_node_split]) <;>
        (by_cases hj : j = 0 <;> simp [hj, BinTrie.getK_empty])
    · cases d with
      | zero => simp at hi; omega
      | succ m =>
        have hiDiv : i / 2 < 2 ^ ((m + 1) - 1) := by
          rw [Nat.add_sub_cancel]; have hi' : i < 2 ^ (m + 1) := by simpa using hi
          rw [Nat.pow_succ, Nat.mul_comm] at hi'; omega
        have stepChild (sub : BinTrie α) (_ : j % 2 = i % 2) (_ : j ≠ 0) :
            (BinTrie.setAuxK dflt v (m + 1) (i / 2) sub).getK dflt (j / 2) =
              if j = i then v else sub.getK dflt (j / 2) := by
          rw [BinTrie.getK_setAuxK dflt v (m + 1) (i / 2) (j / 2) sub (by omega) hiDiv]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji, show j / 2 ≠ i / 2 by omega]
        rw [setAuxK_succ_branch dflt v (m + 1) i t hi0]
        by_cases hj0 : j = 0
        · subst hj0; by_cases hev : i % 2 = 0 <;> simp only [hev, ↓reduceIte] <;>
            cases t <;> simp [BinTrie.getK_node_split, BinTrie.getK_empty, Ne.symm hi0]
        · by_cases hev : i % 2 = 0 <;> simp only [hev, ↓reduceIte] <;> cases t with
          | empty =>
            rw [BinTrie.getK_node_split, BinTrie.getK_empty]; by_cases hjev : j % 2 = 0
            · first | (simp [hj0, hjev, BinTrie.getK_empty, show j ≠ i by omega]; done)
                    | simpa [hj0, hjev, BinTrie.getK_empty] using stepChild .empty (by omega) hj0
            · first | (simp [hj0, hjev, BinTrie.getK_empty, show j ≠ i by omega]; done)
                    | simpa [hj0, hjev, BinTrie.getK_empty] using stepChild .empty (by omega) hj0
          | node w l r =>
            rw [BinTrie.getK_node_split, BinTrie.getK_node_split]; by_cases hjev : j % 2 = 0
            · first | (simp [hj0, hjev, show j ≠ i by omega]; done)
                    | simpa [hj0, hjev] using stepChild l (by omega) hj0
            · first | (simp [hj0, hjev, show j ≠ i by omega]; done)
                    | simpa [hj0, hjev] using stepChild r (by omega) hj0

public theorem BinTrie.getK_setK {α : Type u} (dflt v : α) {i : Nat} (hi : i < 2 ^ 32)
    (j : Nat) (t : BinTrie α) :
    (BinTrie.setK dflt v i t).getK dflt j = if j = i then v else t.getK dflt j :=
  BinTrie.getK_setAuxK dflt v 33 i j t (by decide) hi

/-! ### 8-Element Paged `BinTrie` Builder Specification -/

private theorem setTrie1K_eq {α : Type u} (dflt v : α) (t : BinTrie α) :
    setTrie1K v t = BinTrie.setAuxK dflt v 1 0 t := by cases t <;> rfl

private theorem setTrie2K_eq {α : Type u} (dflt v : α) {i : Nat} (hi : i < 2) (t : BinTrie α) :
    setTrie2K dflt v i t = BinTrie.setAuxK dflt v 2 i t := by
  match i, hi with
  | 0, _ => cases t <;> rfl
  | 1, _ => cases t with | empty => rfl | node _ _ _ => erw [setTrie2K, setTrie1K_eq dflt]; rfl

private theorem setTrie4K_eq {α : Type u} (dflt v : α) {i : Nat} (hi : i < 4) (t : BinTrie α) :
    setTrie4K dflt v i t = BinTrie.setAuxK dflt v 3 i t := by
  match i, hi with
  | 0, _ => cases t <;> rfl
  | 1, _ => cases t <;> (unfold setTrie4K; erw [setTrie2K_eq dflt v (i := 0) (by decide)]; rfl)
  | 2, _ | 3, _ =>
    cases t <;> (unfold setTrie4K; erw [setTrie2K_eq dflt v (i := 1) (by decide)]; rfl)

private theorem getK_setTrie8K {α : Type u} (dflt v : α) {i : Nat} (hi : i < 8)
    (j : Nat) (t : BinTrie α) :
    (setTrie8K dflt v i t).getK dflt j = if j = i then v else t.getK dflt j := by
  have heq : setTrie8K dflt v i t = BinTrie.setAuxK dflt v 4 i t := by
    match i, hi with
    | 0, _ => cases t <;> rfl
    | 1, _ => cases t <;> (unfold setTrie8K; erw [setTrie4K_eq dflt v (i := 0) (by decide)]; rfl)
    | 2, _ | 3, _ =>
      cases t <;> (unfold setTrie8K; erw [setTrie4K_eq dflt v (i := 1) (by decide)]; rfl)
    | 4, _ | 5, _ =>
      cases t <;> (unfold setTrie8K; erw [setTrie4K_eq dflt v (i := 2) (by decide)]; rfl)
    | 6, _ | 7, _ =>
      cases t <;> (unfold setTrie8K; erw [setTrie4K_eq dflt v (i := 3) (by decide)]; rfl)
  rw [heq]; exact BinTrie.getK_setAuxK dflt v 4 i j t (by decide) hi

private theorem shr3_eq_div8 (n : Nat) : Nat.shiftRight n 3 = n / 8 := by
  change n >>> 3 = n / 8; rw [Nat.shiftRight_eq_div_pow]

private theorem land7_eq_mod8 (n : Nat) : Nat.land n 7 = n % 8 := Nat.and_two_pow_sub_one_eq_mod n 3

private theorem projPageSlotK_getK {α : Type u} (dflt : α) (k : Nat)
    (pages : BinTrie (BinTrie α)) :
    ∀ hi : Nat, (projPageSlotK dflt k pages).getK dflt hi = (pages.getK .empty hi).getK dflt k := by
  induction pages with
  | empty => intro hi; rfl
  | node page l r ihL ihR =>
    intro hi; change (BinTrie.node (page.getK dflt k) (projPageSlotK dflt k l)
      (projPageSlotK dflt k r)).getK dflt hi = _
    rw [BinTrie.getK_node_split, BinTrie.getK_node_split]
    by_cases h0 : hi = 0
    · simp [h0]
    · by_cases hev : hi % 2 = 0 <;> simp [h0, hev, ihL, ihR]

private theorem interleaveTrieK_getK {α : Type u} (dflt : α) (tE tO : BinTrie α) (j : Nat) :
    (interleaveTrieK dflt tE tO).getK dflt j =
      if j % 2 = 0 then tE.getK dflt (j / 2) else tO.getK dflt (j / 2) := by
  unfold interleaveTrieK; rw [BinTrie.getK_node_split]; by_cases hj : j = 0 <;> simp [hj]

/-- Shape invariant of the 8-paged sequential `BinTrie (BinTrie α)` accumulator at step `k`. -/
@[expose] public def Paged8Wf {α : Type u} (k : Nat) (st : BinTrie (BinTrie α)) : Prop :=
  if k = 0 then st = .empty else ∃ cur pages, st = .node cur pages .empty

public theorem paged8_zero_wf {α : Type u} : Paged8Wf 0 (.empty : BinTrie (BinTrie α)) := rfl

public theorem paged8_push_wf {α : Type u} (dflt v : α) {k : Nat} {st : BinTrie (BinTrie α)}
    (hwf : Paged8Wf k st) : Paged8Wf (k + 1) (pagedPush8K dflt v k st) := by
  unfold Paged8Wf at hwf ⊢; simp only [Nat.succ_ne_zero, ↓reduceIte]
  by_cases hk : k = 0
  · subst hk; simp only [↓reduceIte] at hwf; subst hwf; exact ⟨_, _, rfl⟩
  · simp only [hk, ↓reduceIte] at hwf; rcases hwf with ⟨_, _, rfl⟩
    dsimp only [pagedPush8K]; rw [(nat_beq_false_iff k 0).mpr hk]
    cases Nat.beq (Nat.land k 7) 0 <;> exact ⟨_, _, rfl⟩

public theorem paged8_lookup_push {α : Type u} (dflt v : α) {k : Nat} {st : BinTrie (BinTrie α)}
    (hwf : Paged8Wf k st) (hk : k < 2 ^ 32) {c : Nat} (hc : c < k + 1) :
    pagedLookup8K dflt (Nat.shiftRight k 3) (pagedPush8K dflt v k st) c =
      if c = k then v else pagedLookup8K dflt (Nat.shiftRight (Nat.sub k 1) 3) st c := by
  by_cases hk0 : k = 0
  · subst hk0; obtain rfl : c = 0 := by omega
    have hst : st = .empty := hwf; subst hst; rfl
  · unfold Paged8Wf at hwf; simp only [hk0, ↓reduceIte] at hwf; rcases hwf with ⟨cur, pages, rfl⟩
    dsimp only [pagedPush8K, pagedLookup8K]
    rw [shr3_eq_div8, shr3_eq_div8, show Nat.sub k 1 = k - 1 from rfl, shr3_eq_div8,
      land7_eq_mod8, land7_eq_mod8, (nat_beq_false_iff k 0).mpr hk0]
    by_cases hmod0 : k % 8 = 0
    · rw [(nat_beq_true_iff _ _).mpr hmod0,
        show Nat.sub (k / 8) 1 = (k - 1) / 8 by change k / 8 - 1 = (k - 1) / 8; omega]
      dsimp only; by_cases hck : c = k
      · subst hck; rw [Nat.beq_refl]; dsimp only; rw [hmod0]; simp [BinTrie.getK_node_split]
      · rw [(nat_beq_false_iff (c / 8) (k / 8)).mpr (by omega)]; dsimp only
        rw [BinTrie.getK_setAuxK .empty cur 30 _ (c / 8) pages (by decide) (by omega)]
        by_cases hcp : c / 8 = (k - 1) / 8
        · simp [hcp, Nat.beq_refl, hck]
        · simp [hcp, (nat_beq_false_iff _ _).mpr hcp, hck]
    · rw [(nat_beq_false_iff _ _).mpr hmod0, show (k - 1) / 8 = k / 8 by omega]; dsimp only
      by_cases hcd : c / 8 = k / 8
      · rw [hcd, Nat.beq_refl]; dsimp only; rw [getK_setTrie8K dflt v (by omega) (c % 8) cur]
        by_cases hcm : c % 8 = k % 8
        · simp [show c = k by omega]
        · simp [hcm, show c ≠ k by omega]
      · rw [(nat_beq_false_iff _ _).mpr hcd]; simp [show c ≠ k by omega]

public theorem paged8_unpage_eq_lookup {α : Type u} (dflt : α) {n : Nat} {st : BinTrie (BinTrie α)}
    (hwf : Paged8Wf n st) (hn0 : n ≠ 0) (hn : n ≤ 2 ^ 32) {c : Nat} (hc : c < n) :
    (unpageState8K dflt n st).getK dflt c =
      pagedLookup8K dflt (Nat.shiftRight (Nat.sub n 1) 3) st c := by
  unfold Paged8Wf at hwf; simp only [hn0, ↓reduceIte] at hwf; rcases hwf with ⟨cur, pages, rfl⟩
  unfold unpageState8K; dsimp only [pagedLookup8K]
  repeat rw [interleaveTrieK_getK]
  repeat rw [projPageSlotK_getK]
  rw [show Nat.sub n 1 = n - 1 from rfl, shr3_eq_div8, shr3_eq_div8, land7_eq_mod8]
  have hgetP (slot : Nat) :
      ((BinTrie.setAuxK .empty cur 30 ((n - 1) / 8) pages).getK .empty (c / 8)).getK dflt slot =
        (Bool.rec (motive := fun _ => BinTrie α) (pages.getK .empty (c / 8)) cur
          (Nat.beq (c / 8) ((n - 1) / 8))).getK dflt slot := by
    rw [BinTrie.getK_setAuxK .empty cur 30 _ (c / 8) pages (by decide) (by omega)]
    by_cases hEq : c / 8 = (n - 1) / 8
    · simp [hEq, Nat.beq_refl]
    · simp [hEq, (nat_beq_false_iff _ _).mpr hEq]
  by_cases b0 : c % 2 = 0 <;> by_cases b1 : (c / 2) % 2 = 0 <;>
    by_cases b2 : ((c / 2) / 2) % 2 = 0 <;>
    simp only [b0, b1, b2, ↓reduceIte, show ((c / 2) / 2) / 2 = c / 8 by omega, hgetP] <;>
    congr 1 <;> omega

/-! ### `dacFoldK` & `dacFoldRightK` Equivalence to Sequential Folds -/

public theorem shiftRight_add_eq (x a b : Nat) :
    Nat.shiftRight (Nat.shiftRight x a) b = Nat.shiftRight x (a + b) := by
  change (x >>> a) >>> b = x >>> (a + b)
  simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_add]

public theorem land_pow_sub_one (s B : Nat) : Nat.land s (2 ^ B - 1) = s % 2 ^ B :=
  Nat.and_two_pow_sub_one_eq_mod s B

private theorem mask_double_ident (B : Nat) :
    Nat.mul (2 ^ B - 1) (Nat.add (2 ^ B - 1) 2) = 2 ^ (B + B) - 1 := by
  change (2 ^ B - 1) * ((2 ^ B - 1) + 2) = 2 ^ (B + B) - 1
  have h1 : (2 ^ B - 1) + 2 = 2 ^ B + 1 := by have : 1 ≤ 2 ^ B := Nat.one_le_two_pow; omega
  rw [Nat.pow_add, h1, Nat.mul_add, Nat.mul_one, Nat.sub_mul, Nat.one_mul]
  have hsq : 2 ^ B ≤ 2 ^ B * 2 ^ B := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos B); omega

private theorem mask512K_eq {n : Nat} (hn : n = 256 + 256) : mask512K = 2 ^ n - 1 := by
  unfold mask512K; dsimp only
  rw [show mask128K = 2 ^ 128 - 1 from rfl, mask_double_ident 128,
      show (128 + 128 : Nat) = 256 from rfl, mask_double_ident 256, ← hn]

private theorem mask_half_ident (B : Nat) :
    Nat.shiftRight (2 ^ (B + B) - 1) B = 2 ^ B - 1 := by
  change (2 ^ (B + B) - 1) >>> B = 2 ^ B - 1
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_add]
  have hpos : 0 < 2 ^ B := Nat.two_pow_pos B
  have hsq : 2 ^ B ≤ 2 ^ B * 2 ^ B := Nat.le_mul_of_pos_right _ hpos
  rw [show 2 ^ B * 2 ^ B - 1 = (2 ^ B - 1) * 2 ^ B + (2 ^ B - 1) by
    rw [Nat.sub_mul, Nat.one_mul]; omega,
    Nat.mul_comm (2 ^ B - 1) (2 ^ B), Nat.mul_add_div hpos,
    Nat.div_eq_of_lt (by omega : 2 ^ B - 1 < 2 ^ B), Nat.add_zero]

private theorem shiftRight_mul_add (s eb a : Nat) :
    Nat.shiftRight (Nat.shiftRight s eb) (eb * a) = Nat.shiftRight s (eb * (a + 1)) := by
  rw [shiftRight_add_eq, Nat.mul_add, Nat.mul_one, Nat.add_comm]

private theorem shiftRight_mod_two_pow (s eb B : Nat) (heB : eb ≤ B) :
    Nat.shiftRight (s % 2 ^ B) eb = (Nat.shiftRight s eb) % 2 ^ (B - eb) := by
  change (s % 2 ^ B) >>> eb = (s >>> eb) % 2 ^ (B - eb)
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    show 2 ^ B = 2 ^ (B - eb) * 2 ^ eb by rw [← Nat.pow_add, Nat.sub_add_cancel heB],
    Nat.mod_mul_left_div_self]

public theorem seqFoldK_zero {σ : Type u} (step : Nat → Nat → σ → σ) (eb bm idx s : Nat) (st : σ) :
    seqFoldK step eb bm 0 idx s st = st := rfl

public theorem seqFoldK_succ {σ : Type u} (step : Nat → Nat → σ → σ) (eb bm n idx s : Nat)
    (st : σ) :
    seqFoldK step eb bm (n + 1) idx s st =
      seqFoldK step eb bm n (idx + 1) (Nat.shiftRight s eb) (step idx (Nat.land s bm) st) := rfl

public theorem seqFoldK_add {σ : Type u} (step : Nat → Nat → σ → σ) (elemBits baseMask : Nat)
    (a b idx s : Nat) (st : σ) :
    seqFoldK step elemBits baseMask (a + b) idx s st =
      seqFoldK step elemBits baseMask b (idx + a) (Nat.shiftRight s (elemBits * a))
        (seqFoldK step elemBits baseMask a idx s st) := by
  induction a generalizing idx s st with
  | zero =>
    rw [Nat.zero_add, Nat.add_zero, Nat.mul_zero, seqFoldK_zero]
    change _ = seqFoldK step elemBits baseMask b idx (s >>> 0) st; rw [Nat.shiftRight_zero]
  | succ a ih =>
    rw [Nat.succ_add, seqFoldK_succ, seqFoldK_succ,
      ih (idx + 1) (Nat.shiftRight s elemBits) (step idx (Nat.land s baseMask) st),
      show idx + 1 + a = idx + (a + 1) by omega, shiftRight_mul_add]

public theorem seqFoldK_mask_congr {σ : Type u} (step : Nat → Nat → σ → σ)
    (elemBits : Nat) (n : Nat) :
    ∀ (idx s B : Nat) (st : σ), elemBits * n ≤ B →
      seqFoldK step elemBits (2 ^ elemBits - 1) n idx (s % 2 ^ B) st =
        seqFoldK step elemBits (2 ^ elemBits - 1) n idx s st := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro idx s B st hB
    have heB : elemBits ≤ B := by rw [Nat.mul_succ] at hB; omega
    rw [seqFoldK_succ, seqFoldK_succ, land_pow_sub_one, land_pow_sub_one,
      Nat.mod_mod_of_dvd s (Nat.pow_dvd_pow 2 heB), shiftRight_mod_two_pow s elemBits B heB]
    exact ih _ _ _ _ (by rw [Nat.mul_succ] at hB; omega)

private theorem dacNextSpec (elemBits k cnt bits mask : Nat)
    (hcnt : cnt = 2 ^ k) (hbits : bits = elemBits * cnt) (hmask : mask = 2 ^ bits - 1) :
    1 ≤ k → Nat.shiftRight cnt 1 = 2 ^ (k - 1) ∧
      Nat.shiftRight bits 1 = elemBits * Nat.shiftRight cnt 1 ∧
      Nat.shiftRight mask (Nat.shiftRight bits 1) = 2 ^ (Nat.shiftRight bits 1) - 1 := by
  intro hk; cases k with | zero => omega | succ m =>
    rw [Nat.add_sub_cancel]
    have hc' : Nat.shiftRight cnt 1 = 2 ^ m := by
      rw [hcnt, Nat.pow_succ]; change (2 ^ m * 2) >>> 1 = 2 ^ m
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
    have hb' : Nat.shiftRight bits 1 = elemBits * 2 ^ m := by
      rw [hbits, hcnt, Nat.pow_succ]; change (elemBits * (2 ^ m * 2)) >>> 1 = elemBits * 2 ^ m
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide)]
    have hm' : Nat.shiftRight mask (elemBits * 2 ^ m) = 2 ^ (elemBits * 2 ^ m) - 1 := by
      rw [hmask, show bits = (elemBits * 2 ^ m) + (elemBits * 2 ^ m) by
        rw [hbits, hcnt, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]]
      exact mask_half_ident (elemBits * 2 ^ m)
    rw [hc', hb', hm']; exact ⟨rfl, rfl, rfl⟩

private theorem dacTopGen_eq {σ : Type u}
    (run topAux : Nat → Nat → Nat → Nat → Nat → Nat → Nat → σ → σ)
    (seqF : Nat → Nat → Nat → σ → σ) (elemBits : Nat)
    (hRun : ∀ curD n s cnt bits mask st, n ≤ 2 ^ curD →
      (1 ≤ curD → cnt = 2 ^ (curD - 1) ∧ bits = elemBits * cnt ∧ mask = 2 ^ bits - 1) →
      run curD n 0 s cnt bits mask st = seqF n 0 s st)
    (hStep : ∀ remLvl curD n s cnt bits mask st,
      topAux (remLvl + 1) curD n s cnt bits mask st =
        condK (natLeK n (cnt + cnt)) (run curD n 0 s cnt bits mask st)
          (topAux remLvl (curD + 1) n s (cnt + cnt) (bits + bits)
            (Nat.mul mask (Nat.add mask 2)) st))
    (hBase : ∀ curD n s cnt bits mask st,
      topAux 0 curD n s cnt bits mask st = run curD n 0 s cnt bits mask st) :
    ∀ (remLvl curD n s cnt bits mask : Nat) (st : σ),
      1 ≤ curD → cnt = 2 ^ (curD - 1) → bits = elemBits * cnt → mask = 2 ^ bits - 1 →
      n ≤ 2 ^ (curD + remLvl) → topAux remLvl curD n s cnt bits mask st = seqF n 0 s st := by
  intro remLvl; induction remLvl with
  | zero =>
    intro curD n s cnt bits mask st _ hc hb hm hn
    rw [Nat.add_zero] at hn; rw [hBase]
    exact hRun curD n s cnt bits mask st hn (fun _ => ⟨hc, hb, hm⟩)
  | succ remLvl ih =>
    intro curD n s cnt bits mask st _ hc hb hm hn; rw [hStep]
    have hcap : cnt + cnt = 2 ^ curD := by
      cases curD with
      | zero => omega
      | succ _ => rw [Nat.add_sub_cancel] at hc; rw [hc, Nat.pow_succ]; omega
    by_cases hle : n ≤ cnt + cnt
    · rw [(natLeK_eq_true_iff _ _).mpr hle, condK_true]
      exact hRun curD n s cnt bits mask st (by rwa [← hcap]) (fun _ => ⟨hc, hb, hm⟩)
    · rw [(natLeK_eq_false_iff _ _).mpr (by omega), condK_false]
      exact ih (curD + 1) n s (cnt + cnt) (bits + bits) (Nat.mul mask (Nat.add mask 2)) st
        (by omega) (by rw [Nat.add_sub_cancel, hcap]) (by rw [hb, Nat.mul_add])
        (by rw [hm, mask_double_ident bits])
        (by rwa [show curD + 1 + remLvl = curD + (remLvl + 1) by omega])

private theorem dacRunK_succ {σ : Type u} (step : Nat → Nat → σ → σ) (bm k : Nat)
    (rem idx s halfCnt halfBits halfMask : Nat) (st : σ) :
    dacRunK step bm (k + 1) rem idx s halfCnt halfBits halfMask st =
      condK (Nat.beq rem 0) st
        (let nC := Nat.shiftRight halfCnt 1; let nB := Nat.shiftRight halfBits 1
         let nM := Nat.shiftRight halfMask nB
         condK (natLeK rem halfCnt) (dacRunK step bm k rem idx (Nat.land s halfMask) nC nB nM st)
           (dacRunK step bm k (Nat.sub rem halfCnt) (Nat.add idx halfCnt)
             (Nat.shiftRight s halfBits) nC nB nM
             (dacRunK step bm k halfCnt idx (Nat.land s halfMask) nC nB nM st))) := rfl

private theorem dacRunK_eq_seqFoldK {σ : Type u} (step : Nat → Nat → σ → σ) (elemBits : Nat) :
    ∀ (d rem idx s cnt bits mask : Nat) (st : σ), rem ≤ 2 ^ d →
      (1 ≤ d → cnt = 2 ^ (d - 1) ∧ bits = elemBits * cnt ∧ mask = 2 ^ bits - 1) →
      dacRunK step (2 ^ elemBits - 1) d rem idx s cnt bits mask st =
        seqFoldK step elemBits (2 ^ elemBits - 1) rem idx s st := by
  intro d; induction d with
  | zero =>
    intro rem _ _ _ _ _ _ hrem _
    cases rem with | zero => rfl | succ r => cases r with | zero => rfl | succ _ => simp at hrem
  | succ k ih =>
    intro rem idx s cnt bits mask st hrem hinv
    rcases hinv (Nat.succ_pos k) with ⟨hcnt, hbits, hmask⟩
    rw [Nat.add_sub_cancel] at hcnt; rw [dacRunK_succ]
    by_cases h0 : rem = 0
    · subst h0; rfl
    · rw [(nat_beq_false_iff rem 0).mpr h0, condK_false]; dsimp only
      have ns := dacNextSpec elemBits k cnt bits mask hcnt hbits hmask
      by_cases hle : rem ≤ cnt
      · rw [(natLeK_eq_true_iff rem cnt).mpr hle, condK_true,
          ih rem idx (Nat.land s mask) _ _ _ st (by rwa [← hcnt]) ns, hmask, land_pow_sub_one]
        exact seqFoldK_mask_congr _ _ _ _ _ _ _ (by rw [hbits]; exact Nat.mul_le_mul_left _ hle)
      · rw [(natLeK_eq_false_iff rem cnt).mpr (by omega), condK_false]
        have hr2 : rem - cnt ≤ 2 ^ k := by rw [Nat.pow_succ] at hrem; rw [hcnt]; omega
        rw [ih cnt idx (Nat.land s mask) _ _ _ st (by rw [hcnt]; exact Nat.le_refl _) ns, hmask,
          land_pow_sub_one, seqFoldK_mask_congr step elemBits cnt idx s bits st
            (by rw [hbits]; exact Nat.le_refl _),
          ← hmask, ih (Nat.sub rem cnt) (Nat.add idx cnt) (Nat.shiftRight s bits) _ _ _ _ hr2 ns]
        conv => rhs; rw [show rem = cnt + (rem - cnt) by omega, seqFoldK_add]
        rw [hbits]; rfl

/-- Every `dacFoldK` call with `n ≤ 2^33` equals `seqFoldK` (`O(N log N)` kernel, sequential). -/
public theorem dacFoldK_eq_seqFoldK {σ : Type u} (step : Nat → Nat → σ → σ)
    (elemBits baseMask : Nat) (_hEven : elemBits % 2 = 0) (_hPos : 1 ≤ elemBits)
    (hMask : baseMask = 2 ^ elemBits - 1) {n : Nat} (hn : n ≤ 2 ^ 33) (s : Nat) (st : σ) :
    dacFoldK step elemBits baseMask n s st = seqFoldK step elemBits baseMask n 0 s st := by
  subst hMask; unfold dacFoldK; by_cases h0 : n = 0
  · subst h0; rfl
  · rw [(nat_beq_false_iff n 0).mpr h0, condK_false]
    exact dacTopGen_eq (dacRunK step (2 ^ elemBits - 1)) (dacTopAuxK step (2 ^ elemBits - 1))
      (seqFoldK step elemBits (2 ^ elemBits - 1)) elemBits
      (fun d n s => dacRunK_eq_seqFoldK step elemBits d n 0 s)
      (fun _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)
      32 1 n s 1 elemBits (2 ^ elemBits - 1) st (by decide) rfl (by simp) (by simp) hn

public theorem seqFoldRightK_zero {σ : Type u} (step : Nat → Nat → σ → σ)
    (eb bm idx s : Nat) (st : σ) :
    seqFoldRightK step eb bm 0 idx s st = st := rfl

public theorem seqFoldRightK_succ {σ : Type u} (step : Nat → Nat → σ → σ) (eb bm n idx s : Nat)
    (st : σ) :
    seqFoldRightK step eb bm (n + 1) idx s st =
      step idx (Nat.land s bm) (seqFoldRightK step eb bm n (idx + 1)
        (Nat.shiftRight s eb) st) := rfl

private theorem dacRunRightK_succ {σ : Type u} (step : Nat → Nat → σ → σ) (bm k : Nat)
    (rem idx s halfCnt halfBits halfMask : Nat) (st : σ) :
    dacRunRightK step bm (k + 1) rem idx s halfCnt halfBits halfMask st =
      condK (Nat.beq rem 0) st
        (let nC := Nat.shiftRight halfCnt 1; let nB := Nat.shiftRight halfBits 1
         let nM := Nat.shiftRight halfMask nB
         condK (natLeK rem halfCnt)
           (dacRunRightK step bm k rem idx (Nat.land s halfMask) nC nB nM st)
           (dacRunRightK step bm k halfCnt idx (Nat.land s halfMask) nC nB nM
             (dacRunRightK step bm k (rem - halfCnt) (idx + halfCnt)
               (Nat.shiftRight s halfBits) nC nB nM st))) := rfl

public theorem seqFoldRightK_add {σ : Type u} (step : Nat → Nat → σ → σ) (elemBits baseMask : Nat)
    (a b idx s : Nat) (st : σ) :
    seqFoldRightK step elemBits baseMask (a + b) idx s st =
      seqFoldRightK step elemBits baseMask a idx s (seqFoldRightK step elemBits baseMask b (idx + a)
        (Nat.shiftRight s (elemBits * a)) st) := by
  induction a generalizing idx s st with
  | zero =>
    rw [Nat.zero_add, Nat.add_zero, Nat.mul_zero, seqFoldRightK_zero]
    change _ = seqFoldRightK step elemBits baseMask b idx (s >>> 0) st; rw [Nat.shiftRight_zero]
  | succ a ih =>
    rw [Nat.succ_add, seqFoldRightK_succ, seqFoldRightK_succ,
      ih (idx + 1) (Nat.shiftRight s elemBits) st,
      show idx + 1 + a = idx + (a + 1) by omega, shiftRight_mul_add]

public theorem seqFoldRightK_mask_congr {σ : Type u} (step : Nat → Nat → σ → σ) (elemBits : Nat)
    (n : Nat) :
    ∀ (idx s B : Nat) (st : σ), elemBits * n ≤ B →
      seqFoldRightK step elemBits (2 ^ elemBits - 1) n idx (s % 2 ^ B) st =
        seqFoldRightK step elemBits (2 ^ elemBits - 1) n idx s st := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro idx s B st hB; have heB : elemBits ≤ B := by rw [Nat.mul_succ] at hB; omega
    rw [seqFoldRightK_succ, seqFoldRightK_succ, land_pow_sub_one, land_pow_sub_one,
      Nat.mod_mod_of_dvd s (Nat.pow_dvd_pow 2 heB), shiftRight_mod_two_pow s elemBits B heB,
      ih _ _ _ _ (by rw [Nat.mul_succ] at hB; omega)]

private theorem dacRunRightK_eq_seqFoldRightK {σ : Type u} (step : Nat → Nat → σ → σ)
    (elemBits : Nat) :
    ∀ (d rem idx s cnt bits mask : Nat) (st : σ), rem ≤ 2 ^ d →
      (1 ≤ d → cnt = 2 ^ (d - 1) ∧ bits = elemBits * cnt ∧ mask = 2 ^ bits - 1) →
      dacRunRightK step (2 ^ elemBits - 1) d rem idx s cnt bits mask st =
        seqFoldRightK step elemBits (2 ^ elemBits - 1) rem idx s st := by
  intro d; induction d with
  | zero =>
    intro rem _ _ _ _ _ _ hrem _
    cases rem with | zero => rfl | succ r => cases r with | zero => rfl | succ _ => simp at hrem
  | succ k ih =>
    intro rem idx s cnt bits mask st hrem hinv
    rcases hinv (Nat.succ_pos k) with ⟨hcnt, hbits, hmask⟩
    rw [Nat.add_sub_cancel] at hcnt; rw [dacRunRightK_succ]
    by_cases h0 : rem = 0
    · subst h0; rfl
    · rw [(nat_beq_false_iff rem 0).mpr h0, condK_false]; dsimp only
      have ns := dacNextSpec elemBits k cnt bits mask hcnt hbits hmask
      by_cases hle : rem ≤ cnt
      · rw [(natLeK_eq_true_iff rem cnt).mpr hle, condK_true,
          ih rem idx (Nat.land s mask) _ _ _ st (by rwa [← hcnt]) ns, hmask, land_pow_sub_one]
        exact seqFoldRightK_mask_congr _ _ _ _ _ _ _
          (by rw [hbits]; exact Nat.mul_le_mul_left _ hle)
      · rw [(natLeK_eq_false_iff rem cnt).mpr (by omega), condK_false]
        have hr2 : rem - cnt ≤ 2 ^ k := by rw [Nat.pow_succ] at hrem; rw [hcnt]; omega
        rw [ih (rem - cnt) (idx + cnt) (Nat.shiftRight s bits) _ _ _ st hr2 ns,
          ih cnt idx (Nat.land s mask) _ _ _ _ (by rw [hcnt]; exact Nat.le_refl _) ns, hmask,
          land_pow_sub_one, seqFoldRightK_mask_congr step elemBits cnt idx s bits _
            (by rw [hbits]; exact Nat.le_refl _)]
        conv => rhs; rw [show rem = cnt + (rem - cnt) by omega, seqFoldRightK_add]
        rw [hbits]

/-- Every `dacFoldRightK` call with `n ≤ 2^33` equals `seqFoldRightK`. -/
public theorem dacFoldRightK_eq_seqFoldRightK {σ : Type u} (step : Nat → Nat → σ → σ)
    (elemBits baseMask : Nat) (_hEven : elemBits % 2 = 0) (_hPos : 1 ≤ elemBits)
    (hMask : baseMask = 2 ^ elemBits - 1) {n : Nat} (hn : n ≤ 2 ^ 33) (s : Nat) (st : σ) :
    dacFoldRightK step elemBits baseMask n s st =
      seqFoldRightK step elemBits baseMask n 0 s st := by
  subst hMask; unfold dacFoldRightK; by_cases h0 : n = 0
  · subst h0; rfl
  · rw [(nat_beq_false_iff n 0).mpr h0, condK_false]
    exact dacTopGen_eq (dacRunRightK step (2 ^ elemBits - 1))
      (dacTopRightAuxK step (2 ^ elemBits - 1)) (seqFoldRightK step elemBits (2 ^ elemBits - 1))
      elemBits (fun d n s => dacRunRightK_eq_seqFoldRightK step elemBits d n 0 s)
      (fun _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)
      32 1 n s 1 elemBits (2 ^ elemBits - 1) st (by decide) rfl (by simp) (by simp) hn

/-! ### Little-Endian Byte-Chunk & Section-Offset Lemmas -/

public theorem encodeBytes_append (xs ys : List UInt8) :
    encodeBytes (xs ++ ys) = littleEndian xs + 2 ^ (8 * xs.length) * encodeBytes ys := by
  unfold encodeBytes
  rw [littleEndian_append, List.length_append, Nat.mul_add, Nat.pow_add, Nat.mul_add]
  omega

public theorem shiftRight_encodeBytes_append (xs ys : List UInt8) :
    Nat.shiftRight (encodeBytes (xs ++ ys)) (8 * xs.length) = encodeBytes ys := by
  rw [encodeBytes_append]
  change (littleEndian xs + 2 ^ (8 * xs.length) * encodeBytes ys) >>> (8 * xs.length) = _
  rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm (2 ^ (8 * xs.length)),
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (littleEndian_lt xs),
    Nat.zero_add]

public theorem land_encodeBytes_append (xs ys : List UInt8) :
    Nat.land (encodeBytes (xs ++ ys)) (2 ^ (8 * xs.length) - 1) = littleEndian xs := by
  rw [land_pow_sub_one, encodeBytes_append, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (littleEndian_lt xs)]

public theorem encodeChunks_length {α : Type} (k : Nat) (enc : α → List UInt8) (xs : List α)
    (hk : ∀ x ∈ xs, (enc x).length = k) : (encodeChunks enc xs).length = xs.length * k := by
  rw [encodeChunks_eq_spec]; induction xs with
  | nil => exact (Nat.zero_mul k).symm
  | cons x xs ih =>
    change (enc x ++ encodeChunksSpec enc xs).length = (x :: xs).length * k
    rw [List.length_append, List.length_cons, hk x (List.mem_cons_self ..),
      ih (fun y hy => hk y (List.mem_cons_of_mem _ hy)), Nat.add_mul, Nat.one_mul, Nat.add_comm]

public theorem encodeAlignedChunks_length {α : Type} (k : Nat) (enc : α → List UInt8) (xs : List α)
    (hk : ∀ x ∈ xs, (enc x).length = k) :
    (encodeAlignedChunks k enc xs).length = align8 (xs.length * k) := by
  unfold encodeAlignedChunks zeroPadBytes pad8Count
  rw [List.length_append, encodeChunks_length k enc xs hk, List.length_replicate]
  have hge := align8_ge (xs.length * k); omega

private theorem align8_add_of_mod8 {base m : Nat} (hb : base % 8 = 0) :
    align8 (base + m) = base + align8 m := by unfold align8; omega

public theorem littleEndian_u32ToBytesLE (w : UInt32) :
    littleEndian (u32ToBytesLE w) = w.toNat := by
  dsimp only [u32ToBytesLE, littleEndian]; have hw : w.toNat < 4294967296 := w.toBitVec.isLt
  have hsh (k : Nat) (hk : k < 32) :
      (w >>> UInt32.ofNat k).toUInt8.toNat = (w.toNat / 2 ^ k) % 256 := by
    change (w >>> UInt32.ofNat k).toNat % 256 = _
    simp only [UInt32.toNat_shiftRight,
      show (UInt32.ofNat k).toNat = k from Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt hk]; change (w.toNat >>> k) % 256 = _; rw [Nat.shiftRight_eq_div_pow]
  have h1 : (w >>> 8).toUInt8.toNat = (w.toNat / 256) % 256 := hsh 8 (by decide)
  have h2 : (w >>> 16).toUInt8.toNat = ((w.toNat / 256) / 256) % 256 := by
    simpa [Nat.div_div_eq_div_mul] using hsh 16 (by decide)
  have h3 : (w >>> 24).toUInt8.toNat = (((w.toNat / 256) / 256) / 256) % 256 := by
    simpa [Nat.div_div_eq_div_mul] using hsh 24 (by decide)
  change w.toNat % 256 + 256 * ((w >>> 8).toUInt8.toNat + 256 *
    ((w >>> 16).toUInt8.toNat + 256 * (w >>> 24).toUInt8.toNat)) = w.toNat
  rw [h1, h2, h3]; omega

public theorem littleEndian_u64ToBytesLE (x : UInt64) :
    littleEndian (u64ToBytesLE x) = x.toNat := by
  unfold u64ToBytesLE
  rw [littleEndian_append, u32ToBytesLE_length, littleEndian_u32ToBytesLE,
      littleEndian_u32ToBytesLE]
  have hx : x.toNat < 18446744073709551616 := x.toBitVec.isLt
  have hhi : (x >>> 32).toUInt32.toNat = x.toNat / 4294967296 := by
    change (x >>> 32).toNat % 4294967296 = _; rw [UInt64.toNat_shiftRight]
    change (x.toNat >>> 32) % 4294967296 = _
    rw [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
  rw [show x.toUInt32.toNat = x.toNat % 4294967296 from rfl, hhi]; omega

public theorem rawRecord_fields_of_littleEndian (r : RawRecord) :
    let rec128 := littleEndian r.toBytesLE
    w32 rec128 = r.w0.toNat ∧ w32 (Nat.shiftRight rec128 32) = r.w1.toNat ∧
    w32 (Nat.shiftRight rec128 64) = r.w2.toNat ∧ w32 (Nat.shiftRight rec128 96) = r.w3.toNat := by
  have split32 (a b : Nat) (ha : a < 2 ^ 32) :
      w32 (a + 2 ^ 32 * b) = a ∧ Nat.shiftRight (a + 2 ^ 32 * b) 32 = b :=
    ⟨by change (a + 2 ^ 32 * b) &&& (2 ^ 32 - 1) = a
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha],
     by change (a + 2 ^ 32 * b) >>> 32 = b
        rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt ha, Nat.zero_add]⟩
  have hle : littleEndian r.toBytesLE =
      r.w0.toNat + 2 ^ 32 * (r.w1.toNat + 2 ^ 32 * (r.w2.toNat + 2 ^ 32 * r.w3.toNat)) := by
    unfold RawRecord.toBytesLE
    simp only [List.append_assoc, littleEndian_append, u32ToBytesLE_length,
      littleEndian_u32ToBytesLE]
  dsimp only; rw [hle]
  rcases split32 r.w0.toNat _ r.w0.toBitVec.isLt with ⟨f0, s1⟩
  rcases split32 r.w1.toNat _ r.w1.toBitVec.isLt with ⟨f1, s2⟩
  rcases split32 r.w2.toNat _ r.w2.toBitVec.isLt with ⟨f2, s3⟩
  have hw3 : r.w3.toNat < 2 ^ 32 := r.w3.toBitVec.isLt
  have f3 : w32 r.w3.toNat = r.w3.toNat := by
    change r.w3.toNat &&& (2 ^ 32 - 1) = r.w3.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hw3]
  refine ⟨f0, by rwa [s1], ?_, ?_⟩
  · rw [show (64 : Nat) = 32 + 32 from rfl, ← shiftRight_add_eq, s1, s2]; exact f2
  · rw [show (96 : Nat) = 32 + (32 + 32) from rfl, ← shiftRight_add_eq, s1, ← shiftRight_add_eq,
      s2, s3]; exact f3

/-- Extract item `i` (`< xs.length`) of a fixed `k`-byte chunk stream
`encodeBytes (encodeChunks enc xs ++ tail)`. -/
public theorem chunk_at_encodeBytes {α : Type} (k : Nat) (enc : α → List UInt8)
    (xs : List α) (tail : List UInt8) (hk : ∀ x ∈ xs, (enc x).length = k)
    {i : Nat} (hi : i < xs.length) :
    Nat.land (Nat.shiftRight (encodeBytes (encodeChunks enc xs ++ tail)) ((8 * k) * i))
      (2 ^ (8 * k) - 1) = littleEndian (enc xs[i]) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hkx : (enc x).length = k := hk x (List.mem_cons_self ..)
    have hhead : encodeChunks enc (x :: xs) ++ tail = enc x ++ (encodeChunks enc xs ++ tail) := by
      rw [encodeChunks_eq_spec, encodeChunksSpec, ← encodeChunks_eq_spec, List.append_assoc]
    cases i with
    | zero =>
      rw [Nat.mul_zero, List.getElem_cons_zero, hhead, ← hkx]
      exact land_encodeBytes_append (enc x) (encodeChunks enc xs ++ tail)
    | succ i' =>
      rw [List.getElem_cons_succ, hhead,
        show (8 * k) * (i' + 1) = 8 * (enc x).length + (8 * k) * i' by
          rw [hkx, Nat.mul_add, Nat.mul_one, Nat.add_comm],
        ← shiftRight_add_eq, shiftRight_encodeBytes_append]
      exact ih (fun y hy => hk y (List.mem_cons_of_mem _ hy)) (Nat.lt_of_succ_lt_succ hi)

/-- Exact decomposition of `Prob.toBytes ++ tail` into section offsets matching
`ProbHeader.layout`. -/
public theorem prob_sections_encodeBytes {p : Prob} (hwf : p.WellFramed) (tail : List UInt8) :
    let lay := p.header.layout; let in0n := encodeBytes (p.toBytes ++ tail)
    let eS := encodeAlignedChunks recordBytes SortRec.toBytesLE p.sorts.toList
    let eY := encodeAlignedChunks recordBytes SymRec.toBytesLE p.syms.toList
    let eN := encodeAlignedChunks recordBytes NodeRec.toBytesLE p.nodes.toList
    let eP := encodeAlignedChunks 4 u32ToBytesLE p.pool.toList
    let eL := encodeAlignedChunks 8 u64ToBytesLE p.lits.toList
    let eA := encodeAlignedChunks 4 u32ToBytesLE p.asserts.toList
    let eM := encodeAlignedChunks 4 u32ToBytesLE p.lemmas.toList
    let eD := encodeAlignedChunks 4 u32ToBytesLE p.dt.toList
    p.toBytes.length = lay.totalBytes ∧ p.header.probBytes.toNat = lay.totalBytes ∧
    probHdrBitsK in0n = littleEndian (encodeChunks u32ToBytesLE p.header.toWords.toList) ∧
    (∀ k (hk : k < 16), hdrWordK (probHdrBitsK in0n) k = (p.header.toWords[k]).toNat) ∧
    Nat.shiftRight in0n (8 * lay.sortOff) =
      encodeBytes (eS ++ eY ++ eN ++ eP ++ eL ++ eA ++ eM ++ eD ++ tail) ∧
    Nat.shiftRight in0n (8 * lay.symOff) =
      encodeBytes (eY ++ eN ++ eP ++ eL ++ eA ++ eM ++ eD ++ tail) ∧
    Nat.shiftRight in0n (8 * lay.nodeOff) =
      encodeBytes (eN ++ eP ++ eL ++ eA ++ eM ++ eD ++ tail) ∧
    Nat.shiftRight in0n (8 * lay.poolOff) = encodeBytes (eP ++ eL ++ eA ++ eM ++ eD ++ tail) ∧
    Nat.shiftRight in0n (8 * lay.litOff) = encodeBytes (eL ++ eA ++ eM ++ eD ++ tail) ∧
    Nat.shiftRight in0n (8 * lay.assertOff) = encodeBytes (eA ++ eM ++ eD ++ tail) ∧
    Nat.shiftRight in0n (8 * lay.lemmaOff) = encodeBytes (eM ++ eD ++ tail) := by
  intro lay in0n eS eY eN eP eL eA eM eD
  unfold Prob.WellFramed Prob.wellFramedB at hwf
  simp only [Bool.and_eq_true, beq_iff_eq] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hSorts⟩, hSyms⟩, hNodes⟩, hPool⟩, hLit⟩,
    hAsserts⟩, hLemmas⟩, hDt⟩, hProbB⟩, _⟩
  let s0 := encodeChunks u32ToBytesLE p.header.toWords.toList
  have hcatAll : p.toBytes ++ tail =
      s0 ++ (eS ++ (eY ++ (eN ++ (eP ++ (eL ++ (eA ++ (eM ++ (eD ++ tail)))))))) := by
    unfold Prob.toBytes; simp only [s0, eS, eY, eN, eP, eL, eA, eM, eD, List.append_assoc]
  have hl0 : s0.length = 64 := by
    dsimp [s0]; rw [encodeChunks_length 4 u32ToBytesLE _ (fun _ _ => rfl),
      show p.header.toWords.toList.length = 16 by simpa using ProbHeader.toWords_size p.header]
  have ho1 : lay.sortOff = s0.length := by rw [hl0]; rfl
  have hS {xs ys : List UInt8} {prev k n : Nat} {α : Type} (enc : α → List UInt8) (zs : List α)
      (hP : prev = xs.length) (hm : prev % 8 = 0) (hk : ∀ x ∈ zs, (enc x).length = k)
      (hn : zs.length = n) (hy : ys = encodeAlignedChunks k enc zs) :
      align8 (prev + n * k) = (xs ++ ys).length := by
    have hm' : xs.length % 8 = 0 := hP ▸ hm
    rw [hP, align8_add_of_mod8 hm', hy, List.length_append,
      encodeAlignedChunks_length k enc zs hk, hn]
  have ho2 : lay.symOff = (s0 ++ eS).length :=
    hS _ _ ho1 (show probHeaderBytes % 8 = 0 from rfl) (fun _ _ => rfl) (by simp [hSorts]) rfl
  have ho3 : lay.nodeOff = (s0 ++ eS ++ eY).length :=
    hS _ _ ho2 (align8_mod _) (fun _ _ => rfl) (by simp [hSyms]) rfl
  have ho4 : lay.poolOff = (s0 ++ eS ++ eY ++ eN).length :=
    hS _ _ ho3 (align8_mod _) (fun _ _ => rfl) (by simp [hNodes]) rfl
  have ho5 : lay.litOff = (s0 ++ eS ++ eY ++ eN ++ eP).length :=
    hS _ _ ho4 (align8_mod _) (fun _ _ => rfl) (by simp [hPool]) rfl
  have ho6 : lay.assertOff = (s0 ++ eS ++ eY ++ eN ++ eP ++ eL).length :=
    hS _ _ ho5 (align8_mod _) (fun _ _ => rfl) (by simp [hLit]) rfl
  have ho7 : lay.lemmaOff = (s0 ++ eS ++ eY ++ eN ++ eP ++ eL ++ eA).length :=
    hS _ _ ho6 (align8_mod _) (fun _ _ => rfl) (by simp [hAsserts]) rfl
  have ho8 : lay.dtOff = (s0 ++ eS ++ eY ++ eN ++ eP ++ eL ++ eA ++ eM).length :=
    hS _ _ ho7 (align8_mod _) (fun _ _ => rfl) (by simp [hLemmas]) rfl
  have hoT : lay.totalBytes = p.toBytes.length := by
    rw [show p.toBytes.length = (s0 ++ eS ++ eY ++ eN ++ eP ++ eL ++ eA ++ eM ++ eD).length from
      congrArg List.length (by unfold Prob.toBytes; rfl)]
    exact hS _ _ ho8 (align8_mod _) (fun _ _ => rfl) (by simp [hDt]) rfl
  let rest0 := eS ++ (eY ++ (eN ++ (eP ++ (eL ++ (eA ++ (eM ++ (eD ++ tail)))))))
  have hhdrBits : probHdrBitsK in0n = littleEndian s0 := by
    unfold probHdrBitsK; dsimp only [in0n]
    rw [hcatAll, mask512K_eq (n := 8 * s0.length) (by rw [hl0])]
    exact land_encodeBytes_append s0 rest0
  have hhdrWords : ∀ k (hk : k < 16),
      hdrWordK (probHdrBitsK in0n) k =
        (p.header.toWords[k]'(by rw [ProbHeader.toWords_size]; exact hk)).toNat := by
    intro k hk
    have hchunk := chunk_at_encodeBytes 4 u32ToBytesLE p.header.toWords.toList rest0
      (fun _ _ => rfl) (by simpa [ProbHeader.toWords_size] using hk)
    rw [littleEndian_u32ToBytesLE] at hchunk; rw [hhdrBits]; refine Eq.trans ?_ hchunk
    unfold hdrWordK w32
    have hbits0 : 32 * k + 32 ≤ 8 * s0.length := by rw [hl0]; omega
    have hdvd : 2 ^ 32 ∣ 2 ^ (8 * s0.length - 32 * k) := Nat.pow_dvd_pow 2 (by omega)
    rw [encodeBytes_append s0 rest0]
    change ((littleEndian s0 >>> (32 * k)) &&& (2 ^ 32 - 1)) =
      (((littleEndian s0 + 2 ^ (8 * s0.length) * encodeBytes rest0) >>> (32 * k)) &&& (2 ^ 32 - 1))
    simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    rw [show 2 ^ (8 * s0.length) = 2 ^ (32 * k) * 2 ^ (8 * s0.length - 32 * k) by
      rw [← Nat.pow_add]; congr 1; omega, Nat.mul_assoc,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos (32 * k)),
      ← Nat.mod_mod_of_dvd (_ + _) hdvd, Nat.add_mul_mod_self_left, Nat.mod_mod_of_dvd _ hdvd]
  have hshPre (pre suf : List UInt8)
      (hc : s0 ++ (eS ++ (eY ++ (eN ++ (eP ++ (eL ++ (eA ++ (eM ++ (eD ++ tail)))))))) =
        pre ++ suf) :
      Nat.shiftRight in0n (8 * pre.length) = encodeBytes suf := by
    dsimp only [in0n]; rw [hcatAll, hc]; exact shiftRight_encodeBytes_append pre suf
  refine ⟨hoT.symm, hProbB, hhdrBits, hhdrWords, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ho1]; exact hshPre s0 _ (by simp [List.append_assoc])
  · rw [ho2]; exact hshPre (s0 ++ eS) _ (by simp [List.append_assoc])
  · rw [ho3]; exact hshPre (s0 ++ eS ++ eY) _ (by simp [List.append_assoc])
  · rw [ho4]; exact hshPre (s0 ++ eS ++ eY ++ eN) _ (by simp [List.append_assoc])
  · rw [ho5]; exact hshPre (s0 ++ eS ++ eY ++ eN ++ eP) _ (by simp [List.append_assoc])
  · rw [ho6]; exact hshPre (s0 ++ eS ++ eY ++ eN ++ eP ++ eL) _ (by simp [List.append_assoc])
  · rw [ho7]; exact hshPre (s0 ++ eS ++ eY ++ eN ++ eP ++ eL ++ eA) _ (by simp [List.append_assoc])

/-- `romSliceK b.n` equals `encodeBytes rom` whenever `b.Valid` and
`splitIn0 b.toList = some (p, rom)`. -/
public theorem romSliceK_eq_encodeBytes (b : SizedBytes) (hv : b.Valid)
    {p : Prob} {rom : List UInt8}
    (hd : splitIn0 b.toList = some (p, rom)) : romSliceK b.n = encodeBytes rom := by
  rcases eq_append_of_splitIn0 hd with ⟨hwf, _, hcat⟩
  have hbn : b.n = encodeBytes (p.toBytes ++ rom) := by
    simpa [SizedBytes.ofList, ← hcat] using
      (congrArg SizedBytes.n (SizedBytes.ofList_toList hv)).symm
  rw [hbn]
  rcases prob_sections_encodeBytes hwf rom with ⟨hplen, hprobB, _, hwords, _⟩
  unfold romSliceK probBytesK
  have hw10 := hwords 10 (by decide)
  change hdrWordK (probHdrBitsK (encodeBytes (p.toBytes ++ rom))) 10 =
    p.header.probBytes.toNat at hw10
  rw [hw10, hprobB, ← hplen]; exact shiftRight_encodeBytes_append p.toBytes rom

/-- Section byte offset readers on `probHdrBitsK` match `p.header.layout` identically. -/
public theorem hdr_offsets_eq_layout {p : Prob} (hwf : p.WellFramed) (tail : List UInt8) :
    let hdr := probHdrBitsK (encodeBytes (p.toBytes ++ tail))
    let lay := p.header.layout
    symOffBytesOfHdrK hdr = lay.symOff ∧ nodeOffBytesOfHdrK hdr = lay.nodeOff ∧
    poolOffBytesOfHdrK hdr = lay.poolOff ∧ litOffBytesOfHdrK hdr = lay.litOff ∧
    assertOffBytesOfHdrK hdr = lay.assertOff ∧ lemmaOffBytesOfHdrK hdr = lay.lemmaOff ∧
    dtOffBytesOfHdrK hdr = lay.dtOff ∧ totalOffBytesOfHdrK hdr = lay.totalBytes := by
  rcases prob_sections_encodeBytes hwf tail with ⟨_, _, _, hwords, _⟩
  intro hdr lay
  have w (k : Nat) (hk : k < 16) : hdrWordK hdr k =
      (p.header.toWords[k]'(by rw [ProbHeader.toWords_size]; exact hk)).toNat := hwords k hk
  have hSym : symOffBytesOfHdrK hdr = lay.symOff := by
    dsimp only [lay]; unfold symOffBytesOfHdrK ProbHeader.layout
    rw [align8K_eq_align8, w 2 (by decide)]; rfl
  have hNode : nodeOffBytesOfHdrK hdr = lay.nodeOff := by
    unfold nodeOffBytesOfHdrK; rw [align8K_eq_align8, hSym, w 3 (by decide)]; rfl
  have hPool : poolOffBytesOfHdrK hdr = lay.poolOff := by
    unfold poolOffBytesOfHdrK; rw [align8K_eq_align8, hNode, w 4 (by decide)]; rfl
  have hLit : litOffBytesOfHdrK hdr = lay.litOff := by
    unfold litOffBytesOfHdrK; rw [align8K_eq_align8, hPool, w 5 (by decide)]; rfl
  have hAssert : assertOffBytesOfHdrK hdr = lay.assertOff := by
    unfold assertOffBytesOfHdrK; rw [align8K_eq_align8, hLit, w 6 (by decide)]; rfl
  have hLemma : lemmaOffBytesOfHdrK hdr = lay.lemmaOff := by
    unfold lemmaOffBytesOfHdrK; rw [align8K_eq_align8, hAssert, w 7 (by decide)]; rfl
  have hDt : dtOffBytesOfHdrK hdr = lay.dtOff := by
    unfold dtOffBytesOfHdrK; rw [align8K_eq_align8, hLemma, w 8 (by decide)]; rfl
  have hTot : totalOffBytesOfHdrK hdr = lay.totalBytes := by
    unfold totalOffBytesOfHdrK; rw [align8K_eq_align8, hDt, w 9 (by decide)]; rfl
  exact ⟨hSym, hNode, hPool, hLit, hAssert, hLemma, hDt, hTot⟩

/-! ### `rarrayOfArrayD`, `buildU32TrieK`, `buildU64TrieK`, and Fold Helpers -/

private theorem foldlK_eq_foldl {α : Type} (op : α → α → α) :
    ∀ (xs : List α) (acc : α), foldlK op xs acc = xs.foldl op acc
  | [], _ => rfl | y :: ys, acc => foldlK_eq_foldl op ys (op acc y)

private theorem foldl_eq_foldLeft1 {α : Type} (op : α → α → α) (unit : α) :
    ∀ (xs : List α) (acc : α), xs.foldl op acc = foldLeft1 op unit (acc :: xs)
  | [], _ => by unfold foldLeft1; rfl
  | y :: ys, acc => by
    rw [List.foldl_cons, foldl_eq_foldLeft1 op unit ys (op acc y)]; conv => rhs; unfold foldLeft1

public theorem foldLeft1K_eq_foldLeft1 {α : Type} (op : α → α → α) (unit : α) :
    ∀ (xs : List α), foldLeft1K op unit xs = foldLeft1 op unit xs
  | [] => by unfold foldLeft1K foldLeft1; rfl
  | x :: xs => (foldlK_eq_foldl op xs x).trans (foldl_eq_foldLeft1 op unit xs x)

private theorem rarrayBuildK_get {α : Type u} (arr : Array α) (dflt : α) :
    ∀ (fuel lo hi i : Nat) (_ : lo ≤ i) (hhi : i < hi)
      (hsz : hi ≤ arr.size) (_ : hi - lo ≤ fuel + 1),
      (rarrayBuildK arr dflt fuel lo hi).get i = arr[i]'(Nat.lt_of_lt_of_le hhi hsz)
  | 0, lo, hi, i, hlo, hhi, hsz, _ => by
    obtain rfl : i = lo := by omega
    have hlt := Nat.lt_of_lt_of_le hhi hsz
    change (arr[i]?.getD dflt) = arr[i]; rw [Array.getElem?_eq_getElem hlt, Option.getD_some]
  | fuel + 1, lo, hi, i, hlo, hhi, hsz, hfuel => by
    change (if hi ≤ lo + 1 then Lean.RArray.leaf ((arr[lo]?).getD dflt)
      else Lean.RArray.branch ((lo + hi) / 2) (rarrayBuildK arr dflt fuel lo ((lo + hi) / 2))
        (rarrayBuildK arr dflt fuel ((lo + hi) / 2) hi)).get i =
      arr[i]'(Nat.lt_of_lt_of_le hhi hsz)
    by_cases h1 : hi ≤ lo + 1
    · simp only [h1, ↓reduceIte]; obtain rfl : i = lo := by omega
      have hlt := Nat.lt_of_lt_of_le hhi hsz
      change (arr[i]?.getD dflt) = arr[i]; rw [Array.getElem?_eq_getElem hlt, Option.getD_some]
    · simp only [h1, ↓reduceIte]; let mid := (lo + hi) / 2
      change Bool.rec (motive := fun _ => α) ((rarrayBuildK arr dflt fuel lo mid).get i)
        ((rarrayBuildK arr dflt fuel mid hi).get i) (Nat.ble mid i) = _
      by_cases hmid : mid ≤ i
      · rw [Nat.ble_eq.mpr hmid]
        exact rarrayBuildK_get arr dflt fuel mid hi i hmid hhi hsz (by omega)
      · rw [show Nat.ble mid i = false by cases hb : Nat.ble mid i <;>
          first | rfl | exact absurd (Nat.ble_eq.mp hb) hmid]
        exact rarrayBuildK_get arr dflt fuel lo mid i hlo (by omega) (by omega) (by omega)

public theorem rarrayOfArrayD_get {α : Type u} (arr : Array α) (dflt : α)
    {i : Nat} (hi : i < arr.size) :
    (rarrayOfArrayD arr dflt).get i = arr[i] := by
  unfold rarrayOfArrayD
  have hne : (arr.size == 0) = false :=
    Bool.eq_false_iff.mpr fun h => by have := beq_iff_eq.mp h; omega
  rw [hne]
  exact rarrayBuildK_get arr dflt arr.size 0 arr.size i (Nat.zero_le _) hi
    (Nat.le_refl _) (by omega)


end LeanQbe.T.Examples.Cpc.Wire
