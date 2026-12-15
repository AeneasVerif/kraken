/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Ref.Dimacs

/-!
# Declarative Textbook DIMACS CNF Grammar & Equivalence (`Proofs.Lib.DimacsDoc`)

Human-auditable ~30-line declarative specification `DimacsDoc : List UInt8 → CNF Nat → Prop`
proved extensionally equivalent (`parseDimacs_eq_dimacsDoc`, `<= std3`, `0` `sorry`) to the
operational parser `Kissat.Ref.parseDimacs` (= `Dimacs.parseDimacs` by `rfl`).

Also includes:
- `StandardDimacsDoc`: strict textbook subset (line-start `'c'` comments, single-line header)
  proved sound via `standardDimacsDoc_sound`.
- Kernel-checked corner-case theorems: `\r\n` CRLF, tabs, comments (leading/inter-clause/EOF),
  empty CNF (`p cnf 0 0`), empty clause (`p cnf 1 1\n0\n`), `INT32_MIN` (`-2147483648`) rejection,
  `-0` rejection, `2^28` bound overflow rejection, `nc` mismatch, trailing junk, and SATLIB `%`.
-/

set_option autoImplicit false


namespace LeanQbe.T.Examples.Kissat.Spec

open Std.Internal.Sat
open LeanQbe.T.Examples.Kissat.Ref

/-! ## 1. Declarative Textbook DIMACS CNF Grammar (~30 lines) -/

/-- Whitespace (`' '`, `'\t'..'\r'`) and complete `'c' .. '\n'` comment lines. -/
public inductive DimacsTrivia : List UInt8 → Prop where
  | nil : DimacsTrivia []
  | ws {b bs} : isDimacsWs b = true → DimacsTrivia bs → DimacsTrivia (b :: bs)
  | comment {body bs} : (∀ b ∈ body, b ≠ 10) → DimacsTrivia bs →
      DimacsTrivia (99 :: body ++ 10 :: bs)

/-- Non-empty sequence of ASCII whitespace bytes. -/
@[expose] public def DimacsWs1 (ws : List UInt8) : Prop :=
  ws ≠ [] ∧ ∀ b ∈ ws, isDimacsWs b = true

/-- Token delimiter: EOF or next byte is ASCII whitespace. -/
@[expose] public def DimacsDelim (rest : List UInt8) : Prop :=
  match rest with | [] => True | b :: _ => isDimacsWs b = true

/-- Unsigned ASCII decimal literal `< 2^28` (`dimacsBound`). -/
@[expose] public def DimacsDecNat (ds : List UInt8) (n : Nat) : Prop :=
  ds ≠ [] ∧ (∀ b ∈ ds, isDimacsDigit b = true) ∧
  ds.foldl (fun acc b => acc * 10 + (b.toNat - 48)) 0 = n ∧ n < dimacsBound

/-- Single `0`-terminated clause of signed decimal literals with variables in `1..mv`. -/
public inductive DimacsClause (mv : Nat) : List UInt8 → List (Literal Nat) → List UInt8 → Prop where
  | zero {t ds rest} :
      DimacsTrivia t → DimacsDecNat ds 0 → DimacsDelim rest →
      DimacsClause mv (t ++ ds ++ rest) [] rest
  | pos {t ds v rest lits rest'} :
      DimacsTrivia t → DimacsDecNat ds v → 1 ≤ v → v ≤ mv → DimacsDelim rest →
      DimacsClause mv rest lits rest' →
      DimacsClause mv (t ++ ds ++ rest) ((v, true) :: lits) rest'
  | neg {t ds v rest lits rest'} :
      DimacsTrivia t → DimacsDecNat ds v → 1 ≤ v → v ≤ mv → DimacsDelim rest →
      DimacsClause mv rest lits rest' →
      DimacsClause mv (t ++ 45 :: ds ++ rest) ((v, false) :: lits) rest'

/-- Sequence of clauses followed only by whitespace/comments until EOF. -/
public inductive DimacsClauses (mv : Nat) : List UInt8 → List (CNF.Clause Nat) → Prop where
  | eof {t} : DimacsTrivia t → DimacsClauses mv t []
  | eofComment {t body} :
      DimacsTrivia t → (∀ b ∈ body, b ≠ 10) → DimacsClauses mv (t ++ 99 :: body) []
  | cons {bs lits rest cls} :
      DimacsClause mv bs lits rest → DimacsClauses mv rest cls →
      DimacsClauses mv bs (CNF.Clause.ofLiterals lits :: cls)

/-- Declarative ASCII DIMACS CNF document: `p cnf <mv> <nc>` followed by `nc` clauses. -/
@[expose] public def DimacsDoc (bs : List UInt8) (cnf : CNF Nat) : Prop :=
  ∃ t ws1 ws2 ws3 dMv dNc mv rest cls,
    DimacsTrivia t ∧ DimacsWs1 ws1 ∧ DimacsWs1 ws2 ∧ DimacsWs1 ws3 ∧
    DimacsDecNat dMv mv ∧ DimacsDecNat dNc cls.length ∧ DimacsDelim rest ∧
    bs = t ++ [112] ++ ws1 ++ [99, 110, 102] ++ ws2 ++ dMv ++ ws3 ++ dNc ++ rest ∧
    DimacsClauses mv rest cls ∧ cnf = CNF.mk cls.toArray

/-! ## 2. Unfolding Equations & Byte Classification Lemmas -/

private theorem skipWsCommentsAux_true_nil : skipWsCommentsAux true [] = [] := rfl
private theorem skipWsCommentsAux_true_10 (bs : List UInt8) :
    skipWsCommentsAux true (10 :: bs) = skipWsCommentsAux false bs := rfl
private theorem skipWsCommentsAux_false_nil : skipWsCommentsAux false [] = [] := rfl
private theorem skipWsCommentsAux_false_cons (b : UInt8) (bs : List UInt8) :
    skipWsCommentsAux false (b :: bs) =
      if isDimacsWs b then skipWsCommentsAux false bs
      else if b == 99 then skipWsCommentsAux true bs
      else b :: bs := rfl
private theorem skipWsCommentsAux_true_cons_ne {b : UInt8} (hb : b ≠ 10) (bs : List UInt8) :
    skipWsCommentsAux true (b :: bs) = skipWsCommentsAux true bs :=
  LeanQbe.T.Examples.Dimacs.skipWsCommentsAux.eq_3 b bs (fun h => hb h)

private theorem skipWs_nil_eq : skipWs [] = [] := rfl
private theorem skipWs_cons_eq (b : UInt8) (bs : List UInt8) :
    skipWs (b :: bs) = if isDimacsWs b then skipWs bs else b :: bs := rfl

private theorem parseDigitsAux_nil_eq (acc : Nat) :
    parseDigitsAux acc [] = some (acc, []) := rfl
private theorem parseDigitsAux_cons_eq (acc : Nat) (b : UInt8) (bs : List UInt8) :
    parseDigitsAux acc (b :: bs) =
      if isDimacsDigit b then
        let acc' := acc * 10 + (b.toNat - 48)
        if acc' < dimacsBound then parseDigitsAux acc' bs else none
      else if isDimacsWs b then some (acc, b :: bs)
      else none := rfl

private theorem parseClauseAux_succ_eq (fuel mv : Nat) (acc : List (Literal Nat))
    (bs : List UInt8) :
    parseClauseAux (fuel + 1) mv acc bs =
      match skipWsComments bs with
      | [] => none
      | 45 :: rest =>
        match parseNat rest with
        | some (v, rest') =>
          if 1 ≤ v && v ≤ mv then parseClauseAux fuel mv ((v, false) :: acc) rest' else none
        | none => none
      | b :: rest =>
        match parseNat (b :: rest) with
        | some (0, rest') => some (CNF.Clause.ofLiterals acc.reverse, rest')
        | some (v, rest') =>
          if 1 ≤ v && v ≤ mv then parseClauseAux fuel mv ((v, true) :: acc) rest' else none
        | none => none := rfl

private theorem parseClauses_zero_eq (mv : Nat) (cnf : CNF Nat) (bs : List UInt8) :
    parseClauses mv 0 cnf bs = if (skipWsComments bs).isEmpty then some cnf else none := rfl

private theorem parseClauses_succ_eq (mv k : Nat) (cnf : CNF Nat) (bs : List UInt8) :
    parseClauses mv (k + 1) cnf bs = (do
      let (cl, bs') ← parseClause mv bs
      parseClauses mv k (cnf.add cl) bs') := rfl

private theorem digit_bounds {b : UInt8} (hd : isDimacsDigit b = true) :
    48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  unfold isDimacsDigit at hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  exact hd

private theorem ws_false_of_digit {b : UInt8} (hd : isDimacsDigit b = true) :
    isDimacsWs b = false := by
  have := digit_bounds hd; unfold isDimacsWs; grind

private theorem ne_99_of_digit {b : UInt8} (hd : isDimacsDigit b = true) : b ≠ 99 := by
  have := digit_bounds hd; grind

private theorem ne_45_of_digit {b : UInt8} (hd : isDimacsDigit b = true) : b ≠ 45 := by
  have := digit_bounds hd; grind

private theorem skipWsCommentsAux_comment_append {body rest : List UInt8}
    (hbody : ∀ b ∈ body, b ≠ 10) :
    skipWsCommentsAux true (body ++ 10 :: rest) = skipWsCommentsAux false rest := by
  induction body with
  | nil => exact skipWsCommentsAux_true_10 rest
  | cons b bs ih =>
    have hb : b ≠ 10 := hbody b List.mem_cons_self
    have htl : ∀ c ∈ bs, c ≠ 10 := fun c hc => hbody c (List.mem_cons_of_mem _ hc)
    rw [List.cons_append, skipWsCommentsAux_true_cons_ne hb, ih htl]

private theorem skipWsCommentsAux_comment_eof {body : List UInt8}
    (hbody : ∀ b ∈ body, b ≠ 10) :
    skipWsCommentsAux true body = [] := by
  induction body with
  | nil => exact skipWsCommentsAux_true_nil
  | cons b bs ih =>
    have hb : b ≠ 10 := hbody b List.mem_cons_self
    have htl : ∀ c ∈ bs, c ≠ 10 := fun c hc => hbody c (List.mem_cons_of_mem _ hc)
    rw [skipWsCommentsAux_true_cons_ne hb, ih htl]

private theorem skipWsComments_trivia_append {t rest : List UInt8} (ht : DimacsTrivia t) :
    skipWsComments (t ++ rest) = skipWsComments rest := by
  induction ht with
  | nil => rfl
  | ws hws _ ih =>
    rw [List.cons_append, skipWsComments, skipWsCommentsAux_false_cons]
    simp only [hws, ↓reduceIte]
    exact ih
  | @comment body bs hbody _ ih =>
    have h1 : (99 :: body ++ 10 :: bs) ++ rest = 99 :: (body ++ 10 :: (bs ++ rest)) := by
      simp [List.append_assoc]
    rw [h1, skipWsComments, skipWsCommentsAux_false_cons]
    have hws99 : isDimacsWs 99 = false := rfl
    simp only [hws99, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rw [skipWsCommentsAux_comment_append hbody]
    exact ih

private theorem split_at_nl (bs : List UInt8) :
    (∀ b ∈ bs, b ≠ 10) ∨ ∃ body rest, (∀ b ∈ body, b ≠ 10) ∧ bs = body ++ 10 :: rest := by
  induction bs with
  | nil => left; intro _ h; cases h
  | cons b tl ih =>
    by_cases h10 : b = 10
    · right
      refine ⟨[], tl, ?_, by simp [h10]⟩
      intro _ h; cases h
    · rcases ih with hno | ⟨body, rest, hbody, htl⟩
      · left
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact h10
        · exact hno c hmem
      · right
        refine ⟨b :: body, rest, ?_, by simp [htl]⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact h10
        · exact hbody c hmem

private theorem skipWsComments_eq_cons_iff {bs rest : List UInt8} {b : UInt8} :
    skipWsComments bs = b :: rest ↔
      isDimacsWs b = false ∧ b ≠ 99 ∧ ∃ t, DimacsTrivia t ∧ bs = t ++ b :: rest := by
  constructor
  · intro h
    suffices ∀ n (xs : List UInt8), xs.length ≤ n → skipWsComments xs = b :: rest →
        isDimacsWs b = false ∧ b ≠ 99 ∧ ∃ t, DimacsTrivia t ∧ xs = t ++ b :: rest from
      this bs.length bs (Nat.le_refl _) h
    intro n
    induction n with
    | zero =>
      intro xs hlen hskip
      cases xs with
      | nil => rw [skipWsComments, skipWsCommentsAux_false_nil] at hskip; cases hskip
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro xs hlen hskip
      cases xs with
      | nil => rw [skipWsComments, skipWsCommentsAux_false_nil] at hskip; cases hskip
      | cons x xs' =>
        rw [skipWsComments, skipWsCommentsAux_false_cons] at hskip
        by_cases hws : isDimacsWs x = true
        · simp only [hws, ↓reduceIte] at hskip
          have ⟨h1, h2, t, ht, heq⟩ := ih xs' (by simp at hlen; omega) hskip
          exact ⟨h1, h2, x :: t, .ws hws ht, by simp [heq]⟩
        · simp only [Bool.eq_false_iff.mpr hws, Bool.false_eq_true, ↓reduceIte] at hskip
          by_cases hc : x = 99
          · subst hc
            simp only [beq_self_eq_true, ↓reduceIte] at hskip
            rcases split_at_nl xs' with hno | ⟨body, tail, hbody, hxs'⟩
            · rw [skipWsCommentsAux_comment_eof hno] at hskip; cases hskip
            · rw [hxs', skipWsCommentsAux_comment_append hbody] at hskip
              have hlen' : tail.length ≤ n := by
                simp only [hxs', List.length_cons, List.length_append] at hlen; omega
              have ⟨h1, h2, t, ht, heq⟩ := ih tail hlen' hskip
              refine ⟨h1, h2, 99 :: body ++ 10 :: t, .comment hbody ht, ?_⟩
              simp [hxs', heq, List.append_assoc]
          · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte] at hskip
            injection hskip with hxb htl
            subst hxb; subst htl
            exact ⟨Bool.eq_false_iff.mpr hws, hc, [], .nil, rfl⟩
  · rintro ⟨hws, h99, t, ht, rfl⟩
    rw [skipWsComments_trivia_append ht, skipWsComments, skipWsCommentsAux_false_cons]
    simp only [hws, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne h99]

private theorem skipWsComments_eq_nil_iff {bs : List UInt8} :
    skipWsComments bs = [] ↔
      ∃ t, DimacsTrivia t ∧
        (bs = t ∨ ∃ body, (∀ b ∈ body, b ≠ 10) ∧ bs = t ++ 99 :: body) := by
  constructor
  · intro h
    suffices ∀ n (xs : List UInt8), xs.length ≤ n → skipWsComments xs = [] →
        ∃ t, DimacsTrivia t ∧
          (xs = t ∨ ∃ body, (∀ b ∈ body, b ≠ 10) ∧ xs = t ++ 99 :: body) from
      this bs.length bs (Nat.le_refl _) h
    intro n
    induction n with
    | zero =>
      intro xs hlen _
      cases xs with
      | nil => exact ⟨[], .nil, Or.inl rfl⟩
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro xs hlen hskip
      cases xs with
      | nil => exact ⟨[], .nil, Or.inl rfl⟩
      | cons x xs' =>
        rw [skipWsComments, skipWsCommentsAux_false_cons] at hskip
        by_cases hws : isDimacsWs x = true
        · simp only [hws, ↓reduceIte] at hskip
          rcases ih xs' (by simp at hlen; omega) hskip with ⟨t, ht, htEq | ⟨body, hbody, htEq⟩⟩
          · exact ⟨x :: t, .ws hws ht, Or.inl (by simp [htEq])⟩
          · exact ⟨x :: t, .ws hws ht, Or.inr ⟨body, hbody, by simp [htEq]⟩⟩
        · simp only [Bool.eq_false_iff.mpr hws, Bool.false_eq_true, ↓reduceIte] at hskip
          by_cases hc : x = 99
          · subst hc
            simp only [beq_self_eq_true, ↓reduceIte] at hskip
            rcases split_at_nl xs' with hno | ⟨body, tail, hbody, hxs'⟩
            · exact ⟨[], .nil, Or.inr ⟨xs', hno, rfl⟩⟩
            · rw [hxs', skipWsCommentsAux_comment_append hbody] at hskip
              have hlen' : tail.length ≤ n := by
                simp only [hxs', List.length_cons, List.length_append] at hlen; omega
              rcases ih tail hlen' hskip with ⟨t, ht, htEq | ⟨body2, hbody2, htEq⟩⟩
              · exact ⟨99 :: body ++ 10 :: t, .comment hbody ht,
                  Or.inl (by simp [hxs', htEq])⟩
              · refine ⟨99 :: body ++ 10 :: t, .comment hbody ht, Or.inr ⟨body2, hbody2, ?_⟩⟩
                simp [hxs', htEq, List.append_assoc]
          · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte] at hskip
            cases hskip
  · rintro ⟨t, ht, rfl | ⟨body, hbody, rfl⟩⟩
    · have := skipWsComments_trivia_append (rest := []) ht
      simpa [skipWsComments, skipWsCommentsAux_false_nil] using this
    · rw [skipWsComments_trivia_append ht, skipWsComments, skipWsCommentsAux_false_cons]
      have hws99 : isDimacsWs 99 = false := rfl
      simp only [hws99, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      exact skipWsCommentsAux_comment_eof hbody

/-! ## 3. Whitespace & Decimal Integer Lemmas -/

private theorem skipWs_eq_iff {bs rest : List UInt8} :
    skipWs bs = rest ↔
      (∃ ws, (∀ b ∈ ws, isDimacsWs b = true) ∧ bs = ws ++ rest) ∧
      (∀ b r, rest = b :: r → isDimacsWs b = false) := by
  constructor
  · intro h
    induction bs with
    | nil =>
      rw [skipWs_nil_eq] at h; subst h
      refine ⟨⟨[], ?_, rfl⟩, ?_⟩
      · intro _ hm; cases hm
      · intro _ _ heq; cases heq
    | cons b bs' ih =>
      rw [skipWs_cons_eq] at h
      by_cases hws : isDimacsWs b = true
      · simp only [hws, ↓reduceIte] at h
        rcases ih h with ⟨⟨ws, hws', heq⟩, hhead⟩
        refine ⟨⟨b :: ws, ?_, by simp [heq]⟩, hhead⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hm
        · exact hws
        · exact hws' c hm
      · simp only [Bool.eq_false_iff.mpr hws, Bool.false_eq_true, ↓reduceIte] at h
        subst h
        refine ⟨⟨[], ?_, rfl⟩, ?_⟩
        · intro _ hm; cases hm
        · intro c r heq; injection heq with hcb _; subst hcb
          exact Bool.eq_false_iff.mpr hws
  · rintro ⟨⟨ws, hws, rfl⟩, hhead⟩
    induction ws with
    | nil =>
      cases rest with
      | nil => exact skipWs_nil_eq
      | cons b r =>
        rw [List.nil_append, skipWs_cons_eq]
        simp only [hhead b r rfl, Bool.false_eq_true, ↓reduceIte]
    | cons b ws' ih =>
      rw [List.cons_append, skipWs_cons_eq]
      simp only [hws b List.mem_cons_self, ↓reduceIte]
      exact ih (fun c hc => hws c (List.mem_cons_of_mem _ hc))

private theorem skipWs1_eq_some_iff {bs rest : List UInt8} :
    skipWs1 bs = some rest ↔
      (∃ ws, DimacsWs1 ws ∧ bs = ws ++ rest) ∧
      (∀ b r, rest = b :: r → isDimacsWs b = false) := by
  cases bs with
  | nil =>
    simp only [skipWs1, reduceCtorEq, false_iff, not_and]
    rintro ⟨ws, ⟨hne, _⟩, heq⟩ _
    cases ws with
    | nil => exact hne rfl
    | cons _ _ => cases heq
  | cons b bs' =>
    simp only [skipWs1]
    by_cases hws : isDimacsWs b = true
    · simp only [hws, ↓reduceIte, Option.some.injEq, skipWs_eq_iff]
      constructor
      · rintro ⟨⟨ws, hws', rfl⟩, hhead⟩
        refine ⟨⟨b :: ws, ⟨List.cons_ne_nil _ _, ?_⟩, rfl⟩, hhead⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hm
        · exact hws
        · exact hws' c hm
      · rintro ⟨⟨ws, ⟨hne, hws'⟩, heq⟩, hhead⟩
        cases ws with
        | nil => exact absurd rfl hne
        | cons w ws' =>
          injection heq with hbw htl
          exact ⟨⟨ws', fun c hc => hws' c (List.mem_cons_of_mem _ hc), htl⟩, hhead⟩
    · simp only [hws, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      rintro ⟨ws, ⟨hne, hws'⟩, heq⟩ _
      cases ws with
      | nil => exact hne rfl
      | cons w ws' =>
        injection heq with hbw _
        subst hbw
        exact hws (hws' b List.mem_cons_self)

private theorem foldl_digits_ge (ds : List UInt8) (acc : Nat) :
    acc ≤ ds.foldl (fun a b => a * 10 + (b.toNat - 48)) acc := by
  induction ds generalizing acc with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (by omega) (ih _)

private theorem parseDigitsAux_eq_some_iff {acc n : Nat} {bs rest : List UInt8}
    (hacc : acc < dimacsBound) :
    parseDigitsAux acc bs = some (n, rest) ↔
      ∃ ds, (∀ b ∈ ds, isDimacsDigit b = true) ∧
        ds.foldl (fun a b => a * 10 + (b.toNat - 48)) acc = n ∧
        n < dimacsBound ∧ bs = ds ++ rest ∧ DimacsDelim rest := by
  induction bs generalizing acc with
  | nil =>
    rw [parseDigitsAux_nil_eq]
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      refine ⟨[], ?_, rfl, hacc, rfl, trivial⟩
      intro _ h; cases h
    · rintro ⟨ds, _, hval, _, heq, _⟩
      cases ds with
      | nil => exact ⟨hval, by simpa using heq⟩
      | cons _ _ => simp at heq
  | cons b bs' ih =>
    rw [parseDigitsAux_cons_eq]
    by_cases hd : isDimacsDigit b = true
    · simp only [hd, ↓reduceIte]
      have hwsb : isDimacsWs b = false := ws_false_of_digit hd
      by_cases hlt : acc * 10 + (b.toNat - 48) < dimacsBound
      · simp only [hlt, ↓reduceIte, ih hlt]
        constructor
        · rintro ⟨ds, hds, hval, hn, rfl, hdel⟩
          refine ⟨b :: ds, ?_, hval, hn, rfl, hdel⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hm
          · exact hd
          · exact hds c hm
        · rintro ⟨ds, hds, hval, hn, heq, hdel⟩
          cases ds with
          | nil =>
            simp only [List.nil_append] at heq
            rw [← heq] at hdel
            simp [DimacsDelim, hwsb] at hdel
          | cons d ds' =>
            injection heq with hbd htl
            subst hbd
            exact ⟨ds', fun c hc => hds c (List.mem_cons_of_mem _ hc), hval, hn, htl, hdel⟩
      · simp only [hlt, ↓reduceIte, reduceCtorEq, false_iff]
        rintro ⟨ds, _, hval, hn, heq, hdel⟩
        cases ds with
        | nil =>
          simp only [List.nil_append] at heq
          rw [← heq] at hdel
          simp [DimacsDelim, hwsb] at hdel
        | cons d ds' =>
          injection heq with hbd _
          subst hbd
          have hge := foldl_digits_ge ds' (acc * 10 + (b.toNat - 48))
          simp only [List.foldl_cons] at hval
          omega
    · simp only [Bool.eq_false_iff.mpr hd, Bool.false_eq_true, ↓reduceIte]
      by_cases hws : isDimacsWs b = true
      · simp only [hws, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          refine ⟨[], ?_, rfl, hacc, rfl, hws⟩
          intro _ h; cases h
        · rintro ⟨ds, hds, hval, _, heq, _⟩
          cases ds with
          | nil => exact ⟨hval, by simpa using heq⟩
          | cons d _ =>
            injection heq with hbd _
            subst hbd
            exact absurd (hds b List.mem_cons_self) hd
      · simp only [Bool.eq_false_iff.mpr hws, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
          false_iff]
        rintro ⟨ds, hds, _, _, heq, hdel⟩
        cases ds with
        | nil =>
          simp only [List.nil_append] at heq
          rw [← heq] at hdel
          exact hws hdel
        | cons d _ =>
          injection heq with hbd _
          subst hbd
          exact hd (hds b List.mem_cons_self)

private theorem parseNat_eq_some_iff {bs rest : List UInt8} {n : Nat} :
    parseNat bs = some (n, rest) ↔
      ∃ ds, DimacsDecNat ds n ∧ bs = ds ++ rest ∧ DimacsDelim rest := by
  cases bs with
  | nil =>
    simp only [parseNat, reduceCtorEq, false_iff]
    rintro ⟨ds, ⟨hne, _⟩, heq, _⟩
    cases ds with
    | nil => exact hne rfl
    | cons _ _ => cases heq
  | cons b bs' =>
    simp only [parseNat]
    by_cases hd : isDimacsDigit b = true
    · have hb : b.toNat - 48 < dimacsBound := by
        have := digit_bounds hd; unfold dimacsBound; omega
      simp only [hd, ↓reduceIte, parseDigitsAux_eq_some_iff hb]
      constructor
      · rintro ⟨ds, hds, hval, hn, rfl, hdel⟩
        refine ⟨b :: ds, ⟨List.cons_ne_nil _ _, ?_, ?_, hn⟩, rfl, hdel⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hm
          · exact hd
          · exact hds c hm
        · simpa [List.foldl_cons] using hval
      · rintro ⟨ds, ⟨hne, hds, hval, hn⟩, heq, hdel⟩
        cases ds with
        | nil => exact absurd rfl hne
        | cons d ds' =>
          injection heq with hbd htl
          subst hbd
          refine ⟨ds', fun c hc => hds c (List.mem_cons_of_mem _ hc), ?_, hn, htl, hdel⟩
          simpa [List.foldl_cons] using hval
    · simp only [hd, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨ds, ⟨hne, hds, _⟩, heq, _⟩
      cases ds with
      | nil => exact hne rfl
      | cons d _ =>
        injection heq with hbd _
        subst hbd
        exact hd (hds b List.mem_cons_self)

/-! ## 4. Header, Clause & Document Equivalence Lemmas -/

private theorem parseHeader_eq_some_iff {bs rest : List UInt8} {mv nc : Nat} :
    parseHeader bs = some (mv, nc, rest) ↔
      ∃ t ws1 ws2 ws3 dMv dNc,
        DimacsTrivia t ∧ DimacsWs1 ws1 ∧ DimacsWs1 ws2 ∧ DimacsWs1 ws3 ∧
        DimacsDecNat dMv mv ∧ DimacsDecNat dNc nc ∧ DimacsDelim rest ∧
        bs = t ++ [112] ++ ws1 ++ [99, 110, 102] ++ ws2 ++ dMv ++ ws3 ++ dNc ++ rest := by
  constructor
  · intro h
    unfold parseHeader at h
    cases hskip : skipWsComments bs with
    | nil => simp [hskip] at h
    | cons b0 bs1 =>
      rw [hskip] at h
      by_cases hb0 : b0 = 112
      · subst hb0
        have h1 : (do
            let bs2 ← skipWs1 bs1
            match bs2 with
            | 99 :: 110 :: 102 :: bs3 =>
              let bs4 ← skipWs1 bs3
              let (mv, bs5) ← parseNat bs4
              let bs6 ← skipWs1 bs5
              let (nc, bs7) ← parseNat bs6
              some (mv, nc, bs7)
            | _ => none) = some (mv, nc, rest) := h
        cases hws1 : skipWs1 bs1 with
        | none => simp [hws1] at h1
        | some bs2 =>
          simp only [hws1, bind, Option.bind] at h1
          rcases bs2 with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, bs3⟩⟩⟩
          · simp at h1
          · simp at h1
          · simp at h1
          · by_cases hcnf : c1 = 99 ∧ c2 = 110 ∧ c3 = 102
            · rcases hcnf with ⟨rfl, rfl, rfl⟩
              have h2 : (do
                  let bs4 ← skipWs1 bs3
                  let (mv, bs5) ← parseNat bs4
                  let bs6 ← skipWs1 bs5
                  let (nc, bs7) ← parseNat bs6
                  some (mv, nc, bs7)) = some (mv, nc, rest) := h1
              cases hws2 : skipWs1 bs3 with
              | none => simp [hws2] at h2
              | some bs4 =>
                simp only [hws2, bind, Option.bind] at h2
                cases hmv : parseNat bs4 with
                | none => simp [hmv] at h2
                | some p1 =>
                  rcases p1 with ⟨mv', bs5⟩
                  simp only [hmv] at h2
                  cases hws3 : skipWs1 bs5 with
                  | none => simp [hws3] at h2
                  | some bs6 =>
                    simp only [hws3] at h2
                    cases hnc : parseNat bs6 with
                    | none => simp [hnc] at h2
                    | some p2 =>
                      rcases p2 with ⟨nc', bs7⟩
                      simp only [hnc, Option.some.injEq, Prod.mk.injEq] at h2
                      rcases h2 with ⟨rfl, rfl, rfl⟩
                      rcases (skipWsComments_eq_cons_iff.mp hskip).2.2 with ⟨t, ht, hbs⟩
                      rcases (skipWs1_eq_some_iff.mp hws1).1 with ⟨ws1, hW1, hbs1⟩
                      rcases (skipWs1_eq_some_iff.mp hws2).1 with ⟨ws2, hW2, hbs3⟩
                      rcases parseNat_eq_some_iff.mp hmv with ⟨dMv, hDMv, hbs4, _⟩
                      rcases (skipWs1_eq_some_iff.mp hws3).1 with ⟨ws3, hW3, hbs5⟩
                      rcases parseNat_eq_some_iff.mp hnc with ⟨dNc, hDNc, hbs6, hdel⟩
                      refine ⟨t, ws1, ws2, ws3, dMv, dNc, ht, hW1, hW2, hW3, hDMv, hDNc, hdel, ?_⟩
                      simp [hbs, hbs1, hbs3, hbs4, hbs5, hbs6, List.append_assoc]
            · split at h1
              · rename_i heq
                injection heq with hc1 htl; injection htl with hc2 htl2; injection htl2 with hc3 _
                exact absurd ⟨hc1, hc2, hc3⟩ hcnf
              · cases h1
      · split at h
        · rename_i heq; injection heq with h1 _; exact absurd h1 hb0
        · cases h
  · rintro ⟨t, ws1, ws2, ws3, dMv, dNc, ht, hW1, hW2, hW3, hDMv, hDNc, hdel, rfl⟩
    have hskip : skipWsComments (t ++ [112] ++ ws1 ++ [99, 110, 102] ++ ws2 ++
        dMv ++ ws3 ++ dNc ++ rest) =
        112 :: (ws1 ++ [99, 110, 102] ++ ws2 ++ dMv ++ ws3 ++ dNc ++ rest) := by
      rw [skipWsComments_eq_cons_iff]
      refine ⟨rfl, by decide, t, ht, ?_⟩
      simp [List.append_assoc]
    have hws1 : skipWs1 (ws1 ++ [99, 110, 102] ++ ws2 ++ dMv ++ ws3 ++ dNc ++ rest) =
        some (99 :: 110 :: 102 :: (ws2 ++ dMv ++ ws3 ++ dNc ++ rest)) := by
      rw [skipWs1_eq_some_iff]
      refine ⟨⟨ws1, hW1, by simp [List.append_assoc]⟩, ?_⟩
      intro b r heq; injection heq with h _; subst h; rfl
    have hws2 : skipWs1 (ws2 ++ dMv ++ ws3 ++ dNc ++ rest) =
        some (dMv ++ ws3 ++ dNc ++ rest) := by
      rw [skipWs1_eq_some_iff]
      refine ⟨⟨ws2, hW2, by simp [List.append_assoc]⟩, ?_⟩
      intro b r heq
      cases hd : dMv with
      | nil => exact absurd hd hDMv.1
      | cons d ds =>
        rw [hd] at heq; simp only [List.cons_append] at heq
        injection heq with h _; subst h
        exact ws_false_of_digit (hDMv.2.1 d (by simp [hd]))
    have hdelMv : DimacsDelim (ws3 ++ dNc ++ rest) := by
      cases hw : ws3 with
      | nil => exact absurd hw hW3.1
      | cons w ws =>
        simp only [List.cons_append, DimacsDelim]
        exact hW3.2 w (by simp [hw])
    have hmv : parseNat (dMv ++ ws3 ++ dNc ++ rest) = some (mv, ws3 ++ dNc ++ rest) := by
      rw [parseNat_eq_some_iff]
      exact ⟨dMv, hDMv, by simp [List.append_assoc], hdelMv⟩
    have hws3 : skipWs1 (ws3 ++ dNc ++ rest) = some (dNc ++ rest) := by
      rw [skipWs1_eq_some_iff]
      refine ⟨⟨ws3, hW3, by simp [List.append_assoc]⟩, ?_⟩
      intro b r heq
      cases hd : dNc with
      | nil => exact absurd hd hDNc.1
      | cons d ds =>
        rw [hd] at heq; simp only [List.cons_append] at heq
        injection heq with h _; subst h
        exact ws_false_of_digit (hDNc.2.1 d (by simp [hd]))
    have hnc : parseNat (dNc ++ rest) = some (nc, rest) := by
      rw [parseNat_eq_some_iff]
      exact ⟨dNc, hDNc, rfl, hdel⟩
    unfold parseHeader
    rw [hskip]
    simp only [hws1, hws2, hmv, hws3, hnc, bind, Option.bind]

private theorem parseClauseAux_eq_some_iff {fuel mv : Nat} {acc : List (Literal Nat)}
    {bs rest : List UInt8} {cl : CNF.Clause Nat} (hfuel : bs.length + 1 ≤ fuel) :
    parseClauseAux fuel mv acc bs = some (cl, rest) ↔
      ∃ lits, DimacsClause mv bs lits rest ∧ cl = CNF.Clause.ofLiterals (acc.reverse ++ lits) := by
  induction fuel generalizing acc bs with
  | zero => omega
  | succ fuel ih =>
    constructor
    · intro h
      rw [parseClauseAux_succ_eq] at h
      cases hskip : skipWsComments bs with
      | nil => rw [hskip] at h; cases h
      | cons b r =>
        rw [hskip] at h
        rcases (skipWsComments_eq_cons_iff.mp hskip).2.2 with ⟨t, ht, hbs⟩
        by_cases h45 : b = 45
        · subst h45
          have h1 : (match parseNat r with
              | some (v, rest') =>
                if 1 ≤ v && v ≤ mv then parseClauseAux fuel mv ((v, false) :: acc) rest' else none
              | none => none) = some (cl, rest) := h
          cases hnat : parseNat r with
          | none => rw [hnat] at h1; cases h1
          | some p =>
            rcases p with ⟨v, rest'⟩
            rw [hnat] at h1; dsimp only at h1
            by_cases hrange : (1 ≤ v && v ≤ mv) = true
            · simp only [hrange, ↓reduceIte] at h1
              rcases parseNat_eq_some_iff.mp hnat with ⟨ds, hds, hr, hdel⟩
              have hpos : 0 < ds.length := List.length_pos_iff.mpr hds.1
              have hlt : rest'.length + 1 ≤ fuel := by
                rw [hbs, hr, List.length_append, List.length_cons, List.length_append] at hfuel
                omega
              rcases (ih hlt).mp h1 with ⟨lits, hcl, hclEq⟩
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
              refine ⟨(v, false) :: lits, ?_, ?_⟩
              · have heq : bs = t ++ 45 :: ds ++ rest' := by
                  simp [hbs, hr, List.append_assoc]
                rw [heq]
                exact .neg ht hds hrange.1 hrange.2 hdel hcl
              · simpa [List.reverse_cons, List.append_assoc] using hclEq
            · simp only [Bool.eq_false_iff.mpr hrange, Bool.false_eq_true, ↓reduceIte] at h1
              cases h1
        · have hstep : (match parseNat (b :: r) with
              | some (0, rest') => some (CNF.Clause.ofLiterals acc.reverse, rest')
              | some (v, rest') =>
                if 1 ≤ v && v ≤ mv then parseClauseAux fuel mv ((v, true) :: acc) rest' else none
              | none => none) = some (cl, rest) := by
            split at h
            · contradiction
            · rename_i h'; injection h' with h1 _; exact absurd h1 h45
            · rename_i h'; injection h' with h1 h2; subst h1; subst h2; exact h
          cases hnat : parseNat (b :: r) with
          | none => rw [hnat] at hstep; cases hstep
          | some p =>
            rcases p with ⟨v, rest'⟩
            rw [hnat] at hstep
            rcases parseNat_eq_some_iff.mp hnat with ⟨ds, hds, hr, hdel⟩
            cases v with
            | zero =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hstep
              rcases hstep with ⟨rfl, rfl⟩
              refine ⟨[], ?_, by simp⟩
              have heq : bs = t ++ ds ++ rest' := by simp [hbs, hr, List.append_assoc]
              rw [heq]
              exact .zero ht hds hdel
            | succ v' =>
              have hstep' : (if 1 ≤ v' + 1 && v' + 1 ≤ mv then
                  parseClauseAux fuel mv ((v' + 1, true) :: acc) rest' else none) =
                  some (cl, rest) := hstep
              by_cases hrange : (1 ≤ v' + 1 && v' + 1 ≤ mv) = true
              · simp only [hrange, ↓reduceIte] at hstep'
                have hpos : 0 < ds.length := List.length_pos_iff.mpr hds.1
                have hlt : rest'.length + 1 ≤ fuel := by
                  rw [hbs, hr, List.length_append, List.length_append] at hfuel; omega
                rcases (ih hlt).mp hstep' with ⟨lits, hcl, hclEq⟩
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
                refine ⟨(v' + 1, true) :: lits, ?_, ?_⟩
                · have heq : bs = t ++ ds ++ rest' := by simp [hbs, hr, List.append_assoc]
                  rw [heq]
                  exact .pos ht hds hrange.1 hrange.2 hdel hcl
                · simpa [List.reverse_cons, List.append_assoc] using hclEq
              · simp only [Bool.eq_false_iff.mpr hrange, Bool.false_eq_true, ↓reduceIte] at hstep'
                cases hstep'
    · rintro ⟨lits, hcl, rfl⟩
      cases hcl with
      | @zero t ds _ ht hds hdel =>
        cases hd0 : ds with
        | nil => exact absurd hd0 hds.1
        | cons d ds' =>
          have hd : isDimacsDigit d = true := hds.2.1 d (by simp [hd0])
          have hskip : skipWsComments (t ++ (d :: ds') ++ rest) = d :: (ds' ++ rest) := by
            rw [skipWsComments_eq_cons_iff]
            exact ⟨ws_false_of_digit hd, ne_99_of_digit hd, t, ht, by simp [List.append_assoc]⟩
          have hnat : parseNat (d :: (ds' ++ rest)) = some (0, rest) := by
            rw [parseNat_eq_some_iff]
            exact ⟨d :: ds', hd0 ▸ hds, rfl, hdel⟩
          have hne45 : d ≠ 45 := ne_45_of_digit hd
          rw [parseClauseAux_succ_eq, hskip]
          split
          · contradiction
          · rename_i heq; injection heq with h1 _; exact absurd h1 hne45
          · rename_i heq; injection heq with h1 h2; subst h1; subst h2; rw [hnat]; simp
      | @pos t ds v r1 lits1 _ ht hds h1 hle hdel hnext =>
        cases hd0 : ds with
        | nil => exact absurd hd0 hds.1
        | cons d ds' =>
          have hd : isDimacsDigit d = true := hds.2.1 d (by simp [hd0])
          have hskip : skipWsComments (t ++ (d :: ds') ++ r1) = d :: (ds' ++ r1) := by
            rw [skipWsComments_eq_cons_iff]
            exact ⟨ws_false_of_digit hd, ne_99_of_digit hd, t, ht, by simp [List.append_assoc]⟩
          have hnat : parseNat (d :: (ds' ++ r1)) = some (v, r1) := by
            rw [parseNat_eq_some_iff]
            exact ⟨d :: ds', hd0 ▸ hds, rfl, hdel⟩
          have hne45 : d ≠ 45 := ne_45_of_digit hd
          have hlt : r1.length + 1 ≤ fuel := by
            simp only [hd0, List.length_append, List.length_cons] at hfuel; omega
          have hrec := (ih (acc := (v, true) :: acc) hlt).mpr
            ⟨lits1, hnext, by simp [List.reverse_cons, List.append_assoc]⟩
          rw [parseClauseAux_succ_eq, hskip]
          split
          · contradiction
          · rename_i heq; injection heq with h1' _; exact absurd h1' hne45
          · rename_i heq; injection heq with h1' h2'; subst h1'; subst h2'
            rw [hnat]
            cases hv : v with
            | zero => omega
            | succ v' =>
              have hrange : (1 ≤ v' + 1 && v' + 1 ≤ mv) = true := by
                simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
              change (if 1 ≤ v' + 1 && v' + 1 ≤ mv then
                  parseClauseAux fuel mv ((v' + 1, true) :: acc) r1 else none) = _
              simp only [hrange, ↓reduceIte]
              simpa [hv] using hrec
      | @neg t ds v r1 lits1 _ ht hds h1 hle hdel hnext =>
        have hskip : skipWsComments (t ++ 45 :: ds ++ r1) = 45 :: (ds ++ r1) := by
          rw [skipWsComments_eq_cons_iff]
          exact ⟨rfl, by decide, t, ht, by simp [List.append_assoc]⟩
        have hnat : parseNat (ds ++ r1) = some (v, r1) := by
          rw [parseNat_eq_some_iff]; exact ⟨ds, hds, rfl, hdel⟩
        have hpos : 0 < ds.length := List.length_pos_iff.mpr hds.1
        have hlt : r1.length + 1 ≤ fuel := by
          simp only [List.length_append, List.length_cons] at hfuel; omega
        have hrec := (ih (acc := (v, false) :: acc) hlt).mpr
          ⟨lits1, hnext, by simp [List.reverse_cons, List.append_assoc]⟩
        rw [parseClauseAux_succ_eq, hskip]
        change (match parseNat (ds ++ r1) with
          | some (v, rest') =>
            if 1 ≤ v && v ≤ mv then parseClauseAux fuel mv ((v, false) :: acc) rest' else none
          | none => none) = _
        rw [hnat]
        have hrange : (1 ≤ v && v ≤ mv) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, hle⟩
        simp only [hrange, ↓reduceIte]
        exact hrec

private theorem parseClause_eq_some_iff {mv : Nat} {bs rest : List UInt8} {cl : CNF.Clause Nat} :
    parseClause mv bs = some (cl, rest) ↔
      ∃ lits, DimacsClause mv bs lits rest ∧ cl = CNF.Clause.ofLiterals lits := by
  unfold parseClause
  simpa using (parseClauseAux_eq_some_iff (fuel := bs.length + 1) (acc := []) (Nat.le_refl _))

private theorem cnf_add_toList (cnf : CNF Nat) (cl : CNF.Clause Nat) :
    (cnf.add cl).clauses.toList = cnf.clauses.toList ++ [cl] := by
  simp [CNF.add]

private theorem parseClauses_eq_some_iff {mv nc : Nat} {acc res : CNF Nat} {bs : List UInt8} :
    parseClauses mv nc acc bs = some res ↔
      ∃ cls, cls.length = nc ∧ DimacsClauses mv bs cls ∧
        res = CNF.mk (acc.clauses.toList ++ cls).toArray := by
  induction nc generalizing acc bs with
  | zero =>
    rw [parseClauses_zero_eq]
    by_cases hemp : (skipWsComments bs).isEmpty = true
    · simp only [hemp, ↓reduceIte, Option.some.injEq]
      have hnil : skipWsComments bs = [] := List.isEmpty_iff.mp hemp
      rcases skipWsComments_eq_nil_iff.mp hnil with ⟨t, ht, rfl | ⟨body, hbody, rfl⟩⟩
      · constructor
        · rintro rfl
          exact ⟨[], rfl, .eof ht, by cases acc; simp⟩
        · rintro ⟨cls, hlen, _, rfl⟩
          have : cls = [] := List.eq_nil_of_length_eq_zero hlen
          subst this; cases acc; simp
      · constructor
        · rintro rfl
          exact ⟨[], rfl, .eofComment ht hbody, by cases acc; simp⟩
        · rintro ⟨cls, hlen, _, rfl⟩
          have : cls = [] := List.eq_nil_of_length_eq_zero hlen
          subst this; cases acc; simp
    · simp only [hemp, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨cls, hlen, hcls, _⟩
      have hclsNil : cls = [] := List.eq_nil_of_length_eq_zero hlen
      subst hclsNil
      cases hcls with
      | eof ht =>
        have hnil := skipWsComments_eq_nil_iff.mpr ⟨_, ht, Or.inl rfl⟩
        simp [hnil] at hemp
      | eofComment ht hbody =>
        have hnil := skipWsComments_eq_nil_iff.mpr ⟨_, ht, Or.inr ⟨_, hbody, rfl⟩⟩
        simp [hnil] at hemp
  | succ k ih =>
    rw [parseClauses_succ_eq]
    constructor
    · intro h
      cases hcl : parseClause mv bs with
      | none => simp [hcl] at h
      | some p =>
        rcases p with ⟨cl, bs'⟩
        rw [hcl] at h; dsimp only [Option.bind] at h
        rcases parseClause_eq_some_iff.mp hcl with ⟨lits, hDC, rfl⟩
        rcases ih.mp h with ⟨cls, hlen, hDCs, rfl⟩
        refine ⟨CNF.Clause.ofLiterals lits :: cls, by simp [hlen], .cons hDC hDCs, ?_⟩
        simp [cnf_add_toList, List.append_assoc]
    · rintro ⟨cls, hlen, hDCs, rfl⟩
      cases hDCs with
      | eof _ => simp at hlen
      | eofComment _ _ => simp at hlen
      | @cons _ lits bs' cls' hDC hDCs' =>
        have hcl : parseClause mv bs = some (CNF.Clause.ofLiterals lits, bs') :=
          parseClause_eq_some_iff.mpr ⟨lits, hDC, rfl⟩
        rw [hcl]; dsimp only [Option.bind]
        apply ih.mpr
        refine ⟨cls', by simp at hlen; omega, hDCs', ?_⟩
        simp [cnf_add_toList, List.append_assoc]

/-! ## 5. Main Equivalence & Strict Textbook Subset Theorems -/

/-- Exact equivalence (`<= std3`) between operational `parseDimacs` and declarative `DimacsDoc`. -/
public theorem parseDimacs_eq_dimacsDoc (bs : List UInt8) (cnf : CNF Nat) :
    parseDimacs bs = some cnf ↔ DimacsDoc bs cnf := by
  unfold parseDimacs DimacsDoc
  constructor
  · intro h
    cases hhdr : parseHeader bs with
    | none => simp [hhdr] at h
    | some p =>
      rcases p with ⟨mv, nc, rest⟩
      rw [hhdr] at h; dsimp only [Option.bind] at h
      rcases parseHeader_eq_some_iff.mp hhdr with
        ⟨t, ws1, ws2, ws3, dMv, dNc, ht, hW1, hW2, hW3, hDMv, hDNc, hdel, hbs⟩
      rcases parseClauses_eq_some_iff.mp h with ⟨cls, hlen, hDCs, rfl⟩
      subst hlen
      refine ⟨t, ws1, ws2, ws3, dMv, dNc, mv, rest, cls,
        ht, hW1, hW2, hW3, hDMv, hDNc, hdel, hbs, hDCs, ?_⟩
      simp [CNF.empty]
  · rintro ⟨t, ws1, ws2, ws3, dMv, dNc, mv, rest, cls,
      ht, hW1, hW2, hW3, hDMv, hDNc, hdel, hbs, hDCs, rfl⟩
    have hhdr : parseHeader bs = some (mv, cls.length, rest) :=
      parseHeader_eq_some_iff.mpr
        ⟨t, ws1, ws2, ws3, dMv, dNc, ht, hW1, hW2, hW3, hDMv, hDNc, hdel, hbs⟩
    rw [hhdr]; dsimp only [Option.bind]
    apply parseClauses_eq_some_iff.mpr
    exact ⟨cls, rfl, hDCs, by simp [CNF.empty]⟩

/-- Functional uniqueness of `DimacsDoc`: each byte stream denotes at most one `CNF Nat`. -/
public theorem dimacsDoc_unique {bs : List UInt8} {c1 c2 : CNF Nat}
    (h1 : DimacsDoc bs c1) (h2 : DimacsDoc bs c2) : c1 = c2 := by
  have e1 := (parseDimacs_eq_dimacsDoc bs c1).mpr h1
  have e2 := (parseDimacs_eq_dimacsDoc bs c2).mpr h2
  rw [e1] at e2
  exact Option.some.inj e2

/-- Strict textbook header trivia: leading `'c' .. '\n'` lines only (no mid-line comments). -/
public inductive StandardCommentLines : List UInt8 → Prop where
  | nil : StandardCommentLines []
  | line {body rest} :
      (∀ b ∈ body, b ≠ 10) → StandardCommentLines rest →
      StandardCommentLines (99 :: body ++ 10 :: rest)

/-- Strict canonical textbook DIMACS document: line-start `'c'` comments, single-line
`p cnf <mv> <nc>\n` header, and `0`-terminated clauses with whitespace separators. -/
@[expose] public def StandardDimacsDoc (bs : List UInt8) (cnf : CNF Nat) : Prop :=
  ∃ comments dMv dNc mv rest cls,
    StandardCommentLines comments ∧
    DimacsDecNat dMv mv ∧ DimacsDecNat dNc cls.length ∧
    bs = comments ++ [112, 32, 99, 110, 102, 32] ++ dMv ++ [32] ++ dNc ++ [10] ++ rest ∧
    DimacsClauses mv rest cls ∧ cnf = CNF.mk cls.toArray

private theorem standardCommentLines_trivia {cs : List UInt8}
    (h : StandardCommentLines cs) : DimacsTrivia cs := by
  induction h with
  | nil => exact .nil
  | line hbody _ ih => exact .comment hbody ih

/-- Every `StandardDimacsDoc` is accepted by `parseDimacs` with the exact same `CNF Nat`. -/
public theorem standardDimacsDoc_sound {bs : List UInt8} {cnf : CNF Nat}
    (h : StandardDimacsDoc bs cnf) : parseDimacs bs = some cnf := by
  rcases h with ⟨cs, dMv, dNc, mv, rest, cls, hcs, hDMv, hDNc, hbs, hcls, rfl⟩
  rw [parseDimacs_eq_dimacsDoc]
  have hsp : DimacsWs1 [32] := ⟨List.cons_ne_nil _ _, fun b hb => by simp at hb; subst hb; rfl⟩
  have hcls' : DimacsClauses mv (10 :: rest) cls := by
    cases hcls with
    | eof ht => exact .eof (.ws rfl ht)
    | eofComment ht hbody => exact .eofComment (.ws rfl ht) hbody
    | cons hcl hrest =>
      refine .cons ?_ hrest
      cases hcl with
      | zero ht hd hdel => exact .zero (.ws rfl ht) hd hdel
      | pos ht hd h1 hle hdel hn => exact .pos (.ws rfl ht) hd h1 hle hdel hn
      | neg ht hd h1 hle hdel hn => exact .neg (.ws rfl ht) hd h1 hle hdel hn
  refine ⟨cs, [32], [32], [32], dMv, dNc, mv, 10 :: rest, cls,
    standardCommentLines_trivia hcs, hsp, hsp, hsp, hDMv, hDNc, rfl, ?_, hcls', rfl⟩
  simpa [List.append_assoc] using hbs

/-! ## 6. Corner-Case Regression Theorems (Kernel-Checked `rfl`, `<= std3`) -/

/-- Helper encoding an ASCII string literal as `List UInt8` (kernel-reducible). -/
@[expose] public def asciiBytes (s : String) : List UInt8 :=
  s.toList.map (fun c => c.toNat.toUInt8)

/-- CRLF (`\r\n`) line endings in comments, header, and clauses are accepted. -/
public theorem parseDimacs_crlf :
    parseDimacs (asciiBytes "c crlf comment\r\np cnf 2 1\r\n1 -2 0\r\n") =
      some (CNF.mk #[CNF.Clause.ofLiterals [(1, true), (2, false)]]) := rfl

/-- Tabs (`\t`) are accepted as whitespace separators in header and clauses. -/
public theorem parseDimacs_tabs :
    parseDimacs (asciiBytes "p\tcnf\t2\t1\n1\t-2\t0\n") =
      some (CNF.mk #[CNF.Clause.ofLiterals [(1, true), (2, false)]]) := rfl

/-- Leading, inter-clause, mid-clause, and trailing `'c'` comments are accepted. -/
public theorem parseDimacs_comments :
    parseDimacs (asciiBytes "c lead\np cnf 2 2\nc mid\n1 c inline\n2 0\nc between\n-1 0\nc end\n") =
      some (CNF.mk #[
        CNF.Clause.ofLiterals [(1, true), (2, true)],
        CNF.Clause.ofLiterals [(1, false)]
      ]) := rfl

/-- Unterminated trailing `'c'` comment at EOF (no final `'\n'`) is accepted. -/
public theorem parseDimacs_comment_eof :
    parseDimacs (asciiBytes "p cnf 1 1\n1 0\nc trailing without newline") =
      some (CNF.mk #[CNF.Clause.ofLiterals [(1, true)]]) := rfl

/-- Empty CNF (`p cnf 0 0\n`) parses to `CNF.empty` (trivially satisfiable). -/
public theorem parseDimacs_empty_cnf :
    parseDimacs (asciiBytes "p cnf 0 0\n") = some CNF.empty := rfl

/-- Empty clause (`p cnf 1 1\n0\n`) parses to a 1-clause CNF containing `[]` (UNSAT). -/
public theorem parseDimacs_empty_clause :
    parseDimacs (asciiBytes "p cnf 1 1\n0\n") =
      some (CNF.mk #[CNF.Clause.ofLiterals []]) := rfl

/-- `INT32_MIN` (`-2147483648`) is cleanly rejected without integer overflow. -/
public theorem parseDimacs_int32_min_reject :
    parseDimacs (asciiBytes "p cnf 1 1\n-2147483648 0\n") = none := rfl

/-- Negative zero (`-0`) is rejected. -/
public theorem parseDimacs_neg_zero_reject :
    parseDimacs (asciiBytes "p cnf 1 1\n-0 0\n") = none := rfl

/-- Variable/count bound overflow (`2^28 = 268435456`) is rejected. -/
public theorem parseDimacs_bound_overflow_reject :
    parseDimacs (asciiBytes "p cnf 268435456 0\n") = none := rfl

/-- Header clause-count mismatch (`nc = 2` with only `1` clause) is rejected. -/
public theorem parseDimacs_nc_mismatch_reject :
    parseDimacs (asciiBytes "p cnf 1 2\n1 0\n") = none := rfl

/-- Trailing non-comment junk after the final clause is rejected. -/
public theorem parseDimacs_trailing_junk_reject :
    parseDimacs (asciiBytes "p cnf 1 1\n1 0\njunk\n") = none := rfl

/-- SATLIB `%` end-of-file footer is rejected. -/
public theorem parseDimacs_satlib_percent_reject :
    parseDimacs (asciiBytes "p cnf 1 1\n1 0\n%\n0\n") = none := rfl

/-- Declarative `DimacsDoc` rejects `INT32_MIN` for every `cnf`. -/
public theorem not_dimacsDoc_int32_min (cnf : CNF Nat) :
    ¬ DimacsDoc (asciiBytes "p cnf 1 1\n-2147483648 0\n") cnf := by
  intro h
  have hp := (parseDimacs_eq_dimacsDoc _ cnf).mpr h
  rw [parseDimacs_int32_min_reject] at hp
  cases hp

/-- Declarative `DimacsDoc` rejects trailing junk for every `cnf`. -/
public theorem not_dimacsDoc_trailing_junk (cnf : CNF Nat) :
    ¬ DimacsDoc (asciiBytes "p cnf 1 1\n1 0\njunk\n") cnf := by
  intro h
  have hp := (parseDimacs_eq_dimacsDoc _ cnf).mpr h
  rw [parseDimacs_trailing_junk_reject] at hp
  cases hp

end LeanQbe.T.Examples.Kissat.Spec
