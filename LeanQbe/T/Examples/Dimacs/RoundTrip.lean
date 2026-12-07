/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Dimacs.Format

/-!
# Shared ASCII DIMACS Encoder Lemmas & Generalized Round-Trip (`Dimacs.RoundTrip`)

Pure (`Dimacs.Format`-only) proof library providing:
- `natToBytes_*` decimal ASCII length & digit lemmas.
- `mem_foldl_lit_max_le` & `cnfMaxVar_le_of_all` variable-bound lemmas.
- Generalized `parseDimacs_encodeDimacsWithMv` (arbitrary `nv < dimacsBound` with `nv ≥ maxVar`)
  and canonical corollary `parseDimacs_encodeDimacs`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Dimacs

open Std.Sat

/-! ## 1. Decimal ASCII encoding (`natToBytes*`) -/

@[simp] theorem natToBytesAux_zero (n : Nat) (acc : List UInt8) :
    natToBytesAux 0 n acc = acc := rfl

theorem natToBytesAux_succ (fuel n : Nat) (acc : List UInt8) :
    natToBytesAux (fuel + 1) n acc =
      if n < 10 then (48 + n % 10).toUInt8 :: acc
      else natToBytesAux fuel (n / 10) ((48 + n % 10).toUInt8 :: acc) := rfl

theorem natToBytesAux_acc (fuel n : Nat) (acc : List UInt8) :
    natToBytesAux fuel n acc = natToBytesAux fuel n [] ++ acc := by
  induction fuel generalizing n acc with
  | zero => simp [natToBytesAux]
  | succ fuel ih =>
    rw [natToBytesAux_succ, natToBytesAux_succ]
    by_cases h : n < 10 <;> simp only [h, ↓reduceIte] <;> grind

theorem natToBytesAux_fuel_irrel {f1 f2 n : Nat} (acc : List UInt8)
    (h1 : n < f1) (h2 : n < f2) : natToBytesAux f1 n acc = natToBytesAux f2 n acc := by
  induction f1 generalizing f2 n acc with
  | zero => omega
  | succ fuel1 ih =>
    cases f2 with
    | zero => omega
    | succ fuel2 =>
      rw [natToBytesAux_succ, natToBytesAux_succ]
      by_cases h : n < 10
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]; exact ih _ (by omega) (by omega)

theorem natToBytes_lt_10 {n : Nat} (h : n < 10) : natToBytes n = [(48 + n).toUInt8] := by
  unfold natToBytes; rw [natToBytesAux_succ]; simp only [h, ↓reduceIte, Nat.mod_eq_of_lt h]

theorem natToBytes_ge_10 {n : Nat} (h : 10 ≤ n) :
    natToBytes n = natToBytes (n / 10) ++ [(48 + n % 10).toUInt8] := by
  unfold natToBytes; conv => lhs; rw [natToBytesAux_succ]
  simp only [show ¬ n < 10 by omega, ↓reduceIte]
  rw [natToBytesAux_acc, natToBytesAux_fuel_irrel (f2 := n / 10 + 1) [] (by omega) (by omega)]

theorem natToBytes_length_pos (n : Nat) : 0 < (natToBytes n).length := by
  by_cases h : n < 10
  · rw [natToBytes_lt_10 h, List.length_singleton]; decide
  · rw [natToBytes_ge_10 (by omega), List.length_append, List.length_singleton]; omega

private theorem natToBytes_length_pow10 :
    ∀ k n : Nat, n < 10 ^ (k + 1) → (natToBytes n).length ≤ k + 1
  | 0, n, hn => by
    have hlt : n < 10 := by simpa using hn
    rw [natToBytes_lt_10 hlt, List.length_singleton]
    exact Nat.le_refl _
  | k + 1, n, hn => by
    by_cases h10 : n < 10
    · rw [natToBytes_lt_10 h10, List.length_singleton]; omega
    · rw [natToBytes_ge_10 (by omega), List.length_append, List.length_singleton]
      have hd : n / 10 < 10 ^ (k + 1) := by
        have hpow : 10 ^ (k + 1 + 1) = 10 ^ (k + 1) * 10 := Nat.pow_succ _ _
        omega
      have ih := natToBytes_length_pow10 k (n / 10) hd
      omega

theorem natToBytes_length_le_10 {n : Nat} (hn : n < 2 ^ 32) :
    (natToBytes n).length ≤ 10 :=
  natToBytes_length_pow10 9 n (Nat.lt_trans hn (by decide))

private theorem digit_bounds {b : UInt8} (hd : isDimacsDigit b = true) :
    48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  unfold isDimacsDigit at hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  exact hd

private theorem digit_toNat {d : Nat} (hd : d < 10) : ((48 + d).toUInt8).toNat = 48 + d := by
  simp [Nat.toUInt8, Nat.mod_eq_of_lt (by omega : 48 + d < 256)]

private theorem isDimacsDigit_digit {d : Nat} (hd : d < 10) :
    isDimacsDigit ((48 + d).toUInt8) = true := by unfold isDimacsDigit; grind

private theorem isDimacsWs_of_digit {b : UInt8} (hd : isDimacsDigit b = true) :
    isDimacsWs b = false := by have := digit_bounds hd; unfold isDimacsWs; grind

private theorem isDimacsDigit_of_ws {b : UInt8} (hw : isDimacsWs b = true) :
    isDimacsDigit b = false := by
  cases hd : isDimacsDigit b
  · rfl
  · simp [isDimacsWs_of_digit hd] at hw

private theorem ne_99_of_digit {b : UInt8} (hd : isDimacsDigit b = true) : (b == 99) = false := by
  have := digit_bounds hd; grind

private theorem ne_45_of_digit {b : UInt8} (hd : isDimacsDigit b = true) : b ≠ 45 := by
  have := digit_bounds hd; grind

theorem natToBytes_digits (n : Nat) :
    natToBytes n ≠ [] ∧ ∀ b ∈ natToBytes n, isDimacsDigit b = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 10
    · rw [natToBytes_lt_10 h]
      exact ⟨by simp, fun b hb => by rw [List.mem_singleton.mp hb]; exact isDimacsDigit_digit h⟩
    · rw [natToBytes_ge_10 (by omega)]; obtain ⟨_, hdig⟩ := ih (n / 10) (by omega)
      refine ⟨by simp, fun b hb => ?_⟩
      rcases List.mem_append.mp hb with hb | hb
      · exact hdig b hb
      · rw [List.mem_singleton.mp hb]; exact isDimacsDigit_digit (by omega)

theorem encodeDimacsClause_ofLiterals (xs : List (Literal Nat)) :
    encodeDimacsClause (CNF.Clause.ofLiterals xs) =
      xs.flatMap encodeDimacsLit ++ [asciiZero, asciiNewline] := by
  unfold encodeDimacsClause
  simp only [CNF.Clause.literals_ofLiterals]

theorem encodeDimacs_eq_encodeDimacsWithMv (cnf : CNF Nat) :
    encodeDimacs cnf = encodeDimacsWithMv (cnfMaxVar cnf) cnf.clauses.toList := rfl

/-! ## 2. Variable-bound helpers (`cnfMaxVar`) -/

private theorem foldl_mono_ge {α : Type} (f : Nat → α → Nat) (hf : ∀ m x, m ≤ f m x)
    (xs : List α) (m0 : Nat) : m0 ≤ xs.foldl f m0 := by
  induction xs generalizing m0 with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (hf m0 x) (ih _)

private theorem mem_le_foldl_lit_max {ls : List (Literal Nat)} {l : Literal Nat} (m0 : Nat)
    (hl : l ∈ ls) : l.1 ≤ ls.foldl (fun m' x => Nat.max m' x.1) m0 := by
  induction ls generalizing m0 with
  | nil => nomatch hl
  | cons x ls ih =>
    rcases List.mem_cons.mp hl with rfl | hl
    · exact Nat.le_trans (Nat.le_max_right m0 l.1)
        (foldl_mono_ge _ (fun _ _ => Nat.le_max_left _ _) ls _)
    · exact ih _ hl

theorem mem_le_cnfMaxVar {cnf : CNF Nat} {cl : CNF.Clause Nat} {l : Literal Nat}
    (hcl : cl ∈ cnf.clauses.toList) (hl : l ∈ cl.literals) : l.1 ≤ cnfMaxVar cnf := by
  unfold cnfMaxVar; rw [← Array.foldl_toList]
  suffices ∀ (cls : List (CNF.Clause Nat)) (m0 : Nat), cl ∈ cls →
      l.1 ≤ cls.foldl (fun m c => c.literals.foldl (fun m' x => Nat.max m' x.1) m) m0 from
    this cnf.clauses.toList 0 hcl
  intro cls; induction cls with
  | nil => intro _ h; nomatch h
  | cons c cls ih =>
    intro m0 h
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_trans (mem_le_foldl_lit_max m0 hl)
        (foldl_mono_ge _ (fun m c' => foldl_mono_ge _ (fun _ _ => Nat.le_max_left _ _)
          c'.literals m) cls _)
    · exact ih _ h

theorem mem_foldl_lit_max_le {ls : List (Literal Nat)} {bound : Nat}
    (h : ∀ l ∈ ls, l.1 ≤ bound) (m0 : Nat) (hm0 : m0 ≤ bound) :
    ls.foldl (fun m' l => Nat.max m' l.1) m0 ≤ bound := by
  induction ls generalizing m0 with
  | nil => exact hm0
  | cons l ls ih =>
    simp only [List.foldl_cons]
    exact ih (fun x hx => h x (by simp [hx])) _ (Nat.max_le.mpr ⟨hm0, h l (by simp)⟩)

theorem cnfMaxVar_le_of_all {cnf : CNF Nat} {bound : Nat}
    (h : ∀ cl ∈ cnf.clauses.toList, ∀ l ∈ cl.literals, l.1 ≤ bound) :
    cnfMaxVar cnf ≤ bound := by
  unfold cnfMaxVar
  rw [← Array.foldl_toList]
  suffices ∀ (cls : List (CNF.Clause Nat)) (m0 : Nat),
      m0 ≤ bound → (∀ cl ∈ cls, ∀ l ∈ cl.literals, l.1 ≤ bound) →
      cls.foldl (fun m cl => cl.literals.foldl (fun m' l => Nat.max m' l.1) m) m0 ≤ bound from
    this cnf.clauses.toList 0 (Nat.zero_le _) h
  intro cls
  induction cls with
  | nil => intro m0 hm0 _; exact hm0
  | cons cl cls ih =>
    intro m0 hm0 hcls
    simp only [List.foldl_cons]
    exact ih _ (mem_foldl_lit_max_le (hcls cl (by simp)) m0 hm0)
      (fun c hc => hcls c (by simp [hc]))

/-! ## 3. Scanner/clause helpers & generalized DIMACS round-trip -/

private theorem skipWsCommentsAux_false_cons (b : UInt8) (bs : List UInt8) :
    skipWsCommentsAux false (b :: bs) =
      if isDimacsWs b then skipWsCommentsAux false bs
      else if b == 99 then skipWsCommentsAux true bs
      else b :: bs := rfl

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

private theorem parseClauseAux_succ_45 {fuel mv : Nat} {acc : List (Literal Nat)}
    {bs rest : List UInt8} (h : skipWsComments bs = 45 :: rest) :
    parseClauseAux (fuel + 1) mv acc bs =
      match parseNat rest with
      | some (v, rest') =>
        if 1 ≤ v && v ≤ mv then parseClauseAux fuel mv ((v, false) :: acc) rest' else none
      | none => none := by
  rw [parseClauseAux_succ_eq, h]; rfl

private theorem parseClauseAux_succ_pos {fuel mv : Nat} {acc : List (Literal Nat)}
    {bs rest : List UInt8} {b : UInt8} (h : skipWsComments bs = b :: rest) (hb : b ≠ 45) :
    parseClauseAux (fuel + 1) mv acc bs =
      match parseNat (b :: rest) with
      | some (0, rest') => some (CNF.Clause.ofLiterals acc.reverse, rest')
      | some (v, rest') =>
        if 1 ≤ v && v ≤ mv then parseClauseAux fuel mv ((v, true) :: acc) rest' else none
      | none => none := by
  rw [parseClauseAux_succ_eq, h]; split
  · cases ‹_ = []›
  · exact absurd (List.cons.inj ‹_›).1 hb
  · cases ‹b :: rest = _ :: _›; rfl

private theorem skipWsCommentsAux_length_le :
    ∀ (inC : Bool) (bs : List UInt8), (skipWsCommentsAux inC bs).length ≤ bs.length
  | inC, [] => by cases inC <;> simp [skipWsCommentsAux]
  | true, b :: bs => by
    by_cases h10 : b = 10
    · subst h10; exact Nat.le_trans (skipWsCommentsAux_length_le false bs) (Nat.le_succ _)
    · rw [skipWsCommentsAux.eq_3 b bs h10]
      exact Nat.le_trans (skipWsCommentsAux_length_le true bs) (Nat.le_succ _)
  | false, b :: bs => by
    rw [skipWsCommentsAux_false_cons]
    split
    · exact Nat.le_trans (skipWsCommentsAux_length_le false bs) (Nat.le_succ _)
    · split
      · exact Nat.le_trans (skipWsCommentsAux_length_le true bs) (Nat.le_succ _)
      · exact Nat.le_refl _

theorem skipWsComments_length_le (bs : List UInt8) :
    (skipWsComments bs).length ≤ bs.length :=
  skipWsCommentsAux_length_le false bs

theorem parseDigitsAux_lt_bound {acc : Nat} {bs : List UInt8} {v : Nat} {rest : List UInt8}
    (hacc : acc < dimacsBound) (h : parseDigitsAux acc bs = some (v, rest)) :
    v < dimacsBound := by
  induction bs generalizing acc with
  | nil => simp [parseDigitsAux] at h; obtain ⟨rfl, _⟩ := h; exact hacc
  | cons b bs ih =>
    rw [parseDigitsAux.eq_2] at h
    by_cases hd : isDimacsDigit b
    · simp only [hd, ↓reduceIte] at h
      split at h
      · exact ih ‹_› h
      · cases h
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · simp at h; obtain ⟨rfl, _⟩ := h; exact hacc
      · cases h

theorem parseNat_lt_bound {bs : List UInt8} {v : Nat} {rest : List UInt8}
    (h : parseNat bs = some (v, rest)) : v < dimacsBound := by
  cases bs with
  | nil => nomatch h
  | cons b bs =>
    simp only [parseNat] at h
    split at h
    · rename_i hd
      unfold isDimacsDigit at hd
      have := b.toNat_lt
      exact parseDigitsAux_lt_bound (by unfold dimacsBound; omega) h
    · nomatch h

private theorem parseDigitsAux_length_le :
    ∀ (bs : List UInt8) (acc n : Nat) (rest : List UInt8),
      parseDigitsAux acc bs = some (n, rest) → rest.length ≤ bs.length
  | [], _, _, _, h => by
    simp [parseDigitsAux] at h
    obtain ⟨_, rfl⟩ := h
    exact Nat.le_refl _
  | b :: bs, acc, n, rest, h => by
    rw [parseDigitsAux] at h
    split at h
    · dsimp only at h
      split at h
      · exact Nat.le_trans (parseDigitsAux_length_le bs _ n rest h) (Nat.le_succ _)
      · cases h
    · split at h
      · simp at h
        obtain ⟨_, rfl⟩ := h
        exact Nat.le_refl _
      · cases h

theorem parseNat_length_lt {bs rest : List UInt8} {n : Nat}
    (h : parseNat bs = some (n, rest)) : rest.length < bs.length := by
  cases bs with
  | nil => simp [parseNat] at h
  | cons b bs =>
    simp only [parseNat] at h
    split at h
    · exact Nat.lt_succ_of_le (parseDigitsAux_length_le bs (b.toNat - 48) n rest h)
    · cases h

theorem parseClauseAux_fuel_irrel :
    ∀ {f1 f2 mv : Nat} {acc : List (Literal Nat)} {bs : List UInt8},
      bs.length < f1 → bs.length < f2 →
      parseClauseAux f1 mv acc bs = parseClauseAux f2 mv acc bs
  | 0, _, _, _, _, h1, _ => by omega
  | _, 0, _, _, _, _, h2 => by omega
  | f1 + 1, f2 + 1, mv, acc, bs, h1, h2 => by
    have hsw : (skipWsComments bs).length ≤ bs.length := skipWsCommentsAux_length_le false bs
    cases hs : skipWsComments bs with
    | nil => simp [parseClauseAux_succ_eq, hs]
    | cons b rest =>
      have hblen : (b :: rest).length ≤ bs.length := by rwa [← hs]
      simp only [List.length_cons] at hblen
      by_cases hb : b = 45
      · subst hb
        rw [parseClauseAux_succ_45 hs, parseClauseAux_succ_45 hs]
        rcases hp : parseNat rest with _ | ⟨v, rest'⟩
        · rfl
        · have hlt := parseNat_length_lt hp
          dsimp only
          split
          · exact parseClauseAux_fuel_irrel (by omega) (by omega)
          · rfl
      · rw [parseClauseAux_succ_pos hs hb, parseClauseAux_succ_pos hs hb]
        rcases hp : parseNat (b :: rest) with _ | ⟨v, rest'⟩
        · rfl
        · have hlt := parseNat_length_lt hp
          cases v with
          | zero => rfl
          | succ v' =>
            split <;> rename_i heq
            · cases heq
            · cases heq
              split
              · simp only [List.length_cons] at hlt
                exact parseClauseAux_fuel_irrel (by omega) (by omega)
              · rfl
            · cases heq

private theorem skipWs_natToBytes_append (n : Nat) (tail : List UInt8) :
    skipWs (natToBytes n ++ tail) = natToBytes n ++ tail := by
  obtain ⟨hne, hdig⟩ := natToBytes_digits n
  rcases h : natToBytes n with _ | ⟨b, bs⟩
  · exact absurd h hne
  · rw [List.cons_append, skipWs, isDimacsWs_of_digit (hdig b (by simp [h]))]; rfl

private theorem skipWsComments_natToBytes_append (n : Nat) (tail : List UInt8) :
    skipWsComments (natToBytes n ++ tail) = natToBytes n ++ tail := by
  obtain ⟨hne, hdig⟩ := natToBytes_digits n
  rcases h : natToBytes n with _ | ⟨b, bs⟩
  · exact absurd h hne
  · have hb := hdig b (by simp [h])
    rw [List.cons_append, skipWsComments, skipWsCommentsAux_false_cons,
      isDimacsWs_of_digit hb, ne_99_of_digit hb]
    simp only [Bool.false_eq_true, ↓reduceIte]

private theorem parseNat_natToBytes_append {n : Nat} (hn : n < dimacsBound) (tail : List UInt8) :
    parseNat (natToBytes n ++ tail) = parseDigitsAux n tail := by
  induction n using Nat.strongRecOn generalizing tail with
  | ind n ih =>
    by_cases h : n < 10
    · rw [natToBytes_lt_10 h, List.singleton_append, parseNat]
      simp only [isDimacsDigit_digit h, ↓reduceIte, digit_toNat h]; grind
    · rw [natToBytes_ge_10 (by omega), List.append_assoc, List.singleton_append,
        ih (n / 10) (by omega) (by omega)]
      have hd : n % 10 < 10 := by omega
      rw [parseDigitsAux]; simp only [isDimacsDigit_digit hd, ↓reduceIte, digit_toNat hd]; grind

private theorem parseNat_natToBytes_ws {n : Nat} {w : UInt8} {rest : List UInt8}
    (hn : n < dimacsBound) (hw : isDimacsWs w = true) :
    parseNat (natToBytes n ++ w :: rest) = some (n, w :: rest) := by
  rw [parseNat_natToBytes_append hn, parseDigitsAux]; simp [isDimacsDigit_of_ws hw, hw]

theorem parseHeader_encodeDimacsWithMv (nv nc : Nat) (body : List UInt8)
    (hnv : nv < dimacsBound) (hnc : nc < dimacsBound) :
    parseHeader (dimacsHeaderPrefix ++ natToBytes nv ++ [asciiSpace] ++
      natToBytes nc ++ [asciiNewline] ++ body) =
      some (nv, nc, 10 :: body) := by
  unfold parseHeader
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  let tail := natToBytes nv ++ 32 :: (natToBytes nc ++ 10 :: body)
  have hws2 : skipWs1 (32 :: tail) = some tail := by
    simp [tail, skipWs1, show isDimacsWs 32 = true by decide, skipWs_natToBytes_append]
  have hp1 := parseNat_natToBytes_ws (rest := natToBytes nc ++ 10 :: body)
    hnv (by decide : isDimacsWs 32 = true)
  have hws3 : skipWs1 (32 :: (natToBytes nc ++ 10 :: body)) =
      some (natToBytes nc ++ 10 :: body) := by
    simp [skipWs1, show isDimacsWs 32 = true by decide, skipWs_natToBytes_append]
  have hp2 := parseNat_natToBytes_ws (rest := body) hnc (by decide : isDimacsWs 10 = true)
  have hsw0 : skipWsComments (112 :: 32 :: 99 :: 110 :: 102 :: 32 :: tail) =
      112 :: 32 :: 99 :: 110 :: 102 :: 32 :: tail := rfl
  have hws1 : skipWs1 (32 :: 99 :: 110 :: 102 :: 32 :: tail) =
      some (99 :: 110 :: 102 :: 32 :: tail) := rfl
  dsimp only [tail] at hsw0 hws1 hws2
  simp [hsw0, hws1, hws2, hp1, hws3, hp2]

private theorem parseClauseAux_ws_cons {fuel mv : Nat} {acc : List (Literal Nat)}
    {w : UInt8} {bs : List UInt8} (hw : isDimacsWs w = true) :
    parseClauseAux fuel mv acc (w :: bs) = parseClauseAux fuel mv acc bs := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    have hsw : skipWsComments (w :: bs) = skipWsComments bs := by
      rw [skipWsComments, skipWsCommentsAux_false_cons, hw]; simp only [↓reduceIte]; rfl
    rw [parseClauseAux_succ_eq, hsw, ← parseClauseAux_succ_eq]

private theorem parseClause_ws_cons {mv : Nat} {w : UInt8} {bs : List UInt8}
    (hw : isDimacsWs w = true) : parseClause mv (w :: bs) = parseClause mv bs := by
  unfold parseClause; rw [parseClauseAux_ws_cons hw]
  exact parseClauseAux_fuel_irrel (by simp; omega) (by omega)

private theorem encodeDimacsLit_length_ge_2 (l : Literal Nat) :
    2 ≤ (encodeDimacsLit l).length := by
  unfold encodeDimacsLit; obtain ⟨hne, _⟩ := natToBytes_digits l.1
  have hpos : 1 ≤ (natToBytes l.1).length := by grind
  cases l.2 <;> simp <;> omega

private theorem parseClauseAux_encodeLits {ls : List (Literal Nat)} {fuel mv : Nat}
    {acc : List (Literal Nat)} {rest : List UInt8}
    (hmv : mv < dimacsBound) (hls : ∀ l ∈ ls, 1 ≤ l.1 ∧ l.1 ≤ mv)
    (hfuel : (ls.flatMap encodeDimacsLit ++ ([asciiZero, asciiNewline] ++ rest)).length < fuel) :
    parseClauseAux fuel mv acc (ls.flatMap encodeDimacsLit ++ ([asciiZero, asciiNewline] ++ rest)) =
      some (CNF.Clause.ofLiterals (acc.reverse ++ ls), 10 :: rest) := by
  induction ls generalizing fuel acc with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [List.flatMap_nil, List.nil_append, List.cons_append, List.append_nil]
      rw [parseClauseAux_succ_pos (h := rfl) (by decide)]; rfl
  | cons l ls ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨v, pol⟩ := l; obtain ⟨hv1, hvm⟩ := hls (v, pol) (by simp)
      have hv_lt : v < dimacsBound := Nat.lt_of_le_of_lt hvm hmv
      have hls' : ∀ x ∈ ls, 1 ≤ x.1 ∧ x.1 ≤ mv := fun x hx => hls x (by simp [hx])
      let tail := ls.flatMap encodeDimacsLit ++ ([asciiZero, asciiNewline] ++ rest)
      have hlen_lit := encodeDimacsLit_length_ge_2 (v, pol)
      have hfuel' : tail.length < fuel := by grind
      simp only [List.flatMap_cons, List.append_assoc]
      change parseClauseAux (fuel + 1) mv acc (encodeDimacsLit (v, pol) ++ tail) = _
      have hcond : (1 ≤ v && v ≤ mv) = true := by simp [hv1, hvm]
      have hpn := parseNat_natToBytes_ws (rest := tail) hv_lt (by decide : isDimacsWs 32 = true)
      cases pol with
      | false =>
        rw [show encodeDimacsLit (v, false) ++ tail = 45 :: (natToBytes v ++ 32 :: tail) by
            simp [encodeDimacsLit], parseClauseAux_succ_45 rfl, hpn]
        simp only [hcond, ↓reduceIte]
        rw [parseClauseAux_ws_cons (by decide : isDimacsWs 32 = true), ih hls' hfuel']
        simp [List.reverse_cons]
      | true =>
        rw [show encodeDimacsLit (v, true) ++ tail = natToBytes v ++ 32 :: tail by
          simp [encodeDimacsLit]]
        have hsw := skipWsComments_natToBytes_append v (32 :: tail)
        obtain ⟨hne, hdig⟩ := natToBytes_digits v
        rcases hnb : natToBytes v with _ | ⟨b, bs_v⟩
        · exact absurd hnb hne
        · have hb_ne45 : b ≠ 45 := ne_45_of_digit (hdig b (by simp [hnb]))
          rw [hnb, List.cons_append] at hsw hpn
          rw [List.cons_append, parseClauseAux_succ_pos hsw hb_ne45, hpn]
          cases v with
          | zero => omega
          | succ k =>
            simp only [hcond, ↓reduceIte]
            rw [parseClauseAux_ws_cons (by decide : isDimacsWs 32 = true), ih hls' hfuel']
            simp [List.reverse_cons]

private theorem parseClause_encodeDimacsClause {mv : Nat} {cl : CNF.Clause Nat} {rest : List UInt8}
    (hmv : mv < dimacsBound) (hcl : ∀ l ∈ cl.literals, 1 ≤ l.1 ∧ l.1 ≤ mv) :
    parseClause mv (encodeDimacsClause cl ++ rest) = some (cl, 10 :: rest) := by
  unfold parseClause encodeDimacsClause
  rw [List.append_assoc, parseClauseAux_encodeLits hmv hcl (by omega)]; simp

private theorem parseClauses_encodeDimacsClauses {mv : Nat} {cls : List (CNF.Clause Nat)}
    (accCnf : CNF Nat) (hmv : mv < dimacsBound)
    (hcls : ∀ cl ∈ cls, ∀ l ∈ cl.literals, 1 ≤ l.1 ∧ l.1 ≤ mv) :
    parseClauses mv cls.length accCnf (10 :: cls.flatMap encodeDimacsClause) =
      some (cls.foldl CNF.add accCnf) := by
  induction cls generalizing accCnf with
  | nil =>
    simp only [List.length_nil, List.flatMap_nil, List.foldl_nil]
    rw [parseClauses]; simp [show skipWsComments [10] = [] from rfl]
  | cons cl cls ih =>
    simp only [List.length_cons, List.flatMap_cons]
    have hpc : parseClause mv (10 :: (encodeDimacsClause cl ++ cls.flatMap encodeDimacsClause)) =
        some (cl, 10 :: cls.flatMap encodeDimacsClause) := by
      rw [parseClause_ws_cons (by decide : isDimacsWs 10 = true)]
      exact parseClause_encodeDimacsClause hmv (fun l hl => hcls cl (by simp) l hl)
    rw [parseClauses, hpc]; grind

private theorem foldl_add_clauses_toList (cls : List (CNF.Clause Nat)) (init : CNF Nat) :
    (cls.foldl CNF.add init).clauses.toList = init.clauses.toList ++ cls := by
  induction cls generalizing init with | nil => simp | cons cl cls ih => simp [CNF.add, ih]

/-- Generalized ASCII DIMACS round-trip for an arbitrary header variable count `nv < dimacsBound`
and clause list `cls` with variables in `1..nv`. -/
theorem parseDimacs_encodeDimacsWithMv
    (nv : Nat) (cls : List (CNF.Clause Nat))
    (hnv : nv < dimacsBound)
    (hnc : cls.length < dimacsBound)
    (hcls : ∀ cl ∈ cls, ∀ l ∈ cl.literals, 1 ≤ l.1 ∧ l.1 ≤ nv) :
    parseDimacs (encodeDimacsWithMv nv cls) = some (cls.foldl CNF.add CNF.empty) := by
  unfold parseDimacs encodeDimacsWithMv
  rw [parseHeader_encodeDimacsWithMv nv cls.length (cls.flatMap encodeDimacsClause) hnv hnc]
  dsimp
  exact parseClauses_encodeDimacsClauses CNF.empty hnv hcls

/-- Exact round-trip: `parseDimacs (encodeDimacs cnf) = some cnf` for every `ValidDimacsCnf cnf`. -/
theorem parseDimacs_encodeDimacs {cnf : CNF Nat} (h : ValidDimacsCnf cnf) :
    parseDimacs (encodeDimacs cnf) = some cnf := by
  obtain ⟨hmv, hnc, hpos⟩ := h
  rw [encodeDimacs_eq_encodeDimacsWithMv]
  rw [parseDimacs_encodeDimacsWithMv (cnfMaxVar cnf) cnf.clauses.toList hmv (by simpa using hnc)
    (fun cl hcl l hl => ⟨hpos cl hcl l hl, mem_le_cnfMaxVar hcl hl⟩)]
  congr 1; rcases cnf with ⟨arr⟩
  rcases hfold : arr.toList.foldl CNF.add CNF.empty with ⟨cs⟩
  have hlist := foldl_add_clauses_toList arr.toList CNF.empty
  rw [hfold] at hlist; simp [CNF.empty] at hlist; exact congrArg CNF.mk hlist

end LeanQbe.T.Examples.Dimacs
