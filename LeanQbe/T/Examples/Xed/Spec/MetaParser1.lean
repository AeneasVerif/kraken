/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Xed.Spec.Ast
public import LeanQbe.T.Examples.Xed.Spec.Lex

/-!
# Intel XED Metadata Parsers (Part 1: `MetaParser1.lean`)

Total recursive-descent parsers, pretty-printers, and structural lossless
round-trip theorems (`parse (pretty ast) = .ok ast`, `<= std3`) for:
- `all-state.txt` (`StateMacro`)
- `all-fields.txt` (`FieldDecl`)
- `all-registers.txt` (`RegDecl`)
- `all-widths.txt` (`WidthDecl`)
- `all-extra-widths.txt` (`ExtraWidthDecl`)
- `all-element-types.txt` (`ElemType`)
- `all-pointer-names.txt` (`PtrName`)
- `metaenum` files (`*enum.txt`, `all-element-type-base.txt`, `all-errors.txt`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Xed.Spec.MetaParser1

open LeanQbe.T.Examples.Xed.Spec
open LeanQbe.T.Examples.Xed.Spec.Lex

-- ============================================================================
-- 1. Numeric Helpers, Safe Token Predicates, and Line-List Combinators
-- ============================================================================

/-- Convert a decimal digit `< 10` to its ASCII character. -/
@[expose] public def digitChar (d : Nat) : Char :=
  match d with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | _ => '9'

/-- Parse an ASCII decimal digit character. -/
@[expose] public def parseDigit? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat) else none

@[expose] public def parseDecAux (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: cs =>
    match parseDigit? c with
    | none => none
    | some d => parseDecAux (acc * 10 + d) cs

/-- Parse a non-empty unsigned decimal integer string. -/
@[expose] public def parseNat? (s : String) : Option Nat :=
  match s.toList with
  | [] => none
  | cs => parseDecAux 0 cs

@[expose] public def natToDecCharsPos (n : Nat) : List Char :=
  if _h : n = 0 then []
  else natToDecCharsPos (n / 10) ++ [digitChar (n % 10)]
termination_by n

@[expose] public def natToDecChars (n : Nat) : List Char :=
  if n = 0 then ['0'] else natToDecCharsPos n

/-- Format a natural number as canonical decimal text. -/
@[expose] public def prettyNat (n : Nat) : String :=
  String.ofList (natToDecChars n)

/-- Parse a signed decimal integer string (optional leading `-`). -/
@[expose] public def parseInt? (s : String) : Option Int :=
  match s.toList with
  | [] => none
  | c :: cs =>
    if c == '-' then
      match cs with
      | [] => none
      | _ => (parseDecAux 0 cs).map fun n => - (n : Int)
    else
      (parseDecAux 0 (c :: cs)).map fun n => (n : Int)

/-- Format a signed integer as canonical decimal text. -/
@[expose] public def prettyInt (i : Int) : String :=
  if i < 0 then "-" ++ prettyNat i.natAbs else prettyNat i.toNat

/-- Parse a list of lines using a per-line parser. -/
@[expose] public def parseLineList {α : Type} (p : String → Except String α) :
    List String → Except String (List α)
  | [] => .ok []
  | l :: ls => do
    let a ← p l
    let rest ← parseLineList p ls
    .ok (a :: rest)

/-- Decidable check for a safe token (non-empty, no whitespace, no `#`, no `\`). -/
@[expose] public def isSafeTok (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => !isAsciiWs c && c != '#' && c != '\\')

/-- Decidable check for a safe plain token (also no `/` or `:`). -/
@[expose] public def isSafePlainTok (s : String) : Bool :=
  isSafeTok s && s.toList.all (fun c => c != '/' && c != ':')

/-- Token with no ASCII whitespace, `#`, or `\`. -/
@[expose] public def SafeTok (s : String) : Prop :=
  CanonicalTok s ∧ '#' ∉ s.toList ∧ '\\' ∉ s.toList

/-- Token also free of `/` and `:`. -/
@[expose] public def SafePlainTok (s : String) : Prop :=
  SafeTok s ∧ '/' ∉ s.toList ∧ ':' ∉ s.toList

public theorem safeTok_of_isSafeTok {s : String} (h : isSafeTok s = true) : SafeTok s := by
  unfold isSafeTok at h
  rw [Bool.and_eq_true, Bool.not_eq_true', String.isEmpty_eq_false_iff, List.all_eq_true] at h
  obtain ⟨hne, hall⟩ := h
  refine ⟨⟨hne, fun c hc => ?_⟩, fun hm => ?_, fun hm => ?_⟩
  · have := hall c hc
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.1.1
  · have := hall '#' hm; simp at this
  · have := hall '\\' hm; simp at this

public theorem parseDigit_digitChar {d : Nat} (hd : d < 10) :
    parseDigit? (digitChar d) = some d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | _ + 10 => omega

private theorem digitChar_safe_aux (d : Nat) :
    isAsciiWs (digitChar d) = false ∧ digitChar d ≠ '#' ∧
    digitChar d ≠ '\\' ∧ digitChar d ≠ '\n' ∧ digitChar d ≠ '\r' ∧
    digitChar d ≠ '/' ∧ digitChar d ≠ ':' ∧ digitChar d ≠ '-' := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | _ + 10 => change isAsciiWs '9' = false ∧ '9' ≠ '#' ∧ '9' ≠ '\\' ∧ '9' ≠ '\n' ∧
      '9' ≠ '\r' ∧ '9' ≠ '/' ∧ '9' ≠ ':' ∧ '9' ≠ '-'; decide

private theorem parseDecAux_append (acc : Nat) (xs ys : List Char) :
    parseDecAux acc (xs ++ ys) =
      match parseDecAux acc xs with
      | none => none
      | some acc' => parseDecAux acc' ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons c xs ih =>
    simp only [List.cons_append, parseDecAux]
    cases parseDigit? c with
    | none => rfl
    | some d => exact ih (acc * 10 + d)

private theorem parseDecAux_natToDecCharsPos (n : Nat) (hn : n ≠ 0) (acc : Nat) :
    parseDecAux acc (natToDecCharsPos n) =
      some (acc * 10 ^ (natToDecCharsPos n).length + n) := by
  induction n using Nat.strongRecOn generalizing acc with
  | ind n ih =>
    rw [natToDecCharsPos.eq_def]
    simp only [hn, ↓reduceDIte]
    rw [parseDecAux_append]
    by_cases hq : n / 10 = 0
    · have hpos : natToDecCharsPos (n / 10) = [] := by
        rw [natToDecCharsPos.eq_def]; simp [hq]
      rw [hpos]
      simp only [List.nil_append, List.length_singleton, Nat.pow_one, parseDecAux,
        parseDigit_digitChar (Nat.mod_lt n (by omega))]
      congr 1; omega
    · have hdiv : n / 10 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      have ih1 := ih (n / 10) hdiv hq acc
      rw [ih1]
      simp only [parseDecAux, parseDigit_digitChar (Nat.mod_lt n (by omega)),
        List.length_append, List.length_singleton, Nat.pow_succ]
      congr 1
      have hdm : n / 10 * 10 + n % 10 = n := by omega
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, hdm]

public theorem parseNat_prettyNat (n : Nat) : parseNat? (prettyNat n) = some n := by
  unfold parseNat? prettyNat natToDecChars
  rw [String.toList_ofList]
  by_cases hn : n = 0
  · subst hn; decide
  · simp only [hn, ↓reduceIte]
    have hpos : natToDecCharsPos n ≠ [] := by
      rw [natToDecCharsPos.eq_def]; simp [hn]
    cases hcs : natToDecCharsPos n with
    | nil => exact False.elim (hpos hcs)
    | cons c cs =>
      have h1 := parseDecAux_natToDecCharsPos n hn 0
      rw [hcs] at h1
      simpa using h1

private theorem natToDecCharsPos_chars (n : Nat) :
    ∀ c ∈ natToDecCharsPos n, ∃ d, c = digitChar d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [natToDecCharsPos.eq_def]
    by_cases hn : n = 0
    · simp only [hn, ↓reduceDIte]; intro c hc; simp at hc
    · simp only [hn, ↓reduceDIte]
      intro c hc
      rw [List.mem_append] at hc
      rcases hc with hc1 | hc2
      · exact ih (n / 10) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)) c hc1
      · simp only [List.mem_singleton] at hc2
        exact ⟨n % 10, hc2⟩

public theorem prettyNat_chars (n : Nat) :
    ∀ c ∈ (prettyNat n).toList, ∃ d, c = digitChar d := by
  unfold prettyNat natToDecChars
  rw [String.toList_ofList]
  split
  · intro c hc; simp only [List.mem_singleton] at hc; exact ⟨0, hc⟩
  · exact natToDecCharsPos_chars n

public theorem prettyNat_safe (n : Nat) : SafePlainTok (prettyNat n) := by
  have hne : prettyNat n ≠ "" := by
    intro h
    have hp := parseNat_prettyNat n
    rw [h] at hp; simp [parseNat?] at hp
  have hchars := prettyNat_chars n
  refine ⟨⟨⟨hne, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro c hc; obtain ⟨d, rfl⟩ := hchars c hc; exact (digitChar_safe_aux d).1
  · intro hm; obtain ⟨d, hd⟩ := hchars '#' hm; exact (digitChar_safe_aux d).2.1 hd.symm
  · intro hm; obtain ⟨d, hd⟩ := hchars '\\' hm; exact (digitChar_safe_aux d).2.2.1 hd.symm
  · intro hm; obtain ⟨d, hd⟩ := hchars '/' hm; exact (digitChar_safe_aux d).2.2.2.2.2.1 hd.symm
  · intro hm; obtain ⟨d, hd⟩ := hchars ':' hm; exact (digitChar_safe_aux d).2.2.2.2.2.2.1 hd.symm

public theorem prettyNat_no_minus (n : Nat) : '-' ∉ (prettyNat n).toList := by
  intro hm
  obtain ⟨d, hd⟩ := prettyNat_chars n '-' hm
  exact (digitChar_safe_aux d).2.2.2.2.2.2.2 hd.symm

public theorem parseInt_prettyInt (i : Int) : parseInt? (prettyInt i) = some i := by
  unfold parseInt? prettyInt
  by_cases hlt : i < 0
  · simp only [hlt, ↓reduceIte]
    have hstr : ("-" ++ prettyNat i.natAbs).toList = '-' :: (prettyNat i.natAbs).toList := by
      rw [String.toList_append]; simp
    rw [hstr]
    simp only [beq_self_eq_true, ↓reduceIte]
    have hp := parseNat_prettyNat i.natAbs
    unfold parseNat? at hp
    cases hcs : (prettyNat i.natAbs).toList with
    | nil => rw [hcs] at hp; contradiction
    | cons c cs =>
      rw [hcs] at hp
      simp only [hp]
      have hi : -(i.natAbs : Int) = i := by omega
      exact congrArg some hi
  · simp only [hlt, ↓reduceIte]
    have hp := parseNat_prettyNat i.toNat
    unfold parseNat? at hp
    cases hcs : (prettyNat i.toNat).toList with
    | nil => rw [hcs] at hp; contradiction
    | cons c cs =>
      have hnc : c ≠ '-' :=
        fun hc => prettyNat_no_minus i.toNat (hcs ▸ hc ▸ List.mem_cons_self)
      have hbeq : (c == '-') = false := beq_eq_false_iff_ne.mpr hnc
      dsimp only
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hcs] at hp
      change (parseDecAux 0 (c :: cs)).map (fun n => (n : Int)) = some i
      have hp' : parseDecAux 0 (c :: cs) = some i.toNat := hp
      rw [hp']
      have hi : (i.toNat : Int) = i := by omega
      exact congrArg (fun x => some (x : Int)) hi

public theorem prettyInt_safe (i : Int) : SafePlainTok (prettyInt i) := by
  unfold prettyInt
  split
  · have hs := prettyNat_safe i.natAbs
    have hne : ("-" ++ prettyNat i.natAbs) ≠ "" := by
      intro h; have h0 := congrArg String.toList h
      rw [String.toList_append] at h0; simp at h0
    have hmem : ∀ c ∈ ("-" ++ prettyNat i.natAbs).toList,
        c = '-' ∨ c ∈ (prettyNat i.natAbs).toList := by
      intro c hc; rw [String.toList_append] at hc; simpa using hc
    refine ⟨⟨⟨hne, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · intro c hc; rcases hmem c hc with rfl | hc'
      · decide
      · exact hs.1.1.2 c hc'
    · intro hm; rcases hmem '#' hm with h1 | h2
      · contradiction
      · exact hs.1.2.1 h2
    · intro hm; rcases hmem '\\' hm with h1 | h2
      · contradiction
      · exact hs.1.2.2 h2
    · intro hm; rcases hmem '/' hm with h1 | h2
      · contradiction
      · exact hs.2.1 h2
    · intro hm; rcases hmem ':' hm with h1 | h2
      · contradiction
      · exact hs.2.2 h2
  · exact prettyNat_safe i.toNat

private theorem not_ws_implies_no_nl_cr {s : String} (h : CanonicalTok s) :
    '\n' ∉ s.toList ∧ '\r' ∉ s.toList :=
  ⟨fun hm => by have := h.2 '\n' hm; contradiction,
   fun hm => by have := h.2 '\r' hm; contradiction⟩

private theorem joinSpaces_first_last (ts : List String) (hne : ts ≠ [])
    (h : ∀ t ∈ ts, SafeTok t) :
    ∃ c cs, (joinWith " " ts).toList = c :: cs ∧ isAsciiWs c = false ∧
      ∀ d, (joinWith " " ts).toList.getLast? = some d →
        isAsciiWs d = false ∧ d ≠ '\\' := by
  induction ts with
  | nil => exact False.elim (hne rfl)
  | cons t rest ih =>
    have ht := h t List.mem_cons_self
    cases rest with
    | nil =>
      unfold joinWith
      cases htl : t.toList with
      | nil => exact False.elim (ht.1.1 (by rw [← String.ofList_toList (s := t), htl]))
      | cons c cs =>
        refine ⟨c, cs, rfl, ht.1.2 c (htl ▸ List.mem_cons_self), fun d hd => ?_⟩
        have hd_mem : d ∈ c :: cs := List.mem_of_getLast? hd
        exact ⟨ht.1.2 d (htl ▸ hd_mem), fun hdl => ht.2.2 (htl ▸ hdl ▸ hd_mem)⟩
    | cons t2 rs =>
      have hrest : ∀ x ∈ (t2 :: rs), SafeTok x := fun x hx => h x (List.mem_cons_of_mem t hx)
      obtain ⟨c2, cs2, heq2, _, hlast2⟩ := ih (by simp) hrest
      unfold joinWith
      cases htl : t.toList with
      | nil => exact False.elim (ht.1.1 (by rw [← String.ofList_toList (s := t), htl]))
      | cons c cs =>
        have hcat : (t ++ " " ++ joinWith " " (t2 :: rs)).toList =
            c :: (cs ++ ' ' :: (c2 :: cs2)) := by
          rw [String.toList_append, String.toList_append, htl, heq2]
          simp
        refine ⟨c, cs ++ ' ' :: (c2 :: cs2), hcat, ht.1.2 c (htl ▸ List.mem_cons_self),
          fun d hd => ?_⟩
        rw [hcat] at hd
        have hlast_app : (c :: (cs ++ ' ' :: c2 :: cs2)).getLast? =
            (c2 :: cs2).getLast? := by
          have heq_app : c :: (cs ++ ' ' :: c2 :: cs2) =
              (c :: (cs ++ [' '])) ++ (c2 :: cs2) := by simp
          rw [heq_app, List.getLast?_append]
          rfl
        rw [hlast_app] at hd
        exact hlast2 d (heq2 ▸ hd)

private theorem joinSpaces_mem_props (ts : List String) (h : ∀ t ∈ ts, SafeTok t) :
    '#' ∉ (joinWith " " ts).toList ∧ '\n' ∉ (joinWith " " ts).toList ∧
    '\r' ∉ (joinWith " " ts).toList := by
  induction ts with
  | nil => simp [joinWith]
  | cons t rest ih =>
    have ht := h t List.mem_cons_self
    have hn := not_ws_implies_no_nl_cr ht.1
    cases rest with
    | nil => exact ⟨ht.2.1, hn.1, hn.2⟩
    | cons t2 rs =>
      have ih1 := ih (fun x hx => h x (List.mem_cons_of_mem t hx))
      unfold joinWith
      simp only [String.toList_append, List.mem_append]
      refine ⟨?_, ?_, ?_⟩
      · rintro ((h1a | h1b) | h2)
        · exact ht.2.1 h1a
        · contradiction
        · exact ih1.1 h2
      · rintro ((h1a | h1b) | h2)
        · exact hn.1 h1a
        · contradiction
        · exact ih1.2.1 h2
      · rintro ((h1a | h1b) | h2)
        · exact hn.2 h1a
        · contradiction
        · exact ih1.2.2 h2

/-- Joining a non-empty `SafeTok` list with `" "` yields a `CanonicalLine`. -/
public theorem joinSpaces_canonicalLine {toks : List String} (hne : toks ≠ [])
    (h : ∀ t ∈ toks, SafeTok t) : CanonicalLine (joinWith " " toks) := by
  obtain ⟨c, cs, hlist, hch, hlast⟩ := joinSpaces_first_last toks hne h
  obtain ⟨hhash, hnl, hcr⟩ := joinSpaces_mem_props toks h
  have hne_str : joinWith " " toks ≠ "" := fun he => by
    have := congrArg String.toList he; rw [hlist] at this; contradiction
  have htrim : trimAscii (joinWith " " toks) = joinWith " " toks := by
    unfold trimAscii dropTrailingWs
    rw [hlist, dropLeadingWs_of_hd hch]
    cases hrev : (c :: cs).reverse with
    | nil =>
      have := congrArg List.reverse hrev; simp at this
    | cons r rs =>
      have hl_eq : (c :: cs).getLast? = some r := by
        rw [List.getLast?_eq_head?_reverse, hrev]; rfl
      have hr : isAsciiWs r = false := (hlast r (hlist ▸ hl_eq)).1
      rw [dropLeadingWs_of_hd hr, ← hrev, List.reverse_reverse, ← hlist, String.ofList_toList]
  have hnbs : ¬ endsWithBackslash (joinWith " " toks) := by
    unfold endsWithBackslash
    intro hbs
    have heq := beq_iff_eq.mp hbs
    exact (hlast '\\' heq).2 rfl
  exact ⟨hne_str, hhash, hnl, hcr, htrim, hnbs⟩

public theorem parseLineList_pretty {α : Type} (wf : α → Prop)
    (p : String → Except String α) (pr : α → String)
    (hLine : ∀ a, wf a → p (pr a) = .ok a)
    (hCanon : ∀ a, wf a → CanonicalLine (pr a)) :
    ∀ xs, (∀ a ∈ xs, wf a) →
      parseLineList p (preprocessString false (joinWith "\n" (xs.map pr))) = .ok xs := by
  intro xs hxs
  rw [preprocessString_canonical false (xs.map pr) (fun l hl => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
    exact hCanon a (hxs a ha))]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := hxs x List.mem_cons_self
    have hrest : ∀ y ∈ xs, wf y := fun y hy => hxs y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, parseLineList, hLine x hx, ih hrest, bind, Except.bind]

-- ============================================================================
-- 2. `all-state.txt` Parser & Pretty-Printer
-- ============================================================================

@[expose] public def parseStateLine (l : String) : Except String StateMacro :=
  match tokSplit l with
  | k :: v :: vs => .ok { name := k, tokens := v :: vs }
  | _ => .error s!"invalid state macro line: {l}"

@[expose] public def prettyStateLine (m : StateMacro) : String :=
  joinWith " " (m.name :: m.tokens)

@[expose] public def parseStateLines (ls : List String) : Except String (List StateMacro) :=
  parseLineList parseStateLine ls

@[expose] public def parseState (s : String) : Except String (List StateMacro) :=
  parseStateLines (preprocessString false s)

@[expose] public def parseStateBytes (raw : ByteArray) : Except String (List StateMacro) := do
  let ls ← preprocessBytes false raw
  parseStateLines ls

@[expose] public def prettyState (ms : List StateMacro) : String :=
  joinWith "\n" (ms.map prettyStateLine)

@[expose] public def StateMacroWf (m : StateMacro) : Prop :=
  SafeTok m.name ∧ m.tokens ≠ [] ∧ ∀ t ∈ m.tokens, SafeTok t

public theorem parseStateLine_pretty (m : StateMacro) (hm : StateMacroWf m) :
    parseStateLine (prettyStateLine m) = .ok m := by
  unfold parseStateLine prettyStateLine
  have htoks : ∀ t ∈ (m.name :: m.tokens), CanonicalTok t := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact hm.1.1
    · exact (hm.2.2 t ht').1
  rw [tokSplit_join_canonical _ htoks]
  rcases m with ⟨nm, toks⟩
  cases toks with
  | nil => exact False.elim (hm.2.1 rfl)
  | cons v vs => rfl

public theorem parseState_pretty (ms : List StateMacro) (hms : ∀ m ∈ ms, StateMacroWf m) :
    parseState (prettyState ms) = .ok ms := by
  apply parseLineList_pretty StateMacroWf parseStateLine prettyStateLine parseStateLine_pretty
  · intro m hm
    apply joinSpaces_canonicalLine (by simp)
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact hm.1
    · exact hm.2.2 t ht'
  · exact hms

-- ============================================================================
-- 3. `all-fields.txt` Parser & Pretty-Printer
-- ============================================================================

@[expose] public def parseFieldVis : String → Except String FieldVis
  | "SUPPRESSED" => .ok .suppressed
  | "EXPLICIT" => .ok .explicit
  | s => .error s!"invalid field visibility: {s}"

@[expose] public def prettyFieldVis : FieldVis → String
  | .suppressed => "SUPPRESSED"
  | .explicit => "EXPLICIT"

@[expose] public def parseFieldPrint : String → Except String FieldPrint
  | "NOPRINT" => .ok .noprint
  | "PRINT" => .ok .print
  | s => .error s!"invalid field print: {s}"

@[expose] public def prettyFieldPrint : FieldPrint → String
  | .noprint => "NOPRINT"
  | .print => "PRINT"

@[expose] public def parseFieldScope : String → Except String FieldScope
  | "INTERNAL" => .ok .internal
  | "PUBLIC" => .ok .public_
  | s => .error s!"invalid field scope: {s}"

@[expose] public def prettyFieldScope : FieldScope → String
  | .internal => "INTERNAL"
  | .public_ => "PUBLIC"

@[expose] public def parseFieldIo : String → Except String FieldIo
  | "DO" => .ok .do_ | "DI" => .ok .di | "DS" => .ok .ds
  | "EO" => .ok .eo | "EI" => .ok .ei
  | s => .error s!"invalid field IO: {s}"

@[expose] public def prettyFieldIo : FieldIo → String
  | .do_ => "DO" | .di => "DI" | .ds => "DS"
  | .eo => "EO" | .ei => "EI"

@[expose] public def parseFieldLine (l : String) : Except String FieldDecl := do
  match tokSplit l with
  | [nm, "SCALAR", ctype, bitsS, visS, prS, scS, dIoS, eIoS] =>
    let some bits := parseNat? bitsS | .error s!"invalid field bits: {bitsS}"
    let vis ← parseFieldVis visS
    let pm ← parseFieldPrint prS
    let sc ← parseFieldScope scS
    let dIo ← parseFieldIo dIoS
    let eIo ← parseFieldIo eIoS
    .ok { name := nm, ctype := ctype, bits := bits, vis := vis,
          printMode := pm, scope := sc, decIo := dIo, encIo := eIo }
  | _ => .error s!"invalid field line: {l}"

@[expose] public def prettyFieldLine (f : FieldDecl) : String :=
  joinWith " " [f.name, "SCALAR", f.ctype, prettyNat f.bits, prettyFieldVis f.vis,
    prettyFieldPrint f.printMode, prettyFieldScope f.scope,
    prettyFieldIo f.decIo, prettyFieldIo f.encIo]

@[expose] public def parseFields (s : String) : Except String (List FieldDecl) :=
  parseLineList parseFieldLine (preprocessString false s)

@[expose] public def parseFieldsBytes (raw : ByteArray) : Except String (List FieldDecl) := do
  let ls ← preprocessBytes false raw
  parseLineList parseFieldLine ls

@[expose] public def prettyFields (fs : List FieldDecl) : String :=
  joinWith "\n" (fs.map prettyFieldLine)

@[expose] public def FieldDeclWf (f : FieldDecl) : Prop :=
  SafeTok f.name ∧ SafeTok f.ctype

private theorem fieldConstToks_safe :
    SafeTok "SCALAR" ∧
    (∀ v, SafeTok (prettyFieldVis v)) ∧
    (∀ p, SafeTok (prettyFieldPrint p)) ∧
    (∀ s, SafeTok (prettyFieldScope s)) ∧
    (∀ io, SafeTok (prettyFieldIo io)) := by
  refine ⟨safeTok_of_isSafeTok (by decide),
    fun v => by cases v <;> exact safeTok_of_isSafeTok (by decide),
    fun p => by cases p <;> exact safeTok_of_isSafeTok (by decide),
    fun s => by cases s <;> exact safeTok_of_isSafeTok (by decide),
    fun io => by cases io <;> exact safeTok_of_isSafeTok (by decide)⟩

private theorem parseFieldVis_pretty (v : FieldVis) :
    parseFieldVis (prettyFieldVis v) = .ok v := by cases v <;> rfl

private theorem parseFieldPrint_pretty (p : FieldPrint) :
    parseFieldPrint (prettyFieldPrint p) = .ok p := by cases p <;> rfl

private theorem parseFieldScope_pretty (s : FieldScope) :
    parseFieldScope (prettyFieldScope s) = .ok s := by cases s <;> rfl

private theorem parseFieldIo_pretty (io : FieldIo) :
    parseFieldIo (prettyFieldIo io) = .ok io := by cases io <;> rfl

public theorem parseFieldLine_pretty (f : FieldDecl) (hf : FieldDeclWf f) :
    parseFieldLine (prettyFieldLine f) = .ok f := by
  unfold parseFieldLine prettyFieldLine
  have hct := fieldConstToks_safe
  have htoks : ∀ t ∈ [f.name, "SCALAR", f.ctype, prettyNat f.bits, prettyFieldVis f.vis,
      prettyFieldPrint f.printMode, prettyFieldScope f.scope,
      prettyFieldIo f.decIo, prettyFieldIo f.encIo], CanonicalTok t := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf.1.1
    · exact hct.1.1
    · exact hf.2.1
    · exact (prettyNat_safe f.bits).1.1
    · exact (hct.2.1 f.vis).1
    · exact (hct.2.2.1 f.printMode).1
    · exact (hct.2.2.2.1 f.scope).1
    · exact (hct.2.2.2.2 f.decIo).1
    · exact (hct.2.2.2.2 f.encIo).1
  rw [tokSplit_join_canonical _ htoks]
  simp only [parseNat_prettyNat, parseFieldVis_pretty, parseFieldPrint_pretty,
    parseFieldScope_pretty, parseFieldIo_pretty, bind, Except.bind]

public theorem parseFields_pretty (fs : List FieldDecl) (hfs : ∀ f ∈ fs, FieldDeclWf f) :
    parseFields (prettyFields fs) = .ok fs := by
  apply parseLineList_pretty FieldDeclWf parseFieldLine prettyFieldLine parseFieldLine_pretty
  · intro f hf
    apply joinSpaces_canonicalLine (by simp)
    intro t ht
    have hct := fieldConstToks_safe
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf.1
    · exact hct.1
    · exact hf.2
    · exact (prettyNat_safe f.bits).1
    · exact hct.2.1 f.vis
    · exact hct.2.2.1 f.printMode
    · exact hct.2.2.2.1 f.scope
    · exact hct.2.2.2.2 f.decIo
    · exact hct.2.2.2.2 f.encIo
  · exact hfs

-- ============================================================================
-- 4. `all-registers.txt` Parser & Pretty-Printer
-- ============================================================================

@[expose] public def parseRegWidth (s : String) : Except String RegWidth :=
  if s == "NA" then .ok .na
  else if s == "32/64" then .ok .pair32_64
  else match parseNat? s with
    | some n => .ok (.fixed n)
    | none => .error s!"invalid register width: {s}"

@[expose] public def prettyRegWidth : RegWidth → String
  | .fixed n => prettyNat n
  | .pair32_64 => "32/64"
  | .na => "NA"

@[expose] public def parseEnclosing (s : String) : Except String (String × Option String) :=
  match splitOnChar '/' s with
  | [a] => .ok (a, none)
  | [a, b] => .ok (a, some b)
  | _ => .error s!"invalid enclosing register spec: {s}"

@[expose] public def prettyEnclosing (e1 : String) (e2 : Option String) : String :=
  match e2 with
  | none => e1
  | some s2 => e1 ++ "/" ++ s2

@[expose] public def parseRegLine (l : String) : Except String RegDecl := do
  match tokSplit l with
  | [nm, cls, wS] =>
    let w ← parseRegWidth wS
    .ok ⟨nm, cls, w, none, none, none, none, none⟩
  | [nm, cls, wS, encS] =>
    let w ← parseRegWidth wS
    let (e1, e2) ← parseEnclosing encS
    .ok ⟨nm, cls, w, some e1, e2, none, none, none⟩
  | [nm, cls, wS, encS, idS] =>
    let w ← parseRegWidth wS
    let (e1, e2) ← parseEnclosing encS
    let some rid := parseNat? idS | .error s!"invalid reg id: {idS}"
    .ok ⟨nm, cls, w, some e1, e2, some rid, none, none⟩
  | [nm, cls, wS, encS, idS, kindS] =>
    let w ← parseRegWidth wS
    let (e1, e2) ← parseEnclosing encS
    let some rid := parseNat? idS | .error s!"invalid reg id: {idS}"
    .ok ⟨nm, cls, w, some e1, e2, some rid, some kindS, none⟩
  | [nm, cls, wS, encS, idS, kindS, prS] =>
    let w ← parseRegWidth wS
    let (e1, e2) ← parseEnclosing encS
    let some rid := parseNat? idS | .error s!"invalid reg id: {idS}"
    .ok ⟨nm, cls, w, some e1, e2, some rid, some kindS, some prS⟩
  | _ => .error s!"invalid register line: {l}"

@[expose] public def prettyRegToks (r : RegDecl) : List String :=
  let base := [r.name, r.regClass, prettyRegWidth r.width]
  match r.enclosing, r.regId, r.idKind, r.printName with
  | some e1, some rid, some k, some p =>
    base ++ [prettyEnclosing e1 r.enclSecondary, prettyNat rid, k, p]
  | some e1, some rid, some k, none =>
    base ++ [prettyEnclosing e1 r.enclSecondary, prettyNat rid, k]
  | some e1, some rid, none, none =>
    base ++ [prettyEnclosing e1 r.enclSecondary, prettyNat rid]
  | some e1, none, none, none =>
    base ++ [prettyEnclosing e1 r.enclSecondary]
  | _, _, _, _ => base

@[expose] public def prettyRegLine (r : RegDecl) : String :=
  joinWith " " (prettyRegToks r)

@[expose] public def parseRegisters (s : String) : Except String (List RegDecl) :=
  parseLineList parseRegLine (preprocessString false s)

@[expose] public def parseRegistersBytes (raw : ByteArray) : Except String (List RegDecl) := do
  let ls ← preprocessBytes false raw
  parseLineList parseRegLine ls

@[expose] public def prettyRegisters (rs : List RegDecl) : String :=
  joinWith "\n" (rs.map prettyRegLine)

@[expose] public def RegDeclWf (r : RegDecl) : Prop :=
  SafeTok r.name ∧ SafeTok r.regClass ∧
  (∀ e1, r.enclosing = some e1 → SafePlainTok e1) ∧
  (∀ e2, r.enclSecondary = some e2 → SafePlainTok e2) ∧
  (∀ k, r.idKind = some k → SafeTok k) ∧
  (∀ p, r.printName = some p → SafeTok p) ∧
  (r.enclSecondary.isSome → r.enclosing.isSome) ∧
  (r.regId.isSome → r.enclosing.isSome) ∧
  (r.idKind.isSome → r.regId.isSome) ∧
  (r.printName.isSome → r.idKind.isSome)

private theorem parseRegWidth_pretty (w : RegWidth) :
    parseRegWidth (prettyRegWidth w) = .ok w := by
  cases w with
  | pair32_64 | na => rfl
  | fixed n =>
    unfold parseRegWidth prettyRegWidth
    have hna : (prettyNat n == "NA") = false := beq_eq_false_iff_ne.mpr (fun h => by
      have hp := parseNat_prettyNat n; rw [h] at hp; contradiction)
    have h32 : (prettyNat n == "32/64") = false := beq_eq_false_iff_ne.mpr (fun h => by
      have hp := parseNat_prettyNat n; rw [h] at hp; contradiction)
    simp [hna, h32, parseNat_prettyNat]

private theorem parseEnclosing_pretty (e1 : String) (e2 : Option String)
    (h1 : SafePlainTok e1) (h2 : ∀ s, e2 = some s → SafePlainTok s) :
    parseEnclosing (prettyEnclosing e1 e2) = .ok (e1, e2) := by
  cases e2 with
  | none =>
    unfold parseEnclosing prettyEnclosing splitOnChar
    rw [splitOnChar_go_nil '/' e1.toList h1.2.1, String.ofList_toList]
  | some s2 =>
    have hs2 := h2 s2 rfl
    unfold parseEnclosing prettyEnclosing splitOnChar
    rw [String.toList_append, String.toList_append]
    have hsl : ("/" : String).toList = ['/'] := by decide
    rw [hsl, List.append_assoc, List.singleton_append]
    rw [splitOnChar_go_cons_sep '/' e1.toList s2.toList h1.2.1, String.ofList_toList]
    rw [splitOnChar_go_nil '/' s2.toList hs2.2.1, String.ofList_toList]

private theorem prettyEnclosing_safe (e1 : String) (e2 : Option String)
    (h1 : SafePlainTok e1) (h2 : ∀ s, e2 = some s → SafePlainTok s) :
    SafeTok (prettyEnclosing e1 e2) := by
  cases e2 with
  | none => exact h1.1
  | some s2 =>
    have hs2 := h2 s2 rfl
    unfold prettyEnclosing
    have hne : e1 ++ "/" ++ s2 ≠ "" := by
      intro h; have h0 := congrArg String.toList h
      rw [String.toList_append, String.toList_append] at h0; simp at h0
    have hmem : ∀ c ∈ (e1 ++ "/" ++ s2).toList,
        c ∈ e1.toList ∨ c = '/' ∨ c ∈ s2.toList := by
      intro c hc; rw [String.toList_append, String.toList_append] at hc
      simp only [List.mem_append] at hc
      rcases hc with (h1' | hslash) | h2'
      · exact Or.inl h1'
      · have hst : ("/" : String).toList = ['/'] := by decide
        rw [hst] at hslash; simp only [List.mem_singleton] at hslash
        exact Or.inr (Or.inl hslash)
      · exact Or.inr (Or.inr h2')
    refine ⟨⟨hne, ?_⟩, ?_, ?_⟩
    · intro c hc; rcases hmem c hc with ha | rfl | hb
      · exact h1.1.1.2 c ha
      · decide
      · exact hs2.1.1.2 c hb
    · intro hm; rcases hmem '#' hm with ha | h1' | hb
      · exact h1.1.2.1 ha
      · contradiction
      · exact hs2.1.2.1 hb
    · intro hm; rcases hmem '\\' hm with ha | h1' | hb
      · exact h1.1.2.2 ha
      · contradiction
      · exact hs2.1.2.2 hb

private theorem regWidth_safe (w : RegWidth) : SafeTok (prettyRegWidth w) := by
  cases w with
  | fixed n => exact (prettyNat_safe n).1
  | pair32_64 => exact safeTok_of_isSafeTok (by decide)
  | na => exact safeTok_of_isSafeTok (by decide)

private theorem prettyRegToks_safe (r : RegDecl) (hr : RegDeclWf r) :
    prettyRegToks r ≠ [] ∧ ∀ t ∈ prettyRegToks r, SafeTok t := by
  rcases hr with ⟨hn, hc, he1, he2, hk, hp, _, _, _, _⟩
  unfold prettyRegToks
  split
  · refine ⟨by simp, fun t ht => ?_⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
    · exact hn
    · exact hc
    · exact regWidth_safe r.width
    · exact prettyEnclosing_safe _ r.enclSecondary (he1 _ ‹_›) he2
    · exact (prettyNat_safe _).1
    · exact hk _ ‹_›
    · exact hp _ ‹_›
  · refine ⟨by simp, fun t ht => ?_⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (rfl | rfl | rfl) | (rfl | rfl | rfl)
    · exact hn
    · exact hc
    · exact regWidth_safe r.width
    · exact prettyEnclosing_safe _ r.enclSecondary (he1 _ ‹_›) he2
    · exact (prettyNat_safe _).1
    · exact hk _ ‹_›
  · refine ⟨by simp, fun t ht => ?_⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (rfl | rfl | rfl) | (rfl | rfl)
    · exact hn
    · exact hc
    · exact regWidth_safe r.width
    · exact prettyEnclosing_safe _ r.enclSecondary (he1 _ ‹_›) he2
    · exact (prettyNat_safe _).1
  · refine ⟨by simp, fun t ht => ?_⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (rfl | rfl | rfl) | rfl
    · exact hn
    · exact hc
    · exact regWidth_safe r.width
    · exact prettyEnclosing_safe _ r.enclSecondary (he1 _ ‹_›) he2
  · refine ⟨by simp, fun t ht => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact hn
    · exact hc
    · exact regWidth_safe r.width

public theorem parseRegLine_pretty (r : RegDecl) (hr : RegDeclWf r) :
    parseRegLine (prettyRegLine r) = .ok r := by
  have ⟨_, hts⟩ := prettyRegToks_safe r hr
  rcases hr with ⟨_, _, he1, he2, _, _, hse, hre, hkr, hpk⟩
  unfold parseRegLine prettyRegLine
  rw [tokSplit_join_canonical _ (fun t ht => (hts t ht).1)]
  rcases r with ⟨nm, cls, w, encl, encl2, rid, kind, pr⟩
  cases encl with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, imp_false, Bool.not_eq_true] at hse hre
    cases encl2 with
    | some _ => contradiction
    | none =>
      cases rid with
      | some _ => contradiction
      | none =>
        cases kind with
        | some _ => simp only [Option.isSome_some, true_implies] at hkr; contradiction
        | none =>
          cases pr with
          | some _ => simp only [Option.isSome_some, true_implies] at hpk; contradiction
          | none => simp [prettyRegToks, parseRegWidth_pretty, bind, Except.bind]
  | some e1 =>
    cases rid with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, imp_false, Bool.not_eq_true] at hkr
      cases kind with
      | some _ => contradiction
      | none =>
        cases pr with
        | some _ => simp only [Option.isSome_some, true_implies] at hpk; contradiction
        | none =>
          simp [prettyRegToks, parseRegWidth_pretty, bind, Except.bind,
            parseEnclosing_pretty e1 encl2 (he1 e1 rfl) he2]
    | some n =>
      cases kind with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, imp_false, Bool.not_eq_true] at hpk
        cases pr with
        | some _ => contradiction
        | none =>
          simp [prettyRegToks, parseRegWidth_pretty, parseNat_prettyNat, bind, Except.bind,
            parseEnclosing_pretty e1 encl2 (he1 e1 rfl) he2]
      | some k =>
        cases pr with
        | none =>
          simp [prettyRegToks, parseRegWidth_pretty, parseNat_prettyNat, bind, Except.bind,
            parseEnclosing_pretty e1 encl2 (he1 e1 rfl) he2]
        | some p =>
          simp [prettyRegToks, parseRegWidth_pretty, parseNat_prettyNat, bind, Except.bind,
            parseEnclosing_pretty e1 encl2 (he1 e1 rfl) he2]

public theorem parseRegisters_pretty (rs : List RegDecl) (hrs : ∀ r ∈ rs, RegDeclWf r) :
    parseRegisters (prettyRegisters rs) = .ok rs := by
  apply parseLineList_pretty RegDeclWf parseRegLine prettyRegLine parseRegLine_pretty
  · intro r hr
    have ⟨hne, hts⟩ := prettyRegToks_safe r hr
    exact joinSpaces_canonicalLine hne hts
  · exact hrs

-- ============================================================================
-- 5. `all-widths.txt`, `all-extra-widths.txt`, `all-element-types.txt`, `all-pointer-names.txt`
-- ============================================================================

@[expose] public def parseWidthAtom (s : String) : Except String WidthAtom :=
  if endsWithStr s "bits" then
    let pfx := String.ofList (s.toList.take (s.toList.length - 4))
    match parseNat? pfx with
    | some n => .ok (.bits n)
    | none => .error s!"invalid bit width atom: {s}"
  else
    match parseNat? s with
    | some n => .ok (.bytes n)
    | none => .error s!"invalid byte width atom: {s}"

@[expose] public def prettyWidthAtom : WidthAtom → String
  | .bits n => prettyNat n ++ "bits"
  | .bytes n => prettyNat n

@[expose] public def parseWidthLine (l : String) : Except String WidthDecl := do
  match tokSplit l with
  | [nm, xt, w16S] =>
    let w16 ← parseWidthAtom w16S
    .ok ⟨nm, xt, w16, none⟩
  | [nm, xt, w16S, w32S, w64S] =>
    let w16 ← parseWidthAtom w16S
    let w32 ← parseWidthAtom w32S
    let w64 ← parseWidthAtom w64S
    .ok ⟨nm, xt, w16, some (w32, w64)⟩
  | _ => .error s!"invalid width line: {l}"

@[expose] public def prettyWidthToks (w : WidthDecl) : List String :=
  match w.scaled with
  | none => [w.name, w.xtype, prettyWidthAtom w.w16]
  | some (w32, w64) =>
    [w.name, w.xtype, prettyWidthAtom w.w16, prettyWidthAtom w32, prettyWidthAtom w64]

@[expose] public def prettyWidthLine (w : WidthDecl) : String :=
  joinWith " " (prettyWidthToks w)

@[expose] public def parseWidths (s : String) : Except String (List WidthDecl) :=
  parseLineList parseWidthLine (preprocessString false s)

@[expose] public def parseWidthsBytes (raw : ByteArray) : Except String (List WidthDecl) := do
  let ls ← preprocessBytes false raw
  parseLineList parseWidthLine ls

@[expose] public def prettyWidths (ws : List WidthDecl) : String :=
  joinWith "\n" (ws.map prettyWidthLine)

@[expose] public def WidthDeclWf (w : WidthDecl) : Prop :=
  SafeTok w.name ∧ SafeTok w.xtype

private theorem prettyWidthAtom_safe (a : WidthAtom) : SafeTok (prettyWidthAtom a) := by
  cases a with
  | bytes n => exact (prettyNat_safe n).1
  | bits n =>
    unfold prettyWidthAtom
    have hs := prettyNat_safe n
    have hne : prettyNat n ++ "bits" ≠ "" := by
      intro h; have h0 := congrArg String.toList h
      rw [String.toList_append] at h0; simp at h0
    have hmem : ∀ c ∈ (prettyNat n ++ "bits").toList,
        c ∈ (prettyNat n).toList ∨ c ∈ ("bits" : String).toList := by
      intro c hc; rw [String.toList_append] at hc; exact List.mem_append.mp hc
    refine ⟨⟨hne, ?_⟩, ?_, ?_⟩
    · intro c hc; rcases hmem c hc with h1 | h2
      · exact hs.1.1.2 c h1
      · have h2' : c = 'b' ∨ c = 'i' ∨ c = 't' ∨ c = 's' := by
          have hb : ("bits" : String).toList = ['b', 'i', 't', 's'] := by decide
          rw [hb] at h2; simpa using h2
        rcases h2' with rfl | rfl | rfl | rfl <;> decide
    · intro hm; rcases hmem '#' hm with h1 | h2
      · exact hs.1.2.1 h1
      · contradiction
    · intro hm; rcases hmem '\\' hm with h1 | h2
      · exact hs.1.2.2 h1
      · contradiction

private theorem digitChar_ne_s (d : Nat) : 's' ≠ digitChar d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | _ + 10 => change 's' ≠ '9'; decide

private theorem parseWidthAtom_pretty (a : WidthAtom) :
    parseWidthAtom (prettyWidthAtom a) = .ok a := by
  cases a with
  | bytes n =>
    unfold parseWidthAtom prettyWidthAtom endsWithStr
    have hnb : ((prettyNat n).toList.reverse.take ("bits" : String).toList.length ==
        ("bits" : String).toList.reverse) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have hhd : ("bits" : String).toList.reverse = ['s', 't', 'i', 'b'] := by decide
      have hlen : ("bits" : String).toList.length = 4 := by decide
      rw [hhd, hlen] at heq
      have hmem : 's' ∈ (prettyNat n).toList.reverse.take 4 := by rw [heq]; simp
      have hmem' : 's' ∈ (prettyNat n).toList :=
        List.mem_reverse.mp (List.mem_of_mem_take hmem)
      obtain ⟨d, hd⟩ := prettyNat_chars n 's' hmem'
      exact digitChar_ne_s d hd
    simp only [hnb, Bool.false_eq_true, ↓reduceIte, parseNat_prettyNat]
  | bits n =>
    unfold parseWidthAtom prettyWidthAtom endsWithStr
    have hrev : (prettyNat n ++ "bits").toList.reverse =
        ['s', 't', 'i', 'b'] ++ (prettyNat n).toList.reverse := by
      rw [String.toList_append, List.reverse_append]; rfl
    have hend : ((prettyNat n ++ "bits").toList.reverse.take ("bits" : String).toList.length ==
        ("bits" : String).toList.reverse) = true := by
      have hl : ("bits" : String).toList.length = 4 := by decide
      have hrev_bits : ("bits" : String).toList.reverse = ['s', 't', 'i', 'b'] := by decide
      rw [hrev, hl, hrev_bits]
      simp
    simp only [hend, ↓reduceIte]
    have htake : ((prettyNat n ++ "bits").toList.take
        ((prettyNat n ++ "bits").toList.length - 4)) = (prettyNat n).toList := by
      rw [String.toList_append, List.length_append]
      have hl : ("bits" : String).toList.length = 4 := by decide
      rw [hl, Nat.add_sub_cancel, List.take_left]
    rw [htake, String.ofList_toList, parseNat_prettyNat]

public theorem parseWidthLine_pretty (w : WidthDecl) (hw : WidthDeclWf w) :
    parseWidthLine (prettyWidthLine w) = .ok w := by
  unfold parseWidthLine prettyWidthLine
  rcases w with ⟨nm, xt, w16, sc⟩
  cases sc with
  | none =>
    have htoks : ∀ t ∈ [nm, xt, prettyWidthAtom w16], CanonicalTok t := by
      intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact hw.1.1
      · exact hw.2.1
      · exact (prettyWidthAtom_safe w16).1
    simp [prettyWidthToks, tokSplit_join_canonical _ htoks, parseWidthAtom_pretty,
      bind, Except.bind]
  | some p =>
    rcases p with ⟨w32, w64⟩
    have htoks : ∀ t ∈ [nm, xt, prettyWidthAtom w16, prettyWidthAtom w32,
        prettyWidthAtom w64], CanonicalTok t := by
      intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact hw.1.1
      · exact hw.2.1
      · exact (prettyWidthAtom_safe w16).1
      · exact (prettyWidthAtom_safe w32).1
      · exact (prettyWidthAtom_safe w64).1
    simp [prettyWidthToks, tokSplit_join_canonical _ htoks, parseWidthAtom_pretty,
      bind, Except.bind]

public theorem parseWidths_pretty (ws : List WidthDecl) (hws : ∀ w ∈ ws, WidthDeclWf w) :
    parseWidths (prettyWidths ws) = .ok ws := by
  apply parseLineList_pretty WidthDeclWf parseWidthLine prettyWidthLine parseWidthLine_pretty
  · intro w hw
    cases hsc : w.scaled with
    | none =>
      apply joinSpaces_canonicalLine (by simp [prettyWidthToks, hsc])
      intro t ht; simp only [prettyWidthToks, hsc, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact hw.1
      · exact hw.2
      · exact prettyWidthAtom_safe w.w16
    | some p =>
      rcases p with ⟨w32, w64⟩
      apply joinSpaces_canonicalLine (by simp [prettyWidthToks, hsc])
      intro t ht; simp only [prettyWidthToks, hsc, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact hw.1
      · exact hw.2
      · exact prettyWidthAtom_safe w.w16
      · exact prettyWidthAtom_safe w32
      · exact prettyWidthAtom_safe w64
  · exact hws

-- `all-extra-widths.txt`

@[expose] public def parseExtraWidthKind : String → Except String ExtraWidthKind
  | "nt" => .ok .nt
  | "reg" => .ok .reg
  | "imm_const" => .ok .immConst
  | s => .error s!"invalid extra width kind: {s}"

@[expose] public def prettyExtraWidthKind : ExtraWidthKind → String
  | .nt => "nt"
  | .reg => "reg"
  | .immConst => "imm_const"

@[expose] public def parseExtraWidthLine (l : String) : Except String ExtraWidthDecl := do
  match tokSplit l with
  | [kS, nm, w] =>
    let k ← parseExtraWidthKind kS
    .ok ⟨k, nm, w⟩
  | _ => .error s!"invalid extra width line: {l}"

@[expose] public def prettyExtraWidthLine (e : ExtraWidthDecl) : String :=
  joinWith " " [prettyExtraWidthKind e.kind, e.name, e.width]

@[expose] public def parseExtraWidths (s : String) : Except String (List ExtraWidthDecl) :=
  parseLineList parseExtraWidthLine (preprocessString false s)

@[expose] public def parseExtraWidthsBytes (raw : ByteArray) :
    Except String (List ExtraWidthDecl) := do
  let ls ← preprocessBytes false raw
  parseLineList parseExtraWidthLine ls

@[expose] public def prettyExtraWidths (es : List ExtraWidthDecl) : String :=
  joinWith "\n" (es.map prettyExtraWidthLine)

@[expose] public def ExtraWidthDeclWf (e : ExtraWidthDecl) : Prop :=
  SafeTok e.name ∧ SafeTok e.width

public theorem parseExtraWidthLine_pretty (e : ExtraWidthDecl) (he : ExtraWidthDeclWf e) :
    parseExtraWidthLine (prettyExtraWidthLine e) = .ok e := by
  unfold parseExtraWidthLine prettyExtraWidthLine
  have hk : SafeTok (prettyExtraWidthKind e.kind) := by
    cases e.kind <;> exact safeTok_of_isSafeTok (by decide)
  have htoks : ∀ t ∈ [prettyExtraWidthKind e.kind, e.name, e.width], CanonicalTok t := by
    intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact hk.1
    · exact he.1.1
    · exact he.2.1
  rw [tokSplit_join_canonical _ htoks]
  rcases e with ⟨k, nm, w⟩
  cases k <;> simp [prettyExtraWidthKind, parseExtraWidthKind, bind, Except.bind]

public theorem parseExtraWidths_pretty (es : List ExtraWidthDecl)
    (hes : ∀ e ∈ es, ExtraWidthDeclWf e) :
    parseExtraWidths (prettyExtraWidths es) = .ok es := by
  apply parseLineList_pretty ExtraWidthDeclWf parseExtraWidthLine
    prettyExtraWidthLine parseExtraWidthLine_pretty
  · intro e he
    apply joinSpaces_canonicalLine (by simp)
    intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · cases e.kind <;> exact safeTok_of_isSafeTok (by decide)
    · exact he.1
    · exact he.2
  · exact hes

-- `all-element-types.txt`

@[expose] public def parseElemTypeLine (l : String) : Except String ElemType := do
  match tokSplit l with
  | [nm, bt, bS] =>
    let some bits := parseNat? bS | .error s!"invalid elem bits: {bS}"
    .ok ⟨nm, bt, bits⟩
  | _ => .error s!"invalid element type line: {l}"

@[expose] public def prettyElemTypeLine (e : ElemType) : String :=
  joinWith " " [e.name, e.baseType, prettyNat e.bits]

@[expose] public def parseElemTypes (s : String) : Except String (List ElemType) :=
  parseLineList parseElemTypeLine (preprocessString false s)

@[expose] public def parseElemTypesBytes (raw : ByteArray) :
    Except String (List ElemType) := do
  let ls ← preprocessBytes false raw
  parseLineList parseElemTypeLine ls

@[expose] public def prettyElemTypes (es : List ElemType) : String :=
  joinWith "\n" (es.map prettyElemTypeLine)

@[expose] public def ElemTypeWf (e : ElemType) : Prop :=
  SafeTok e.name ∧ SafeTok e.baseType

public theorem parseElemTypeLine_pretty (e : ElemType) (he : ElemTypeWf e) :
    parseElemTypeLine (prettyElemTypeLine e) = .ok e := by
  unfold parseElemTypeLine prettyElemTypeLine
  have htoks : ∀ t ∈ [e.name, e.baseType, prettyNat e.bits], CanonicalTok t := by
    intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact he.1.1
    · exact he.2.1
    · exact (prettyNat_safe e.bits).1.1
  rw [tokSplit_join_canonical _ htoks]
  dsimp only
  simp [parseNat_prettyNat]

public theorem parseElemTypes_pretty (es : List ElemType) (hes : ∀ e ∈ es, ElemTypeWf e) :
    parseElemTypes (prettyElemTypes es) = .ok es := by
  apply parseLineList_pretty ElemTypeWf parseElemTypeLine
    prettyElemTypeLine parseElemTypeLine_pretty
  · intro e he
    apply joinSpaces_canonicalLine (by simp)
    intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact he.1
    · exact he.2
    · exact (prettyNat_safe e.bits).1
  · exact hes

-- `all-pointer-names.txt`

@[expose] public def parsePtrNameLine (l : String) : Except String PtrName := do
  match tokSplit l with
  | [bS, intel, att] =>
    let some bytes := parseNat? bS | .error s!"invalid pointer bytes: {bS}"
    .ok ⟨bytes, intel, att⟩
  | _ => .error s!"invalid pointer name line: {l}"

@[expose] public def prettyPtrNameLine (p : PtrName) : String :=
  joinWith " " [prettyNat p.bytes, p.intelName, p.attSuffix]

@[expose] public def parsePtrNames (s : String) : Except String (List PtrName) :=
  parseLineList parsePtrNameLine (preprocessString false s)

@[expose] public def parsePtrNamesBytes (raw : ByteArray) : Except String (List PtrName) := do
  let ls ← preprocessBytes false raw
  parseLineList parsePtrNameLine ls

@[expose] public def prettyPtrNames (ps : List PtrName) : String :=
  joinWith "\n" (ps.map prettyPtrNameLine)

@[expose] public def PtrNameWf (p : PtrName) : Prop :=
  SafeTok p.intelName ∧ SafeTok p.attSuffix

public theorem parsePtrNameLine_pretty (p : PtrName) (hp : PtrNameWf p) :
    parsePtrNameLine (prettyPtrNameLine p) = .ok p := by
  unfold parsePtrNameLine prettyPtrNameLine
  have htoks : ∀ t ∈ [prettyNat p.bytes, p.intelName, p.attSuffix], CanonicalTok t := by
    intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (prettyNat_safe p.bytes).1.1
    · exact hp.1.1
    · exact hp.2.1
  rw [tokSplit_join_canonical _ htoks]
  dsimp only
  simp [parseNat_prettyNat]

public theorem parsePtrNames_pretty (ps : List PtrName) (hps : ∀ p ∈ ps, PtrNameWf p) :
    parsePtrNames (prettyPtrNames ps) = .ok ps := by
  apply parseLineList_pretty PtrNameWf parsePtrNameLine prettyPtrNameLine parsePtrNameLine_pretty
  · intro p hp
    apply joinSpaces_canonicalLine (by simp)
    intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (prettyNat_safe p.bytes).1
    · exact hp.1
    · exact hp.2
  · exact hps

end LeanQbe.T.Examples.Xed.Spec.MetaParser1
