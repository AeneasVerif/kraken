/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Xed.Spec.Ast
public import LeanQbe.T.Examples.Xed.Spec.Lex
public import LeanQbe.T.Examples.Xed.Spec.MetaParser1
public import LeanQbe.T.Examples.Xed.Spec.MetaEnumParser

/-!
# Intel XED Metadata Parsers (Part 2: `MetaParser2.lean`)

Total recursive-descent parsers, pretty-printers, `CompatMode` merge helpers,
and structural lossless round-trip theorems (`parse (pretty ast) = .ok ast`,
`<= std3`) for:
- `all-conversion-table.txt` (`ConvTable`)
- `all-chip-models.txt` (`ChipDecl`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Xed.Spec.MetaParser2

open LeanQbe.T.Examples.Xed.Spec
open LeanQbe.T.Examples.Xed.Spec.Lex
open LeanQbe.T.Examples.Xed.Spec.MetaParser1

-- ============================================================================
-- 1. Small String & Hex Helpers
-- ============================================================================

/-- Check whether `s` starts with prefix `pre`. -/
@[expose] public def startsWithStr (s pre : String) : Bool :=
  s.toList.take pre.toList.length == pre.toList

/-- Strip prefix `pre` if present. -/
@[expose] public def stripPrefixStr (pre s : String) : Option String :=
  if startsWithStr s pre then some (String.ofList (s.toList.drop pre.toList.length)) else none

/-- Strip suffix `suf` if present. -/
@[expose] public def stripSuffixStr (suf s : String) : Option String :=
  if endsWithStr s suf then
    some (String.ofList (s.toList.take (s.toList.length - suf.toList.length)))
  else none

/-- Parse one ASCII hexadecimal digit. -/
@[expose] public def parseHexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

@[expose] public def parseHexAux (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: cs =>
    match parseHexDigit? c with
    | none => none
    | some d => parseHexAux (acc * 16 + d) cs

/-- Parse a `0x...` or `0X...` non-empty hexadecimal integer. -/
@[expose] public def parseHexNat? (s : String) : Option Nat :=
  match s.toList with
  | '0' :: 'x' :: d :: ds => parseHexAux 0 (d :: ds)
  | '0' :: 'X' :: d :: ds => parseHexAux 0 (d :: ds)
  | _ => none

@[expose] public def hexChar (d : Nat) : Char :=
  match d with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | 9 => '9'
  | 10 => 'A' | 11 => 'B' | 12 => 'C' | 13 => 'D' | 14 => 'E'
  | _ => 'F'

@[expose] public def natToHexCharsPos (n : Nat) : List Char :=
  if _h : n = 0 then []
  else natToHexCharsPos (n / 16) ++ [hexChar (n % 16)]
termination_by n

@[expose] public def natToHexChars (n : Nat) : List Char :=
  if n = 0 then ['0'] else natToHexCharsPos n

/-- Format `n` as canonical uppercase hexadecimal (`0x...`). -/
@[expose] public def prettyHexNat (n : Nat) : String :=
  String.ofList ('0' :: 'x' :: natToHexChars n)

public theorem parseHexDigit_hexChar {d : Nat} (hd : d < 16) :
    parseHexDigit? (hexChar d) = some d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | _ + 16 => omega

private theorem hexChar_safe_aux (d : Nat) :
    isAsciiWs (hexChar d) = false ∧ hexChar d ≠ '#' ∧ hexChar d ≠ '\\' ∧
    hexChar d ≠ '/' ∧ hexChar d ≠ ':' ∧ hexChar d ≠ '\'' ∧ hexChar d ≠ '"' := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | _ + 16 =>
    change isAsciiWs 'F' = false ∧ 'F' ≠ '#' ∧ 'F' ≠ '\\' ∧
      'F' ≠ '/' ∧ 'F' ≠ ':' ∧ 'F' ≠ '\'' ∧ 'F' ≠ '"'
    decide

private theorem parseHexAux_append (acc : Nat) (xs ys : List Char) :
    parseHexAux acc (xs ++ ys) =
      match parseHexAux acc xs with
      | none => none
      | some acc' => parseHexAux acc' ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons c xs ih =>
    simp only [List.cons_append, parseHexAux]
    cases parseHexDigit? c with
    | none => rfl
    | some d => exact ih (acc * 16 + d)

private theorem parseHexAux_natToHexCharsPos (n : Nat) (hn : n ≠ 0) (acc : Nat) :
    parseHexAux acc (natToHexCharsPos n) =
      some (acc * 16 ^ (natToHexCharsPos n).length + n) := by
  induction n using Nat.strongRecOn generalizing acc with
  | ind n ih =>
    rw [natToHexCharsPos.eq_def]
    simp only [hn, ↓reduceDIte]
    rw [parseHexAux_append]
    by_cases hq : n / 16 = 0
    · have hpos : natToHexCharsPos (n / 16) = [] := by
        rw [natToHexCharsPos.eq_def]; simp [hq]
      rw [hpos]
      simp only [List.nil_append, List.length_singleton, Nat.pow_one, parseHexAux,
        parseHexDigit_hexChar (Nat.mod_lt n (by omega))]
      congr 1; omega
    · have hdiv : n / 16 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      rw [ih (n / 16) hdiv hq acc]
      simp only [parseHexAux, parseHexDigit_hexChar (Nat.mod_lt n (by omega)),
        List.length_append, List.length_singleton, Nat.pow_succ]
      congr 1
      have hdm : n / 16 * 16 + n % 16 = n := by omega
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, hdm]

public theorem parseHexNat_prettyHexNat (n : Nat) : parseHexNat? (prettyHexNat n) = some n := by
  unfold parseHexNat? prettyHexNat natToHexChars
  rw [String.toList_ofList]
  by_cases hn : n = 0
  · subst hn; decide
  · simp only [hn, ↓reduceIte]
    have hpos : natToHexCharsPos n ≠ [] := by
      rw [natToHexCharsPos.eq_def]; simp [hn]
    cases hcs : natToHexCharsPos n with
    | nil => exact False.elim (hpos hcs)
    | cons c cs =>
      have h1 := parseHexAux_natToHexCharsPos n hn 0
      rw [hcs] at h1
      simpa using h1

private theorem natToHexCharsPos_chars (n : Nat) :
    ∀ c ∈ natToHexCharsPos n, ∃ d, c = hexChar d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [natToHexCharsPos.eq_def]
    cases Classical.em (n = 0) with
    | inl hz => simp [hz]
    | inr hn =>
      simp only [hn, ↓reduceDIte]
      intro c hc
      rw [List.mem_append] at hc
      rcases hc with hc1 | hc2
      · exact ih (n / 16) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)) c hc1
      · simp only [List.mem_singleton] at hc2
        exact ⟨n % 16, hc2⟩

public theorem prettyHexNat_safe (n : Nat) :
    SafePlainTok (prettyHexNat n) ∧ '\'' ∉ (prettyHexNat n).toList ∧
      '"' ∉ (prettyHexNat n).toList := by
  have hchars : ∀ c ∈ (natToHexChars n), ∃ d, c = hexChar d := by
    unfold natToHexChars
    cases Classical.em (n = 0) with
    | inl hz => simp [hz]; exact ⟨0, rfl⟩
    | inr hn => simp [hn]; exact natToHexCharsPos_chars n
  have hne : prettyHexNat n ≠ "" := by
    intro h
    have hp := parseHexNat_prettyHexNat n
    rw [h] at hp; simp [parseHexNat?] at hp
  have hlist : (prettyHexNat n).toList = '0' :: 'x' :: natToHexChars n := by
    unfold prettyHexNat; rw [String.toList_ofList]
  refine ⟨⟨⟨⟨hne, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro c hc
    rw [hlist] at hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · decide
    · rcases List.mem_cons.mp hc' with rfl | hm
      · decide
      · obtain ⟨d, rfl⟩ := hchars c hm; exact (hexChar_safe_aux d).1
  · intro hm; rw [hlist] at hm
    rcases List.mem_cons.mp hm with h | hm'
    · cases h
    · rcases List.mem_cons.mp hm' with h | hm''
      · cases h
      · obtain ⟨d, hd⟩ := hchars '#' hm''; exact (hexChar_safe_aux d).2.1 hd.symm
  · intro hm; rw [hlist] at hm
    rcases List.mem_cons.mp hm with h | hm'
    · cases h
    · rcases List.mem_cons.mp hm' with h | hm''
      · cases h
      · obtain ⟨d, hd⟩ := hchars '\\' hm''; exact (hexChar_safe_aux d).2.2.1 hd.symm
  · intro hm; rw [hlist] at hm
    rcases List.mem_cons.mp hm with h | hm'
    · cases h
    · rcases List.mem_cons.mp hm' with h | hm''
      · cases h
      · obtain ⟨d, hd⟩ := hchars '/' hm''; exact (hexChar_safe_aux d).2.2.2.1 hd.symm
  · intro hm; rw [hlist] at hm
    rcases List.mem_cons.mp hm with h | hm'
    · cases h
    · rcases List.mem_cons.mp hm' with h | hm''
      · cases h
      · obtain ⟨d, hd⟩ := hchars ':' hm''; exact (hexChar_safe_aux d).2.2.2.2.1 hd.symm
  · intro hm; rw [hlist] at hm
    rcases List.mem_cons.mp hm with h | hm'
    · cases h
    · rcases List.mem_cons.mp hm' with h | hm''
      · cases h
      · obtain ⟨d, hd⟩ := hchars '\'' hm''; exact (hexChar_safe_aux d).2.2.2.2.2.1 hd.symm
  · intro hm; rw [hlist] at hm
    rcases List.mem_cons.mp hm with h | hm'
    · cases h
    · rcases List.mem_cons.mp hm' with h | hm''
      · cases h
      · obtain ⟨d, hd⟩ := hchars '"' hm''; exact (hexChar_safe_aux d).2.2.2.2.2.2 hd.symm

-- ============================================================================
-- 2. Common Prefix / Suffix / Split Inversion Lemmas
-- ============================================================================

public theorem startsWithStr_eq (a b : String) :
    startsWithStr (a ++ b) a = true := by
  unfold startsWithStr
  simp [String.toList_append]

public theorem stripPrefixStr_eq (a b : String) :
    stripPrefixStr a (a ++ b) = some b := by
  unfold stripPrefixStr
  rw [startsWithStr_eq]
  simp [String.toList_append, String.ofList_toList]

@[grind =] public theorem endsWithStr_eq (a suf : String) :
    endsWithStr (a ++ suf) suf = true := by
  unfold endsWithStr
  simp [String.toList_append, List.reverse_append]

@[grind =] public theorem stripSuffixStr_eq (a suf : String) :
    stripSuffixStr suf (a ++ suf) = some a := by
  unfold stripSuffixStr
  rw [endsWithStr_eq]
  simp [String.toList_append, List.length_append, String.ofList_toList]

public theorem startsWithStr_false_of_ne_len {s pre : String}
    (hne : s.toList.take pre.toList.length ≠ pre.toList) :
    startsWithStr s pre = false := by
  unfold startsWithStr; exact beq_false_of_ne hne

public theorem startsWithStr_ne_head {a b : String} (ca cb : Char) (csa csb : List Char)
    (ha : a.toList = ca :: csa) (hb : b.toList = cb :: csb) (hne : ca ≠ cb) :
    startsWithStr a b = false := by
  apply startsWithStr_false_of_ne_len
  rw [ha, hb]; simp [hne]

private theorem splitFirstChars_pref (sep lhs rest : List Char)
    (hcross : ∀ i, i < lhs.length → ((lhs ++ rest).drop i).take sep.length ≠ sep)
    (acc : List Char) :
    splitFirstChars sep acc (lhs ++ rest) =
      splitFirstChars sep (lhs.reverse ++ acc) rest := by
  induction lhs generalizing acc with
  | nil => rfl
  | cons c xs ih =>
    have hd0 : ((c :: xs ++ rest).take sep.length) ≠ sep := by
      simpa using hcross 0 (by simp)
    have hxs : ∀ i, i < xs.length → ((xs ++ rest).drop i).take sep.length ≠ sep := by
      intro i hi; simpa [List.drop_succ_cons] using hcross (i + 1) (by simp; omega)
    simp only [List.cons_append, splitFirstChars]
    have hif : ((c :: (xs ++ rest)).take sep.length == sep) = false := beq_false_of_ne hd0
    rw [hif]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ih hxs (c :: acc)]
    simp [List.append_assoc]

public theorem splitFirstChars_hit_exact (sep lhs rhs : List Char)
    (hne : sep ≠ [])
    (hcross : ∀ i, i < lhs.length → ((lhs ++ sep ++ rhs).drop i).take sep.length ≠ sep) :
    splitFirstChars sep [] (lhs ++ sep ++ rhs) =
      some (String.ofList lhs, String.ofList rhs) := by
  have hno' : ∀ i, i < lhs.length →
      ((lhs ++ (sep ++ rhs)).drop i).take sep.length ≠ sep := by
    intro i hi; simpa [List.append_assoc] using hcross i hi
  rw [List.append_assoc, splitFirstChars_pref sep lhs (sep ++ rhs) hno' []]
  cases hsep : sep with
  | nil => exact False.elim (hne hsep)
  | cons s ss =>
    simp only [List.cons_append, splitFirstChars, List.append_nil, List.reverse_reverse,
      List.length_cons, List.drop_succ_cons]
    have ht : (s :: (ss ++ rhs)).take (ss.length + 1) = s :: ss := by simp
    rw [ht]
    simp

private theorem dropLeadingWs_le_len (cs : List Char) :
    (dropLeadingWs cs).length ≤ cs.length := by
  induction cs with
  | nil => simp [dropLeadingWs]
  | cons c cs ih =>
    simp only [dropLeadingWs]
    cases isAsciiWs c <;> simp <;> omega

public theorem splitFirstStr_single_hit (sep : Char) (a b : String) (ha : sep ∉ a.toList) :
    splitFirstStr (String.ofList [sep]) (a ++ String.ofList [sep] ++ b) = some (a, b) := by
  unfold splitFirstStr
  have hne : (String.ofList [sep]).isEmpty = false :=
    String.isEmpty_eq_false_iff.mpr (fun h => by
      have := congrArg (fun x : String => x.toList) h; simp at this)
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte, String.toList_ofList]
  have h1 : (a ++ String.ofList [sep] ++ b).toList = a.toList ++ [sep] ++ b.toList := by
    rw [String.toList_append, String.toList_append, String.toList_ofList]
  rw [h1]
  have hno : ∀ i, i < a.toList.length → (a.toList.drop i).take 1 ≠ [sep] := by
    intro i hi heq
    have hmem : sep ∈ (a.toList.drop i).take 1 := by rw [heq]; simp
    exact ha (List.mem_of_mem_drop (List.mem_of_mem_take hmem))
  have hcross : ∀ i, i < a.toList.length →
      ((a.toList ++ [sep] ++ b.toList).drop i).take 1 ≠ [sep] := by
    intro i hi heq
    rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_of_lt hi)] at heq
    have hsub : ((a.toList.drop i ++ ([sep] ++ b.toList)).take 1) = (a.toList.drop i).take 1 := by
      apply List.take_append_of_le_length; simp [List.length_drop]; omega
    rw [hsub] at heq
    exact hno i hi heq
  simpa [String.ofList_toList] using
    splitFirstChars_hit_exact [sep] a.toList b.toList (by simp) hcross

private theorem trimAscii_of_canonicalTok {t : String} (ht : CanonicalTok t) :
    trimAscii t = t :=
  trimAscii_of_no_ws ht.2

private theorem trimAscii_space_right {s : String} (hs : trimAscii s = s) (hne : s ≠ "") :
    trimAscii (s ++ " ") = s := by
  unfold trimAscii dropTrailingWs
  cases hsl : s.toList with
  | nil => exact False.elim (hne (by rw [← String.ofList_toList (s := s), hsl]))
  | cons c cs =>
    have hnon : ∀ d, s.toList.getLast? = some d → isAsciiWs d = false := by
      intro d hd
      cases hdw : isAsciiWs d with
      | false => rfl
      | true =>
        have hr : ∃ rs, (c :: cs).reverse = d :: rs := by
          cases hrev : (c :: cs).reverse with
          | nil => have := congrArg List.reverse hrev; simp at this
          | cons r rs =>
            have hg : (c :: cs).getLast? = some r := by
              rw [List.getLast?_eq_head?_reverse, hrev]; rfl
            rw [hsl] at hd; rw [hd] at hg; injection hg with eq; exact ⟨rs, eq ▸ rfl⟩
        obtain ⟨rs, hrs⟩ := hr
        have hc : isAsciiWs c = false := by
          cases hcw : isAsciiWs c with
          | false => rfl
          | true =>
            have heq := congrArg (fun x : String => x.toList.length) hs
            unfold trimAscii dropTrailingWs at heq
            rw [String.toList_ofList, hsl] at heq
            have h1 : (dropLeadingWs (c :: cs)).length < (c :: cs).length := by
              simp only [dropLeadingWs, hcw, ↓reduceIte]
              have := dropLeadingWs_le_len cs; simp; omega
            have h2 := dropLeadingWs_le_len (dropLeadingWs (c :: cs)).reverse
            rw [List.length_reverse] at *; omega
        have heq := congrArg (fun x : String => x.toList.length) hs
        unfold trimAscii dropTrailingWs at heq
        rw [String.toList_ofList, hsl, dropLeadingWs_of_hd hc] at heq
        have hlen1 : (dropLeadingWs (c :: cs).reverse).length < (c :: cs).length := by
          rw [hrs]; simp only [dropLeadingWs, hdw, ↓reduceIte]
          have := dropLeadingWs_le_len rs
          have hl : (c :: cs).length = (d :: rs).length := by rw [← hrs, List.length_reverse]
          simp at hl ⊢; omega
        rw [List.length_reverse] at heq; omega
    have hc : isAsciiWs c = false := by
      cases hcw : isAsciiWs c with
      | false => rfl
      | true =>
        have heq := congrArg (fun x : String => x.toList.length) hs
        unfold trimAscii dropTrailingWs at heq
        rw [String.toList_ofList, hsl] at heq
        have h1 : (dropLeadingWs (c :: cs)).length < (c :: cs).length := by
          simp only [dropLeadingWs, hcw, ↓reduceIte]
          have := dropLeadingWs_le_len cs; simp; omega
        have h2 := dropLeadingWs_le_len (dropLeadingWs (c :: cs)).reverse
        rw [List.length_reverse] at *; omega
    rw [String.toList_append, hsl, show (" " : String).toList = [' '] by decide]
    have hdl : dropLeadingWs (c :: cs ++ [' ']) = c :: cs ++ [' '] := by
      rw [List.cons_append]; exact dropLeadingWs_of_hd hc
    rw [hdl, List.reverse_append, List.reverse_singleton, List.singleton_append]
    simp only [dropLeadingWs, show isAsciiWs ' ' = true by decide, ↓reduceIte]
    have hlast : (c :: cs).reverse = (c :: cs).reverse := rfl
    cases hrev : (c :: cs).reverse with
    | nil => have := congrArg List.reverse hrev; simp at this
    | cons r rs =>
      have hg : (c :: cs).getLast? = some r := by rw [List.getLast?_eq_head?_reverse, hrev]; rfl
      have hr : isAsciiWs r = false := hnon r (hsl ▸ hg)
      rw [dropLeadingWs_of_hd hr, ← hrev, List.reverse_reverse, ← hsl, String.ofList_toList]

private theorem trimAscii_space_left {s : String} (hs : trimAscii s = s) (hne : s ≠ "") :
    trimAscii (" " ++ s) = s := by
  have h1 : trimAscii (" " ++ s) =
      String.ofList (dropTrailingWs (dropLeadingWs (' ' :: s.toList))) := by
    unfold trimAscii; rw [String.toList_append]; simp
  rw [h1]
  simp only [dropLeadingWs, show isAsciiWs ' ' = true by decide, ↓reduceIte]
  cases hsl : s.toList with
  | nil => exact False.elim (hne (by rw [← String.ofList_toList (s := s), hsl]))
  | cons c cs =>
    have hc : isAsciiWs c = false := by
      cases hcw : isAsciiWs c with
      | false => rfl
      | true =>
        have heq := congrArg (fun x : String => x.toList.length) hs
        unfold trimAscii dropTrailingWs at heq
        rw [String.toList_ofList, hsl] at heq
        have hlt : (dropLeadingWs (c :: cs)).length < (c :: cs).length := by
          simp only [dropLeadingWs, hcw, ↓reduceIte]
          have := dropLeadingWs_le_len cs; simp; omega
        have hle := dropLeadingWs_le_len (dropLeadingWs (c :: cs)).reverse
        rw [List.length_reverse] at *; omega
    have hdl : dropLeadingWs (c :: cs) = c :: cs := dropLeadingWs_of_hd hc
    have ht : String.ofList (dropTrailingWs (c :: cs)) = s := by
      have ht0 : trimAscii s = String.ofList (dropTrailingWs (dropLeadingWs s.toList)) := rfl
      rw [hsl, hdl] at ht0; rw [← ht0, hs]
    rw [hdl]; exact ht

private theorem splitFirstStr_arrow_hit (a b : String) (ha : '-' ∉ a.toList) :
    splitFirstStr "->" (a ++ " -> " ++ b) = some (a ++ " ", " " ++ b) := by
  unfold splitFirstStr
  have hne : ("->" : String).isEmpty = false := by decide
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hstr : (a ++ " -> " ++ b).toList =
      (a.toList ++ [' ']) ++ ['-', '>'] ++ (' ' :: b.toList) := by
    rw [String.toList_append, String.toList_append]; simp [List.append_assoc]
  rw [hstr]
  have hno_char : '-' ∉ a.toList ++ [' '] := by simp [ha]
  have hno : ∀ i, i < (a.toList ++ [' ']).length →
      ((a.toList ++ [' ']).drop i).take 2 ≠ ['-', '>'] := by
    intro i hi heq
    have hmem : '-' ∈ ((a.toList ++ [' ']).drop i).take 2 := by rw [heq]; simp
    exact hno_char (List.mem_of_mem_drop (List.mem_of_mem_take hmem))
  have hcross : ∀ i, i < (a.toList ++ [' ']).length →
      (((a.toList ++ [' ']) ++ ['-', '>'] ++ (' ' :: b.toList)).drop i).take 2 ≠ ['-', '>'] := by
    intro i hi heq
    rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_of_lt hi)] at heq
    have hhead : ((a.toList ++ [' ']).drop i ++ (['-', '>'] ++ ' ' :: b.toList)).head? =
        some ((a.toList ++ [' '])[i]) := by
      rw [List.head?_eq_getElem?]
      rw [List.getElem?_append_left (by rw [List.length_drop]; omega)]
      rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hi]
    have hfirst := congrArg List.head? heq
    simp only [List.head?_take] at hfirst
    rw [hhead] at hfirst
    injection hfirst with hc
    exact hno_char (hc ▸ List.getElem_mem hi)
  have hsep_list : ("->" : String).toList = ['-', '>'] := by decide
  rw [hsep_list]
  simpa [String.ofList_toList] using
    splitFirstChars_hit_exact ['-', '>'] (a.toList ++ [' ']) (' ' :: b.toList) (by simp) hcross

-- ============================================================================
-- 3. Conversion Table Parser (`all-conversion-table.txt`)
-- ============================================================================

/-- Parse a `KEY -> 'VAL' | error` entry from `all-conversion-table.txt`. -/
@[expose] public def parseConvEntry (line : String) : Except String ConvEntry := do
  match splitFirstStr "->" line with
  | none => .error s!"invalid conversion entry (missing ->): {line}"
  | some (kRaw, vRaw) =>
    let k := trimAscii kRaw
    let v := trimAscii vRaw
    if k.isEmpty then .error s!"empty key in conversion entry: {line}"
    else if v == "error" then .ok ⟨k, none⟩
    else
      match v.toList with
      | '\'' :: cs =>
        match cs.reverse with
        | '\'' :: innerRev => .ok ⟨k, some (String.ofList innerRev.reverse)⟩
        | _ => .error s!"unclosed single quote in conversion entry: {line}"
      | _ => .error s!"expected 'val' or error in conversion entry: {line}"

/-- Pretty-print a `ConvEntry`. -/
@[expose] public def prettyConvEntry (e : ConvEntry) : String :=
  match e.val with
  | none => e.key ++ " -> error"
  | some s => e.key ++ " -> '" ++ s ++ "'"

/-- Collect contiguous non-`::` lines belonging to a block body. -/
@[expose] public def collectNonHeaders : List String → List String × List String
  | [] => ([], [])
  | l :: ls =>
    if endsWithStr l "::" then ([], l :: ls)
    else
      let (body, rest) := collectNonHeaders ls
      (l :: body, rest)

/-- Parse a `NAME(ARG_FIELD)::` header line. -/
@[expose] public def parseConvHeader (line : String) : Except String (String × String) := do
  match splitFirstStr "(" line with
  | none => .error s!"invalid conversion table header: {line}"
  | some (nm, rest) =>
    match stripSuffixStr ")::" rest with
    | none => .error s!"invalid conversion table header suffix: {line}"
    | some arg =>
      if nm.isEmpty || arg.isEmpty then .error s!"empty field in conversion header: {line}"
      else .ok (nm, arg)

/-- Pretty-print a `ConvTable` header. -/
@[expose] public def prettyConvHeader (t : ConvTable) : String :=
  t.name ++ "(" ++ t.argField ++ ")::"

/-- Pretty-print one `ConvTable`. -/
@[expose] public def prettyConvTable (t : ConvTable) : String :=
  joinWith "\n" (prettyConvHeader t :: t.entries.map prettyConvEntry)

/-- Parse a list of preprocessed `all-conversion-table.txt` lines. -/
@[expose] public def parseConvLines : List String → Except String (List ConvTable)
  | [] => .ok []
  | hdr :: ls => do
    let (nm, arg) ← parseConvHeader hdr
    let pair := collectNonHeaders ls
    let entries ← parseLineList parseConvEntry pair.1
    let more ← parseConvLines pair.2
    .ok (⟨nm, arg, entries⟩ :: more)
termination_by lines => lines.length
decreasing_by
  have hle : (collectNonHeaders ls).2.length ≤ ls.length := by
    induction ls with
    | nil => simp [collectNonHeaders]
    | cons x xs ih =>
      simp only [collectNonHeaders]
      split
      · simp
      · simp; omega
  simp only [List.length_cons]
  omega

/-- Parse `all-conversion-table.txt` text. -/
@[expose] public def parseConvTables (s : String) : Except String (List ConvTable) :=
  parseConvLines (preprocessString false s)

/-- Parse `all-conversion-table.txt` raw bytes. -/
@[expose] public def parseConvTablesBytes (raw : ByteArray) : Except String (List ConvTable) := do
  parseConvLines (← preprocessBytes false raw)

/-- Pretty-print a list of `ConvTable`s as canonical newline-separated lines. -/
@[expose] public def prettyConvTables (ts : List ConvTable) : String :=
  joinWith "\n" (ts.flatMap fun t => prettyConvHeader t :: t.entries.map prettyConvEntry)

@[expose] public def ConvEntryWf (e : ConvEntry) : Prop :=
  SafePlainTok e.key ∧ '-' ∉ e.key.toList ∧
  match e.val with
  | none => True
  | some s => '\'' ∉ s.toList ∧ '#' ∉ s.toList ∧ '\n' ∉ s.toList ∧ '\r' ∉ s.toList

@[expose] public def ConvTableWf (t : ConvTable) : Prop :=
  SafePlainTok t.name ∧ '(' ∉ t.name.toList ∧
  SafePlainTok t.argField ∧ ')' ∉ t.argField.toList ∧
  ∀ e ∈ t.entries, ConvEntryWf e

private theorem not_endsWith_coloncolon_of_last {s : String} {last : Char}
    (hlast : s.toList.getLast? = some last) (hne : last ≠ ':') :
    endsWithStr s "::" = false := by
  unfold endsWithStr
  apply beq_false_of_ne
  intro htake
  cases hsl : s.toList with
  | nil => rw [hsl] at hlast; cases hlast
  | cons c cs =>
    cases hrev : (c :: cs).reverse with
    | nil => have := congrArg List.reverse hrev; simp at this
    | cons r rs =>
      have hg : s.toList.getLast? = some r := by
        rw [hsl, List.getLast?_eq_head?_reverse, hrev]; rfl
      rw [hlast] at hg; injection hg with eq
      have h1 : s.toList.reverse = last :: rs := by rw [hsl, hrev, eq]
      rw [h1] at htake
      have hhd := congrArg List.head? htake
      simp at hhd
      exact hne hhd

public theorem canonicalLine_of_bounds {s : String}
    (hne : s ≠ "") (hh : '#' ∉ s.toList) (hn : '\n' ∉ s.toList) (hr : '\r' ∉ s.toList)
    (hhead : ∀ c, s.toList.head? = some c → isAsciiWs c = false)
    (hlast : ∀ d, s.toList.getLast? = some d → isAsciiWs d = false ∧ d ≠ '\\') :
    CanonicalLine s := by
  have htrim : trimAscii s = s := by
    unfold trimAscii dropTrailingWs
    cases hsl : s.toList with
    | nil => exact False.elim (hne (by rw [← String.ofList_toList (s := s), hsl]))
    | cons c cs =>
      have hc := hhead c (by rw [hsl]; rfl)
      rw [dropLeadingWs_of_hd hc]
      cases hrev : (c :: cs).reverse with
      | nil => have := congrArg List.reverse hrev; simp at this
      | cons d rs =>
        have hgl : s.toList.getLast? = some d := by
          rw [hsl, List.getLast?_eq_head?_reverse, hrev]; rfl
        have hd := (hlast d hgl).1
        rw [dropLeadingWs_of_hd hd, ← hrev, List.reverse_reverse, ← hsl, String.ofList_toList]
  have hnbs : ¬ endsWithBackslash s := by
    unfold endsWithBackslash
    intro hbs
    have heq := beq_iff_eq.mp hbs
    exact (hlast '\\' heq).2 rfl
  exact ⟨hne, hh, hn, hr, htrim, hnbs⟩

private theorem getLast_append_nonempty {α : Type} (xs : List α) {y : α} (ys : List α)
    (hy : ys.getLast? = some y) : (xs ++ ys).getLast? = some y := by
  rw [List.getLast?_append, hy]; rfl

private theorem head_append_nonempty {α : Type} {x : α} (xs ys : List α)
    (hx : xs.head? = some x) : (xs ++ ys).head? = some x := by
  cases xs with
  | nil => cases hx
  | cons a _ => simpa using hx

private theorem safeTok_bounds {s : String} (hs : SafeTok s) :
    (∀ c, s.toList.head? = some c → isAsciiWs c = false) ∧
    (∀ d, s.toList.getLast? = some d → isAsciiWs d = false ∧ d ≠ '\\') := by
  refine ⟨fun c hc => hs.1.2 c (List.mem_of_head? hc), fun d hd => ?_⟩
  have hm := List.mem_of_getLast? hd
  exact ⟨hs.1.2 d hm, fun eq => hs.2.2 (eq ▸ hm)⟩

private theorem parseConvEntry_pretty (e : ConvEntry) (he : ConvEntryWf e) :
    parseConvEntry (prettyConvEntry e) = .ok e ∧ CanonicalLine (prettyConvEntry e) ∧
      endsWithStr (prettyConvEntry e) "::" = false := by
  obtain ⟨hk_safe, hk_no_minus, hv⟩ := he
  have hk_ne := hk_safe.1.1.1
  have hk_trim := trimAscii_of_canonicalTok hk_safe.1.1
  have hk_no_hash := hk_safe.1.2.1
  have hk_no_nl : '\n' ∉ e.key.toList := fun h => by
    have := hk_safe.1.1.2 '\n' h; revert this; decide
  have hk_no_cr : '\r' ∉ e.key.toList := fun h => by
    have := hk_safe.1.1.2 '\r' h; revert this; decide
  have hk_b := safeTok_bounds hk_safe.1
  rcases e with ⟨k, val⟩
  dsimp only at hk_safe hk_no_minus hv hk_ne hk_trim hk_no_hash hk_no_nl hk_no_cr hk_b
  cases hkn : k.toList with
  | nil => exact False.elim (hk_ne (by rw [← String.ofList_toList (s := k), hkn]))
  | cons kc kcs =>
    have hkh : k.toList.head? = some kc := by rw [hkn]; rfl
    cases val with
    | none =>
      have hparse : parseConvEntry (prettyConvEntry ⟨k, none⟩) = .ok ⟨k, none⟩ := by
        unfold prettyConvEntry parseConvEntry
        dsimp only
        have hs : k ++ " -> error" = k ++ " -> " ++ "error" := by
          rw [String.append_assoc]; rfl
        rw [hs, splitFirstStr_arrow_hit k "error" hk_no_minus]
        dsimp only
        rw [trimAscii_space_right hk_trim hk_ne,
          trimAscii_space_left (by decide) (by decide)]
        have hne : k.isEmpty = false := String.isEmpty_eq_false_iff.mpr hk_ne
        simp [hne]
      have hlast_err : (k ++ " -> error").toList.getLast? = some 'r' := by
        rw [String.toList_append]
        exact getLast_append_nonempty _ _ (by decide)
      have hcan : CanonicalLine (prettyConvEntry ⟨k, none⟩) := by
        unfold prettyConvEntry; dsimp only
        apply canonicalLine_of_bounds
        · intro h; have := congrArg String.length h; simp [String.length_append] at this
        · rw [String.toList_append]; simp [hk_no_hash]
        · rw [String.toList_append]; simp [hk_no_nl]
        · rw [String.toList_append]; simp [hk_no_cr]
        · intro c hc
          rw [String.toList_append, head_append_nonempty _ _ hkh] at hc
          exact hk_b.1 c (hkh.trans hc)
        · intro d hd
          rw [hlast_err] at hd; injection hd with eq; subst eq; decide
      have hnend : endsWithStr (prettyConvEntry ⟨k, none⟩) "::" = false := by
        unfold prettyConvEntry; dsimp only
        exact not_endsWith_coloncolon_of_last hlast_err (by decide)
      exact ⟨hparse, hcan, hnend⟩
    | some s =>
      obtain ⟨hs_q, hs_hash, hs_nl, hs_cr⟩ := hv
      have hparse : parseConvEntry (prettyConvEntry ⟨k, some s⟩) = .ok ⟨k, some s⟩ := by
        unfold prettyConvEntry parseConvEntry
        dsimp only
        have hs : k ++ " -> '" ++ s ++ "'" = k ++ " -> " ++ ("'" ++ s ++ "'") := by
          simp only [show (" -> '" : String) = " -> " ++ "'" from rfl, String.append_assoc]
        rw [hs, splitFirstStr_arrow_hit k ("'" ++ s ++ "'") hk_no_minus]
        dsimp only
        rw [trimAscii_space_right hk_trim hk_ne]
        have hsq_list : ("'" ++ s ++ "'").toList = '\'' :: (s.toList ++ ['\'']) := by
          rw [String.toList_append, String.toList_append]; simp
        have hsq_last : ("'" ++ s ++ "'").toList.getLast? = some '\'' := by
          rw [String.toList_append, String.toList_append]
          exact getLast_append_nonempty _ _ (by decide)
        have hsq_trim : trimAscii ("'" ++ s ++ "'") = "'" ++ s ++ "'" := by
          apply (canonicalLine_of_bounds
            (by intro h; have := congrArg (fun x : String => x.toList.length) h
                rw [hsq_list] at this; simp at this)
            (by rw [String.toList_append, String.toList_append]; simp [hs_hash])
            (by rw [String.toList_append, String.toList_append]; simp [hs_nl])
            (by rw [String.toList_append, String.toList_append]; simp [hs_cr])
            (fun c hc => by rw [hsq_list] at hc; injection hc with eq; subst eq; decide)
            (fun d hd => by rw [hsq_last] at hd; injection hd with eq; subst eq; decide)).2.2.2.2.1
        rw [trimAscii_space_left hsq_trim
          (by intro h; have := congrArg (fun x : String => x.toList.length) h
              rw [hsq_list] at this; simp at this)]
        have hne : k.isEmpty = false := String.isEmpty_eq_false_iff.mpr hk_ne
        have hnot_err : ("'" ++ s ++ "'" == "error") = false := by
          apply beq_false_of_ne; intro heq
          have := congrArg (fun x : String => x.toList.head?) heq
          rw [String.toList_append, String.toList_append] at this
          simp at this
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hnot_err]
        rw [String.toList_append, String.toList_append]
        simp [String.ofList_toList]
      have hlast_q : (k ++ " -> '" ++ s ++ "'").toList.getLast? = some '\'' := by
        rw [String.toList_append, String.toList_append]
        exact getLast_append_nonempty _ _ (by decide)
      have hcan : CanonicalLine (prettyConvEntry ⟨k, some s⟩) := by
        unfold prettyConvEntry; dsimp only
        apply canonicalLine_of_bounds
        · intro h; have := congrArg String.length h; simp [String.length_append] at this
        · rw [String.toList_append, String.toList_append, String.toList_append]
          simp [hk_no_hash, hs_hash]
        · rw [String.toList_append, String.toList_append, String.toList_append]
          simp [hk_no_nl, hs_nl]
        · rw [String.toList_append, String.toList_append, String.toList_append]
          simp [hk_no_cr, hs_cr]
        · intro c hc
          rw [String.toList_append, String.toList_append, String.toList_append,
            List.append_assoc, List.append_assoc, head_append_nonempty _ _ hkh] at hc
          exact hk_b.1 c (hkh.trans hc)
        · intro d hd
          rw [hlast_q] at hd; injection hd with eq; subst eq; decide
      have hnend : endsWithStr (prettyConvEntry ⟨k, some s⟩) "::" = false := by
        unfold prettyConvEntry; dsimp only
        exact not_endsWith_coloncolon_of_last hlast_q (by decide)
      exact ⟨hparse, hcan, hnend⟩

private theorem collectNonHeaders_exact (body rest : List String)
    (hbody : ∀ b ∈ body, endsWithStr b "::" = false)
    (hrest : match rest with | [] => True | r :: _ => endsWithStr r "::" = true) :
    collectNonHeaders (body ++ rest) = (body, rest) := by
  induction body with
  | nil =>
    cases rest with
    | nil => rfl
    | cons r rs =>
      dsimp only at hrest
      simp only [List.nil_append, collectNonHeaders, hrest, ↓reduceIte]
  | cons b bs ih =>
    have hb := hbody b List.mem_cons_self
    have hbs : ∀ x ∈ bs, endsWithStr x "::" = false :=
      fun x hx => hbody x (List.mem_cons_of_mem b hx)
    simp only [List.cons_append, collectNonHeaders, hb, Bool.false_eq_true, ↓reduceIte, ih hbs]

private theorem parseConvHeader_pretty (t : ConvTable) (ht : ConvTableWf t) :
    parseConvHeader (prettyConvHeader t) = .ok (t.name, t.argField) ∧
      CanonicalLine (prettyConvHeader t) ∧
      endsWithStr (prettyConvHeader t) "::" = true := by
  obtain ⟨hn_safe, hn_par, ha_safe, ha_par, _⟩ := ht
  have hno_par : '(' ∉ t.name.toList := hn_par
  have h1 : prettyConvHeader t = t.name ++ String.ofList ['('] ++ (t.argField ++ ")::") := by
    unfold prettyConvHeader; rw [show String.ofList ['('] = "(" by decide]
    simp [String.append_assoc]
  have hparse : parseConvHeader (prettyConvHeader t) = .ok (t.name, t.argField) := by
    unfold parseConvHeader
    have hsplit : splitFirstStr "(" (prettyConvHeader t) = some (t.name, t.argField ++ ")::") := by
      rw [h1, show ("(" : String) = String.ofList ['('] by decide]
      exact splitFirstStr_single_hit '(' t.name (t.argField ++ ")::") hno_par
    rw [hsplit]
    dsimp only
    rw [stripSuffixStr_eq t.argField ")::" ]
    dsimp only
    rw [String.isEmpty_eq_false_iff.mpr hn_safe.1.1.1,
      String.isEmpty_eq_false_iff.mpr ha_safe.1.1.1]
    rfl
  have hcan : CanonicalLine (prettyConvHeader t) := by
    unfold prettyConvHeader
    have hn_nl : '\n' ∉ t.name.toList := fun h => by
      have := hn_safe.1.1.2 '\n' h; revert this; decide
    have hn_cr : '\r' ∉ t.name.toList := fun h => by
      have := hn_safe.1.1.2 '\r' h; revert this; decide
    have ha_nl : '\n' ∉ t.argField.toList := fun h => by
      have := ha_safe.1.1.2 '\n' h; revert this; decide
    have ha_cr : '\r' ∉ t.argField.toList := fun h => by
      have := ha_safe.1.1.2 '\r' h; revert this; decide
    have hnb : t.name.toList ≠ [] := by
      intro h; exact hn_safe.1.1.1 (by rw [← String.ofList_toList (s := t.name), h])
    cases hnl : t.name.toList with
    | nil => exact False.elim (hnb hnl)
    | cons nc ncs =>
      have hnh : t.name.toList.head? = some nc := by rw [hnl]; rfl
      apply canonicalLine_of_bounds
      · intro h; have := congrArg String.length h; simp [String.length_append] at this
      · rw [String.toList_append, String.toList_append, String.toList_append]
        simp [hn_safe.1.2.1, ha_safe.1.2.1]
      · rw [String.toList_append, String.toList_append, String.toList_append]
        simp [hn_nl, ha_nl]
      · rw [String.toList_append, String.toList_append, String.toList_append]
        simp [hn_cr, ha_cr]
      · intro c hc
        rw [String.toList_append, String.toList_append, String.toList_append,
          List.append_assoc, List.append_assoc, head_append_nonempty _ _ hnh] at hc
        exact (safeTok_bounds hn_safe.1).1 c (hnh.trans hc)
      · intro d hd
        have hl : (t.name ++ "(" ++ t.argField ++ ")::").toList.getLast? = some ':' := by
          rw [String.toList_append, String.toList_append, String.toList_append]
          exact getLast_append_nonempty _ _ (by decide)
        rw [hl] at hd; injection hd with eq; subst eq; decide
  have hend : endsWithStr (prettyConvHeader t) "::" = true := by
    unfold prettyConvHeader
    have : t.name ++ "(" ++ t.argField ++ ")::" = (t.name ++ "(" ++ t.argField) ++ ")::" := by
      simp [String.append_assoc]
    have : endsWithStr ((t.name ++ "(" ++ t.argField ++ ")") ++ "::") "::" = true :=
      endsWithStr_eq _ "::"
    simpa [String.append_assoc] using this
  exact ⟨hparse, hcan, hend⟩

private theorem parseConvEntries_pretty (es : List ConvEntry)
    (hes : ∀ e ∈ es, ConvEntryWf e) :
    parseLineList parseConvEntry (es.map prettyConvEntry) = .ok es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := (parseConvEntry_pretty e (hes e List.mem_cons_self)).1
    have hrest := ih (fun x hx => hes x (List.mem_cons_of_mem e hx))
    simp only [List.map_cons, parseLineList, he, hrest, bind, Except.bind]

private theorem parseConvLines_pretty (ts : List ConvTable) (hts : ∀ t ∈ ts, ConvTableWf t) :
    parseConvLines (ts.flatMap fun t => prettyConvHeader t :: t.entries.map prettyConvEntry) =
      .ok ts := by
  induction ts with
  | nil => rw [List.flatMap_nil, parseConvLines.eq_1]
  | cons t ts ih =>
    have ht := hts t List.mem_cons_self
    have hts' : ∀ x ∈ ts, ConvTableWf x := fun x hx => hts x (List.mem_cons_of_mem t hx)
    have hhdr := parseConvHeader_pretty t ht
    have hbody_ne : ∀ b ∈ t.entries.map prettyConvEntry, endsWithStr b "::" = false := by
      intro b hb
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      exact (parseConvEntry_pretty e (ht.2.2.2.2 e he)).2.2
    have hrest_hdr :
        match ts.flatMap (fun u => prettyConvHeader u :: u.entries.map prettyConvEntry) with
        | [] => True
        | r :: _ => endsWithStr r "::" = true := by
      cases ts with
      | nil => simp
      | cons u us =>
        simp only [List.flatMap_cons, List.cons_append]
        exact (parseConvHeader_pretty u (hts' u List.mem_cons_self)).2.2
    simp only [List.flatMap_cons, List.cons_append]
    rw [parseConvLines.eq_2]
    dsimp only
    rw [hhdr.1]
    simp only [bind, Except.bind]
    rw [collectNonHeaders_exact _ _ hbody_ne hrest_hdr]
    rw [parseConvEntries_pretty t.entries ht.2.2.2.2, ih hts']

public theorem parseConvTables_pretty (ts : List ConvTable) (hts : ∀ t ∈ ts, ConvTableWf t) :
    parseConvTables (prettyConvTables ts) = .ok ts := by
  unfold parseConvTables prettyConvTables
  rw [preprocessString_canonical false _ (fun l hl => by
    obtain ⟨t, ht, hmem⟩ := List.mem_flatMap.mp hl
    simp only [List.mem_cons, List.mem_map] at hmem
    rcases hmem with rfl | ⟨e, he, rfl⟩
    · exact (parseConvHeader_pretty t (hts t ht)).2.1
    · exact (parseConvEntry_pretty e ((hts t ht).2.2.2.2 e he)).2.1)]
  exact parseConvLines_pretty ts hts

-- ============================================================================
-- 4. Chip Model Parser (`all-chip-models.txt`)
-- ============================================================================

/-- Parse a single chip model RHS token. -/
@[expose] public def parseChipExpr (tok : String) : Except String ChipExpr := do
  match stripPrefixStr "ALL_OF(" tok with
  | some rest =>
    match stripSuffixStr ")" rest with
    | some chip =>
      if chip.isEmpty then .error s!"empty ALL_OF() chip name: {tok}"
      else .ok (.allOf chip)
    | none => .error s!"unclosed ALL_OF( token: {tok}"
  | none =>
    match stripPrefixStr "COMMON_SUBSET(" tok with
    | some rest =>
      match stripSuffixStr ")" rest with
      | some inner =>
        match splitFirstStr "," inner with
        | some (c1, c2) =>
          if c1.isEmpty || c2.isEmpty then .error s!"empty COMMON_SUBSET arg: {tok}"
          else .ok (.commonSubset c1 c2)
        | none => .error s!"COMMON_SUBSET missing comma: {tok}"
      | none => .error s!"unclosed COMMON_SUBSET( token: {tok}"
    | none =>
      match stripPrefixStr "NOT(" tok with
      | some rest =>
        match stripSuffixStr ")" rest with
        | some ext =>
          if ext.isEmpty then .error s!"empty NOT() ext: {tok}"
          else .ok (.notExt ext)
        | none => .error s!"unclosed NOT( token: {tok}"
      | none =>
        if tok.isEmpty then .error "empty chip expression token"
        else .ok (.lit tok)

/-- Pretty-print a `ChipExpr`. -/
@[expose] public def prettyChipExpr : ChipExpr → String
  | .allOf chip => "ALL_OF(" ++ chip ++ ")"
  | .commonSubset c1 c2 => "COMMON_SUBSET(" ++ c1 ++ "," ++ c2 ++ ")"
  | .notExt ext => "NOT(" ++ ext ++ ")"
  | .lit ext => ext

/-- Parse one preprocessed line from `all-chip-models.txt`. -/
@[expose] public def parseChipLine (line : String) : Except String ChipDecl := do
  match splitFirstStr ":" line with
  | none => .error s!"missing ':' in chip model line: {line}"
  | some (nmRaw, rhsRaw) =>
    let nm := trimAscii nmRaw
    if nm.isEmpty then .error s!"empty chip name in line: {line}"
    else
      let exprs ← (tokSplit rhsRaw).mapM parseChipExpr
      .ok ⟨nm, exprs⟩

/-- Pretty-print one `ChipDecl`. -/
@[expose] public def prettyChipDecl (c : ChipDecl) : String :=
  if c.exprs.isEmpty then c.name ++ ":"
  else c.name ++ ": " ++ joinWith " " (c.exprs.map prettyChipExpr)

/-- Parse `all-chip-models.txt` text. -/
@[expose] public def parseChipDecls (s : String) : Except String (List ChipDecl) :=
  parseLineList parseChipLine (preprocessString false s)

/-- Parse `all-chip-models.txt` raw bytes. -/
@[expose] public def parseChipDeclsBytes (raw : ByteArray) : Except String (List ChipDecl) := do
  parseLineList parseChipLine (← preprocessBytes false raw)

/-- Pretty-print a list of `ChipDecl`s. -/
@[expose] public def prettyChipDecls (cs : List ChipDecl) : String :=
  joinWith "\n" (cs.map prettyChipDecl)

@[expose] public def ChipExprWf : ChipExpr → Prop
  | .allOf chip => SafeTok chip ∧ ')' ∉ chip.toList
  | .commonSubset c1 c2 =>
    SafeTok c1 ∧ ',' ∉ c1.toList ∧ ')' ∉ c1.toList ∧
    SafeTok c2 ∧ ')' ∉ c2.toList
  | .notExt ext => SafeTok ext ∧ ')' ∉ ext.toList
  | .lit ext =>
    SafeTok ext ∧
    ¬ startsWithStr ext "ALL_OF(" ∧
    ¬ startsWithStr ext "COMMON_SUBSET(" ∧
    ¬ startsWithStr ext "NOT("

@[expose] public def ChipDeclWf (c : ChipDecl) : Prop :=
  SafePlainTok c.name ∧ ∀ e ∈ c.exprs, ChipExprWf e

private theorem safeTok_append {a b : String} (ha : SafeTok a) (hb : SafeTok b) :
    SafeTok (a ++ b) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro heq; apply ha.1.1
    have hlen := congrArg (fun x : String => x.toList.length) heq
    rw [String.toList_append, List.length_append] at hlen
    have hlen' : a.toList.length + b.toList.length = 0 := by simpa using hlen
    have h0 : a.toList.length = 0 := by omega
    cases hal : a.toList with
    | nil => rw [← String.ofList_toList (s := a), hal]
    | cons _ _ => rw [hal] at h0; cases h0
  · intro c hc; rw [String.toList_append, List.mem_append] at hc
    rcases hc with h1 | h2
    · exact ha.1.2 c h1
    · exact hb.1.2 c h2
  · intro hm; rw [String.toList_append, List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ha.2.1 h1
    · exact hb.2.1 h2
  · intro hm; rw [String.toList_append, List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ha.2.2 h1
    · exact hb.2.2 h2

private theorem safeTok_of_decide {s : String} (h : isSafeTok s = true) : SafeTok s :=
  safeTok_of_isSafeTok h

private theorem parseChipExpr_pretty (e : ChipExpr) (he : ChipExprWf e) :
    parseChipExpr (prettyChipExpr e) = .ok e ∧ SafeTok (prettyChipExpr e) := by
  cases e with
  | allOf chip =>
    obtain ⟨hs, hpar⟩ := he
    have hsafe : SafeTok (prettyChipExpr (.allOf chip)) :=
      safeTok_append (safeTok_append (safeTok_of_decide (by decide)) hs)
        (safeTok_of_decide (by decide))
    refine ⟨?_, hsafe⟩
    unfold prettyChipExpr parseChipExpr; dsimp only
    have hsp : stripPrefixStr "ALL_OF(" ("ALL_OF(" ++ chip ++ ")") = some (chip ++ ")") := by
      have h1 : "ALL_OF(" ++ chip ++ ")" = "ALL_OF(" ++ (chip ++ ")") := by rw [String.append_assoc]
      rw [h1, stripPrefixStr_eq]
    rw [hsp]; dsimp only
    rw [stripSuffixStr_eq]
    simp [String.isEmpty_eq_false_iff.mpr hs.1.1]
  | commonSubset c1 c2 =>
    obtain ⟨h1, hc1, hp1, h2, hp2⟩ := he
    have hsafe : SafeTok (prettyChipExpr (.commonSubset c1 c2)) :=
      safeTok_append
        (safeTok_append
          (safeTok_append
            (safeTok_append (safeTok_of_decide (by decide)) h1)
            (safeTok_of_decide (by decide)))
          h2)
        (safeTok_of_decide (by decide))
    refine ⟨?_, hsafe⟩
    unfold prettyChipExpr parseChipExpr; dsimp only
    have hpre : startsWithStr ("COMMON_SUBSET(" ++ c1 ++ "," ++ c2 ++ ")") "ALL_OF(" = false :=
      startsWithStr_ne_head 'C' 'A' _ _
        (by rw [String.toList_append, String.toList_append, String.toList_append]; rfl)
        rfl (by decide)
    have hno_all :
        stripPrefixStr "ALL_OF(" ("COMMON_SUBSET(" ++ c1 ++ "," ++ c2 ++ ")") = none := by
      unfold stripPrefixStr; simp [hpre]
    rw [hno_all]; dsimp only
    have hsp : stripPrefixStr "COMMON_SUBSET(" ("COMMON_SUBSET(" ++ c1 ++ "," ++ c2 ++ ")") =
        some (c1 ++ "," ++ c2 ++ ")") := by
      have h1 : "COMMON_SUBSET(" ++ c1 ++ "," ++ c2 ++ ")" =
          "COMMON_SUBSET(" ++ (c1 ++ "," ++ c2 ++ ")") := by
        simp only [String.append_assoc]
      rw [h1, stripPrefixStr_eq]
    rw [hsp]; dsimp only
    have hsuf : stripSuffixStr ")" (c1 ++ "," ++ c2 ++ ")") = some (c1 ++ "," ++ c2) := by
      have : c1 ++ "," ++ c2 ++ ")" = (c1 ++ "," ++ c2) ++ ")" := rfl
      rw [this]; exact stripSuffixStr_eq _ ")"
    rw [hsuf]; dsimp only
    have hcomma : splitFirstStr "," (c1 ++ "," ++ c2) = some (c1, c2) := by
      rw [show ("," : String) = String.ofList [','] by decide]
      exact splitFirstStr_single_hit ',' c1 c2 hc1
    rw [hcomma]
    simp [String.isEmpty_eq_false_iff.mpr h1.1.1, String.isEmpty_eq_false_iff.mpr h2.1.1]
  | notExt ext =>
    obtain ⟨hs, hpar⟩ := he
    have hsafe : SafeTok (prettyChipExpr (.notExt ext)) :=
      safeTok_append (safeTok_append (safeTok_of_decide (by decide)) hs)
        (safeTok_of_decide (by decide))
    refine ⟨?_, hsafe⟩
    unfold prettyChipExpr parseChipExpr; dsimp only
    have h1 : startsWithStr ("NOT(" ++ ext ++ ")") "ALL_OF(" = false :=
      startsWithStr_ne_head 'N' 'A' _ _ (by rw [String.toList_append]; rfl) rfl (by decide)
    have h2 : startsWithStr ("NOT(" ++ ext ++ ")") "COMMON_SUBSET(" = false :=
      startsWithStr_ne_head 'N' 'C' _ _ (by rw [String.toList_append]; rfl) rfl (by decide)
    have hna : stripPrefixStr "ALL_OF(" ("NOT(" ++ ext ++ ")") = none := by
      unfold stripPrefixStr; simp [h1]
    have hnc : stripPrefixStr "COMMON_SUBSET(" ("NOT(" ++ ext ++ ")") = none := by
      unfold stripPrefixStr; simp [h2]
    rw [hna]; dsimp only; rw [hnc]; dsimp only
    have hsp : stripPrefixStr "NOT(" ("NOT(" ++ ext ++ ")") = some (ext ++ ")") := by
      have hstr : "NOT(" ++ ext ++ ")" = "NOT(" ++ (ext ++ ")") := by rw [String.append_assoc]
      rw [hstr, stripPrefixStr_eq]
    rw [hsp]; dsimp only
    rw [stripSuffixStr_eq]
    simp [String.isEmpty_eq_false_iff.mpr hs.1.1]
  | lit ext =>
    obtain ⟨hs, hna, hnc, hnn⟩ := he
    refine ⟨?_, hs⟩
    unfold prettyChipExpr parseChipExpr; dsimp only
    have f1 : stripPrefixStr "ALL_OF(" ext = none := by
      unfold stripPrefixStr; simp [Bool.eq_false_iff.mpr hna]
    have f2 : stripPrefixStr "COMMON_SUBSET(" ext = none := by
      unfold stripPrefixStr; simp [Bool.eq_false_iff.mpr hnc]
    have f3 : stripPrefixStr "NOT(" ext = none := by
      unfold stripPrefixStr; simp [Bool.eq_false_iff.mpr hnn]
    rw [f1]; dsimp only; rw [f2]; dsimp only; rw [f3]; dsimp only
    simp [String.isEmpty_eq_false_iff.mpr hs.1.1]

private theorem list_mapM_except_eq {α β : Type} (f : α → Except String β) (g : α → β)
    (xs : List α) (h : ∀ x ∈ xs, f x = .ok (g x)) :
    xs.mapM f = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.mapM_cons, hx, hxs, List.map_cons, bind, Except.bind, pure, Except.pure]

private theorem parseChipLine_pretty (c : ChipDecl) (hc : ChipDeclWf c) :
    parseChipLine (prettyChipDecl c) = .ok c ∧ CanonicalLine (prettyChipDecl c) := by
  obtain ⟨hn, hex⟩ := hc
  have hn_ne := hn.1.1.1
  have hn_trim := trimAscii_of_canonicalTok hn.1.1
  have hn_col : ':' ∉ c.name.toList := hn.2.2
  have hn_nl : '\n' ∉ c.name.toList := fun hm => by
    have := hn.1.1.2 '\n' hm; revert this; decide
  have hn_cr : '\r' ∉ c.name.toList := fun hm => by
    have := hn.1.1.2 '\r' hm; revert this; decide
  have hn_b := safeTok_bounds hn.1
  rcases c with ⟨nm, exprs⟩
  dsimp only at hn hex hn_ne hn_trim hn_col hn_nl hn_cr hn_b
  cases hnl : nm.toList with
  | nil => exact False.elim (hn_ne (by rw [← String.ofList_toList (s := nm), hnl]))
  | cons nc ncs =>
    have hnh : nm.toList.head? = some nc := by rw [hnl]; rfl
    cases exprs with
    | nil =>
      have hparse : parseChipLine (prettyChipDecl ⟨nm, []⟩) = .ok ⟨nm, []⟩ := by
        unfold prettyChipDecl parseChipLine
        simp only [List.isEmpty_nil, ↓reduceIte]
        have hs : nm ++ ":" = nm ++ String.ofList [':'] ++ "" := by
          rw [show String.ofList [':'] = ":" by decide]; simp
        rw [hs]
        have hhit := splitFirstStr_single_hit ':' nm "" hn_col
        rw [show String.ofList [':'] = ":" by decide] at hhit
        rw [hhit]
        dsimp only
        rw [hn_trim]
        have hne : nm.isEmpty = false := String.isEmpty_eq_false_iff.mpr hn_ne
        simp [hne, tokSplit, tokSplitChars]
      have hcan : CanonicalLine (prettyChipDecl ⟨nm, []⟩) := by
        unfold prettyChipDecl; simp only [List.isEmpty_nil, ↓reduceIte]
        apply canonicalLine_of_bounds
        · intro h; have := congrArg String.length h; simp [String.length_append] at this
        · rw [String.toList_append]; simp [hn.1.2.1]
        · rw [String.toList_append]; simp [hn_nl]
        · rw [String.toList_append]; simp [hn_cr]
        · intro ch hch
          rw [String.toList_append, head_append_nonempty _ _ hnh] at hch
          exact hn_b.1 ch (hnh.trans hch)
        · intro d hd
          have hl : (nm ++ ":").toList.getLast? = some ':' := by
            rw [String.toList_append]; exact getLast_append_nonempty _ _ (by decide)
          rw [hl] at hd; injection hd with eq; subst eq; decide
      exact ⟨hparse, hcan⟩
    | cons e es =>
      let toks := (e :: es).map prettyChipExpr
      have htoks_ne : toks ≠ [] := by simp [toks]
      have htoks_safe : ∀ t ∈ toks, SafeTok t := by
        intro t ht
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
        exact (parseChipExpr_pretty x (hex x hx)).2
      have hcan_rhs := joinSpaces_canonicalLine htoks_ne htoks_safe
      have hsplit_rhs : tokSplit (" " ++ joinWith " " toks) = toks := by
        have hws : (" " ++ joinWith " " toks).toList = ' ' :: (joinWith " " toks).toList := by
          rw [String.toList_append]; simp
        unfold tokSplit
        rw [hws]
        simp only [tokSplitChars, show isAsciiWs ' ' = true by decide, ↓reduceIte]
        exact tokSplit_join_canonical toks (fun t ht => (htoks_safe t ht).1)
      have hparse : parseChipLine (prettyChipDecl ⟨nm, e :: es⟩) = .ok ⟨nm, e :: es⟩ := by
        unfold prettyChipDecl parseChipLine
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        have hstr : nm ++ ": " ++ joinWith " " toks =
            nm ++ ":" ++ (" " ++ joinWith " " toks) := by
          rw [show (": " : String) = ":" ++ " " from rfl,
            ← String.append_assoc, String.append_assoc]
        change parseChipLine (nm ++ ": " ++ joinWith " " toks) = .ok ⟨nm, e :: es⟩
        rw [hstr]
        unfold parseChipLine
        have hhit := splitFirstStr_single_hit ':' nm (" " ++ joinWith " " toks) hn_col
        rw [show String.ofList [':'] = ":" by decide] at hhit
        rw [hhit]
        dsimp only
        rw [hn_trim, hsplit_rhs]
        have hne : nm.isEmpty = false := String.isEmpty_eq_false_iff.mpr hn_ne
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hm : toks.mapM parseChipExpr = .ok (e :: es) := by
          have hok : (e :: es).mapM (fun x => parseChipExpr (prettyChipExpr x)) =
              .ok ((e :: es).map id) :=
            list_mapM_except_eq (fun x => parseChipExpr (prettyChipExpr x)) id (e :: es)
              (fun x hx => (parseChipExpr_pretty x (hex x hx)).1)
          have hmap : toks.mapM parseChipExpr =
              (e :: es).mapM (fun x => parseChipExpr (prettyChipExpr x)) := by
            simp only [toks, List.mapM_map]; rfl
          rw [hmap, hok]
          simp
        rw [hm]
        rfl
      have hcan : CanonicalLine (prettyChipDecl ⟨nm, e :: es⟩) := by
        unfold prettyChipDecl; simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        change CanonicalLine (nm ++ ": " ++ joinWith " " toks)
        obtain ⟨hr_ne, hr_hh, hr_hn, hr_hr, _, hr_bs⟩ := hcan_rhs
        have hlast_r : ∀ d, (joinWith " " toks).toList.getLast? = some d →
            isAsciiWs d = false ∧ d ≠ '\\' := by
          intro d hd
          have hlast_tok : ∀ ts, ts ≠ [] → (∀ t ∈ ts, SafeTok t) →
              ∀ x, (joinWith " " ts).toList.getLast? = some x → isAsciiWs x = false := by
            intro ts hts_ne hts_safe x hx
            induction ts with
            | nil => exact False.elim (hts_ne rfl)
            | cons t ts ih =>
              cases ts with
              | nil =>
                simp only [joinWith] at hx
                exact (safeTok_bounds (hts_safe t List.mem_cons_self)).2 x hx |>.1
              | cons u us =>
                have hjw : joinWith " " (t :: u :: us) = t ++ " " ++ joinWith " " (u :: us) := rfl
                have hsub : (joinWith " " (t :: u :: us)).toList =
                    t.toList ++ " ".toList ++ (joinWith " " (u :: us)).toList := by
                  rw [hjw, String.toList_append, String.toList_append]
                rw [hsub, List.append_assoc, List.getLast?_append] at hx
                cases hgl : (joinWith " " (u :: us)).toList.getLast? with
                | none =>
                  exfalso
                  have hu := (joinSpaces_canonicalLine (by simp)
                    (fun z hz => hts_safe z (List.mem_cons_of_mem t hz))).1
                  have hnil : (joinWith " " (u :: us)).toList = [] :=
                    List.getLast?_eq_none_iff.mp hgl
                  exact hu (by rw [← String.ofList_toList (s := joinWith " " (u :: us)), hnil])
                | some y =>
                  rw [List.getLast?_append, hgl] at hx
                  have hx' : some y = some x := hx
                  injection hx' with hyx
                  subst hyx
                  exact ih (by simp) (fun z hz => hts_safe z (List.mem_cons_of_mem t hz)) hgl
          exact ⟨hlast_tok toks htoks_ne htoks_safe d hd, fun eq => by
            subst eq; exact hr_bs (by unfold endsWithBackslash; exact beq_iff_eq.mpr hd)⟩
        have hgl_append : ∀ d, (nm ++ ": " ++ joinWith " " toks).toList.getLast? = some d →
            (joinWith " " toks).toList.getLast? = some d := by
          intro d hd
          rw [String.toList_append, List.getLast?_append] at hd
          cases hgl : (joinWith " " toks).toList.getLast? with
          | none =>
            exfalso; apply hr_ne
            have hnil : (joinWith " " toks).toList = [] := List.getLast?_eq_none_iff.mp hgl
            rw [← String.ofList_toList (s := joinWith " " toks), hnil]
          | some y => rw [hgl] at hd; simpa using hd
        apply canonicalLine_of_bounds
        · intro h; have := congrArg String.length h; simp [String.length_append] at this
        · rw [String.toList_append, String.toList_append]; simp [hn.1.2.1, hr_hh]
        · rw [String.toList_append, String.toList_append]; simp [hn_nl, hr_hn]
        · rw [String.toList_append, String.toList_append]; simp [hn_cr, hr_hr]
        · intro c hc
          rw [String.toList_append, String.toList_append, List.append_assoc,
            head_append_nonempty _ _ hnh] at hc
          exact hn_b.1 c (hnh.trans hc)
        · intro d hd; exact hlast_r d (hgl_append d hd)
      exact ⟨hparse, hcan⟩

public theorem parseChipDecls_pretty (cs : List ChipDecl) (hcs : ∀ c ∈ cs, ChipDeclWf c) :
    parseChipDecls (prettyChipDecls cs) = .ok cs := by
  apply parseLineList_pretty ChipDeclWf parseChipLine prettyChipDecl
  · intro c hc; exact (parseChipLine_pretty c hc).1
  · intro c hc; exact (parseChipLine_pretty c hc).2
  · exact hcs

-- ============================================================================
-- 5. CompatMode Normalization & Duplicate-Merge Helpers (§2.5)
-- ============================================================================

@[expose] public def regWidthBits : RegWidth → Nat
  | .fixed n => n
  | .pair32_64 => 64
  | .na => 0

/-- Merge duplicate `RegDecl` rows (`all-registers.txt` has 32 dup `XMM/YMM` lines). -/
@[expose] public def mergeRegisters (compat : CompatMode) (rs : List RegDecl) : List RegDecl :=
  let mergeOne (acc : List RegDecl) (r : RegDecl) : List RegDecl :=
    if acc.any (fun x => x.name == r.name) then
      acc.map fun old =>
        if old.name == r.name then
          let width' :=
            if compat.fixRegWidthCmp then
              if regWidthBits r.width > regWidthBits old.width then r.width else old.width
            else r.width
          let encl' := r.enclosing <|> old.enclosing
          let enclSec' :=
            if old.enclosing != r.enclosing then old.enclosing <|> old.enclSecondary
            else old.enclSecondary
          { old with
            width := width'
            enclosing := encl'
            enclSecondary := enclSec'
            regId := r.regId <|> old.regId
            idKind := r.idKind <|> old.idKind
            printName := r.printName <|> old.printName }
        else old
    else acc ++ [r]
  rs.foldl mergeOne []

/-- Merge duplicate `WidthDecl` rows (`all-widths.txt` has 1 dup `i8`). -/
@[expose] public def mergeWidths (compat : CompatMode) (ws : List WidthDecl) :
    Except String (List WidthDecl) :=
  let step (acc : List WidthDecl) (w : WidthDecl) : Except String (List WidthDecl) :=
    if acc.any (fun x => x.name == w.name) then
      if compat.allowDupWidths then
        .ok (acc.map fun old => if old.name == w.name then w else old)
      else .error s!"duplicate width declaration: {w.name}"
    else .ok (acc ++ [w])
  ws.foldlM step []

/-- Merge duplicate `ElemType` rows (`all-element-types.txt` has 1 dup `2bf16`). -/
@[expose] public def mergeElemTypes (compat : CompatMode) (es : List ElemType) :
    Except String (List ElemType) :=
  let step (acc : List ElemType) (e : ElemType) : Except String (List ElemType) :=
    if acc.any (fun x => x.name == e.name) then
      if compat.allowDupElemTypes then
        .ok (acc.map fun old => if old.name == e.name then e else old)
      else .error s!"duplicate element type declaration: {e.name}"
    else .ok (acc ++ [e])
  es.foldlM step []

/-- Deduplicate/validate `ConvTable` entries (`DFVSTR` has 1 dup key `12`). -/
@[expose] public def mergeConvTables (compat : CompatMode) (ts : List ConvTable) :
    Except String (List ConvTable) :=
  let mergeEntries (tbl : ConvTable) : Except String ConvTable := do
    let entries ← tbl.entries.foldlM (fun acc e =>
      if acc.any (fun x => x.key == e.key) then
        if compat.allowDupDfvs then
          .ok (acc.map fun old => if old.key == e.key then e else old)
        else .error s!"duplicate conversion key '{e.key}' in table {tbl.name}"
      else .ok (acc ++ [e])) []
    .ok { tbl with entries := entries }
  ts.mapM mergeEntries

end LeanQbe.T.Examples.Xed.Spec.MetaParser2
