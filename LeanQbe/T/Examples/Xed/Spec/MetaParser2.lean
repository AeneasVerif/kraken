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

export LeanQbe.T.Examples.Xed.Spec.Lex
  (startsWithStr stripPrefixStr stripSuffixStr)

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

private def isHexOutChar (c : Char) : Bool :=
  c == 'x' || ('0' ≤ c && c ≤ '9') || ('A' ≤ c && c ≤ 'F')

private theorem hexChar_isHexOut (d : Nat) :
    isAsciiWs (hexChar d) = false ∧ isHexOutChar (hexChar d) = true := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | _ + 16 => change isAsciiWs 'F' = false ∧ isHexOutChar 'F' = true; decide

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

private theorem prettyHexNat_char_props (n : Nat) :
    ∀ c ∈ (prettyHexNat n).toList, isAsciiWs c = false ∧ isHexOutChar c = true := by
  unfold prettyHexNat natToHexChars
  rw [String.toList_ofList]
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc1
  · decide
  · rcases List.mem_cons.mp hc1 with rfl | hc2
    · decide
    · split at hc2
      · simp only [List.mem_singleton] at hc2; subst hc2; decide
      · obtain ⟨d, rfl⟩ := natToHexCharsPos_chars n c hc2
        exact hexChar_isHexOut d

public theorem prettyHexNat_safe (n : Nat) :
    SafePlainTok (prettyHexNat n) ∧ '\'' ∉ (prettyHexNat n).toList ∧
      '"' ∉ (prettyHexNat n).toList := by
  have hne : prettyHexNat n ≠ "" := fun h => by
    simpa [h, parseHexNat?] using parseHexNat_prettyHexNat n
  have hnot (c : Char) (hc : isHexOutChar c = false) : c ∉ (prettyHexNat n).toList :=
    fun hm => by rw [(prettyHexNat_char_props n c hm).2] at hc; contradiction
  exact ⟨⟨⟨⟨hne, fun c hm => (prettyHexNat_char_props n c hm).1⟩,
    hnot '#' (by decide), hnot '\\' (by decide)⟩,
    hnot '/' (by decide), hnot ':' (by decide)⟩,
    hnot '\'' (by decide), hnot '"' (by decide)⟩

-- ============================================================================
-- 2. Common Prefix / Suffix / Split Inversion Lemmas
-- ============================================================================

export LeanQbe.T.Examples.Xed.Spec.Lex
  (startsWithStr_eq stripPrefixStr_eq endsWithStr_eq stripSuffixStr_eq)

public theorem startsWithStr_false_of_ne_len {s pre : String}
    (hne : s.toList.take pre.toList.length ≠ pre.toList) :
    startsWithStr s pre = false := by
  unfold startsWithStr; exact beq_false_of_ne hne

public theorem startsWithStr_ne_head {a b : String} (ca cb : Char) (csa csb : List Char)
    (ha : a.toList = ca :: csa) (hb : b.toList = cb :: csb) (hne : ca ≠ cb) :
    startsWithStr a b = false := by
  apply startsWithStr_false_of_ne_len
  rw [ha, hb]; simp [hne]

public theorem splitFirstChars_hit_exact (sep lhs rhs : List Char)
    (hne : sep ≠ [])
    (hcross : ∀ i, i < lhs.length → ((lhs ++ sep ++ rhs).drop i).take sep.length ≠ sep) :
    splitFirstChars sep [] (lhs ++ sep ++ rhs) =
      some (String.ofList lhs, String.ofList rhs) := by
  suffices ∀ acc, splitFirstChars sep acc (lhs ++ (sep ++ rhs)) =
      some (String.ofList (acc.reverse ++ lhs), String.ofList rhs) by
    simpa [List.append_assoc] using this []
  intro acc
  induction lhs generalizing acc with
  | nil =>
    cases sep with
    | nil => exact False.elim (hne rfl)
    | cons s ss => simp [splitFirstChars]
  | cons c xs ih =>
    have hd0 : (c :: (xs ++ (sep ++ rhs))).take sep.length ≠ sep := by
      simpa [List.append_assoc] using hcross 0 (by simp)
    simp only [List.cons_append, splitFirstChars, beq_false_of_ne hd0, Bool.false_eq_true,
      ↓reduceIte]
    simpa [List.append_assoc] using ih (fun i hi => by
      simpa [List.append_assoc] using hcross (i + 1) (by simp; omega)) (c :: acc)

@[grind =] public theorem splitFirstStr_single_hit (sep : Char) (a b : String)
    (ha : sep ∉ a.toList) :
    splitFirstStr (String.ofList [sep]) (a ++ String.ofList [sep] ++ b) = some (a, b) :=
  splitFirstStr_of_head_not_mem (by simp) ha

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

public theorem canonicalLine_of_bounds {s : String}
    (hne : s ≠ "") (hh : '#' ∉ s.toList) (hn : '\n' ∉ s.toList) (hr : '\r' ∉ s.toList)
    (hhead : ∀ c, s.toList.head? = some c → isAsciiWs c = false)
    (hlast : ∀ d, s.toList.getLast? = some d → isAsciiWs d = false ∧ d ≠ '\\') :
    CanonicalLine s := by
  refine ⟨hne, hh, hn, hr, trimAscii_of_ends ?_ ?_, fun hbs => ?_⟩
  · cases hl : s.toList with | nil => trivial | cons c _ => exact hhead c (by simp [hl])
  · cases hr' : s.toList.reverse with
    | nil => trivial
    | cons d _ => exact (hlast d (by rw [List.getLast?_eq_head?_reverse, hr']; rfl)).1
  · exact (hlast '\\' (beq_iff_eq.mp hbs)).2 rfl

private theorem parseConvEntry_pretty (e : ConvEntry) (he : ConvEntryWf e) :
    parseConvEntry (prettyConvEntry e) = .ok e ∧ CanonicalLine (prettyConvEntry e) ∧
      endsWithStr (prettyConvEntry e) "::" = false := by
  rcases e with ⟨k, val⟩
  obtain ⟨hk_safe, hk_no_minus, hv⟩ := he
  dsimp only at hk_safe hk_no_minus hv
  have hcanK : CanonicalLine k := CanonicalLine.of_safeTok hk_safe.1
  have hno_m : '-' ∉ (k ++ " ").toList := by
    rw [String.toList_append]; simp [hk_no_minus]
  have hk_ne : k.isEmpty = false := String.isEmpty_eq_false_iff.mpr hk_safe.1.1.1
  cases val with
  | none =>
    unfold prettyConvEntry; dsimp only
    refine ⟨?_, ?_, ?_⟩
    · have hsp : splitFirstStr "->" (k ++ " -> error") = some (k ++ " ", " error") := by
        rw [show (" -> error" : String) = " " ++ "->" ++ " error" from rfl,
          ← String.append_assoc, ← String.append_assoc]
        exact splitFirstStr_of_head_not_mem (c := '-') (by decide) hno_m
      unfold parseConvEntry
      rw [hsp]; dsimp only
      rw [trimAscii_space_append hcanK]
      have herr : trimAscii " error" = "error" := by decide
      simp [herr, hk_ne]
    · rw [show (" -> error" : String) = " -> " ++ "error" from rfl, ← String.append_assoc]
      exact hcanK.append_mid CanonicalLine.of_decide
    · rw [endsWithStr_append_right (by decide)]; decide
  | some s =>
    obtain ⟨_, hs_hash, hs_nl, hs_cr⟩ := hv
    have hs_all : s.toList.all (fun c => c != '#' && c != '\n' && c != '\r') = true := by
      rw [List.all_eq_true]
      intro c hc
      have h1 : c ≠ '#' := fun h => hs_hash (h ▸ hc)
      have h2 : c ≠ '\n' := fun h => hs_nl (h ▸ hc)
      have h3 : c ≠ '\r' := fun h => hs_cr (h ▸ hc)
      simp [h1, h2, h3]
    have hcanQ : CanonicalLine ("'" ++ s ++ "'") :=
      CanonicalLine.append_mid CanonicalLine.of_decide CanonicalLine.of_decide hs_all
    unfold prettyConvEntry; dsimp only
    refine ⟨?_, ?_, ?_⟩
    · have hsp : splitFirstStr "->" (k ++ " -> '" ++ s ++ "'") =
          some (k ++ " ", " " ++ ("'" ++ s ++ "'")) := by
        have heq : k ++ " -> '" ++ s ++ "'" = (k ++ " ") ++ "->" ++ (" " ++ ("'" ++ s ++ "'")) := by
          simp only [show (" -> '" : String) = " " ++ ("->" ++ (" " ++ "'")) from rfl,
            String.append_assoc]
        rw [heq]
        exact splitFirstStr_of_head_not_mem (c := '-') (by decide) hno_m
      unfold parseConvEntry
      rw [hsp]; dsimp only
      rw [trimAscii_space_append hcanK, trimAscii_space_prepend, hcanQ.2.2.2.2.1]
      have hnot_err : ("'" ++ s ++ "'" == "error") = false :=
        beq_false_of_ne fun heq => by
          have := congrArg (·.toList.head?) heq
          simp [String.toList_append] at this
      simp [hk_ne, hnot_err, String.toList_append, String.ofList_toList]
    · have heq : k ++ " -> '" ++ s ++ "'" = k ++ " -> " ++ ("'" ++ s ++ "'") := by
        simp only [show (" -> '" : String) = " -> " ++ "'" from rfl, String.append_assoc]
      rw [heq]
      exact hcanK.append_mid hcanQ
    · unfold endsWithStr; simp [String.toList_append]

private theorem collectNonHeaders_exact (body rest : List String)
    (hbody : ∀ b ∈ body, endsWithStr b "::" = false)
    (hrest : match rest with | [] => True | r :: _ => endsWithStr r "::" = true) :
    collectNonHeaders (body ++ rest) = (body, rest) := by
  induction body with
  | nil =>
    cases rest with
    | nil => rfl
    | cons r rs => simp [collectNonHeaders, hrest]
  | cons b bs ih =>
    simp [collectNonHeaders, hbody b List.mem_cons_self,
      ih (fun x hx => hbody x (List.mem_cons_of_mem b hx))]

private theorem parseConvHeader_pretty (t : ConvTable) (ht : ConvTableWf t) :
    parseConvHeader (prettyConvHeader t) = .ok (t.name, t.argField) ∧
      CanonicalLine (prettyConvHeader t) ∧
      endsWithStr (prettyConvHeader t) "::" = true := by
  obtain ⟨hn_safe, hn_par, ha_safe, _, _⟩ := ht
  unfold prettyConvHeader
  refine ⟨?_, ?_, ?_⟩
  · unfold parseConvHeader
    rw [show t.name ++ "(" ++ t.argField ++ ")::" = t.name ++ "(" ++ (t.argField ++ ")::") by
        simp [String.append_assoc],
      splitFirstStr_of_head_not_mem (c := '(') (by decide) hn_par]
    dsimp only
    rw [stripSuffixStr_eq]
    simp [String.isEmpty_eq_false_iff.mpr hn_safe.1.1.1,
      String.isEmpty_eq_false_iff.mpr ha_safe.1.1.1]
  · exact ((CanonicalLine.of_safeTok hn_safe.1).append_mid
      (CanonicalLine.of_safeTok ha_safe.1)).append CanonicalLine.of_decide
  · rw [endsWithStr_append_right (by decide)]; decide

private theorem parseConvLines_pretty (ts : List ConvTable) (hts : ∀ t ∈ ts, ConvTableWf t) :
    parseConvLines (ts.flatMap fun t => prettyConvHeader t :: t.entries.map prettyConvEntry) =
      .ok ts := by
  have hent (es : List ConvEntry) (hes : ∀ e ∈ es, ConvEntryWf e) :
      parseLineList parseConvEntry (es.map prettyConvEntry) = .ok es := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp [parseLineList, (parseConvEntry_pretty e (hes e List.mem_cons_self)).1,
        ih (fun x hx => hes x (List.mem_cons_of_mem e hx)), bind, Except.bind]
  induction ts with
  | nil => rw [List.flatMap_nil, parseConvLines.eq_1]
  | cons t ts ih =>
    have ht := hts t List.mem_cons_self
    have hts' : ∀ x ∈ ts, ConvTableWf x := fun x hx => hts x (List.mem_cons_of_mem t hx)
    have hbody_ne : ∀ b ∈ t.entries.map prettyConvEntry, endsWithStr b "::" = false := by
      intro b hb; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      exact (parseConvEntry_pretty e (ht.2.2.2.2 e he)).2.2
    have hrest_hdr :
        match ts.flatMap (fun u => prettyConvHeader u :: u.entries.map prettyConvEntry) with
        | [] => True
        | r :: _ => endsWithStr r "::" = true := by
      cases ts with
      | nil => trivial
      | cons u _ => exact (parseConvHeader_pretty u (hts' u List.mem_cons_self)).2.2
    simp only [List.flatMap_cons, List.cons_append]
    rw [parseConvLines.eq_2]
    dsimp only
    rw [(parseConvHeader_pretty t ht).1]
    simp only [bind, Except.bind, collectNonHeaders_exact _ _ hbody_ne hrest_hdr,
      hent t.entries ht.2.2.2.2, ih hts']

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

@[grind .] public theorem safeTok_append {a b : String} (ha : SafeTok a) (hb : SafeTok b) :
    SafeTok (a ++ b) :=
  Lex.safeTok_append ha hb

@[grind .] public theorem safePlainTok_append {a b : String}
    (ha : SafePlainTok a) (hb : SafePlainTok b) :
    SafePlainTok (a ++ b) :=
  Lex.safePlainTok_append ha hb

private theorem parseChipExpr_pretty (e : ChipExpr) (he : ChipExprWf e) :
    parseChipExpr (prettyChipExpr e) = .ok e ∧ SafeTok (prettyChipExpr e) := by
  cases e with
  | allOf chip =>
    refine ⟨?_, safeTok_append (safeTok_append (safeTok_of_isSafeTok (by decide)) he.1)
      (safeTok_of_isSafeTok (by decide))⟩
    have hsp : stripPrefixStr "ALL_OF(" ("ALL_OF(" ++ chip ++ ")") = some (chip ++ ")") := by
      rw [String.append_assoc, stripPrefixStr_eq]
    unfold prettyChipExpr parseChipExpr; dsimp only
    rw [hsp]; dsimp only
    rw [stripSuffixStr_eq]
    simp [String.isEmpty_eq_false_iff.mpr he.1.1.1]
  | commonSubset c1 c2 =>
    obtain ⟨h1, hc1, _, h2, _⟩ := he
    refine ⟨?_, safeTok_append (safeTok_append (safeTok_append
      (safeTok_append (safeTok_of_isSafeTok (by decide)) h1) (safeTok_of_isSafeTok (by decide))) h2)
      (safeTok_of_isSafeTok (by decide))⟩
    have hno : stripPrefixStr "ALL_OF(" ("COMMON_SUBSET(" ++ c1 ++ "," ++ c2 ++ ")") = none := by
      simp [stripPrefixStr, startsWithStr, String.toList_append]
    have hsp : stripPrefixStr "COMMON_SUBSET(" ("COMMON_SUBSET(" ++ c1 ++ "," ++ c2 ++ ")") =
        some ((c1 ++ "," ++ c2) ++ ")") := by
      rw [show "COMMON_SUBSET(" ++ c1 ++ "," ++ c2 ++ ")" =
        "COMMON_SUBSET(" ++ ((c1 ++ "," ++ c2) ++ ")") by simp [String.append_assoc],
        stripPrefixStr_eq]
    unfold prettyChipExpr parseChipExpr; dsimp only
    rw [hno]; dsimp only
    rw [hsp]; dsimp only
    rw [stripSuffixStr_eq]; dsimp only
    rw [splitFirstStr_of_head_not_mem (c := ',') (by decide) hc1]
    simp [String.isEmpty_eq_false_iff.mpr h1.1.1, String.isEmpty_eq_false_iff.mpr h2.1.1]
  | notExt ext =>
    refine ⟨?_, safeTok_append (safeTok_append (safeTok_of_isSafeTok (by decide)) he.1)
      (safeTok_of_isSafeTok (by decide))⟩
    have hna : stripPrefixStr "ALL_OF(" ("NOT(" ++ ext ++ ")") = none := by
      simp [stripPrefixStr, startsWithStr, String.toList_append]
    have hnc : stripPrefixStr "COMMON_SUBSET(" ("NOT(" ++ ext ++ ")") = none := by
      simp [stripPrefixStr, startsWithStr, String.toList_append]
    have hsp : stripPrefixStr "NOT(" ("NOT(" ++ ext ++ ")") = some (ext ++ ")") := by
      rw [String.append_assoc, stripPrefixStr_eq]
    unfold prettyChipExpr parseChipExpr; dsimp only
    rw [hna]; dsimp only; rw [hnc]; dsimp only
    rw [hsp]; dsimp only
    rw [stripSuffixStr_eq]
    simp [String.isEmpty_eq_false_iff.mpr he.1.1.1]
  | lit ext =>
    obtain ⟨hs, hna, hnc, hnn⟩ := he
    refine ⟨?_, hs⟩
    unfold prettyChipExpr parseChipExpr stripPrefixStr; dsimp only
    simp [Bool.eq_false_iff.mpr hna, Bool.eq_false_iff.mpr hnc, Bool.eq_false_iff.mpr hnn,
      String.isEmpty_eq_false_iff.mpr hs.1.1]

private theorem parseChipLine_pretty (c : ChipDecl) (hc : ChipDeclWf c) :
    parseChipLine (prettyChipDecl c) = .ok c ∧ CanonicalLine (prettyChipDecl c) := by
  rcases c with ⟨nm, exprs⟩
  obtain ⟨hn, hex⟩ := hc
  dsimp only at hn hex
  have hcanN : CanonicalLine nm := CanonicalLine.of_safeTok hn.1
  have hneN : nm.isEmpty = false := String.isEmpty_eq_false_iff.mpr hn.1.1.1
  cases exprs with
  | nil =>
    unfold prettyChipDecl
    simp only [List.isEmpty_nil, ↓reduceIte]
    refine ⟨?_, hcanN.append CanonicalLine.of_decide⟩
    unfold parseChipLine
    rw [show nm ++ ":" = nm ++ ":" ++ "" by simp,
      splitFirstStr_of_head_not_mem (c := ':') (by decide) hn.2.2]
    simp [hcanN.2.2.2.2.1, hneN, tokSplit, tokSplitChars]
  | cons e es =>
    let toks := (e :: es).map prettyChipExpr
    have htoks_safe : ∀ t ∈ toks, SafeTok t := by
      intro t ht; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      exact (parseChipExpr_pretty x (hex x hx)).2
    unfold prettyChipDecl
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, hcanN.append_mid (joinSpaces_canonicalLine (by simp) htoks_safe)⟩
    have hsp : splitFirstStr ":" (nm ++ ": " ++ joinWith " " toks) =
        some (nm, " " ++ joinWith " " toks) := by
      rw [show (": " : String) = ":" ++ " " from rfl, ← String.append_assoc, String.append_assoc]
      exact splitFirstStr_of_head_not_mem (c := ':') (by decide) hn.2.2
    change parseChipLine (nm ++ ": " ++ joinWith " " toks) = .ok ⟨nm, e :: es⟩
    unfold parseChipLine
    rw [hsp]; dsimp only
    have hsplit : tokSplit (" " ++ joinWith " " toks) = toks := by
      unfold tokSplit
      rw [String.toList_append]
      have hsp : (" " : String).toList = [' '] := by decide
      rw [hsp, List.singleton_append]
      simp only [tokSplitChars, show isAsciiWs ' ' = true by decide, ↓reduceIte]
      exact tokSplit_join_canonical toks fun t ht => (htoks_safe t ht).1
    rw [hcanN.2.2.2.2.1, hneN, hsplit]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [list_mapM_ok_id parseChipExpr prettyChipExpr (e :: es)
      (fun x hx => (parseChipExpr_pretty x (hex x hx)).1)]
    rfl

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
